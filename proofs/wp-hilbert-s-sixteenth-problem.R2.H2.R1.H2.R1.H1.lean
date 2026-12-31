import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1
/-! Skeleton H1_A (v2[2..3]) for wp-hilbert-s-sixteenth-problem. -/

section -- module Hilbert16.Rolle.JetDomain



/-!
# Finiteness of regular zeros of expressions in jets

The ambient variables of a regular system can have arbitrary dimension.
The argument of each basic function is a linear image of these variables.
Only this image is required to belong to the given domain.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {E Z A B C X Y P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ B] in
theorem regular_isolated {f : A → B} {x : A} (ha : AnalyticAt ℝ f x)
    (hx : x ∈ regularZeros f) : x ∈ isolatedZeros f := by
  have := FiniteDimensional.complete ℝ A
  let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hx.2).toContinuousLinearEquiv
  have he : HasStrictFDerivAt f (e : A →L[ℝ] B) x := ha.hasStrictFDerivAt
  refine ⟨hx.1, he.eventually_left_inverse.mono fun u hu h => ?_⟩
  rw [h, ← hx.1, he.localInverse_apply_image] at hu
  exact hu.symm

variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {S : Set A} {f : A → B}

namespace RationalJet

end RationalJet

section Substitution

variable {U : Set E} {V : Set A} {q : X →L[ℝ] A} {g : X → Y}
  (hu : AnalyticOnNhd ℝ h U) (hv : IsOpen V) (hm : MapsTo π V U) (hf : RationalJet h π V f)

end Substitution

namespace JetDomain

variable (J : JetDomain D h)

include J in
theorem of_rational {D' : Domain A} (hm : MapsTo π D'.U D.U) (hf : RationalJet h π D'.U f)
    (hg : ∀ i, RationalJet f (ContinuousLinearMap.id ℝ A) D'.U (D'.g i)) :
    JetDomain D' f := by
  refine ⟨hf.analytic J.analytic D'.isOpen hm, hg, ?_⟩
  intro X Y _ _ _ _ _ _ q g hg
  exact J.rational_finite (hg.substitute J.analytic D'.isOpen hm hf)
    (D'.isOpen.preimage q.continuous) (fun _ hx => hm hx)

include J in
theorem restrict {g : E → ℝ} (hg : RationalJet h (ContinuousLinearMap.id ℝ E) D.U g)
    (ha : AnalyticOnNhd ℝ g D.U) : JetDomain (D.restrict g ha) h := by
  have hs : (D.restrict g ha).U ⊆ D.U := inter_subset_left
  refine ⟨fun _ hx => J.analytic _ (hs hx), ?_, ?_⟩
  · intro i
    exact Fin.cases (hg.mono hs) (fun j => (J.margins j).mono hs) i
  · intro X Y _ _ _ _ _ _ q f hf
    exact (J.finite q f hf).subset fun _ hx => ⟨hs hx.1, hx.2⟩

end JetDomain
end Hilbert16
end
end -- module Hilbert16.Rolle.JetDomain

section -- module Hilbert16.Rolle.Curve



/-!
# Deleting one scalar equation

Suppose the differential of the scalar equation is a nowhere-zero
multiple of a row rational in independent jets. Restricting by the
determinant of the augmented system uses only this row. On the
remaining regular curve the scalar function is one-to-one on each
connected component.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

end Hilbert16
end
end -- module Hilbert16.Rolle.Curve

section -- module Hilbert16.Rolle.Graph



/-!
# Adjoining the graph of a first integral

We record a graph slope rational in the original independent jets and
the new coordinate. The vanishing of a global analytic first integral
on the graph allows us to delete the graph equation. All higher jets
are reconstructed on the graph by the chain rule.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {X Y E Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

variable {D : Domain E} {h : E → Z} {w : E → ℝ}
  (J : JetDomain D h) (L : FirstIntegral D h w)

namespace FirstIntegral

end FirstIntegral

include J L in
/-- Closure under adjoining the graph of a first integral. -/
theorem JetDomain.addIntegral : JetDomain D (fun x => (h x, w x)) := by
  let f := fun x => (h x, w x)
  have hf : AnalyticOnNhd ℝ f D.U := fun x hx => (J.analytic x hx).prod (L.analytic x hx)
  have hr : RationalJet f (ContinuousLinearMap.id ℝ E) D.U h :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ Z ℝ) (JetPoly.leaf Jet.base)).rational
  refine ⟨hf, ?_, fun π f hp => L.finite J hp⟩
  intro i
  exact RationalJet.substitute hf D.isOpen (show MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U
    from fun _ hx => hx) hr (J.margins i) (fun _ hx => hx)

end Hilbert16
end
end -- module Hilbert16.Rolle.Graph

section -- module Hilbert16.SmallSublevels



/-!
# From regular systems to arbitrary isolated zeros

For a class closed under the differential operations of §3, finiteness
of all square regular systems also bounds isolated solutions of singular
systems. Count components of the strict sublevel sets q(f(x)) < t,
with no equations and one parameter. A sphere around each of finitely
many selected isolated zeros separates it from all other zeros at
every sufficiently small positive t.
-/

noncomputable section
open Set Function Filter
open scoped Topology

namespace Hilbert16

variable {E Z A B P X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

namespace SmallSublevels

variable (D : Domain A) (f : A → B) (hf : AnalyticOnNhd ℝ f D.U)

public def gap (z : ℝ × A) : ℝ := z.1 - Domain.quad (f z.2)

public def system : Datum ℝ A (Fin 0 → ℝ) where
  dom := (D.pull Prod.snd (fun _ => analyticAt_snd)).restrict (gap f)
    (fun z hz => analyticAt_fst.sub ((Domain.analytic_quad _).comp ((hf z.2 hz).comp analyticAt_snd)))
  f := fun _ => 0
  analytic := fun _ _ => analyticAt_const

omit [FiniteDimensional ℝ A] in
theorem mem_fibre {t : ℝ} {x : A} :
    x ∈ (system D f hf).fibre t ↔ x ∈ D.U ∧ Domain.quad (f x) < t := by
  change ((x ∈ D.U ∧ 0 < t - Domain.quad (f x)) ∧ (0 : Fin 0 → ℝ) = 0) ↔ _
  simp only [sub_pos, and_true]

include hf in
theorem separate_one {x : A} (hx : x ∈ D.U ∩ isolatedZeros f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z w : (system D f hf).fibre t, z.val = x → f w.val = 0 →
      ConnectedComponents.mk w = ConnectedComponents.mk z → w = z := by
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((D.isOpen.eventually_mem hx.1).and hx.2.2)
  have hs : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Metric.sphere x r, t < Domain.quad (f y) := by
    apply (isCompact_sphere x r).eventually_forall_of_forall_eventually
    intro y hy
    obtain ⟨hyU,hy0⟩ := hu (Metric.sphere_subset_closedBall hy)
    have hne : f y ≠ 0 := by
      intro h
      rw [hy0 h, Metric.mem_sphere, dist_self] at hy
      exact hr.ne hy
    have hp : 0 < Domain.quad (f y) := by
      unfold Domain.quad
      exact sq_pos_of_pos (norm_pos_iff.mpr ((Domain.coords B).map_ne_zero_iff.mpr hne))
    have hc : ContinuousAt (fun z : ℝ × A => Domain.quad (f z.2)) (0,y) :=
      ((Domain.analytic_quad _).comp ((hf y hyU).comp (x := ((0:ℝ),y)) analyticAt_snd)).continuousAt
    exact continuousAt_fst.eventually_lt hc hp
  filter_upwards [hs] with t ht z w hzx hw he
  suffices h : w.val ∈ Metric.closedBall x r by
    exact Subtype.ext ((hu h).2 hw |>.trans hzx.symm)
  by_contra! hh
  have hd : r ≤ dist w.val x := le_of_not_ge hh
  have hc : Continuous (fun v : (system D f hf).fibre t => dist v.val x) :=
    continuous_subtype_val.dist continuous_const
  obtain ⟨u,_,heq⟩ := isPreconnected_connectedComponent.intermediate_value
    mem_connectedComponent (ConnectedComponents.coe_eq_coe'.mp he) hc.continuousOn
    (show r ∈ Icc (dist z.val x) (dist w.val x) by simpa [hzx] using And.intro hr.le hd)
  exact (ht u.val heq).not_gt ((mem_fibre D f hf).mp u.property).2

theorem finite (hb : (system D f hf).ComponentBound) :
    (D.U ∩ isolatedZeros f).Finite := by
  classical
  obtain ⟨N,hN⟩ := hb
  by_contra hi
  obtain ⟨s,hs,hn⟩ := (show (D.U ∩ isolatedZeros f).Infinite from hi).exists_subset_card_eq (N+1)
  have H : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : ↥s, ∀ z w : (system D f hf).fibre t,
      z.val = x.val → f w.val = 0 → ConnectedComponents.mk w = ConnectedComponents.mk z → w = z :=
    eventually_all.mpr fun x => separate_one D f hf (hs x.property)
  obtain ⟨t,ht,hsep⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (H.filter_mono nhdsWithin_le_nhds)).exists
  let j : ↥s → (system D f hf).fibre t := fun x => ⟨x.val, (mem_fibre D f hf).mpr
    ⟨(hs x.property).1, by simpa [Domain.quad, (hs x.property).2.1] using ht⟩⟩
  have hinj : Injective (fun x => ConnectedComponents.mk (j x)) := by
    intro x y h
    have he := hsep y (j y) (j x) rfl (hs x.property).2.1 h
    exact Subtype.ext (congrArg (fun v : (system D f hf).fibre t => v.val) he)
  have h := (ENat.card_le_card_of_injective hinj).trans (hN t)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at h
  have : s.card ≤ N := by exact_mod_cast h
  omega

end SmallSublevels

variable {h : E → Z} {π : A →L[ℝ] E} {D : Domain E} {f : A → B}

theorem JetPoly.quad (hf : JetPoly h π f) : JetPoly h π (fun z => Domain.quad (f z)) := by
  let hg := JetPoly.linear (Domain.coords B).toContinuousLinearMap hf
  have H := JetPoly.bilin (innerSL ℝ) hg hg
  change JetPoly h π (fun z => inner ℝ (Domain.coords B (f z)) (Domain.coords B (f z))) at H
  simp only [real_inner_self_eq_norm_sq] at H
  exact H

/-- Only *regular* jet equations are assumed finite in `JetDomain`. -/
theorem JetDomain.isolated_finite (J : JetDomain D h) (hf : JetPoly h π f) :
    (π ⁻¹' D.U ∩ isolatedZeros f).Finite := by
  let U := D.pull π π.analyticAt
  have ha : AnalyticOnNhd ℝ f U.U := hf.analytic J.analytic
  let S := SmallSublevels.system U f ha
  let p := ContinuousLinearMap.snd ℝ ℝ A
  have hv : JetPoly h (π.comp p) (SmallSublevels.gap f) :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ ℝ A) .var).sub (hf.quad.pull p)
  have hp : S.Presentation h (π.comp p) D.U := by
    refine ⟨J.analytic, fun _ hz => hz.1, (JetPoly.const _).rational, ?_⟩
    intro i
    refine Fin.cases hv.rational (fun i => ?_) i
    exact ((J.margins i).pull (π.comp p)).mono (fun _ hz => hz.1)
  have hr : S.FullRank := fun _ _ _ y => ⟨0, Subsingleton.elim _ y⟩
  exact SmallSublevels.finite U f ha (S.counting_principle hr (J.finiteRegularSystems hp))

theorem JetDomain.hereditary (J : JetDomain D h) {G : Datum P X Y} {q : P × X →L[ℝ] E}
    (hg : G.Presentation h q D.U) : G.HF := by
  intro M N T _ _ _ _ _ _ _ _ _ F hd
  obtain ⟨u,_,_,hr⟩ := hg.derived hd
  obtain ⟨a,ha,he⟩ := hr.clear
  rw [he]
  exact (J.isolated_finite ha).subset fun _ hz => ⟨hr.maps hz.1, hz.2⟩

end Hilbert16
end
end -- module Hilbert16.SmallSublevels

section -- module Hilbert16.Rolle



/-!
# Exponentials and logarithms with unbounded structural coordinates

For §3.7 we start with jets whose effective arguments stay in a
compact set of joint analyticity. Logarithms of positive functions
and exponentials can then be appended, one at a time, even if their
arguments diverge. The open domain carries rational margins throughout.
Deletion of the graph equation and the counting principle give regular
finiteness. The small-sublevel argument yields hereditary finiteness.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16.JetDomain

variable {A B E Z : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {D : Domain E} {h : E → Z} {g : E → ℝ}

/-- The initial effective arguments range over a compact set.
The domain itself can have unbounded structural coordinates. -/
theorem of_compact {K : Set A} {π : E →L[ℝ] A} {f : A → B}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℝ f K) (hm : MapsTo π D.U K)
    (hh : RationalJet f π D.U h)
    (hg : ∀ i, RationalJet h (ContinuousLinearMap.id ℝ E) D.U (D.g i)) : JetDomain D h := by
  have ha := hh.analytic hf D.isOpen hm
  refine ⟨ha, hg, ?_⟩
  intro X Y _ _ _ _ _ _ q g hg
  obtain ⟨a, ha', he⟩ := (hg.substitute hf D.isOpen hm hh).clear
  refine (ha'.finite_isolated_zeros hK hf).subset ?_
  rintro z ⟨hz, hi⟩
  have heq := ((D.isOpen.preimage q.continuous).eventually_mem hz).mono he
  exact ⟨hm hz, (isolatedZeros_of_germ heq).mp (regular_isolated (hg.analytic ha z hz) hi)⟩

variable (J : JetDomain D h) (hg : RationalJet h (ContinuousLinearMap.id ℝ E) D.U g)

include J hg in
/-- Adjoin the logarithm of a positive rational expression. -/
theorem addLog (hp : ∀ x ∈ D.U, 0 < g x) :
    JetDomain D (fun x => (h x, Real.log (g x))) := by
  have hm : MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U := fun _ hx => hx
  have ha := hg.analytic J.analytic D.isOpen hm
  have hd := hg.diff J.analytic D.isOpen hm (fun x hx => (ha x hx).differentiableAt)
  let w := fun x => Real.log (g x)
  let k := fun x => (g x)⁻¹ • fderiv ℝ g x
  have hk : RationalJet h (ContinuousLinearMap.id ℝ E) D.U k :=
    (hg.inv (fun x hx => (hp x hx).ne')).smul hd
  have hw (x : E) (hx : x ∈ D.U) : HasFDerivAt w (k x) x :=
    (ha x hx).differentiableAt.hasFDerivAt.log (hp x hx).ne'
  let H := fun z : E × ℝ => z.2 - w z.1
  have hw' : AnalyticOnNhd ℝ w D.U := fun x hx => (analyticAt_log (hp x hx)).comp (ha x hx)
  apply J.addIntegral
  refine ⟨hw', H, fun z hz => analyticAt_snd.sub ((hw' z.1 hz).comp analyticAt_fst),
    fun z => k z.1, hk.pull (ContinuousLinearMap.fst ℝ E ℝ),
    fun _ _ => sub_self _, hw, ?_⟩
  intro z hz
  have he : fderiv ℝ H z = ContinuousLinearMap.snd ℝ E ℝ -
      (k z.1).comp (ContinuousLinearMap.fst ℝ E ℝ) :=
    (hasFDerivAt_snd.sub ((hw z.1 hz).comp z hasFDerivAt_fst)).fderiv
  exact ⟨1, one_ne_zero, fun v => by rw [he, one_mul]; rfl⟩

include J hg in
/-- Adjoin the exponential of a rational expression. The first integral
is `y * exp (-g x) - 1`. Its differential is a nonzero multiple of
`dy - y • dg` everywhere on the enlarged domain. -/
theorem addExp : JetDomain D (fun x => (h x, Real.exp (g x))) := by
  have hm : MapsTo (ContinuousLinearMap.id ℝ E) D.U D.U := fun _ hx => hx
  have ha := hg.analytic J.analytic D.isOpen hm
  have hd := hg.diff J.analytic D.isOpen hm (fun x hx => (ha x hx).differentiableAt)
  let p := ContinuousLinearMap.fst ℝ E ℝ
  let q := ContinuousLinearMap.snd ℝ E ℝ
  let H := fun z : E × ℝ => z.2 * Real.exp (-g z.1) - 1
  let k := fun z : E × ℝ => z.2 • fderiv ℝ g z.1
  have hk : RationalJet h p (p ⁻¹' D.U) k :=
    (JetPoly.linear q JetPoly.var).rational.smul (hd.pull p)
  apply J.addIntegral
  refine ⟨fun x hx => (ha x hx).rexp', H, ?_, k, hk, ?_, ?_, ?_⟩
  · exact fun z hz =>
      (analyticAt_snd.mul ((ha z.1 hz).comp analyticAt_fst).neg.rexp').sub analyticAt_const
  · intro x _
    simp [H, ← Real.exp_add]
  · exact fun x hx => (ha x hx).differentiableAt.hasFDerivAt.exp
  · intro z hz
    have h' := ((ha z.1 hz).differentiableAt.hasFDerivAt.comp z p.hasFDerivAt).neg.exp
    have he := ((q.hasFDerivAt.mul h').sub_const 1).fderiv
    change fderiv ℝ H z = _ at he
    refine ⟨Real.exp (-g z.1), Real.exp_ne_zero _, fun v => ?_⟩
    rw [he]
    change z.2 * (Real.exp (-g z.1) * -(fderiv ℝ g z.1 v.1)) + Real.exp (-g z.1) * v.2 =
      Real.exp (-g z.1) * (v.2 - z.2 * fderiv ℝ g z.1 v.1)
    ring

end Hilbert16.JetDomain
end
end -- module Hilbert16.Rolle

section -- module Hilbert16.Structural



/-!
# Convergent effective arguments

Proposition 3.23. Expressions may use finitely many real exponentials
and logarithms of rational expressions in jets of earlier functions.
The original open domain need not be admissible. Denominators and
positive logarithm arguments become margins on a larger admissible
domain. Only the initial effective arguments are required to converge.
-/

noncomputable section
open Set Function Filter Topology

namespace Hilbert16

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Structural

variable {A B C X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {D : Domain E} {U : Set E} {a : E → A} {f : E → B} {h : E → C}

/-- Extend a rational expression from a subset, cutting the admissible
domain only by nonvanishing of its denominator. -/
private theorem extend (J : JetDomain D h)
    (hf : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) f) :
    ∃ (D' : Domain E) (g : E → B), D'.U ⊆ D.U ∧ U ∩ D.U ⊆ D'.U ∧ JetDomain D' h ∧
      RationalJet h (ContinuousLinearMap.id ℝ E) D'.U g ∧ EqOn g f (U ∩ D'.U) := by
  obtain ⟨n, d, hn, hd, he⟩ := hf
  let δ := fun x => d x * d x
  have hδ : JetPoly h (ContinuousLinearMap.id ℝ E) δ := hd.mul hd
  let D' := D.restrict δ (hδ.analytic J.analytic)
  have hs : D'.U ⊆ D.U := inter_subset_left
  have hs' : U ∩ D.U ⊆ D'.U := fun x hx => ⟨hx.2, mul_self_pos.mpr (he x hx).1⟩
  have hne : ∀ x ∈ D'.U, d x ≠ 0 := fun _ hx => mul_self_pos.mp hx.2
  refine ⟨D', _, hs, hs', J.restrict hδ.rational _, (hd.rational.inv hne).smul hn.rational, ?_⟩
  intro x hx
  change (d x)⁻¹ • n x = f x
  rw [← (he x ⟨hx.1, hs hx.2⟩).2, inv_smul_smul₀ (hne _ hx.2)]

private theorem substitute {g : E → B} (J : JetDomain D h) (hU : IsOpen U)
    (hr : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a)
    (hg : RationalJet a (ContinuousLinearMap.id ℝ E) U g) :
    RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) g :=
  RationalJet.substitute J.analytic (hU.inter D.isOpen) (fun _ hx => hx.2)
    hr (hg.mono inter_subset_left) (fun _ hx => hx)

private theorem accumulate {g g' : E → ℝ} {D' : Domain E} (hs : D'.U ⊆ D.U)
    (hr : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a)
    (J' : JetDomain D' (fun x => (h x, g' x))) (he : EqOn g' g (U ∩ D'.U)) :
    RationalJet (fun x => (h x, g' x)) (ContinuousLinearMap.id ℝ E)
      (U ∩ D'.U) (fun x => (a x, g x)) := by
  let H := fun x => (h x, g' x)
  have hh : RationalJet H (ContinuousLinearMap.id ℝ E) D'.U h :=
    (JetPoly.linear (ContinuousLinearMap.fst ℝ C ℝ) (JetPoly.leaf Jet.base)).rational
  have hg : RationalJet H (ContinuousLinearMap.id ℝ E) (U ∩ D'.U) g' :=
    (JetPoly.linear (ContinuousLinearMap.snd ℝ C ℝ) (JetPoly.leaf Jet.base)).rational
  have ha : RationalJet H (ContinuousLinearMap.id ℝ E) (U ∩ D'.U) a :=
    RationalJet.substitute J'.analytic D'.isOpen (fun _ hx => hx) hh
      (hr.mono (inter_subset_inter_right U hs)) (fun _ hx => hx.2)
  exact ha.pair (hg.congr he)

theorem finite (hf : Structural U a f) (hU : IsOpen U) (J : JetDomain D h)
    (ha : RationalJet h (ContinuousLinearMap.id ℝ E) (U ∩ D.U) a) :
    ((U ∩ D.U) ∩ isolatedZeros f).Finite := by
  induction hf generalizing C D with
  | stop hg =>
    obtain ⟨n, hn, he⟩ := (substitute J hU ha hg).clear
    refine (J.isolated_finite hn).subset ?_
    rintro z ⟨hz, hi⟩
    exact ⟨hz.2, (isolatedZeros_of_germ (((hU.inter D.isOpen).eventually_mem hz).mono he)).mp hi⟩
  | exp hg _ ih =>
    obtain ⟨D', k, hs, ht, J', hk, he⟩ := extend J (substitute J hU ha hg)
    have J'' := J'.addExp hk
    have hx := accumulate hs ha J'' (fun _ hx => congrArg Real.exp (he hx))
    exact (ih J'' hx).subset fun _ hu => ⟨⟨hu.1.1, ht hu.1⟩, hu.2⟩
  | log hg hp _ ih =>
    obtain ⟨D', k, hs, ht, J', hk, he⟩ := extend J (substitute J hU ha hg)
    have hak := hk.analytic J'.analytic D'.isOpen (fun _ hx => hx)
    let G := D'.restrict k hak
    have hGD : G.U ⊆ D'.U := inter_subset_left
    have JG : JetDomain G (fun x => (h x, Real.log (k x))) :=
      (J'.restrict hk hak).addLog (hk.mono hGD) (fun _ hx => hx.2)
    have hx := accumulate (hGD.trans hs) ha JG (fun _ hx => congrArg Real.log (he ⟨hx.1, hGD hx.2⟩))
    refine (ih JG hx).subset ?_
    rintro z ⟨hz, hi⟩
    have hpos : 0 < k z := by rw [he ⟨hz.1, ht hz⟩]; exact hp z hz.1
    exact ⟨⟨hz.1, ht hz, hpos⟩, hi⟩

private def whole (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Domain E where
  U := univ
  isOpen := isOpen_univ
  size := 0
  g := Fin.elim0
  positive i := Fin.elim0 i
  analytic i := Fin.elim0 i
  complete _ _ := by simp

/-- The ambient domain can be arbitrary. All isolated solutions whose
initial effective arguments are sufficiently close to an analytic
extension point lie in one finite set. -/
theorem finite_near {π : E →L[ℝ] X} {b : X → Y} {x : X}
    (hf : Structural U a f) (hU : IsOpen U) (ha : RationalJet b π U a)
    (hb : AnalyticAt ℝ b x) :
    ∃ V ∈ 𝓝 x, ((U ∩ π ⁻¹' V) ∩ isolatedZeros f).Finite := by
  let e := Domain.coords X
  have hn : ∀ᶠ u in 𝓝 (e x), AnalyticAt ℝ b (e.symm u) :=
    e.symm.continuous.continuousAt.eventually (by simpa using hb.eventually_analyticAt)
  obtain ⟨r, hr, hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let K := e.symm '' Metric.closedBall (e x) r
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.symm.continuous
  have haK : AnalyticOnNhd ℝ b K := by rintro _ ⟨y, hy, rfl⟩; exact hh hy
  let V := {y | Domain.quad (y - x) < r ^ 2}
  have hv : V ∈ 𝓝 x := by
    have hc : Continuous (fun y : X => Domain.quad (y - x)) := by
      unfold Domain.quad
      fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa [Domain.quad] using sq_pos_of_pos hr)
  obtain ⟨p, q, hp, hq, hval⟩ := ha
  let H := fun z => (p z, q z)
  let G := fun z => r ^ 2 - Domain.quad (π z - x)
  have hG : JetPoly H (ContinuousLinearMap.id ℝ E) G :=
    (JetPoly.const _).sub (((JetPoly.linear π JetPoly.var).sub (JetPoly.const x)).quad)
  have hGa : AnalyticOnNhd ℝ G univ := fun z _ =>
    analyticAt_const.sub ((Domain.analytic_quad _).comp ((π.analyticAt z).sub analyticAt_const))
  let D := (whole E).restrict G hGa
  have hD : D.U = π ⁻¹' V := by ext z; simp [D, Domain.restrict, whole, G, V]
  have hm : MapsTo π D.U K := by
    intro z hz
    rw [hD] at hz
    refine ⟨e (π z), ?_, e.symm_apply_apply _⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    exact ((sq_lt_sq₀ (norm_nonneg _) hr.le).mp hz).le
  have J : JetDomain D H := by
    apply JetDomain.of_compact hK haK hm (hp.pair hq).rational
    exact Fin.cases hG.rational (fun i => Fin.elim0 i)
  have hp' : JetPoly H (ContinuousLinearMap.id ℝ E) p :=
    JetPoly.linear (ContinuousLinearMap.fst ℝ A ℝ) (JetPoly.leaf Jet.base)
  have hq' : JetPoly H (ContinuousLinearMap.id ℝ E) q :=
    JetPoly.linear (ContinuousLinearMap.snd ℝ A ℝ) (JetPoly.leaf Jet.base)
  refine ⟨V, hv, ?_⟩
  rw [← hD]
  exact hf.finite hU J ⟨p, q, hp', hq', fun z hz => hval z hz.1⟩

/-- Proposition 3.23 for a finite differential expression with structural
logarithms and exponentials. The sequence can already be a subsequence.
The graph variables, multipliers and reciprocal values can diverge. -/
theorem finite_of_convergent {π : E →L[ℝ] X} {b : X → Y} {x : X}
    (hf : Structural U a f) (hU : IsOpen U) (ha : RationalJet b π U a)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f)
    (hx : Tendsto (π ∘ z) atTop (𝓝 x)) (hb : AnalyticAt ℝ b x) : (range z).Finite := by
  obtain ⟨V, hV, hfin⟩ := hf.finite_near hU ha hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hV)
  refine (((finite_Iio N).image z).union hfin).subset ?_
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i N with h | h
  · exact Or.inl ⟨i, h, rfl⟩
  · exact Or.inr ⟨⟨(hz i).1, hN i h⟩, (hz i).2⟩

end Structural
end Hilbert16
end
end -- module Hilbert16.Structural

section -- module Hilbert16.Continuation.Extensions



/-!
# Effective arguments at the boundary (§§3.23, 14.32)

A total function in Lean can have arbitrary values off its declared open set.
Only agreement on that set is needed, even for expressions containing jets.
-/ 

noncomputable section
open Set Function Filter Topology
namespace Hilbert16

variable {E X Y A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {U U' : Set E} {W : Set X} {a : E → A} {f : E → B}
  {π : E →L[ℝ] X} {b : X → Y} {x : X}

theorem Structural.mono (hf : Structural U a f) (hs : U' ⊆ U) : Structural U' a f := by
  induction hf with
  | stop hg => exact .stop (hg.mono hs)
  | exp hg _ ih => exact .exp (hg.mono hs) ih
  | log hg hp _ ih => exact .log (hg.mono hs) (fun y hy => hp y (hs hy)) ih

theorem Structural.finite_near_extension (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (he : ExtendsAt b W x) :
    ∃ V ∈ 𝓝 x, ((U ∩ π ⁻¹' V) ∩ isolatedZeros f).Finite := by
  obtain ⟨g,hg,he⟩ := he
  obtain ⟨T,hT,ht,hx⟩ := mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  let S := U ∩ π ⁻¹' T
  have hS : IsOpen S := ho.inter (ht.preimage π.continuous)
  have hW : AnalyticOnNhd ℝ g (T ∩ W) := fun _ hv => (hT hv.1).1
  have hh : RationalJet g (ContinuousLinearMap.id ℝ X) (T ∩ W) b :=
    (JetPoly.leaf Jet.base).rational.congr (fun _ hv => (hT hv.1).2 hv.2)
  have h₁ : RationalJet g π S a :=
    RationalJet.substitute hW (ht.inter hw) (fun _ hv => hv) hh
      (ha.mono inter_subset_left) (fun _ hv => ⟨hv.2,hm hv.1⟩)
  obtain ⟨V,hV,hfin⟩ := (hf.mono inter_subset_left).finite_near hS h₁ hg
  refine ⟨T ∩ V,inter_mem (ht.mem_nhds hx) hV,hfin.subset ?_⟩
  exact fun _ hv => ⟨⟨⟨hv.1.1,hv.1.2.1⟩,hv.1.2.2⟩,hv.2⟩

theorem Structural.finite_of_extension (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f)
    (hx : Tendsto (π ∘ z) atTop (𝓝 x)) (he : ExtendsAt b W x) : (range z).Finite := by
  obtain ⟨V,hV,hfin⟩ := hf.finite_near_extension ho ha hw hm he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx hV)
  refine (((finite_Iio N).image z).union hfin).subset ?_
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i N with h | h
  · exact Or.inl ⟨i,h,rfl⟩
  · exact Or.inr ⟨⟨(hz i).1,hN i h⟩,(hz i).2⟩

/-- In a finite-dimensional space a sequence with no convergent
subsequence escapes every ball. -/
theorem escapes_of_no_limit {u : ℕ → X}
    (h : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x, ¬ Tendsto (u ∘ φ) atTop (𝓝 x)) :
    Tendsto (fun i => ‖u i‖) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  by_contra hn
  have hk : ∃ᶠ i in atTop, u i ∈ Metric.closedBall 0 R := by
    refine (not_eventually.mp hn).mono fun i hi => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_ge hi
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0:X) R).tendsto_subseq' hk
  exact h φ hφ x hx

/-- Only extension at actual finite subsequential limits is required.
No lower bound on the margins of the solutions is imposed. -/
theorem Structural.escape (hf : Structural U a f)
    (ho : IsOpen U) (ha : RationalJet b π U a) (hw : IsOpen W) (hm : MapsTo π U W)
    (z : ℕ → E) (hz : ∀ i, z i ∈ U ∩ isolatedZeros f) (hinj : Injective z)
    (he : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ x, Tendsto (π ∘ z ∘ φ) atTop (𝓝 x) →
      ExtendsAt b W x) :
    Tendsto (fun i => ‖π (z i)‖) atTop atTop := by
  refine escapes_of_no_limit (u := π ∘ z) fun φ hφ x hx => ?_
  exact infinite_range_of_injective (hinj.comp hφ.injective)
    (hf.finite_of_extension ho ha hw hm (z ∘ φ) (fun i => hz (φ i)) hx (he φ hφ x hx))

end Hilbert16
end
end -- module Hilbert16.Continuation.Extensions

section -- module Hilbert16.Continuation.Path



/-!
# From a vanishing tail to failure of isolation (Lemma 14.31)

Only the weighted equation must extend analytically along the path.
The graph branches need persist just near the hit. The varying free
coordinate is a function of the original tuple.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Continuation

variable {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero E] [Zero Z]

/-- Local uniqueness of the new coordinates over the hit suffices. -/
theorem lift_isolated {f : X → E} {g : Y → Z} {p : Y → X} {y : Y}
    (hc : ContinuousAt p y) (hg : g y = 0)
    (hproj : ∀ᶠ v in 𝓝 y, g v = 0 → f (p v) = 0 ∧ (p v = p y → v = y))
    (hf : p y ∈ isolatedZeros f) : y ∈ isolatedZeros g := by
  refine ⟨hg,?_⟩
  filter_upwards [hproj, hc.eventually hf.2] with v hv hv' h
  exact (hv h).2 (hv' (hv h).1)

/-- A real-analytic determination on a connected interval containing
a half-line vanishes everywhere if it vanishes eventually. -/
theorem zero_on_interval {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {I : Set ℝ} {g : ℝ → B} (hi : IsPreconnected I) (ht : I ∈ atTop)
    (ha : AnalyticOnNhd ℝ g I) (hz : ∀ᶠ t in atTop, g t = 0) :
    EqOn g (fun _ => 0) I := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hz.and ht)
  have he : g =ᶠ[𝓝 (T+1)] (fun _ => 0) :=
    (eventually_gt_nhds (lt_add_one T)).mono fun u hu => (hT _ hu.le).1
  exact ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hi
    (hT _ (lt_add_one T).le).2 he

theorem Hit.not_isolated {f : X → E} {x : X} (H : Hit f x)
    (hz : ∀ᶠ u in atTop, H.sumSq u = 0) : x ∉ isolatedZeros f := by
  have he := zero_on_interval H.connected H.forward H.analytic hz
  rintro ⟨_,hi⟩
  rw [← H.through] at hi
  have ht : ∀ᶠ t in 𝓝 H.time, t ≤ H.time := by
    filter_upwards [H.near,H.moves,H.equations,H.continuous.eventually hi] with t h₁ h₂ h₃ h₄
    by_contra! h
    have hh := h₂ h
    rw [h₄ (h₃ (he h₁)),H.through] at hh
    exact lt_irrefl _ hh
  obtain ⟨t,ht,ht'⟩ := ht.exists_gt
  exact ht.not_ge ht'

/-- Nonvanishing weights can be used to remove pole factors without
changing the zero set, before or after applying the test. -/
theorem weighted_squares {ι : Type*} [Fintype ι] (m v : ι → ℝ) (hm : ∀ i, m i ≠ 0) :
    (∑ i, (m i * v i)^2) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => sq_nonneg (m i * v i))).mp h
    ext i
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (h' i (Finset.mem_univ _)))).resolve_left (hm i)
  · rintro rfl
    simp

section SlowReturn

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The ordinary inputs along the test (14.16). -/
public def slow (a b : A) (δ s t : ℝ) : A := b + Real.exp (-δ*(t-s)) • (a-b)

@[simp] theorem slow_hit (a b : A) (δ s : ℝ) : slow a b δ s s = a := by
  simp [slow]

theorem slow_analytic (a b : A) (δ s t : ℝ) : AnalyticAt ℝ (slow a b δ s) t :=
  analyticAt_const.add (((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).rexp).smul
    analyticAt_const)

theorem slow_tendsto (a b : A) {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Tendsto (slow a b δ s) atTop (𝓝 b) := by
  have h : Tendsto (fun t : ℝ => -δ*(t-s)) atTop atBot :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos hδ)
  have hh := (Real.tendsto_exp_atBot.comp h).smul_const (a-b)
  unfold slow
  simpa using hh.const_add b

theorem slow_room (a b : A) {δ s t B : ℝ} (hδ : 0 ≤ δ) (ht : s-B ≤ t) :
    ‖slow a b δ s t - b‖ ≤ Real.exp (δ*B) * ‖a-b‖ := by
  rw [slow,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr ht)]

end SlowReturn
end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Path

section -- module Hilbert16.Continuation.Reduction



/-!
# Analytic inputs to the hereditary finiteness argument (§14.32)

The representation may change on passing to a subsequence. In
particular the number of fractions of a passage need not be bounded
over the domain of the system. The entire system of enlarged equations
is fixed on the chosen subsequence. All isolated points here are in the
total space, with parameters free.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation

variable {X E : Type} [TopologicalSpace X] [Zero E]
  {f : X → E} {x : X} {z : ℕ → X}

theorem FlatRoot.zero {H : Hit f x} (K : FlatRoot H) : ∀ᶠ u in atTop, H.sumSq u = 0 := by
  have hz := K.S.root_zero K.holomorphic K.noDefects K.connected K.flat K.comparison
    K.edge_nonneg K.boundary K.inner
  filter_upwards [K.ray] with u hu
  exact Complex.ofReal_eq_zero.mp (hu.2.symm.trans (hz hu.1))

namespace Enlargement

variable {V W A B C : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable (L : Enlargement f z V W A B C)

theorem injective (hi : Injective z) : Injective L.points := by
  intro i j he
  apply L.increasing.injective
  apply hi
  rw [← L.projects, ← L.projects, he]

theorem isolated (hz : ∀ i, z i ∈ isolatedZeros f) (i : ℕ) : L.points i ∈ isolatedZeros L.eqn :=
  lift_isolated (L.continuous i) (L.solves i) (L.germ i) (by rw [L.projects]; exact hz _)

/-- Step 2 of §14.32. Even the whole enlarged sequence must escape.
The norm is only that of the arguments of nonstructural leaves. -/
theorem escape (hi : Injective z) (hz : ∀ i, z i ∈ isolatedZeros f) :
    Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop :=
  L.formula.escape L.isOpen L.jets L.openBox L.inBox L.points
    (fun i => ⟨L.member i,L.isolated hz i⟩) (L.injective hi) L.extensions

/-- A single successful test already suffices for the contradiction. -/
public def TestOnEscape : Prop :=
  Tendsto (fun i => ‖L.args (L.points i)‖) atTop atTop →
    ∃ (i : ℕ) (H : Hit L.eqn (L.points i)), Nonempty (FlatRoot H)

theorem impossible (h : L.TestOnEscape) (hi : Injective z) (hz : ∀ i, z i ∈ isolatedZeros f) :
    False := by
  obtain ⟨i,H,⟨K⟩⟩ := h (L.escape hi hz)
  exact H.not_isolated K.zero (L.isolated hz i)

end Enlargement

/-- The analytic obligation for one sequence. In particular, no
uniform asymptotic constants over all such sequences are required. -/
public def HasTest (f : X → E) (z : ℕ → X) : Prop :=
  ∃ (V W A B C : Type)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
    (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : FiniteDimensional ℝ B)
    (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : FiniteDimensional ℝ C)
    (L : Enlargement f z V W A B C), L.TestOnEscape

theorem finite {U : Set X}
    (h : ∀ z : ℕ → X, Injective z → (∀ i, z i ∈ U ∩ isolatedZeros f) → HasTest f z) :
    (U ∩ isolatedZeros f).Finite := by
  by_contra hn
  let e := Set.Infinite.natEmbedding (U ∩ isolatedZeros f) hn
  let s := fun i => (e i).val
  have hi : Injective s := Subtype.val_injective.comp e.injective
  obtain ⟨V,W,A,B,C,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,L,hL⟩ := h s hi (fun i => (e i).property)
  exact L.impossible hL hi (fun i => (e i).property.2)

variable {P Q R : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

public def SequenceTests (D : Datum P Q R) : Prop :=
  ∀ {A B C : Type}
      [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    (G : Datum A B C), D.Derived G → ∀ z : ℕ → A × B,
      Injective z → (∀ i, z i ∈ G.isolated) → HasTest G.f z

theorem hereditary {D : Datum P Q R} (h : SequenceTests D) : D.HF := by
  intro A B C _ _ _ _ _ _ _ _ _ G hd
  rw [G.isolated_eq]
  exact finite fun z hi hz => h G hd z hi (fun i => G.isolated_eq.symm ▸ hz i)

end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Reduction

section -- module Hilbert16.Expansion.Quasianalytic



/-!
# Quasianalyticity along one test (§6.2)

A coefficient in this theorem can itself be a germ or a pair of
germs. One must supply transition and gluing data for every finite
budget on the test. These include the geometry and defect costs at
the targets. Flatness is a conclusion.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion
open Maximum

namespace Chart
variable {ι A : Type*} [Zero A] (C : Chart ι A)

/-- Earlier zero subtrees may precede a nonzero selected coefficient. -/
theorem isolate_first (h : C.AllOrders) {i : ι} {a M : ℝ} {I : Finset ℝ}
    (hB : C.Budget i a M I) (he : ∀ b ∈ I, b < a → ∀ e, C.array i (b :: e) = 0) :
    (C.level i).K.isolates (C.level i).band (C.level i).child a := by
  obtain ⟨hi,hm,ht,hg⟩ := hB
  refine Collars.isolate_ordered ht hi hm fun b hb hba hb' => ?_
  rcases hg b hb hba.le hb' with ⟨_,hc,_⟩ | ⟨j,_,h₁,_,h₃,h₄⟩
  · exact Collars.small_congr (C.level i).K.small_zero (hc (he b hb hba []))
  · have hz : C.ZeroAt j := fun e => (h₁ e).trans (he b hb hba e)
    exact Collars.small_congr (h₄.small (C.flat h hz)) h₃

/-- Theorem 6.2(iii) with an explicit root domain and its proxy
coordinates. Only eventual agreement on the real ray is needed. -/
theorem root_zero (h : C.AllOrders) {i : ι} (hi : C.ZeroAt i) (S : Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : EqOn S.G (fun _ => 0) S.Ω := by
  have hf : FlatRay S.G (C.level i).scale := by
    intro N hN
    obtain ⟨B,hB⟩ := C.flat h hi N hN
    refine ⟨B,?_⟩
    filter_upwards [hr,hB] with u hu hv
    rwa [hu.1]
  exact S.root_zero hg hq hp hf (hr.mono fun _ h => h.2) ha hb ht

end Chart
end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Quasianalytic

section -- module Hilbert16.Continuation.Quasianalytic



/-!
# From zero arrays to a contradiction at an isolated hit (§14.31)

The arrays and the domains are allowed to depend on the test.
All sufficient gluing and maximum-principle inputs are explicit.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Continuation

variable {X E : Type} [TopologicalSpace X] [Zero E] {f : X → E} {x : X}
  {ι A : Type*} [Zero A]

/-- Supply all-orders gluing data and the defect-free root domain
instead of a flatness hypothesis on the test. -/
public def flatRootOfArray (H : Hit f x) (C : Expansion.Chart ι A)
    (h : C.AllOrders) (i : ι) (hi : C.ZeroAt i) (S : Maximum.Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u)
    (he : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : FlatRoot H where
  S := S
  holomorphic := hg
  noDefects := hq
  connected := hp
  ray := hr
  scale := (C.level i).scale
  flat := by
    intro N hN
    obtain ⟨B,hB⟩ := C.flat h hi N hN
    refine ⟨B,?_⟩
    filter_upwards [he,hB] with u hu hb
    rwa [hu.1]
  comparison := he.mono fun _ h => h.2
  edge := a
  edge_nonneg := ha
  boundary := hb
  inner := ht

theorem not_isolated_of_zero_array (H : Hit f x) (C : Expansion.Chart ι A)
    (h : C.AllOrders) (i : ι) (hi : C.ZeroAt i) (S : Maximum.Setting)
    (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0) (hp : IsPreconnected S.Ω)
    (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ S.Ω ∧ S.G u = H.sumSq u)
    (he : ∀ᶠ u : ℝ in atTop, S.G u = (C.level i).G u ∧ (S.L u).re ≤ (C.level i).scale u + 1)
    (a : ℝ) (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : x ∉ isolatedZeros f :=
  H.not_isolated (flatRootOfArray H C h i hi S hg hq hp hr he a ha hb ht).zero

end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Quasianalytic

section -- module Hilbert16.Continuation.Identity



/-!
# Vanishing on a full neighbourhood of an anchor (§§8.38, 8.88)

A different budget, starting point and complex domain may be
used for every independent derivative. No intersection of a
countable family of real neighbourhoods is taken.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

public def diagonal (f : E → ℝ) (n : ℕ) (v : E) (x : E) :=
  iteratedFDeriv ℝ n f x (fun _ => v)

theorem zero_germ (hf : AnalyticAt ℝ f x) (h : ∀ n v, diagonal f n v x = 0) :
    f =ᶠ[𝓝 x] 0 := by
  obtain ⟨p,r,hr⟩ := hf
  filter_upwards [Metric.eball_mem_nhds x hr.r_pos] with y hy
  have hv : y-x ∈ Metric.eball 0 r := by simpa [Metric.mem_eball,edist_eq_enorm_sub] using hy
  have hs := hr.hasSum_iteratedFDeriv hv
  unfold diagonal at h
  simp only [h,smul_zero,add_sub_cancel] at hs
  exact hs.unique hasSum_zero

theorem VanishingTest.tail {g : ℝ → ℝ} (H : VanishingTest g) : ∀ᶠ u in atTop, g u = 0 := by
  have hz := H.chart.root_zero H.orders H.array H.setting H.hol H.noDefects H.connected
    H.scale H.nonneg H.boundary H.inner
  filter_upwards [H.matchRay] with u hu
  exact Complex.ofReal_eq_zero.mp (hu.2.symm.trans (hz hu.1))

/-- Joint analyticity of the equation on the input domain is
enough to continue the independent derivatives along the path. -/
theorem identity_of_tests {D : Set E} {I : Set ℝ} {γ : ℝ → E} {t : ℝ}
    (ho : IsOpen D) (hf : AnalyticOnNhd ℝ f D)
    (hc : IsPreconnected I) (hI : I ∈ atTop) (ht : t ∈ I)
    (hp : MapsTo γ I D) (ha : AnalyticOnNhd ℝ γ I)
    (h : ∀ n v, Nonempty (VanishingTest (diagonal f n v ∘ γ))) :
    f =ᶠ[𝓝 (γ t)] 0 ∧ EqOn f (fun _ => 0) (connectedComponentIn D (γ t)) := by
  have hx := hp ht
  have hz : f =ᶠ[𝓝 (γ t)] 0 := by
    apply zero_germ (hf _ hx)
    intro n v
    obtain ⟨H⟩ := h n v
    have hd : AnalyticOnNhd ℝ (diagonal f n v ∘ γ) I := by
      intro u hu
      have hh := ((hf.iteratedFDeriv_of_isOpen ho n) _ (hp hu)).comp (ha u hu)
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ (fun _ => v)).analyticAt _).comp hh
    exact zero_on_interval hc hI hd H.tail ht
  refine ⟨hz,?_⟩
  exact (hf.mono (connectedComponentIn_subset _ _)).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) hz

end Hilbert16.Continuation
end
end -- module Hilbert16.Continuation.Identity

section -- module Hilbert16.Elimination.Newton



/-!
# A fixed inverse on a root ball (§§6.34, 7.3, 8.3)

The iteration uses one approximate inverse for the whole ball.
The image radius and displacement depend on the inverse norm,
while the contraction constant is fixed to one half.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped NNReal ContDiff

namespace Hilbert16.Elimination

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace Newton
variable {f : E → E} {A : E →L[𝕜] E} {x y z p : E} {r : ℝ} (h : Newton f A x r)

variable [NormedSpace ℝ E]
include h

end Newton
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Newton

section -- module Hilbert16.Elimination.Branch



/-!
# Analytic determination of a regular root on an open domain

The domain of independent inputs can be disconnected or unbounded.
Uniqueness in the common ball fixes the branch on every input.
-/

noncomputable section
open Function Filter Metric Set Topology
open scoped ContDiff
namespace Hilbert16.Elimination

variable {𝕜 E P : Type*} [RCLike 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace RootBox
variable [NormedSpace ℝ E] [CompleteSpace E]
  {U : Set P} {F : P × E → E} {A : E →L[𝕜] E} {x : E} {r : ℝ} (B : RootBox U F A x r)
  {p : P}

/-- A residual bound transports through a selected root. -/
theorem stability {F' : P × E → E} {A' : E →L[𝕜] E} (B' : RootBox U F' A' x r)
    (hp : p ∈ U) {ε : ℝ} (he : ∀ y ∈ closedBall x r, ‖F (p,y) - F' (p,y)‖ ≤ ε) :
    dist (B'.root p) (B.root p) ≤ 2 * ‖A‖ * ε := by
  obtain ⟨hy,hz⟩ := B'.spec hp
  have hh := ball_subset_closedBall hy
  have hl := he _ hh
  rw [hz,sub_zero] at hl
  calc
    _ ≤ _ := B.displacement hp hh
    _ ≤ 2 * (‖A‖ * ε) := mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end RootBox
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Branch

section -- module Hilbert16.Continuation.Sheet



/-!
# Implicit graph equations and independent matrix coordinates

Retain the inverse of the state Jacobian as an independent
coordinate. The differential of the whole augmented graph, and
hence every fixed derivative, is polynomial in the new variables
and in the jets of the defining equation. No estimate on the
determinant at a limit point is needed.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : P × E → E} {s : P → E} {U : Set P} {W : Set (P × E)}

namespace Sheet

public def lift (F : P × E → E) (s : P → E) (p : P) : Space P E :=
  ((p,s p),Ring.inverse (ds F (p,s p)))

variable (L : Sheet U W F s)

theorem poly_ds : JetPoly F (ContinuousLinearMap.id ℝ _) (ds F) :=
  (JetPoly.leaf Jet.base.next).clmComp (.const _)

theorem poly_dp : JetPoly F (ContinuousLinearMap.id ℝ _) (dp F) :=
  (JetPoly.leaf Jet.base.next).clmComp (.const _)

theorem poly_velocity : JetPoly F (ContinuousLinearMap.fst ℝ _ _) (velocity F) :=
  (JetPoly.const _).clmProd
    ((JetPoly.linear (ContinuousLinearMap.snd ℝ (P × E) (E →L[ℝ] E)) .var).clmComp (poly_dp.pull (ContinuousLinearMap.fst ℝ (P × E) (E →L[ℝ] E)))).neg

include L in
omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem graph_derivative {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun x => (x,s x)) (velocity F (lift F s p)) p := by
  have h := (hasFDerivAt_id p).prodMk (L.branch p hp).differentiableAt.hasFDerivAt
  have hh := (L.analytic _ (L.graph p hp)).differentiableAt.hasFDerivAt.comp p h
  have hz : (fun _ => (0:E)) =ᶠ[𝓝 p] F ∘ (fun x => (x,s x)) :=
    (L.openSet.eventually_mem hp).mono fun v hv => (L.solves v hv).symm
  have he := (hh.congr_of_eventuallyEq hz).unique (hasFDerivAt_const (0:E) p)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext rfl ?_)
  let A := ds F (p,s p)
  let B := Ring.inverse A
  have hA : Function.LeftInverse B A := fun u =>
    congrArg (fun Q : E →L[ℝ] E => Q u) (Ring.inverse_mul_cancel _ (L.regular p hp))
  have hv := congrArg (fun q : P →L[ℝ] E => q v) he
  change fderiv ℝ F (p,s p) (v,fderiv ℝ s p v) = 0 at hv
  rw [show (v,fderiv ℝ s p v) = (v,0) + (0,fderiv ℝ s p v) by simp,map_add] at hv
  change dp F (p,s p) v + A (fderiv ℝ s p v) = 0 at hv
  change fderiv ℝ s p v = - B (dp F (p,s p) v)
  rw [← map_neg,← eq_neg_of_add_eq_zero_right hv,hA]

private theorem derivative_inverse (A : E →L[ℝ] E) (ha : IsUnit A) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (Ring.inverse A) (Ring.inverse A)) A := by
  obtain ⟨a,rfl⟩ := ha
  rw [Ring.inverse_unit]
  exact hasFDerivAt_ringInverse a

include L in
theorem differential :
    DifferentialLift U (lift F s) (ContinuousLinearMap.fst ℝ _ _) F W := by
  refine ⟨L.openSet,L.graph,L.analytic,?_⟩
  let π := ContinuousLinearMap.fst ℝ (P × E) (E →L[ℝ] E)
  have hB : JetPoly F π (fun z => z.2) :=
    JetPoly.linear (ContinuousLinearMap.snd ℝ (P × E) (E →L[ℝ] E)) JetPoly.var
  obtain ⟨d,hd,hd'⟩ := poly_ds.derivative L.analytic
  have hD : JetPoly F π (velocity F) := poly_velocity
  have hj := (JetPoly.bilin (T := (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E))
    (ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E)) hB hB).neg
  refine ⟨_,hD.clmProd (hj.clmComp ((hd.pull π).clmComp hD)),fun p hp => ?_⟩
  have he := L.graph_derivative hp
  have hd₁ : HasFDerivAt (ds F) (d (p,s p)) (p,s p) := hd' (p,s p) (L.graph p hp)
  have hd₂ := hd₁.comp p he
  have hi := derivative_inverse (ds F (p,s p)) (L.regular p hp)
  have hd₃ := hi.comp p hd₂
  exact he.prodMk hd₃

end Sheet

theorem Elimination.RootBox.sheet {A : E →L[ℝ] E} {x : E} {r : ℝ}
    (B : Elimination.RootBox U F A x r) :
    Sheet U (U ×ˢ Metric.closedBall x r) F B.root := by
  have hm (p) (hp : p ∈ U) := Metric.ball_subset_closedBall (B.spec hp).1
  refine ⟨B.openSet,fun v hv => B.analytic _ hv.1 _ hv.2,
    fun p hp => ⟨hp,hm p hp⟩,B.analytic_root,fun _ hp => (B.spec hp).2,fun p hp => ?_⟩
  have he : fderiv ℝ (fun y => F (p,y)) (B.root p) = ds F (p,B.root p) :=
    ((B.analytic _ hp _ (hm _ hp)).differentiableAt.hasFDerivAt.comp
      (B.root p) (hasFDerivAt_prodMk_right p _)).fderiv
  obtain ⟨e,he'⟩ := (B.localNewton _ hp).regular (hm _ hp)
  exact ⟨e.toUnit,he'.trans he⟩

end Hilbert16
end
end -- module Hilbert16.Continuation.Sheet

section -- module Hilbert16.Continuation.Substitute



/-! # Substitution without denominators in an open set -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P X Y Z A B : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
variable {π : P →L[ℝ] X} {h : X → Y} {W : Set X} {U : Set P}
  {F f : P → A} {q : Z →L[ℝ] P} {g : Z → B}

/-- Equality of initial functions on an open set gives agreement
also after taking any independent-argument jets. -/
theorem JetPoly.replace (hg : JetPoly f q g) (ho : IsOpen U) (hm : MapsTo π U W)
    (ha : AnalyticOnNhd ℝ h W) (hF : JetPoly h π F) (he : EqOn F f U) :
    ∃ G : Z → B, JetPoly h (π.comp q) G ∧ EqOn G g (q ⁻¹' U) := by
  have L : DifferentialLift U id π h W :=
    ⟨ho,hm,ha,_,JetPoly.const (ContinuousLinearMap.id ℝ P),fun _ _ => hasFDerivAt_id _⟩
  obtain ⟨K,hK,hK'⟩ := L.release hF he hg
  let Q := (ContinuousLinearMap.id ℝ Z).prod q
  exact ⟨K ∘ Q,hK.pull Q,fun z hz => hK' z hz⟩

theorem DifferentialLift.replace {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {V : Set D} {φ : D → Z} (L : DifferentialLift V φ q f U)
    (ho : IsOpen U) (hm : MapsTo π U W) (ha : AnalyticOnNhd ℝ h W)
    (hF : JetPoly h π F) (he : EqOn F f U) : DifferentialLift V φ (π.comp q) h W := by
  obtain ⟨d,hd,hd'⟩ := L.derivative
  obtain ⟨e,he,he'⟩ := hd.replace ho hm ha hF he
  refine ⟨L.openSet,fun p hp => hm (L.maps p hp),ha,e,he,fun p hp => ?_⟩
  rw [he' (L.maps p hp)]
  exact hd' p hp

end Hilbert16
end
end -- module Hilbert16.Continuation.Substitute

section -- module Hilbert16.Defects.Rate



/-! Quantitative real-variable estimates for §5. Polylogarithmic losses in the
first two derivatives can be absorbed into the eighth root of the scale. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma difference_le {f g f' g' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc u v, f' x ≤ C * g' x) :
    f v - f u ≤ C * (g v - g u) := by
  have hd (x : ℝ) (hx : x ∈ Icc u v) : HasDerivAt (fun t => C * g t - f t)
      (C * g' x - f' x) x := ((hg x hx).const_mul C).sub (hf x hx)
  have hm : MonotoneOn (fun t => C * g t - f t) (Icc u v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (h x (interior_subset hx)))
  have := hm (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  dsimp only at this
  linarith

lemma abs_difference_le {f f' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Icc u v, |f' x| ≤ C) : |f v - f u| ≤ C * (v - u) := by
  have h₁ := difference_le (g := id) (g' := fun _ => 1) (C := C) huv hf
    (fun x _ => hasDerivAt_id x) (fun x hx => by simpa using (abs_le.mp (h x hx)).2)
  have h₂ := difference_le (g := id) (g' := fun _ => 1) (C := C) huv
    (f := -f) (f' := -f') (fun x hx => (hf x hx).neg)
    (fun x _ => hasDerivAt_id x) (fun x hx => by simpa using neg_le.mp (abs_le.mp (h x hx)).1)
  exact abs_le.mpr ⟨by dsimp at h₂; linarith, h₁⟩

public def eighth (x : ℝ) := x ^ (1 / 8 : ℝ)

lemma pow_nine_eighths {x : ℝ} (h : 0 < x) : x ^ (9 / 8 : ℝ) = x * eighth x := by
  rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.rpow_add h, Real.rpow_one]
  rfl

lemma eighth_le_sqrt {x X : ℝ} (hx : 0 ≤ x) (hX : 0 ≤ X) (hh : x ≤ X ^ 4) :
    eighth x ≤ Real.sqrt X := by
  unfold eighth
  refine (Real.rpow_le_rpow hx hh (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hX, Real.sqrt_eq_rpow]
  norm_num

namespace Rate
variable {S : Set ℝ} (g : Rate S) {u v x : ℝ}

lemma acc_speed (hx : x ∈ S) : |g.acc x / g.speed x| ≤ 2 * eighth (g.val x) := by
  rw [abs_div, abs_of_pos (g.speed_pos hx), div_le_iff₀ (g.speed_pos hx)]
  refine (g.acceleration x hx).trans ?_
  rw [pow_nine_eighths (g.pos hx)]
  have h : 0 ≤ eighth (g.val x) := Real.rpow_nonneg (g.pos hx).le _
  linarith [mul_le_mul_of_nonneg_right (g.lower x hx) h]

lemma mono (hs : Convex ℝ S) : MonotoneOn g.val S :=
  (strictMonoOn_of_deriv_pos hs (fun x hx => (g.first x hx).continuousAt.continuousWithinAt)
    (fun x hx => (g.first x (interior_subset hx)).deriv.symm ▸ g.speed_pos (interior_subset hx))).monotoneOn

lemma weight_pos (hx : x ∈ S) : 0 < g.weight x := div_pos (Real.exp_pos _) (g.speed_pos hx)

lemma weight_eq (hx : x ∈ S) : g.weight x = Real.exp (g.val x - Real.log (g.speed x)) := by
  rw [Real.exp_sub, Real.exp_log (g.speed_pos hx), weight]

lemma weight_mono (hs : Convex ℝ S) : MonotoneOn g.weight S := by
  have hd (x) (hx : x ∈ S) : HasDerivAt (fun u => g.val u - Real.log (g.speed u))
      (g.speed x - g.acc x / g.speed x) x :=
    (g.first x hx).sub ((g.second x hx).log (g.speed_pos hx).ne')
  have hp (x) (hx : x ∈ S) : g.acc x / g.speed x ≤ g.speed x := by
    have h := g.large x hx
    have hsq := Real.sq_sqrt (g.pos hx).le
    have he : eighth (g.val x) ≤ Real.sqrt (g.val x) :=
      eighth_le_sqrt (g.pos hx).le (g.pos hx).le (le_self_pow₀ (by linarith) (by norm_num))
    have hl : 4 ≤ Real.sqrt (g.val x) := by nlinarith [Real.sqrt_nonneg (g.val x)]
    nlinarith [g.acc_speed hx, le_abs_self (g.acc x / g.speed x), g.lower x hx]
  have hm : MonotoneOn (fun u => g.val u - Real.log (g.speed u)) S :=
    monotoneOn_of_deriv_nonneg hs (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).deriv.symm ▸ sub_nonneg.mpr (hp x (interior_subset hx)))
  intro u hu v hv huv
  rw [g.weight_eq hu, g.weight_eq hv, Real.exp_le_exp]
  exact hm hu hv huv

end Rate
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Rate

section -- module Hilbert16.Defects.Transport



/-! Transport of a speed and of the exponential gap factor, §§5.4–5.5. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma abs_difference_scaled {f g f' g' : ℝ → ℝ} {u v C : ℝ} (huv : u ≤ v)
    (hf : ∀ x ∈ Icc u v, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Icc u v, HasDerivAt g (g' x) x)
    (h : ∀ x ∈ Icc u v, |f' x| ≤ C * g' x) :
    |f v - f u| ≤ C * (g v - g u) := by
  have h₁ := difference_le huv hf hg fun x hx => (abs_le.mp (h x hx)).2
  have h₂ := difference_le (f := -f) (f' := -f') huv (fun x hx => (hf x hx).neg) hg
    (fun x hx => neg_le.mp (abs_le.mp (h x hx)).1)
  exact abs_le.mpr ⟨by dsimp at h₂; linarith, h₁⟩

variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}

lemma rate_transport (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    |Real.log (g.speed v) - Real.log (g.speed u)| ≤
      8 / Real.sqrt (τ.val v) * (τ.val v - τ.val u) := by
  have hsub := hs.ordConnected.out hu hv
  let X := Real.sqrt (τ.val v)
  have hp : 0 < X := Real.sqrt_pos.mpr (τ.pos hv)
  have hx : X ^ 2 = τ.val v := Real.sq_sqrt (τ.pos hv).le
  have h₁ : 1 ≤ X := by nlinarith [τ.large v hv]
  have h₂ : τ.val v / 2 ≤ τ.val u := by
    change τ.val v - τ.val u ≤ X / 8 at hwindow
    nlinarith
  apply abs_difference_scaled (f := fun x => Real.log (g.speed x))
    (f' := fun x => g.acc x / g.speed x) huv
    (fun x hx => (g.second x (hsub hx)).log (g.speed_pos (hsub hx)).ne')
    (fun x hx => τ.first x (hsub hx))
  intro x hm
  have hh := hsub hm
  have hl := h₂.trans (τ.mono hs hu hh hm.1)
  have hr : eighth (g.val x) ≤ X :=
    eighth_le_sqrt (g.pos hh).le (τ.pos hv).le ((g.mono hs hh hv hm.2).trans hg)
  calc
    _ ≤ 2 * eighth (g.val x) := g.acc_speed hh
    _ ≤ 2 * X := by linarith
    _ ≤ 8 / X * τ.speed x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [τ.lower x hh]

lemma rate_compare (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    g.speed u ≤ Real.exp 1 * g.speed v ∧ g.speed v ≤ Real.exp 1 * g.speed u := by
  have h := rate_transport τ g hs hu hv huv hwindow hg
  have h' : |Real.log (g.speed v) - Real.log (g.speed u)| ≤ 1 := by
    refine h.trans ?_
    rw [div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.mpr (τ.pos hv))]
    linarith
  obtain ⟨hl,hr⟩ := abs_le.mp h'
  rw [← Real.exp_log (g.speed_pos hu), ← Real.exp_log (g.speed_pos hv), ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> linarith

lemma gap_loss (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (hwindow : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8)
    (hg : g.val v ≤ τ.val v ^ 4) :
    g.val v - g.val u ≤ Real.exp 2 * (g.speed v / τ.speed v) * (τ.val v - τ.val u) := by
  have hsub := hs.ordConnected.out hu hv
  refine difference_le huv (fun x hx => g.first x (hsub hx)) (fun x hx => τ.first x (hsub hx)) ?_
  intro x hx
  have hh := hsub hx
  have hw : τ.val v - τ.val x ≤ Real.sqrt (τ.val v) / 8 := by linarith [τ.mono hs hu hh hx.1]
  have h₁ := (rate_compare τ g hs hh hv hx.2 hw hg).1
  have h₂ := (rate_compare τ τ hs hh hv hx.2 hw
    (le_self_pow₀ (by linarith [τ.large v hv]) (by norm_num))).2
  have h₃ := mul_le_mul h₁ h₂ (τ.speed_pos hv).le (mul_nonneg (Real.exp_pos _).le (g.speed_pos hv).le)
  rw [show Real.exp 2 * (g.speed v / τ.speed v) * τ.speed x =
    (Real.exp 1 * g.speed v * (Real.exp 1 * τ.speed x)) / τ.speed v by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; ring]
  exact (le_div_iff₀ (τ.speed_pos hv)).mpr h₃

/-- Only the adjacent gap needs the logarithmic differential inequality. -/
lemma central_transport {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hadj : ∀ x ∈ S, g.speed x ≤ K * g.val x * τ.speed x)
    (h : τ.val v ≤ τ.val u + C) :
    g.val v ≤ Real.exp (K * C) * g.val u := by
  have he : 1 ≤ Real.exp (K * C) := Real.one_le_exp (mul_nonneg hK hC)
  rcases le_total v u with hvu | huv
  · exact (g.mono hs hv hu hvu).trans (le_mul_of_one_le_left (g.pos hu).le he)
  have hsub := hs.ordConnected.out hu hv
  have hd : Real.log (g.val v) - Real.log (g.val u) ≤ K * (τ.val v - τ.val u) := by
    refine difference_le (f := fun x => Real.log (g.val x)) (f' := fun x => g.speed x / g.val x)
      huv (fun x hx => (g.first x (hsub hx)).log (g.pos (hsub hx)).ne')
      (fun x hx => τ.first x (hsub hx)) ?_
    exact fun x hx => (div_le_iff₀ (g.pos (hsub hx))).mpr (by
      rw [mul_right_comm]; exact hadj x (hsub hx))
  rw [← Real.exp_log (g.pos hv), ← Real.exp_log (g.pos hu), ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h hK]

end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Transport

section -- module Hilbert16.Defects.LaterTransport



/-! Central comparisons for a later leading index (§5.13, Step 4). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} (τ h J : Rate S) {u v C q : ℝ}

/-- Transport along the shorter of the actual interval and the logarithmic
shift. With this version the proof never leaves the interval between the
defect point u and the target v. -/
theorem later_transport (hC : 0 ≤ C) (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hJ : ∀ x ∈ S, τ.val x = h.val x + J.val x)
    (hq : 0 < q) (hq' : q ≤ 1) (hspeed : J.speed u ≤ q * τ.speed u)
    (hshift : τ.val v - τ.val u ≤ C + Real.log q)
    (hwin : Real.log (1 + τ.val u ^ 2) ≤ Real.sqrt (τ.val u) / 8) :
    Real.exp (h.val v) ≤ Real.exp (C + Real.exp 2) * q * Real.exp (h.val u) := by
  have hlog : Real.log q ≤ 0 := Real.log_nonpos hq.le hq'
  have hsml : q * (-Real.log q) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at hh
    have hm := mul_le_mul_of_nonneg_left hh hq.le
    rw [mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at hm
    linarith
  have hlen : -Real.log q ≤ Real.sqrt (τ.val u) / 8 := by
    rw [← Real.log_inv]
    refine (Real.log_le_log (by positivity) ?_).trans hwin
    have h₁ := (J.fast hu).trans hspeed
    rw [mul_comm] at h₁
    have h₂ := (div_le_iff₀ hq).mpr h₁
    rw [one_div] at h₂
    linarith [τ.upper_sq hu]
  suffices H : h.val v ≤ C + Real.exp 2 + Real.log q + h.val u by
    simpa [Real.exp_add, Real.exp_log hq] using Real.exp_le_exp.mpr H
  rcases le_total u v with huv | hvu
  · linarith [hJ u hu, hJ v hv, J.mono hs hu hv huv, Real.exp_pos 2]
  have hsub := hs.ordConnected.out hv hu
  let y := max (τ.val v) (τ.val u + Real.log q)
  have hy : y ∈ Icc (τ.val v) (τ.val u) :=
    ⟨le_max_left _ _, max_le (τ.mono hs hv hu hvu) (add_le_of_nonpos_right hlog)⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hvu
    (fun z hz => (τ.first z (hsub hz)).continuousAt.continuousWithinAt) hy
  have hts := hsub ht
  have hL : τ.val u - τ.val t ≤ -Real.log q := by
    rw [he]; unfold y
    linarith [le_max_right (τ.val v) (τ.val u + Real.log q)]
  have hR : τ.val t ≤ τ.val u + (C + Real.log q) := by
    rw [he]
    exact max_le (by linarith) (by linarith)
  have h₁ : J.val u ≤ τ.val u ^ 4 := by
    refine le_trans (show J.val u ≤ τ.val u by linarith [hJ u hu, h.pos hu]) ?_
    exact le_self_pow₀ (by linarith [τ.large u hu]) (by norm_num)
  have hgap : J.val u - J.val t ≤ Real.exp 2 := calc
    _ ≤ Real.exp 2 * (J.speed u / τ.speed u) * (τ.val u - τ.val t) :=
      gap_loss τ J hs hts hu ht.2 (hL.trans hlen) h₁
    _ ≤ Real.exp 2 * q * (-Real.log q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ (τ.speed_pos hu)).mpr hspeed)
        (Real.exp_pos _).le) hL (sub_nonneg.mpr (τ.mono hs hts hu ht.2)) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (Real.exp_pos _).le hsml
  linarith [h.mono hs hv hts ht.1, hJ u hu, hJ t hts]

end Hilbert16.Defects
end
end -- module Hilbert16.Defects.LaterTransport

section -- module Hilbert16.Defects.Bounds



/-! Quantitative estimates common to the three types of cutoff defect. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma poly_exp (C : ℝ) (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * x ^ N ≤ Real.exp (a * x) := by
  filter_upwards [(tendsto_exp_mul_div_rpow_atTop N a ha).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hx'
  rw [Real.rpow_natCast] at hx
  exact (le_div_iff₀ (by positivity)).mp hx

lemma rpow_major (C : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x hx hx'
  rw [Real.rpow_sub hx'] at hx
  exact (le_div_iff₀ (by positivity)).mp hx

public def middle (X : ℝ) := X ^ (3 / 2 : ℝ)
public def force (F : ℝ) := F ^ (5 / 6 : ℝ)

lemma major_lower {X : ℝ} (hx : 1 ≤ X) : X ≤ major X := by
  exact Real.self_le_rpow_of_one_le hx (by norm_num)

lemma major_force {X F : ℝ} (hx : 0 ≤ X) (hf : middle X ≤ F) : major X ≤ force F := by
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hf (by norm_num : (0 : ℝ) ≤ 5 / 6)
  rw [← Real.rpow_mul hx] at he
  simpa only [major, force, show (3 / 2 : ℝ) * (5 / 6) = 5 / 4 by norm_num] using he

/-- A quadratic vertical remainder is bounded in the small range. -/
lemma taylor_small {X F t K : ℝ} (hx : 1 ≤ X) (hf : 0 ≤ F) (hK : 0 ≤ K)
    (ht : |t| * X ≤ K) (h : F ≤ middle X) :
    K * F ^ (9 / 8 : ℝ) * t ^ 2 ≤ K ^ 3 := by
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hpow : F ^ (9 / 8 : ℝ) ≤ X ^ 2 := by
    refine (Real.rpow_le_rpow hf h (by norm_num)).trans ?_
    rw [middle, ← Real.rpow_mul hX.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ ≤ K * X ^ 2 * t ^ 2 := by gcongr
    _ = K * (|t| * X) ^ 2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ K * K ^ 2 := by gcongr
    _ = _ := by ring

/-- Polynomial cosine loss is negligible on the logarithmic scale. -/
lemma eventual_loss (K : ℝ) (N : ℕ) : ∀ᶠ F : ℝ in atTop,
    Real.log K + (N : ℝ) * Real.log F ≤ force F ∧ K ^ 3 + force F ≤ F / 2 := by
  have h₁ := rpow_major (4 * N) (by norm_num : (1 / 2 : ℝ) < 5 / 6)
  have h₂ := rpow_major 4 (by norm_num : (5 / 6 : ℝ) < 1)
  filter_upwards [h₁, h₂, eventually_ge_atTop (4 * K ^ 3), eventually_ge_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).eventually_ge_atTop (2 * Real.log K)]
    with F h₁ h₂ h₃ hF h₄
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hF (by norm_num : (0 : ℝ) < 1 / 2))
    (Nat.cast_nonneg (α := ℝ) N)
  rw [Real.rpow_one] at h₂
  unfold force
  constructor <;> linarith

/-- The middle and last ranges of §5.12 can be combined when the inverse
leading cosine is bounded by a polynomial in h = fσ. -/
lemma eventual_force {K : ℝ} (hK : 1 ≤ K) (N : ℕ) :
    ∀ᶠ F : ℝ in atTop, ∀ h R : ℝ, 1 ≤ h → F ≤ K * Real.exp h → Real.exp h ≤ K * F →
      Real.exp h ≤ K ^ 2 * h ^ N * R → 8 * force F ≤ R ∧ h ≤ force F := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨a, ha⟩ := eventually_atTop.mp (poly_exp (8 * K ^ 3) N (by norm_num : (0 : ℝ) < 1 / 6))
  filter_upwards [eventually_ge_atTop (K * Real.exp a), eventual_loss K 1] with F hF hlog
  intro h R hh hupper hlower hR
  have hF' : 0 < F := (mul_pos hK' (Real.exp_pos _)).trans_le hF
  have hx : a ≤ h := Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hK').mp (hF.trans hupper))
  have he : force F ≤ K * Real.exp (h * (5 / 6)) := by
    unfold force
    refine (Real.rpow_le_rpow hF'.le hupper (by norm_num)).trans ?_
    rw [Real.mul_rpow hK'.le (Real.exp_pos _).le, ← Real.exp_mul]
    gcongr
    exact Real.rpow_le_self_of_one_le hK (by norm_num)
  constructor
  · apply (mul_le_mul_iff_right₀ (by positivity : 0 < K ^ 2 * h ^ N)).mp
    calc
      _ ≤ K ^ 2 * h ^ N * (8 * (K * Real.exp (h * (5 / 6)))) := by gcongr
      _ = (8 * K ^ 3 * h ^ N) * Real.exp (h * (5 / 6)) := by ring
      _ ≤ Real.exp ((1 / 6) * h) * Real.exp (h * (5 / 6)) :=
        mul_le_mul_of_nonneg_right (ha h hx) (Real.exp_pos _).le
      _ = Real.exp h := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := hR
  · have he := Real.log_le_log (Real.exp_pos _) hlower
    rw [Real.log_exp, Real.log_mul hK'.ne' hF'.ne'] at he
    exact he.trans (by simpa using hlog.1)

lemma eventual_speed {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ x : ℝ in atTop, ∀ y, 0 ≤ y → y ≤ 2 * x → 2 * R * y ^ (9 / 8 : ℝ) ≤ major x := by
  filter_upwards [rpow_major (2 * R * (2 : ℝ) ^ (9 / 8 : ℝ))
    (by norm_num : (9 / 8 : ℝ) < 5 / 4), eventually_ge_atTop (0 : ℝ)] with x hx hx'
  intro y hy h
  calc
    _ ≤ 2 * R * (2 * x) ^ (9 / 8 : ℝ) := by gcongr
    _ ≤ _ := by rw [Real.mul_rpow (by norm_num) hx', ← mul_assoc]; exact hx

lemma square_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
  have h := Real.add_one_le_exp (t / 4)
  have he : Real.exp (t / 2) = Real.exp (t / 4) ^ 2 := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  rw [he]
  nlinarith

lemma Rate.exp_weight {S : Set ℝ} (g : Rate S) {u : ℝ} (hu : u ∈ S) :
    Real.exp (g.val u / 2) ≤ 16 * g.weight u := by
  rw [Rate.weight, ← mul_div_assoc, le_div_iff₀ (g.speed_pos hu)]
  calc
    _ ≤ Real.exp (g.val u / 2) * (16 * Real.exp (g.val u / 2)) :=
      mul_le_mul_of_nonneg_left ((g.upper_sq hu).trans (square_exp (g.pos hu).le)) (Real.exp_pos _).le
    _ = _ := by rw [mul_left_comm, ← Real.exp_add, add_halves]

end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Bounds

section -- module Hilbert16.Defects.Target



/-! The logarithmic shift of a relevant target and bounded-slope transport. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma eventual_window (C R : ℝ) : ∀ᶠ x : ℝ in atTop,
    C + Real.log (1 + x ^ 2) ≤ Real.sqrt x / 8 ∧ 2 * R ≤ x ^ 2 := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 32)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * R),
    Real.tendsto_sqrt_atTop.eventually_ge_atTop (16 * (C + Real.log 2))] with x hx hx₁ hR hC
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.log_nonneg hx₁)] at hx
  have hu : Real.log (1 + x ^ 2) ≤ Real.log 2 + 2 * Real.log x := by
    calc
      _ ≤ Real.log (2 * x ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  exact ⟨by linarith, by nlinarith⟩

variable {S : Set ℝ} (τ g : Rate S) {u v : ℝ}

lemma bounded_transport {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (hslope : g.speed v ≤ R * τ.speed v)
    (hshift : τ.val v - τ.val u ≤ C + Real.log (1 + τ.speed v / g.speed v))
    (hwin : C + Real.log (1 + τ.val v ^ 2) ≤ Real.sqrt (τ.val v) / 8)
    (hlarge : 2 * R ≤ τ.val v ^ 2) :
    τ.val v ≤ 2 * τ.val u ∧ g.val v - g.val u ≤ shiftCost C R ∧
      g.weight v ≤ Real.exp (1 + shiftCost C R) * g.weight u := by
  have hp := g.speed_pos hv
  have hm := τ.speed_pos hv
  have hτ := τ.pos hu
  have hh : 0 ≤ shiftCost C R := by unfold shiftCost; positivity
  rcases le_total v u with hvu | huv
  · exact ⟨by linarith [τ.mono hs hv hu hvu], by linarith [g.mono hs hv hu hvu],
      (g.weight_mono hs hv hu hvu).trans
        (le_mul_of_one_le_left (g.weight_pos hu).le (Real.one_le_exp (by linarith)))⟩
  have hw : τ.val v - τ.val u ≤ Real.sqrt (τ.val v) / 8 := by
    refine (hshift.trans ?_).trans hwin
    have hb := (div_le_self hm.le (g.fast hv)).trans (τ.upper_sq hv)
    gcongr
  have hg : g.val v ≤ τ.val v ^ 4 := by
    nlinarith [g.lower v hv, mul_le_mul_of_nonneg_left (τ.upper_sq hv) hR,
      mul_le_mul_of_nonneg_right hlarge (sq_nonneg (τ.val v))]
  have hq := gap_loss τ g hs hu hv huv hw hg
  have hlog : (g.speed v / τ.speed v) * Real.log (1 + τ.speed v / g.speed v) ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < 1 + τ.speed v / g.speed v by positivity)
    calc
      _ ≤ (g.speed v / τ.speed v) * (τ.speed v / g.speed v) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  have hgap : g.val v - g.val u ≤ shiftCost C R := by
    unfold shiftCost
    refine hq.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left hshift (div_nonneg hp.le hm.le),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mpr hslope) hC]
  refine ⟨by nlinarith [τ.large v hv, Real.sq_sqrt (τ.pos hv).le], hgap, ?_⟩
  have hspeed := (rate_compare τ g hs hu hv huv hw hg).1
  rw [g.weight_eq hv, g.weight_eq hu, ← Real.exp_add, Real.exp_le_exp]
  have h := Real.log_le_log (g.speed_pos hu) hspeed
  rw [Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp] at h
  linarith

/-- Size and relevance of an uncorrected collar target. -/
lemma shift_of_relevant {a x X Y p μ c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C) (hρ : 0 < ρ)
    (hp : 0 < p) (hm : 0 < μ) (ha : c * Real.exp Y * p / (p + μ) ≤ a)
    (hr : ρ * a ≤ x) (hx : x ≤ C * Real.exp X) :
    Y - X ≤ Real.log (C / (ρ * c)) + Real.log (1 + μ / p) := by
  have he : Real.exp Y ≤ (C / (ρ * c)) * (1 + μ / p) * Real.exp X := by
    have := (mul_le_mul_of_nonneg_left ha hρ.le).trans (hr.trans hx)
    field_simp at this ⊢
    linarith
  have h := Real.log_le_log (Real.exp_pos Y) he
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  linarith

lemma shift_of_central {a x X Y η c C ρ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hρ : 0 < ρ) (hη : 0 < η) (ha : c * Real.exp Y ≤ a)
    (hr : ρ * a ≤ x) (hx : x ≤ C * Real.exp X * η) :
    Y - X ≤ Real.log (C / (ρ * c)) + Real.log η := by
  have he : Real.exp Y ≤ (C / (ρ * c)) * η * Real.exp X := by
    have := (mul_le_mul_of_nonneg_left ha hρ.le).trans (hr.trans hx)
    field_simp
    linarith
  have h := Real.log_le_log (Real.exp_pos Y) he
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp] at h
  linarith

end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Target

section -- module Hilbert16.Defects.Secondary



/-! Secondary cosines (§5.11) and the inverse rates of junction defects (§5.16). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

namespace Point

variable {S : Set ℝ} {K : ℝ} (A : Point S K)

lemma one_le_τ : 1 ≤ A.τ.val A.u := by linarith [A.τ.large A.u A.hu]
lemma τ_le_T : A.τ.val A.u ≤ A.T := le_add_of_nonneg_right (A.g.pos A.hu).le
lemma one_le_T : 1 ≤ A.T := A.one_le_τ.trans A.τ_le_T
include A in
lemma K_pos : 0 < K := by linarith [A.const]
lemma V_pos : 0 < A.V := div_pos (Real.exp_pos _) (add_pos (A.τ.speed_pos A.hu) (A.g.speed_pos A.hu))
lemma upper' : A.x ≤ K * Real.exp (A.τ.val A.u) :=
  A.upper.trans (mul_le_of_le_one_right (mul_nonneg A.K_pos.le (Real.exp_pos _).le) A.cos_le)

end Point

namespace Secondary

variable {S : Set ℝ} {K F β : ℝ} {A : Point S K} {N : ℕ}

lemma pos (H : Secondary A N F β) : 0 < β := by
  have h := A.one_le_T.trans H.lower
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_left (zero_lt_one.trans_le H.loss) (by positivity)) A.K_pos.le

/-- No secondary index, or an index no earlier than the current one. -/
lemma outer (hF : A.T ≤ F) (hl : 1 ≤ K * β * F ^ N) (hb : A.η ≤ β) :
    Secondary A N F β := by
  refine ⟨hF, hl, 0, 0, le_rfl, by simpa, by norm_num, ?_⟩
  have hp := A.cos_pos.trans_le hb
  exact hb.trans ((le_mul_of_one_le_left hp.le (by linarith [A.const])).trans
    (le_mul_of_one_le_right (mul_nonneg A.K_pos.le hp.le) (by linarith [A.g.speed_pos A.hu])))

/-- The inner-band lower bound and the angular-difference bound in (5.11)
and (5.19). For a junction use β = 1/(μ + g′ + D). -/
lemma inner {Δ D k : ℝ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hk' : k ^ 2 ≤ K)
    (hΔ : 0 ≤ Δ) (hF : A.T + Δ ≤ F) (hD : 0 ≤ D) (hD' : D ≤ Δ ^ 2)
    (hb : 1 ≤ k * β * (A.τ.speed A.u + A.g.speed A.u + D))
    (hη : A.η ≤ β + k * (A.g.speed A.u + D) / (A.τ.speed A.u + A.g.speed A.u + D)) :
    Secondary A N F β := by
  let μ := A.τ.speed A.u
  let p := A.g.speed A.u
  have hμ : 0 < μ := A.τ.speed_pos A.hu
  have hp : 0 < p := A.g.speed_pos A.hu
  have hden : 0 < μ + p + D := by positivity
  have hβ : 0 < β := pos_of_mul_pos_right (pos_of_mul_pos_left
    (zero_lt_one.trans_le hb) hden.le) (by linarith)
  have hlo : A.T ≤ F := by linarith
  have hτ := A.τ.pos A.hu
  have hg := A.g.pos A.hu
  have hsq : μ + p + D ≤ (A.T + Δ) ^ 2 := by
    unfold Point.T
    dsimp only [μ, p]
    nlinarith [A.τ.upper_sq A.hu, A.g.upper_sq A.hu,
      mul_nonneg (add_pos hτ hg).le hΔ, mul_pos hτ hg]
  have hn : μ + p + D ≤ F ^ N := calc
    _ ≤ (A.T + Δ) ^ 2 := hsq
    _ ≤ F ^ 2 := by have := A.one_le_T; gcongr
    _ ≤ F ^ N := pow_le_pow_right₀ (A.one_le_T.trans hlo) hN
  have hkK : k ≤ K := by nlinarith
  have hK := A.K_pos
  refine ⟨hlo, hb.trans (by gcongr), Δ, D, hΔ, hF, hD', hη.trans ?_⟩
  have hi : 1 / (μ + p + D) ≤ k * β := (div_le_iff₀ hden).mpr hb
  have hh : k * (p + D) / (μ + p + D) ≤ K * β * (p + D) := calc
    _ = k * (p + D) * (1 / (μ + p + D)) := by ring
    _ ≤ k * (p + D) * (k * β) := by gcongr
    _ = k ^ 2 * β * (p + D) := by ring
    _ ≤ _ := by gcongr
  change β + k * (p + D) / (μ + p + D) ≤ K * β * (1 + p + D)
  linarith [le_mul_of_one_le_left hβ.le (hk.trans hkK)]

/-- Absorption of the earlier gap, Lemma 5.7. -/
lemma angular (H : Secondary A N F β) :
    A.η ≤ 18 * K * β * A.g.speed A.u * Real.exp (F - A.T) := by
  obtain ⟨Δ, D, hΔ, hF, hD, he⟩ := H.relative
  let p := A.g.speed A.u
  have hp : 1 ≤ p := A.g.fast A.hu
  have hx : 1 ≤ Real.exp (F - A.T) := Real.one_le_exp (sub_nonneg.mpr H.lower)
  have h := (square_exp hΔ).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show Δ / 2 ≤ F - A.T by linarith)) (by norm_num))
  have hh : 1 + p + D ≤ 18 * p * Real.exp (F - A.T) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)]
  refine he.trans ((mul_le_mul_of_nonneg_left hh (mul_pos A.K_pos H.pos).le).trans_eq ?_)
  unfold p
  ring

lemma log_loss (H : Secondary A N F β) :
    -(Real.log K + (N : ℝ) * Real.log F) ≤ Real.log β := by
  have hK := A.K_pos
  have hβ := H.pos
  have hF := A.one_le_T.trans H.lower
  have h := Real.log_nonneg H.loss
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hK.ne' hβ.ne', Real.log_pow] at h
  linarith

end Secondary
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Secondary

section -- module Hilbert16.Defects.Weight



/-! Estimates applying both to a junction and a cutoff. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

namespace Weight

variable {S : Set ℝ} {K : ℝ} {A : Point S K} {N : ℕ} (H : Weight A N)

lemma pos : 0 < H.U := mul_pos (Real.exp_pos _) H.secondary.pos

lemma lower : A.τ.val A.u ≤ H.F := A.τ_le_T.trans H.secondary.lower
lemma one_le : 1 ≤ H.F := A.one_le_τ.trans H.lower

public def Loss : Prop := Real.log K + (N : ℝ) * Real.log H.F ≤ force H.F ∧
  K ^ 3 + force H.F ≤ H.F / 2

lemma gain (h : H.Loss) : Real.exp (H.R - force H.F) ≤ H.U := by
  rw [U, ← Real.exp_log H.secondary.pos, ← Real.exp_add, Real.exp_le_exp]
  linarith [h.1, H.secondary.log_loss]

lemma small_envelope (h : H.Loss) (hR : H.F - K ^ 3 ≤ H.R) :
    Real.exp (A.τ.val A.u / 2) ≤ H.U :=
  (Real.exp_le_exp.mpr (by linarith [H.lower, h.2])).trans (H.gain h)

lemma small_weight (hR : H.F - K ^ 3 ≤ H.R) :
    K * (A.η * Real.exp A.T / A.g.speed A.u) ≤ factor K * H.U := by
  have hK := A.K_pos
  have hβ := H.secondary.pos
  have hp := A.g.speed_pos A.hu
  have he : Real.exp H.F ≤ Real.exp (K ^ 3) * Real.exp H.R := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    _ ≤ K * ((18 * K * H.β * A.g.speed A.u * Real.exp (H.F - A.T)) *
        Real.exp A.T / A.g.speed A.u) := by gcongr; exact H.secondary.angular
    _ = 18 * K ^ 2 * H.β * Real.exp H.F := by
      rw [Real.exp_sub]
      field_simp
    _ ≤ 18 * K ^ 2 * H.β * (Real.exp (K ^ 3) * Real.exp H.R) := by gcongr
    _ = _ := by unfold U factor; ring

lemma small_ratio (hR : H.F - K ^ 3 ≤ H.R) :
    A.x * A.g.weight A.u ≤ factor K * H.U := calc
  _ ≤ (K * Real.exp (A.τ.val A.u) * A.η) * A.g.weight A.u :=
    mul_le_mul_of_nonneg_right A.upper (A.g.weight_pos A.hu).le
  _ = K * (A.η * Real.exp A.T / A.g.speed A.u) := by rw [Point.T, Real.exp_add, Rate.weight]; ring
  _ ≤ _ := H.small_weight hR

lemma small_tube (hR : H.F - K ^ 3 ≤ H.R) (hη : 1 ≤ K * A.η) :
    A.V ≤ factor K * H.U := by
  have hp := A.g.speed_pos A.hu
  calc
    _ ≤ Real.exp A.T / A.g.speed A.u := by
      unfold Point.V
      gcongr
      exact le_add_of_nonneg_left (A.τ.speed_pos A.hu).le
    _ ≤ (K * A.η) * (Real.exp A.T / A.g.speed A.u) :=
      le_mul_of_one_le_left (by positivity) hη
    _ = K * (A.η * Real.exp A.T / A.g.speed A.u) := by ring
    _ ≤ _ := H.small_weight hR

lemma large_envelope (h : H.Loss) (hR : 8 * force H.F ≤ H.R)
    (hm : A.τ.val A.u ≤ force H.F) :
    Real.exp (A.τ.val A.u / 2) ≤ H.U :=
  (Real.exp_le_exp.mpr (by linarith [A.one_le_τ])).trans (H.gain h)

lemma large_ratio (h : H.Loss) (hR : 8 * force H.F ≤ H.R)
    (hm : A.τ.val A.u ≤ force H.F) : A.x * Real.exp (H.R / 2) ≤ H.U := by
  have hl : Real.log K ≤ force H.F :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg H.one_le))).trans h.1
  calc
    _ ≤ (K * Real.exp (A.τ.val A.u)) * Real.exp (H.R / 2) :=
      mul_le_mul_of_nonneg_right A.upper' (Real.exp_pos _).le
    _ = Real.exp (Real.log K + A.τ.val A.u + H.R / 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log A.K_pos]
    _ ≤ Real.exp (H.R - force H.F) := by rw [Real.exp_le_exp]; linarith [A.one_le_τ]
    _ ≤ H.U := H.gain h

lemma large_tube (h : H.Loss) (hR : 8 * force H.F ≤ H.R) (hm : A.T ≤ force H.F) :
    A.V ≤ H.U := calc
  _ ≤ Real.exp A.T := div_le_self (Real.exp_pos _).le (by linarith [A.τ.fast A.hu, A.g.fast A.hu])
  _ ≤ Real.exp (H.R - force H.F) := Real.exp_le_exp.mpr (by linarith [A.one_le_T])
  _ ≤ _ := H.gain h

end Weight
end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Weight

section -- module Hilbert16.Defects.Leading



/-! Leading real parts for cutoff defects (§§5.8–5.13). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} {K : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}

variable {h : Rate S} {q : ℝ}

/-- A polynomial lower bound in the *leading* logarithm. Either the relative
speed is at least one half or the current speed is at most twice the leading one. -/
lemma Leading.poly (L : Leading A N h q) (hN : 2 ≤ N) : 1 ≤ K * q * h.val A.u ^ N := by
  cases L with
  | early _ h => exact h
  | equal _ _ h => exact h
  | later J _ hs hη hq =>
    have hK := A.const
    have hh : 1 ≤ h.val A.u := by linarith [h.large A.u A.hu]
    have hp := A.cos_pos.trans_le hη
    have hm := A.τ.speed_pos A.hu
    by_cases hr : 1 / 2 ≤ q
    · exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ hh)
    have ht : A.τ.speed A.u ≤ 2 * h.speed A.u := by
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hr) hm.le]
    calc
      1 ≤ q * A.τ.speed A.u := (J.fast A.hu).trans hq
      _ ≤ q * (2 * h.speed A.u) := by gcongr
      _ ≤ q * (2 * (h.val A.u ^ N)) := by
        gcongr
        exact (h.upper_sq A.hu).trans (pow_le_pow_right₀ hh hN)
      _ ≤ _ := by rw [← mul_assoc, mul_comm q]; gcongr

lemma Leading.transport (L : Leading A N h q) (hne : ¬ A.T ≤ h.val A.u)
    (hq : 0 < q) (hq' : q ≤ 1) {v C : ℝ} (hv : v ∈ S) (hC : 0 ≤ C)
    (hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η)
    (hwin : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8) :
    Real.exp (h.val v) ≤ Real.exp (C + Real.exp 2) * q * Real.exp (h.val A.u) := by
  cases L with
  | early h _ => exact (hne h).elim
  | equal h hη _ =>
    subst h
    rw [← Real.exp_log hq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith [Real.log_le_log A.cos_pos hη, Real.exp_pos 2]
  | later J hJ _ hη hr =>
    apply later_transport A.τ h J hC A.convex A.hu hv hJ hq hq' hr _ hwin
    linarith [Real.log_le_log A.cos_pos hη]

namespace Cutoff
variable {M : ℝ} (L : Cutoff H M)

lemma exp_bound (hN : 2 ≤ N) : Real.exp (L.h.val A.u) ≤ K ^ 2 * L.h.val A.u ^ N * H.R := by
  have hp := A.K_pos
  have hh := L.h.pos A.hu
  calc
    _ ≤ (K * L.q * L.h.val A.u ^ N) * Real.exp (L.h.val A.u) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (L.leading.poly hN)
    _ = (K * L.h.val A.u ^ N) * (L.q * Real.exp (L.h.val A.u)) := by ring
    _ ≤ (K * L.h.val A.u ^ N) * (K * H.R) := mul_le_mul_of_nonneg_left L.dominant (by positivity)
    _ = _ := by ring

lemma central (hne : ¬ A.T ≤ L.h.val A.u) {C v : ℝ} (hv : v ∈ S) (hC : 0 ≤ C)
    (hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η)
    (hwin : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8) :
    A.g.val v ≤ M ^ 2 * Real.exp (C + Real.exp 2) * H.R := by
  have ht := L.leading.transport hne L.pos L.le_one hv hC hshift hwin
  have hM := pos_of_mul_pos_left ((A.g.pos hv).trans_le (L.target v hv)) (Real.exp_pos _).le
  calc
    _ ≤ M * Real.exp (L.h.val v) := L.target v hv
    _ ≤ M * (Real.exp (C + Real.exp 2) * L.q * Real.exp (L.h.val A.u)) :=
      mul_le_mul_of_nonneg_left ht hM.le
    _ ≤ M * (Real.exp (C + Real.exp 2) * (M * H.R)) := by
      rw [mul_assoc (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.fixed hne) (Real.exp_pos _).le)
        hM.le
    _ = _ := by ring

end Cutoff

end Hilbert16.Defects
end
end -- module Hilbert16.Defects.Leading

section -- module Hilbert16.Defects.Comparison



/-! The two regimes of a defect comparison (§§5.9–5.16). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma factor_nonneg (K : ℝ) : 0 ≤ factor K := by unfold factor; positivity

namespace Weight

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} (H : Weight A N)

lemma U_le : H.U ≤ (factor K + 1) * H.U :=
  le_mul_of_one_le_left H.pos.le (by linarith [factor_nonneg K])

lemma factor_le : factor K * H.U ≤ (factor K + 1) * H.U :=
  mul_le_mul_of_nonneg_right (by linarith) H.pos.le

lemma core_small (hl : H.Loss) (hR : H.F - K ^ 3 ≤ H.R) : H.Core M := by
  have h := H.secondary.lower
  unfold Point.T at h
  exact ⟨H.small_envelope hl hR, (min_le_left _ _).trans (by linarith),
    fun hη _ => (H.small_tube hR hη).trans H.factor_le, .inl ((H.small_ratio hR).trans H.factor_le)⟩

lemma core_cutoff (hl : H.Loss) (L : Cutoff H M)
    (hR : 8 * force H.F ≤ H.R) (hh : L.h.val A.u ≤ force H.F) : H.Core M := by
  have hτ := A.one_le_τ
  by_cases he : A.T ≤ L.h.val A.u
  · have ht := he.trans hh
    have hm := A.τ_le_T.trans ht
    refine ⟨H.large_envelope hl hR hm, (min_le_right _ _).trans (by linarith),
      fun _ _ => (H.large_tube hl hR ht).trans H.U_le, .inl ?_⟩
    have hg : A.g.val A.u ≤ H.R / 2 := by unfold Point.T at ht; linarith
    refine ((mul_le_mul_of_nonneg_left ?_ A.nonneg).trans (H.large_ratio hl hR hm)).trans H.U_le
    exact (div_le_self (Real.exp_pos _).le (A.g.fast A.hu)).trans (Real.exp_le_exp.mpr hg)
  have ht := L.taylor.resolve_left he
  have hsmall {X : ℝ} (hX : 1 ≤ X) (hw : |A.t| * X ≤ K) (h : H.F ≤ middle X) :
      H.F - K ^ 3 ≤ H.R := by
    linarith [taylor_small hX (zero_le_one.trans H.one_le) A.K_pos.le hw h]
  rcases le_total H.F (middle (A.τ.val A.u)) with hf | hf
  · exact H.core_small hl (hsmall hτ A.width hf)
  have hmajor := major_force (zero_le_one.trans hτ) hf
  have hm := (major_lower hτ).trans hmajor
  refine ⟨H.large_envelope hl hR hm, (min_le_right _ _).trans (by linarith), ?_,
    .inr ⟨H.large_ratio hl hR hm, by linarith, L, he⟩⟩
  intro hη hw
  rcases le_total H.F (middle A.T) with hf | hf
  · exact (H.small_tube (hsmall A.one_le_T hw hf) hη).trans H.factor_le
  · exact (H.large_tube hl hR ((major_lower A.one_le_T).trans
      (major_force (zero_le_one.trans A.one_le_T) hf))).trans H.U_le

/-- The threshold depends only on the request constants, not the ray, the
base point, or the choice of the defect. -/
theorem core (hK : 2 ≤ K) (hN : 2 ≤ N) :
    ∃ T : ℝ, ∀ {S : Set ℝ} (A : Point S K) (H : Weight A N) {M : ℝ},
      T ≤ A.τ.val A.u → H.Valid M → H.Core M := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((eventual_loss K N).and (eventual_force (show 1 ≤ K by linarith) N))
  refine ⟨T, fun A H M hτ h => ?_⟩
  obtain ⟨hl,hr⟩ := hT H.F (hτ.trans H.lower)
  rcases h with hj | hL
  · exact H.core_small hl (by rw [hj]; exact sub_le_self _ (by positivity))
  obtain ⟨L⟩ := hL
  obtain ⟨hR,hh⟩ := hr _ _ (by linarith [L.h.large A.u A.hu]) L.upper L.lower (L.exp_bound hN)
  exact H.core_cutoff hl L hR hh

end Weight
end Hilbert16.Defects

end
end -- module Hilbert16.Defects.Comparison

section -- module Hilbert16.Defects.Targets



/-! Transport of the two pointwise comparisons to the specified target.
The central exponent is independent of the request constant K (§5.17). -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

lemma capacity_pos (M C : ℝ) : 0 < capacity M C :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

lemma exponent_pos (M c ρ : ℝ) : 0 < exponent M c ρ :=
  div_pos one_pos (mul_pos (by norm_num) (capacity_pos _ _))

lemma collarFactor_pos (K R c ρ : ℝ) : 0 < collarFactor K R c ρ := by
  have := factor_nonneg K
  unfold collarFactor
  positivity

namespace Weight.Core

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K} {H : Weight A N}
  (h : H.Core M) {R c ρ v a : ℝ}

include h

lemma collar (hR : 0 ≤ R) (hc : 0 < c) (hρ : 0 < ρ) (hv : v ∈ S)
    (hw : shift K c ρ + Real.log (1 + A.τ.val v ^ 2) ≤ Real.sqrt (A.τ.val v) / 8)
    (hg : 2 * R ≤ A.τ.val v ^ 2)
    (hm : ∀ y, 0 ≤ y → y ≤ 2 * A.τ.val A.u → 2 * R * y ^ (9 / 8 : ℝ) ≤ major (A.τ.val A.u))
    (hs : A.g.speed v ≤ R * A.τ.speed v)
    (ha : c * Real.exp (A.τ.val v) * A.g.speed v / (A.g.speed v + A.τ.speed v) ≤ a)
    (hr : ρ * a ≤ A.x) : A.x * A.g.weight v ≤ collarFactor K R c ρ * H.U := by
  let C := shift K c ρ
  have hp := shift_of_relevant hc A.K_pos hρ (A.g.speed_pos hv) (A.τ.speed_pos hv) ha hr A.upper'
  have hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log (1 + A.τ.speed v / A.g.speed v) :=
    hp.trans (add_le_add_left (le_max_right _ _) _)
  obtain ⟨ht,_,hd⟩ := bounded_transport A.τ A.g (show 0 ≤ C from le_max_left _ _) hR
    A.convex A.hu hv hs hshift hw hg
  have h₁ : 0 ≤ (factor K + 1) * H.U := H.pos.le.trans H.U_le
  rw [collarFactor, mul_assoc]
  rcases h.regimes with h | ⟨h,h',_⟩
  · calc
      _ ≤ A.x * (Real.exp (1 + shiftCost C R) * A.g.weight A.u) :=
        mul_le_mul_of_nonneg_left hd A.nonneg
      _ = Real.exp (1 + shiftCost C R) * (A.x * A.g.weight A.u) := by ring
      _ ≤ Real.exp (1 + shiftCost C R) * ((factor K + 1) * H.U) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₁
  have hspeed := hs.trans (mul_le_mul_of_nonneg_left (A.τ.upper v hv) hR)
  have hsmall : A.g.val v ≤ H.R / 2 := by
    linarith [A.g.lower v hv, hm _ (A.τ.pos hv).le ht]
  have hgap : A.g.weight v ≤ Real.exp (H.R / 2) :=
    (div_le_self (Real.exp_pos _).le (A.g.fast hv)).trans (Real.exp_le_exp.mpr hsmall)
  exact (((mul_le_mul_of_nonneg_left hgap A.nonneg).trans h).trans H.U_le).trans
    (le_mul_of_one_le_left h₁ (le_add_of_nonneg_left (Real.exp_pos _).le))

lemma central (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ) (hv : v ∈ S)
    (hw : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8)
    (hadj : ∀ x ∈ S, A.g.speed x ≤ M * A.g.val x * A.τ.speed x)
    (hx : A.x ≤ M * Real.exp (A.τ.val A.u) * A.η)
    (ha : c * Real.exp (A.τ.val v) ≤ a) (hr : ρ * a ≤ A.x) :
    A.x * Real.exp (2 * exponent M c ρ * A.g.val v) ≤ 16 * (factor K + 1) * H.U := by
  let C := shift M c ρ
  have hC : 0 ≤ C := le_max_left _ _
  have hshift : A.τ.val v - A.τ.val A.u ≤ C + Real.log A.η :=
    (shift_of_central hc hM hρ A.cos_pos ha hr hx).trans (add_le_add_left (le_max_right _ _) _)
  have hexp {Z : ℝ} (hZ : A.g.val v ≤ capacity M C * Z) :
      Real.exp (2 * exponent M c ρ * A.g.val v) ≤ Real.exp (Z / 2) := by
    apply Real.exp_le_exp.mpr
    have hp := capacity_pos M C
    change 2 * (1 / (4 * capacity M C)) * A.g.val v ≤ Z / 2
    field_simp
    linarith
  rcases h.regimes with h | ⟨h,h',L,he⟩
  · have ht := central_transport A.τ A.g hM.le hC A.convex A.hu hv hadj
      (by linarith [Real.log_nonpos A.cos_pos.le A.cos_le])
    have hgap := hexp (ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (A.g.pos A.hu).le))
    linarith [mul_le_mul_of_nonneg_left (hgap.trans (A.g.exp_weight A.hu)) A.nonneg]
  have hr' : 0 ≤ H.R := by linarith [major_lower A.one_le_τ, A.one_le_τ]
  have ht := L.central he hv hC hshift hw
  have hgap := hexp (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr'))
  linarith [H.U_le, H.pos, mul_le_mul_of_nonneg_left hgap A.nonneg]

/-- This gain holds throughout the support, even without a relevant target. -/
lemma growth : A.x * Real.exp (min (A.g.val A.u / 2) (A.τ.val A.u)) ≤
    16 * (factor K + 1) * H.U := by
  rcases h.regimes with h | ⟨h,h',_⟩
  · have hgap := (Real.exp_le_exp.mpr (min_le_left (A.g.val A.u / 2) (A.τ.val A.u))).trans
      (A.g.exp_weight A.hu)
    linarith [mul_le_mul_of_nonneg_left hgap A.nonneg]
  have ht := (min_le_right (A.g.val A.u / 2) _).trans ((major_lower A.one_le_τ).trans h')
  linarith [H.U_le, H.pos, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) A.nonneg]

end Weight.Core
end Hilbert16.Defects

end
end -- module Hilbert16.Defects.Targets

section -- module Hilbert16.Defects.Uniform



/-! Uniform comparisons. M, c, ρ can be fixed first. N, K, R, a and the
requested growth loss B affect the threshold and prefactors only. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology

variable {S : Set ℝ} {K M : ℝ} {N : ℕ} {A : Point S K}

namespace Weight

/-- Estimates for a defect with rate a, in uncorrected coordinates. -/
public structure Estimates (H : Weight A N) (M c ρ R a B T : ℝ) : Prop where
  envelope : Real.exp (A.τ.val A.u / 2) ≤ H.U
  tube : 1 ≤ K * A.η → |A.t| * A.T ≤ K → A.V ≤ (factor K + 1) * H.U
  collar : ∀ v ∈ S, T ≤ A.τ.val v → A.g.speed v ≤ R * A.τ.speed v →
    ∀ y, c * Real.exp (A.τ.val v) * A.g.speed v / (A.g.speed v + A.τ.speed v) ≤ y →
      ρ * y ≤ A.x → A.x * A.g.weight v ≤ collarFactor K R c ρ * H.U
  central : (∀ v ∈ S, A.g.speed v ≤ M * A.g.val v * A.τ.speed v) →
    A.x ≤ M * Real.exp (A.τ.val A.u) * A.η →
    ∀ v ∈ S, T ≤ A.g.val v → ∀ y, c * Real.exp (A.τ.val v) ≤ y → ρ * y ≤ A.x →
      A.x * Real.exp (exponent M c ρ * A.g.val v) ≤ a * H.U
  growth : T ≤ A.g.val A.u → B * (1 + A.x + A.τ.val A.u) ≤ a * H.U
  difference : T ≤ A.g.val A.u → B ≤ H.R - A.τ.val A.u

/-- Propositions 5.9, 5.10, 5.13, Lemmas 5.16–5.17 and the whole-band
comparison of §5.19. For the latter take x to be the real part of the
current scale. The same two regimes bound the difference from below, so
this argument does not need a case split by the free indices. -/
theorem estimates {c ρ R a B : ℝ} (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ)
    (hK : 2 ≤ K) (hN : 2 ≤ N) (hR : 0 ≤ R) (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ T : ℝ, ∀ {S : Set ℝ} (A : Point S K) (H : Weight A N),
      T ≤ A.τ.val A.u → H.Valid M → H.Estimates M c ρ R a B T := by
  let D := 16 * (factor K + 1)
  have hD : 0 < D := by unfold D; have := factor_nonneg K; positivity
  obtain ⟨t,ht⟩ := core hK hN
  have hp := poly_exp (4 * B / a) 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hq := poly_exp (2 * B * D / a) 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hr := poly_exp (D / a) 0 (exponent_pos M c ρ)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop t).and
    ((eventual_window (shift K c ρ) R).and ((eventual_speed hR).and
      ((eventually_ge_atTop (B + K ^ 3)).and (hp.and (hq.and hr))))))
  refine ⟨T, fun A H hτ h => ?_⟩
  obtain ⟨ht',hw,hm,hb,hp',hq',_⟩ := hT _ hτ
  have h₀ := ht A H ht' h
  have hlog : Real.log (1 + A.τ.val A.u ^ 2) ≤ Real.sqrt (A.τ.val A.u) / 8 :=
    (le_add_of_nonneg_left (le_max_left _ _)).trans hw.1
  refine ⟨h₀.envelope, h₀.tube, ?_, ?_, ?_, ?_⟩
  · intro v hv hv' hs y hy hyr
    obtain ⟨hw,hg⟩ := (hT _ hv').2.1
    exact h₀.collar hR hc hρ hv hw hg hm hs hy hyr
  · intro hadj hx v hv hv' y hy hyr
    have he := (hT _ hv').2.2.2.2.2.2
    rw [pow_zero, mul_one, div_le_iff₀ ha] at he
    have h₁ := h₀.central hM hc hρ hv hlog hadj hx hy hyr
    let z := exponent M c ρ * A.g.val v
    rw [show 2 * exponent M c ρ * A.g.val v = z + z by unfold z; ring, Real.exp_add] at h₁
    apply (mul_le_mul_iff_right₀ (Real.exp_pos z)).mp
    calc
      _ = A.x * (Real.exp z * Real.exp z) := by unfold z; ring
      _ ≤ D * H.U := h₁
      _ ≤ Real.exp z * a * H.U := mul_le_mul_of_nonneg_right he H.pos.le
      _ = _ := by ring
  · intro hg
    have he := (hT _ hg).2.2.2.2.2.1
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ ha, one_div_mul_eq_div] at hp'
    rw [pow_zero, mul_one, one_div_mul_eq_div] at hq' he
    have hw : 2 * B * D / a ≤ Real.exp (min (A.g.val A.u / 2) (A.τ.val A.u)) := by
      rcases le_total (A.g.val A.u / 2) (A.τ.val A.u) with hl | hl
      · rwa [min_eq_left hl]
      rw [min_eq_right hl]
      exact hq'.trans (Real.exp_le_exp.mpr (by linarith [A.one_le_τ]))
    have h₁ : 2 * B * A.x ≤ a * H.U := by
      have ht := (mul_le_mul_of_nonneg_left hw A.nonneg).trans h₀.growth
      change A.x * (2 * B * D / a) ≤ D * H.U at ht
      rw [← mul_div_assoc, div_le_iff₀ ha] at ht
      apply (mul_le_mul_iff_right₀ hD).mp
      linarith
    linarith [mul_le_mul_of_nonneg_right h₀.envelope ha.le, mul_le_mul_of_nonneg_left A.one_le_τ hB]
  · intro hg
    have hg' := (hT _ hg).2.2.2.1
    exact (le_min (by linarith) (by linarith [pow_nonneg A.K_pos.le 3])).trans h₀.difference

end Weight
end Hilbert16.Defects

end
end -- module Hilbert16.Defects.Uniform

section -- module Hilbert16.Flags.Reduction



/-!
# Elimination along the anchors

Here a scale is a real-valued function tending to positive infinity. We
work over one ultrafilter to make successive comparisons without changing
earlier choices. The functions themselves retain their whole domain,
including directions in which the anchors do not move.
-/

open Filter Asymptotics Set
open scoped Topology

namespace Hilbert16.Flags

variable {α : Type*}

/-- Real values have a limit in the extended line along any ultrafilter. -/
theorem trichotomy (u : Ultrafilter α) (x : α → ℝ) :
    Tendsto x u atTop ∨ Tendsto x u atBot ∨ ∃ c, Tendsto x u (𝓝 c) := by
  by_cases h : Tendsto x u atTop
  · exact Or.inl h
  by_cases h' : Tendsto x u atBot
  · exact Or.inr (Or.inl h')
  right
  right
  rw [tendsto_atTop] at h
  rw [tendsto_atBot] at h'
  push Not at h h'
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := h'
  have hab : Icc a b ∈ u.map x := by
    change ∀ᶠ k in (u : Filter α), a ≤ x k ∧ x k ≤ b
    filter_upwards [ha, hb] with k hk hk'
    exact ⟨hk.le, hk'.le⟩
  obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map x) hab
  exact ⟨c, hc⟩

theorem bigO_of_not_littleO {u : Ultrafilter α} {x y : α → ℝ}
    (h : ¬ x =o[(u : Filter α)] y) : y =O[(u : Filter α)] x := by
  rw [isLittleO_iff] at h
  push Not at h
  obtain ⟨c, hc, he⟩ := h
  refine IsBigO.of_bound c⁻¹ (he.mono fun k hk => ?_)
  exact (le_inv_mul_iff₀ hc).mpr hk.le

/-- Cancellation of the limiting ratio lowers the order at a pivot. -/
theorem cancel_pivot {u : Ultrafilter α} {x y : α → ℝ} (hy : Tendsto y u atTop)
    (h : ¬ y =o[(u : Filter α)] x) :
    ∃ c : ℝ, (x - c • y) =o[(u : Filter α)] y := by
  rcases trichotomy u (fun k => x k / y k) with hp | hn | ⟨c, hc⟩
  · exact (h (IsLittleO.of_tendsto_div_atTop hp)).elim
  · exact (h (IsLittleO.of_tendsto_div_atBot hn)).elim
  have hy' : ∀ᶠ k in (u : Filter α), y k ≠ 0 := (hy.eventually_gt_atTop 0).mono fun _ hk => hk.ne'
  refine ⟨c, isLittleO_of_tendsto' (hy'.mono fun _ hk he => (hk he).elim) ?_⟩
  have hs : Tendsto (fun k => x k / y k - c) u (𝓝 0) := by simpa using hc.sub_const c
  refine hs.congr' (hy'.mono fun k hk => ?_)
  simp [sub_div, hk]

/-- Gaussian elimination against any finite family of scales. Only scales
of at most the order of the input are subtracted. The residual is either
negligible relative to, or dominates, each old scale. -/
theorem eliminate (u : Ultrafilter α) (S : Finset (α → ℝ))
    (hS : ∀ z ∈ S, Tendsto z u atTop) (x : α → ℝ) :
    ∃ r : α → ℝ, x - r ∈ Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x} ∧
      r =O[(u : Filter α)] x ∧ ∀ z ∈ S, r =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] r := by
  classical
  induction S using Finset.strongInduction generalizing x with
  | H S ih =>
    by_cases h : ∀ z ∈ S, x =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] x
    · exact ⟨x, by simp, isBigO_refl x _, h⟩
    push Not at h
    obtain ⟨y, hy, hxy, hyx⟩ := h
    have hb := bigO_of_not_littleO hxy
    obtain ⟨c, hc⟩ := cancel_pivot (hS y hy) hyx
    let w := x - c • y
    have hw : w =O[(u : Filter α)] x := hc.isBigO.trans hb
    obtain ⟨r, hr, hrw, hrS⟩ := ih (S.erase y) (Finset.erase_ssubset hy)
      (fun z hz => hS z (Finset.mem_of_mem_erase hz)) w
    let P := Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x}
    have he : w - r ∈ P := by
      refine Submodule.span_mono ?_ hr
      exact fun z hz => ⟨Finset.mem_of_mem_erase hz.1, hz.2.trans hw⟩
    have hcy : c • y ∈ P := P.smul_mem c (Submodule.subset_span ⟨hy, hb⟩)
    refine ⟨r, ?_, hrw.trans hw, fun z hz => ?_⟩
    · rw [show x - r = c • y + (w - r) by dsimp [w]; abel]
      exact P.add_mem hcy he
    · by_cases hzy : z = y
      · subst z
        exact .inl (hrw.trans_isLittleO hc)
      · exact hrS z (Finset.mem_erase.mpr ⟨hzy, hz⟩)

open scoped Classical

theorem Separated.insert {l : Filter α} {S : Finset (α → ℝ)} (h : Separated l S)
    {r : α → ℝ} (hr : Tendsto r l atTop) (hs : ∀ z ∈ S, r =o[l] z ∨ z =o[l] r) :
    Separated l (insert r S) := by
  constructor
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hr
    · exact h.grows _ hz
  · intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with he | hx' <;>
      rcases Finset.mem_insert.mp hy with he' | hy'
    · exact (hne (he.trans he'.symm)).elim
    · rw [he]; exact hs _ hy'
    · rw [he']; exact (hs _ hx').symm
    · exact h.order x hx' y hy' hne

/-- Either introduce a new scale or keep the convergent residual.
The sign is explicit, so the change of coordinate is invertible even
if the residual happens to vanish on the anchors. -/
theorem insert_coordinate (u : Ultrafilter α) {S : Finset (α → ℝ)}
    (hS : Separated u S) (x : α → ℝ) :
    ∃ (r : α → ℝ) (c : ℝ), (c = 1 ∨ c = -1) ∧
      x - c • r ∈ Submodule.span ℝ {z ∈ S | z =O[(u : Filter α)] x} ∧
      r =O[(u : Filter α)] x ∧
      ((r ∉ S ∧ Separated u (insert r S)) ∨ ∃ a, Tendsto r u (𝓝 a)) := by
  obtain ⟨r, hr, hb, hs⟩ := eliminate u S hS.grows x
  have extend : ∀ v : α → ℝ, Tendsto v u atTop →
      (∀ z ∈ S, v =o[(u : Filter α)] z ∨ z =o[(u : Filter α)] v) →
      v ∉ S ∧ Separated u (insert v S) := by
    intro v hv h
    refine ⟨fun hm => ?_, hS.insert hv h⟩
    have h' := (h v hm).elim id id
    obtain ⟨k, hk, hk'⟩ := ((hv.eventually_gt_atTop 0).and (h'.bound (by norm_num : (0 : ℝ) < 1/2))).exists
    rw [Real.norm_eq_abs, abs_of_pos hk] at hk'
    linarith
  rcases trichotomy u r with hp | hn | hc
  · exact ⟨r, 1, .inl rfl, by simpa using hr, hb, .inl (extend _ hp hs)⟩
  · exact ⟨-r, -1, .inr rfl, by simpa using hr, hb.neg_left,
      .inl (extend _ (tendsto_neg_atBot_atTop.comp hn)
        (fun z hz => (hs z hz).imp IsLittleO.neg_left IsLittleO.neg_right))⟩
  · exact ⟨r, 1, .inl rfl, by simpa using hr, hb, .inr hc⟩

/-- Linear reduction in the span of the original coordinates. If the
original family is a basis, the cardinality bound and span equality
force the new family to be a basis too. -/
theorem linear_reduction (u : Ultrafilter α) (X : Finset (α → ℝ)) :
    ∃ S R : Finset (α → ℝ), Separated u S ∧ (∀ r ∈ R, ∃ a, Tendsto r u (𝓝 a)) ∧
      S.card + R.card ≤ X.card ∧
      Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) = Submodule.span ℝ ↑X := by
  induction X using Finset.induction_on with
  | empty =>
    exact ⟨∅, ∅, ⟨by simp, by simp⟩, by simp, by simp, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨S, R, hS, hR, hcard, heq⟩ := ih
    obtain ⟨r, c, hc, hr, _, hor⟩ := insert_coordinate u hS x
    have hcr : x - c • r ∈ Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) :=
      Submodule.span_mono (fun z hz => Finset.mem_union_left R hz.1) hr
    let P := Submodule.span ℝ (↑(insert r (S ∪ R)) : Set (α → ℝ))
    let Q := Submodule.span ℝ (↑(insert x X) : Set (α → ℝ))
    have hp : Submodule.span ℝ (↑(S ∪ R) : Set (α → ℝ)) ≤ P :=
      Submodule.span_mono (Finset.subset_insert _ _)
    have hq : Submodule.span ℝ (↑X : Set (α → ℝ)) ≤ Q :=
      Submodule.span_mono (Finset.subset_insert _ _)
    have hxr : P = Q := by
      have hpx : x ∈ P := by
        have hm := P.add_mem (hp hcr) (P.smul_mem c (Submodule.subset_span (Finset.mem_insert_self ..)))
        simpa using hm
      have hqr : r ∈ Q := by
        rw [heq] at hcr
        have hm := Q.sub_mem (Submodule.subset_span (Finset.mem_insert_self ..)) (hq hcr)
        rcases hc with rfl | rfl <;> simpa using hm
      apply le_antisymm
      · refine Submodule.span_le.mpr (fun z hz => ?_)
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hqr
        · exact hq (heq ▸ Submodule.subset_span hz)
      · refine Submodule.span_le.mpr (fun z hz => ?_)
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hpx
        · exact hp (heq.symm ▸ Submodule.subset_span hz)
    rw [Finset.card_insert_of_notMem hx]
    rcases hor with ⟨hn, hs⟩ | h
    · refine ⟨insert r S, R, hs, hR, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hn]; omega
      · rw [Finset.insert_union]; exact hxr
    · refine ⟨S, insert r R, hS, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact h
        · exact hR _ hy
      · have := Finset.card_insert_le r R; omega
      · rw [Finset.union_insert]; exact hxr

end Hilbert16.Flags
end -- module Hilbert16.Flags.Reduction

section -- module Hilbert16.Flags.Height



/-!
# Termination of logarithmic insertions

Each free residual of a conversion is at most of the order of the
logarithm of its parent. Two steps down a chain of such residuals
remove an entire exponential level, with no multiplicative constant.
Only finitely many original dependent nodes need to be used as
references for the conversion tests.
-/

open Filter Asymptotics Set Function
open scoped Topology

namespace Hilbert16.Flags

variable {α : Type*} {l : Filter α} {w x y z : α → ℝ}

/-- The test for converting a free node `x` relative to a dependent node `d`.
On an ultrafilter the second condition follows whenever the desired
logarithmic separation fails. -/
public def Requires (l : Filter α) (d x : α → ℝ) : Prop :=
  Below l x d ∧ log d =O[l] log x

theorem Requires.trans (hxy : Requires l x y) (hyz : Requires l y z) : Requires l x z :=
  ⟨hyz.1.trans hxy.1, hxy.2.trans hyz.2⟩

theorem Requires.refl (l : Filter α) (x : α → ℝ) : Requires l x x :=
  ⟨Below.of_le .rfl, isBigO_refl _ _⟩

/-- Along a chain, two logarithmic conversions suffice to move down one
exponential level. -/
theorem descend_tower {f : ℕ → α → ℝ} (hg : ∀ n, Tendsto (f n) l atTop)
    (ho : ∀ n, f (n+1) =O[l] log (f n)) {d : α → ℝ} {n : ℕ}
    (h : Below l (f n) d) : ∃ m, f m ≤ᶠ[l] d := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing n with
  | zero => exact ⟨n, hk⟩
  | succ k ih =>
    have hsmall := ((ho (n+1)).trans_isLittleO (log_littleO (hg (n+1)))).trans_isBigO (ho n)
    apply ih (n := n+1+1)
    filter_upwards [hk, eventually_lt hsmall (grows_log (hg n)), (hg n).eventually_gt_atTop 0]
      with a ha hs hp
    rw [iterate_succ_apply'] at ha
    exact hs.le.trans ((Real.log_le_iff_le_exp hp).mpr ha)

/-- A conversion at a tested node produces at most one descendant. -/
public def Descendant (l : Filter α) (D : Finset (α → ℝ)) (y x : α → ℝ) : Prop :=
  Tendsto x l atTop ∧ y =O[l] log x ∧ ∃ d ∈ D, Requires l d x

/-- No infinite chain of required conversions exists. If it did, some
original reference node would trigger infinitely many conversions. After
descending its tower the logarithmic test fails permanently. -/
theorem wellFounded_descendant [l.NeBot] (D : Finset (α → ℝ)) :
    WellFounded (Descendant l D) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f, hf⟩
  have hg : ∀ n, Tendsto (f n) l atTop := fun n => (hf n).1
  have ho : ∀ n, f (n+1) =O[l] log (f n) := fun n => (hf n).2.1
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ d ∈ D, Requires l d (f n) :=
    (Eventually.of_forall (fun n => (hf n).2.2)).frequently
  obtain ⟨d, _, hd⟩ := (frequently_exists_finite D.finite_toSet).mp hfreq
  obtain ⟨n, hn⟩ := hd.exists
  obtain ⟨m, hm⟩ := descend_tower hg ho hn.1
  have hstep : ∀ n, log (f (n+1)) =o[l] log (f n) :=
    fun n => (log_littleO (hg (n+1))).trans_isBigO (ho n)
  have hsmall : ∀ k, m + 1 ≤ k → log (f k) =o[l] log d := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact (hstep m).trans_isBigO (log_bigO_of_le (hg m) hm)
    | succ k _ ih => exact (hstep k).trans ih
  obtain ⟨k, hk, hkd⟩ := frequently_atTop.mp hd (m+1)
  exact not_littleO_self (grows_log (hg k)) ((hsmall k hk).trans_isBigO hkd.2)

end Hilbert16.Flags
end -- module Hilbert16.Flags.Height

section -- module Hilbert16.Flags.Saturation



/-!
# Finite saturation

We record the ambient coordinate functions as finite sets. Strict
little-o comparison orders the scales and gives the meaning of
"smaller" in a triangular relation. The relations are identities
of functions, including away from the anchors.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*}

namespace Frame

variable {f g k : Frame α} {l : Filter α} {x r : α → ℝ}

theorem Inserts.valid (h : Inserts l f g x r) (hf : f.Valid l)
    (hs : Separated l g.scales) (ho : ∀ z ∈ g.ordinary, ∃ a, Tendsto z l (𝓝 a)) :
    g.Valid l := by
  have hx := (Finset.mem_sdiff.mp h.source).1
  refine ⟨hs, ?_, ho, ?_⟩
  · rw [h.dependent]
    exact Finset.insert_subset (h.scales hx) (hf.dep.trans h.scales)
  intro z hz
  rw [h.dependent, Finset.mem_insert] at hz
  rcases hz with he | hz
  · subst z
    obtain ⟨c, _, hc⟩ := h.change
    let P := Submodule.span ℝ (g.lower l x)
    have hm : log x - c • r ∈ P := by
      refine Submodule.span_mono ?_ hc
      exact fun _ hv => Or.inl (Or.inl ⟨h.scales hv.1, hv.2⟩)
    have hr : r ∈ g.lower l x := by
      rcases h.cases with ⟨_, hs, _⟩ | ⟨_, ho⟩
      · exact .inl (.inl ⟨by simp [hs], h.small.trans_isLittleO (log_littleO (hf.grows_free h.source))⟩)
      · exact .inl (.inr (by simp [ho]))
    simpa only [sub_add_cancel] using P.add_mem hm (P.smul_mem c (Submodule.subset_span hr))
  · refine Submodule.span_mono ?_ (hf.triangular z hz)
    exact union_subset_union (union_subset_union
      (fun _ hv => ⟨h.scales hv.1, hv.2⟩) h.ordinary) Subset.rfl

/-- Lemma 4.4. The other nodes keep their values and all contributions
to the shift are of smaller order than the logged node. -/
theorem Valid.insert_log {u : Ultrafilter α} (hf : f.Valid u) (hx : x ∈ f.free) :
    ∃ (g : Frame α) (r : α → ℝ), g.Valid u ∧ Inserts u f g x r := by
  obtain ⟨r, c, hc, he, hr, hor⟩ := insert_coordinate u hf.scales (log x)
  have he' : log x - c • r ∈ Submodule.span ℝ {z ∈ f.scales | z =o[(u : Filter α)] x} := by
    refine Submodule.span_mono ?_ he
    exact fun _ hz => ⟨hz.1, hz.2.trans_isLittleO (log_littleO (hf.grows_free hx))⟩
  rcases hor with ⟨hn, hs⟩ | ho
  · let g : Frame α := ⟨insert r f.scales, insert x f.dependent, f.ordinary⟩
    have hi : Inserts u f g x r := ⟨hx, rfl, .inl ⟨hn, rfl, rfl⟩, hr, c, hc, he'⟩
    exact ⟨g, r, hi.valid hf hs hf.ordinary, hi⟩
  · let g : Frame α := ⟨f.scales, insert x f.dependent, insert r f.ordinary⟩
    have hi : Inserts u f g x r := ⟨hx, rfl, .inr ⟨rfl, rfl⟩, hr, c, hc, he'⟩
    refine ⟨g, r, hi.valid hf hf.scales ?_, hi⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ho
    · exact hf.ordinary z hz

theorem Reaches.trans (h : Reaches l f g) (h' : Reaches l g k) : Reaches l f k := by
  induction h' with
  | refl _ => exact h
  | step _ hi hk ih => exact ih.step hi hk

theorem Reaches.dependent (h : Reaches l f g) : f.dependent ⊆ g.dependent := by
  induction h with
  | refl _ => exact Finset.Subset.refl _
  | step _ hi _ ih => rw [hi.dependent]; exact ih.trans (Finset.subset_insert ..)

theorem Valid.convert_all {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ f.scales ⊆ g.dependent := by
  suffices aux : ∀ S : Finset (α → ℝ), S ⊆ f.scales →
      ∃ g, Reaches u f g ∧ S ⊆ g.dependent from aux _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨f, .refl hf, Finset.empty_subset _⟩
  | @insert x S _ ih =>
    intro hs
    obtain ⟨g, hg, hS⟩ := ih ((Finset.subset_insert x S).trans hs)
    by_cases hx : x ∈ g.dependent
    · exact ⟨g, hg, Finset.insert_subset hx hS⟩
    have hx' : x ∈ g.free := Finset.mem_sdiff.mpr ⟨hg.scales (hs (Finset.mem_insert_self ..)), hx⟩
    obtain ⟨k, r, hk, hi⟩ := hg.valid.insert_log hx'
    exact ⟨k, hg.step hi hk, hi.dependent ▸ Finset.insert_subset_insert x hS⟩

private def Needed (l : Filter α) (D : Finset (α → ℝ)) (x : α → ℝ) : Prop :=
  ∃ d ∈ D, Requires l d x

/-- Follow the single new residual until it no longer needs to be
converted. No new free node requiring a conversion remains. -/
private theorem convert_chain (u : Ultrafilter α) (D : Finset (α → ℝ)) (x : α → ℝ)
    (hf : f.Valid u) (hd : ∀ d ∈ f.dependent, Needed u D d)
    (hx : x ∈ f.free) (hn : Needed u D x) :
    ∃ g, Reaches u f g ∧ (∀ d ∈ g.dependent, Needed u D d) ∧
      ∀ z ∈ g.free, Needed u D z → z ∈ f.free.erase x := by
  induction x using (wellFounded_descendant (l := (u : Filter α)) D).induction generalizing f with
  | h x ih =>
    obtain ⟨g, r, hg, hi⟩ := hf.insert_log hx
    have hr : Reaches u f g := (Reaches.refl hf).step hi hg
    have hD : ∀ d ∈ g.dependent, Needed u D d := by
      rw [hi.dependent, Finset.forall_mem_insert]
      exact ⟨hn, hd⟩
    by_cases he : r ∈ g.free ∧ Needed u D r
    · obtain ⟨k, hk, hdk, hk'⟩ := ih r ⟨hf.grows_free hx, hi.small, hn⟩ hg hD he.1 he.2
      refine ⟨k, hr.trans hk, hdk, fun z hz hz' => ?_⟩
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hk' z hz hz')
      exact (Finset.mem_insert.mp (hi.free hmem)).resolve_left hne
    · refine ⟨g, hr, hD, fun z hz hz' => ?_⟩
      exact (Finset.mem_insert.mp (hi.free hz)).resolve_left (fun h => he (h ▸ ⟨hz, hz'⟩))

/-- Saturate without converting any free scale already separated
from all original dependent nodes. -/
theorem Valid.saturate {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ g.Saturated u ∧
      ∀ x ∈ g.dependent, ∃ d ∈ f.dependent, Requires u d x := by
  let D := f.dependent
  have aux : ∀ S : Finset (α → ℝ), ∀ k : Frame α, k.Valid u →
      (∀ d ∈ k.dependent, Needed u D d) → (∀ x ∈ k.free, Needed u D x → x ∈ S) →
      ∃ g, Reaches u k g ∧ g.Saturated u ∧ ∀ d ∈ g.dependent, Needed u D d := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro k hk hdep hfree
      by_cases h : k.Saturated u
      · exact ⟨k, .refl hk, h, hdep⟩
      unfold Saturated at h
      push Not at h
      obtain ⟨d, hd, x, hx, hh, hlog⟩ := h
      obtain ⟨e, he, hed⟩ := hdep d hd
      have hn : Needed u D x := ⟨e, he, hed.trans ⟨hh.2, bigO_of_not_littleO hlog⟩⟩
      obtain ⟨p, hp, hdp, hfp⟩ := convert_chain u D x hk hdep hx hn
      have hs : ∀ y ∈ p.free, Needed u D y → y ∈ S.erase x := by
        intro y hy hy'
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp (hfp y hy hy')
        exact Finset.mem_erase.mpr ⟨hne, hfree y hmem hy'⟩
      obtain ⟨g, hg, hs, hdg⟩ := ih (S.erase x) (Finset.erase_ssubset (hfree _ hx hn))
        p hp.valid hdp hs
      exact ⟨g, hp.trans hg, hs, hdg⟩
  exact aux f.free f hf (fun d hd => ⟨d, hd, Requires.refl _ _⟩) (fun _ h _ => h)

/-- Proposition 4.5. Finitely many logarithmic changes suffice and
all initially present scales can be made dependent. -/
theorem Valid.finite_saturation {u : Ultrafilter α} (hf : f.Valid u) :
    ∃ g, Reaches u f g ∧ g.Saturated u ∧ f.scales ⊆ g.dependent := by
  obtain ⟨p, hp, hd⟩ := hf.convert_all
  obtain ⟨g, hg, hs, _⟩ := hp.valid.saturate
  exact ⟨g, hp.trans hg, hs, hd.trans hg.dependent⟩

end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Saturation

section -- module Hilbert16.Flags.Subsequence



/-!
# Returning from the ultrafilter to a subsequence

All decisions made in a finite sequence of insertions together with
comparisons of every finite exponential height require only countably
many eventual inequalities. They can therefore be enforced on one
strictly increasing subsequence of the original anchors.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α ι : Type*} {l : Filter α} {x y : α → ℝ}

namespace Records

variable {P Q : Filter α → Prop}

theorem of_forall (h : ∀ k, P k) : Records l P :=
  ⟨⊤, inferInstance, le_top, fun k _ => h k⟩

theorem mono (h : Records l P) (hp : ∀ k, P k → Q k) : Records l Q := by
  obtain ⟨f, hf, hle, hP⟩ := h
  exact ⟨f, hf, hle, fun k hk => hp k (hP k hk)⟩

theorem and (hP : Records l P) (hQ : Records l Q) : Records l (fun k => P k ∧ Q k) := by
  obtain ⟨f, hf, hl, hp⟩ := hP
  obtain ⟨g, hg, hl', hq⟩ := hQ
  exact ⟨f ⊓ g, inferInstance, le_inf hl hl',
    fun k hk => ⟨hp k (hk.trans inf_le_left), hq k (hk.trans inf_le_right)⟩⟩

theorem all [Countable ι] {P : ι → Filter α → Prop} (h : ∀ i, Records l (P i)) :
    Records l (fun k => ∀ i, P i k) := by
  choose f hf hl hp using h
  exact ⟨⨅ i, f i, inferInstance, le_iInf hl, fun k hk i => hp i k (hk.trans (iInf_le f i))⟩

theorem finite {S : Finset ι} {P : ι → Filter α → Prop} (h : ∀ i ∈ S, Records l (P i)) :
    Records l (fun k => ∀ i ∈ S, P i k) :=
  (all (fun i : S => h i i.2)).mono (fun _ h i hi => h ⟨i, hi⟩)

theorem eventually {p : α → Prop} (h : ∀ᶠ a in l, p a) :
    Records l (fun k => ∀ᶠ a in k, p a) :=
  ⟨𝓟 {a | p a}, inferInstance, le_principal_iff.mpr h, fun _ hk => le_principal_iff.mp hk⟩

theorem tendsto {β : Type*} {f : α → β} {t : Filter β} [t.IsCountablyGenerated]
    (h : Tendsto f l t) : Records l (fun k => Tendsto f k t) :=
  ⟨comap f t, inferInstance, map_le_iff_le_comap.mp h, fun _ hk => map_le_iff_le_comap.mpr hk⟩

theorem bigO (h : x =O[l] y) : Records l (fun k => x =O[k] y) := by
  obtain ⟨c, hc⟩ := h.bound
  exact (eventually hc).mono (fun _ h => IsBigO.of_bound c h)

theorem littleO (h : x =o[l] y) : Records l (fun k => x =o[k] y) := by
  have hz : ∀ᶠ a in l, y a = 0 → x a = 0 := by
    filter_upwards [h.bound one_pos] with a ha he
    simpa [he] using ha
  exact ((eventually hz).and (tendsto h.tendsto_div_nhds_zero)).mono
    (fun _ hk => isLittleO_of_tendsto' hk.1 hk.2)

theorem littleO_imp : Records l (fun k => x =o[l] y → x =o[k] y) := by
  by_cases h : x =o[l] y
  · exact (littleO h).mono (fun _ hk _ => hk)
  · exact of_forall fun _ hx => (h hx).elim

theorem extract [l.NeBot] {a : ℕ → α} (ha : l ≤ map a atTop) (hr : Records l P) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ P (map (a ∘ σ) atTop) := by
  obtain ⟨h, hc, hle, hp⟩ := hr
  obtain ⟨σ, hm, hs⟩ := subseq_tendsto_of_neBot (NeBot.mono inferInstance (le_inf hle ha))
  exact ⟨σ, hm, hp _ hs⟩

end Records

namespace Frame

variable {f g : Frame α}

theorem Valid.records (hf : f.Valid l) : Records l (fun k => f.Valid k) := by
  have hS := Records.finite (fun z hz => Records.tendsto (hf.scales.grows z hz))
  have hO : Records l (fun k => ∀ z ∈ f.ordinary, ∃ a, Tendsto z k (𝓝 a)) := by
    refine Records.finite fun z hz => ?_
    obtain ⟨a, ha⟩ := hf.ordinary z hz
    exact (Records.tendsto ha).mono (fun _ hk => ⟨a, hk⟩)
  have hR : Records l (fun k => ∀ x ∈ f.scales, ∀ y ∈ f.scales, x =o[l] y → x =o[k] y) :=
    Records.finite fun _ _ => Records.finite fun _ _ => Records.littleO_imp
  refine (hS.and (hO.and hR)).mono ?_
  rintro k ⟨hs, ho, hr⟩
  refine ⟨⟨hs, fun x hx y hy h => (hf.scales.order x hx y hy h).imp
    (hr x hx y hy) (hr y hy x hx)⟩, hf.dep, ho, ?_⟩
  intro z hz
  refine Submodule.span_mono ?_ (hf.triangular z hz)
  exact union_subset_union (union_subset_union (fun y hy => ⟨hy.1, hr y hy.1 z (hf.dep hz) hy.2⟩)
    Subset.rfl) Subset.rfl

theorem Inserts.records (h : Inserts l f g x y) : Records l (fun k => Inserts k f g x y) := by
  have hR : Records l (fun k => ∀ z ∈ f.scales, z =o[l] x → z =o[k] x) :=
    Records.finite fun _ _ => Records.littleO_imp
  refine ((Records.bigO h.small).and hR).mono ?_
  rintro k ⟨hs, hr⟩
  obtain ⟨c, hc, he⟩ := h.change
  refine ⟨h.source, h.dependent, h.cases, hs, c, hc, Submodule.span_mono ?_ he⟩
  exact fun z hz => ⟨hz.1, hr z hz.1 hz.2⟩

theorem Reaches.records (h : Reaches l f g) : Records l (fun k => Reaches k f g) := by
  induction h with
  | refl hf => exact hf.records.mono fun _ hk => .refl hk
  | step _ hi hg ih =>
    exact (ih.and (hi.records.and hg.records)).mono fun _ hk => hk.1.step hk.2.1 hk.2.2

theorem Saturated.records {u : Ultrafilter α} (hs : f.Saturated u) (hf : f.Valid u) :
    Records u (fun k => k.NeBot → f.Saturated k ∧ f.Decided k) := by
  have hD : Records u (fun k => ∀ x ∈ f.scales, ∀ y ∈ f.scales, ∀ h : ℕ,
      ((∀ᶠ a in (u : Filter α), x a ≤ Real.exp^[h] (y a)) ∧
       (∀ᶠ a in k, x a ≤ Real.exp^[h] (y a))) ∨ (∀ᶠ a in k, Real.exp^[h] (y a) < x a)) := by
    refine Records.finite fun x _ => Records.finite fun y _ => Records.all fun h => ?_
    by_cases he : ∀ᶠ a in (u : Filter α), x a ≤ Real.exp^[h] (y a)
    · exact (Records.eventually he).mono fun _ hk => .inl ⟨he, hk⟩
    · push Not at he
      exact (Records.eventually he).mono fun _ hk => .inr hk
  have hL : Records u (fun k => ∀ d ∈ f.dependent, ∀ x ∈ f.free,
      log x =o[(u : Filter α)] log d → log x =o[k] log d) :=
    Records.finite fun _ _ => Records.finite fun _ _ => Records.littleO_imp
  refine (hD.and hL).mono ?_
  rintro k ⟨hd, hl⟩ hne
  have hb : ∀ x ∈ f.scales, ∀ y ∈ f.scales, Below k x y → Below u x y := by
    rintro x hx y hy ⟨h, hh⟩
    rcases hd x hx y hy h with he | he
    · exact ⟨h, he.1⟩
    · obtain ⟨a, ha, ha'⟩ := (hh.and he).exists
      exact (ha.not_gt ha').elim
  refine ⟨?_, fun x hx y hy h => (hd x hx y hy h).imp_left And.right⟩
  intro d hd' x hx he
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact hl _ hd' _ hx (hs d hd' x hx
    ⟨hb d (hf.dep hd') x hx' he.1, hb x hx' d (hf.dep hd') he.2⟩)

end Frame

/-- Lemma 4.1 and Proposition 4.5 along a subsequence of the
original anchors. Extra countably many conditions (for instance,
escape of a specific clock to infinity) may be retained. -/
theorem exists_initial_frame (a : ℕ → α) (X : Finset (α → ℝ))
    (u : Ultrafilter α) (hu : (u : Filter α) ≤ map a atTop)
    {P : Filter α → Prop} (hP : Records u P) :
    ∃ (σ : ℕ → ℕ) (f g : Frame α), StrictMono σ ∧
      let k := map (a ∘ σ) atTop
      P k ∧ f.dependent = ∅ ∧ f.scales.card + f.ordinary.card ≤ X.card ∧
      Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) = Submodule.span ℝ ↑X ∧
      f.Valid k ∧ Frame.Reaches k f g ∧ f.scales ⊆ g.dependent ∧ g.Saturated k ∧ g.Decided k := by
  obtain ⟨S, R, hS, hR, hc, he⟩ := linear_reduction u X
  let f : Frame α := ⟨S, ∅, R⟩
  have hf : f.Valid u := ⟨hS, Finset.empty_subset _, hR, by simp [f]⟩
  obtain ⟨g, hg, hs, hd⟩ := hf.finite_saturation
  have h := hP.and (hf.records.and (hg.records.and (hs.records hg.valid)))
  obtain ⟨σ, hσ, hpk, hfk, hgk, hs⟩ := h.extract hu
  exact ⟨σ, f, g, hσ, hpk, rfl, hc, he, hfk, hgk, hd, hs inferInstance⟩

end Hilbert16.Flags
end -- module Hilbert16.Flags.Subsequence

section -- module Hilbert16.Flags.Triangular



/-!
# Triangular relations

Order at one sufficiently far anchor realizes the strict comparison on
the whole finite family. Thus arguments by induction on the size of a
scale only require a finite minimum.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} [l.NeBot]

namespace Frame

variable {f g : Frame α}

end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Triangular

section -- module Hilbert16.Flags.Chart



/-!
# Regularity of the full flag chart

The triangular relations give an analytic inverse by back substitution,
and the forward map is analytic wherever the logged nodes are positive.
The inverse forces full column rank, while counting the independent
coordinates gives the opposite dimension inequality. This keeps all
original directions, even ordinary coordinates that vanish on the sequence.
-/

open Filter Asymptotics Set Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {ι : Type*} [Fintype ι]

namespace Frame

variable {f g : Frame (ι → ℝ)} {l : Filter (ι → ℝ)}

/-- In Lemma 4.1 the initial chart is a fixed linear isomorphism. -/
theorem Initial.linearEquiv [l.NeBot] (hf : f.Initial) (hv : f.Valid l) :
    ∃ e : (ι → ℝ) ≃L[ℝ] Space f, ⇑e = f.chart := by
  choose d hd using (fun i : f.coords => hf.linear (coords_subset_nodes f i.2))
  let A := ContinuousLinearMap.pi d
  have hA : ⇑A = f.chart := funext fun x => funext fun i => congrFun (hd i) x
  have hb := ((Reaches.refl hv).regular hf).2 0 (by simp [domain, hf.dep])
  rw [← hA, A.fderiv] at hb
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv, hA⟩

end Frame
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Chart

section -- module Hilbert16.Flags.Existence



/-!
# Initial flag charts for escaping sequences

This combines the constructions of Lemma 4.1 and Proposition 4.5
with the regularity part of Lemma 4.10. No ultrafilter appears in
the result about a given real sequence.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*}

theorem exists_escaping_ultrafilter (a : ℕ → α) (x : α → ℝ)
    (h : ¬ BddAbove (range (x ∘ a))) :
    ∃ u : Ultrafilter α, (u : Filter α) ≤ map a atTop ∧ Tendsto x u atTop := by
  have hm : ∀ n : ℕ, ∃ m ≥ n, (n : ℝ) ≤ x (a m) := by
    intro n
    obtain ⟨b, hb⟩ := ((finite_Iio n).image (x ∘ a)).bddAbove
    obtain ⟨_, ⟨m, rfl⟩, hmax⟩ := not_bddAbove_iff.mp h (max b n)
    refine ⟨m, le_of_not_gt (fun hn => ?_), (le_max_right _ _).trans hmax.le⟩
    exact hmax.not_ge ((hb ⟨m, hn, rfl⟩).trans (le_max_left _ _))
  choose σ hσ hx using hm
  have hσ' := tendsto_atTop_mono hσ tendsto_id
  have hx' := tendsto_atTop_mono hx tendsto_natCast_atTop_atTop
  let l := map (a ∘ σ) atTop
  let u := Ultrafilter.of l
  have hu : (u : Filter α) ≤ l := Ultrafilter.of_le l
  have ha : l ≤ map a atTop := by
    rw [show l = map a (map σ atTop) from map_map.symm]
    exact map_mono hσ'
  have ht : Tendsto x l atTop := tendsto_map'_iff.mpr hx'
  exact ⟨u, hu.trans ha, ht.mono_left hu⟩

/-- A finite linear combination of convergent functions is convergent. -/
theorem tendsto_of_span {l : Filter α} {S : Set (α → ℝ)} {x : α → ℝ}
    (hs : ∀ y ∈ S, ∃ c, Tendsto y l (𝓝 c)) (hx : x ∈ Submodule.span ℝ S) :
    ∃ c, Tendsto x l (𝓝 c) := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact hs _ h
  | zero => exact ⟨0, tendsto_const_nhds⟩
  | add _ _ _ _ h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
  | smul c _ _ h => exact ⟨_, h.choose_spec.const_mul c⟩

/-- Lemma 4.1 and Proposition 4.5. The given unbounded coordinate
escapes on the subsequence. Both the linear and saturated frames
retain every independent direction. -/
theorem exists_saturated_chart {ι : Type*} [Fintype ι] (a : ℕ → ι → ℝ) (i : ι)
    (hi : ¬ BddAbove (range (fun n => |a n i|))) :
    ∃ (σ : ℕ → ℕ) (f g : Frame (ι → ℝ)), StrictMono σ ∧
      let k := map (a ∘ σ) atTop
      Tendsto (fun n => |a (σ n) i|) atTop atTop ∧
      f.Initial ∧ f.Valid k ∧ f.scales.Nonempty ∧
      (∃ e : (ι → ℝ) ≃L[ℝ] f.Space, ⇑e = f.chart) ∧
      Frame.Reaches k f g ∧ f.scales ⊆ g.dependent ∧ g.Saturated k ∧ g.Decided k ∧
      g.coords.card = Fintype.card ι ∧ ∀ x ∈ g.domain, Function.Bijective (fderiv ℝ g.chart x) := by
  obtain ⟨u, hu, ht⟩ := exists_escaping_ultrafilter a (fun x => |x i|) hi
  obtain ⟨σ, f, g, hm, htk, hd, hc, hsp, hv, hr, hdep, hs, he⟩ :=
    exists_initial_frame a (projections ι) u hu (Records.tendsto ht)
  let k := map (a ∘ σ) atTop
  have hinit : f.Initial := ⟨hd, hc.trans Finset.card_image_le, hsp⟩
  have hne : f.scales.Nonempty := by
    by_contra hn
    have hpi : (fun x : ι → ℝ => x i) ∈ Submodule.span ℝ (↑f.nodes : Set ((ι → ℝ) → ℝ)) := by
      rw [hsp]
      exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [Frame.nodes, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.empty_union] at hpi
    obtain ⟨c, hc⟩ := tendsto_of_span hv.ordinary hpi
    exact not_tendsto_nhds_of_tendsto_atTop htk _ hc.abs
  exact ⟨σ, f, g, hm, tendsto_map'_iff.mp htk, hinit, hv, hne,
    hinit.linearEquiv hv, hr, hdep, hs, he, hr.regular hinit⟩

end Hilbert16.Flags
end -- module Hilbert16.Flags.Existence

section -- module Hilbert16.Flags.Leading



/-!
# Leading coefficients and children of dependent scales

Boundedness of an affine combination is equivalent to the vanishing
of all its scale coefficients. Applied to a triangular relation, the
first scale with nonzero coefficient has a positive coefficient and
belongs to the same height block as its parent.
-/

open Filter Asymptotics Set
open scoped Topology Classical

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α}

/-- Real linear combinations are controlled by the largest scale with
nonzero coefficient. -/
theorem Separated.leading [l.NeBot] (hs : Separated l S) (c : (α → ℝ) → ℝ)
    (b : α → ℝ) (hb : b =O[l] fun _ => (1 : ℝ)) (hc : ∃ z ∈ S, c z ≠ 0) :
    ∃ z ∈ S, c z ≠ 0 ∧ (∀ y ∈ S, c y ≠ 0 → y ≠ z → y =o[l] z) ∧
      ((∑ y ∈ S, c y • y) + b - c z • z) =o[l] z := by
  obtain ⟨a, ha⟩ := hs.ordered
  let T := S.filter (fun z => c z ≠ 0)
  obtain ⟨x, hx, hx'⟩ := hc
  obtain ⟨z, hz, hm⟩ := T.exists_max_image (fun y => y a) ⟨x, Finset.mem_filter.mpr ⟨hx, hx'⟩⟩
  obtain ⟨hzs, hzc⟩ := Finset.mem_filter.mp hz
  have he : ∀ y ∈ S, c y ≠ 0 → y ≠ z → y =o[l] z := by
    intro y hy hc hne
    refine (hs.order y hy z hzs hne).resolve_right fun h => ?_
    exact ((ha z hzs y hy).mp h).not_ge (hm y (Finset.mem_filter.mpr ⟨hy, hc⟩))
  refine ⟨z, hzs, hzc, he, ?_⟩
  have hsum : (∑ y ∈ S.erase z, c y • y) =o[l] z := by
    refine IsLittleO.sum fun y hy => ?_
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    by_cases hc' : c y = 0
    · rw [hc', zero_smul]; exact isLittleO_zero _ _
    · exact (he y hy hc' hne).const_smul_left _
  rw [← Finset.sum_erase_add _ _ hzs, add_right_comm, add_sub_cancel_right]
  exact hsum.add (littleO_of_bounded hb (hs.grows z hzs))

/-- Last assertion of Lemma 4.1, also for affine combinations
in any separated flag. -/
theorem Separated.bounded_iff [l.NeBot] (hs : Separated l S) (c : (α → ℝ) → ℝ)
    (b : α → ℝ) (hb : b =O[l] fun _ => (1 : ℝ)) :
    ((∑ y ∈ S, c y • y) + b) =O[l] (fun _ => (1 : ℝ)) ↔ ∀ z ∈ S, c z = 0 := by
  constructor
  · intro hh
    by_contra! he
    obtain ⟨z, hz, hc, _, hr⟩ := hs.leading c b hb he
    exact hc (tendsto_nhds_unique (ratio_of_remainder (hs.grows z hz) hr)
      (littleO_of_bounded hh (hs.grows z hz)).tendsto_div_nhds_zero)
  · intro h
    rw [Finset.sum_eq_zero (fun z hz => by rw [h z hz, zero_smul]), zero_add]
    exact hb

theorem sameHeight_of_log {x y : α → ℝ} (hx : Tendsto x l atTop) (hy : Tendsto y l atTop)
    (h : y =o[l] x) (hlog : log x =O[l] y) : SameHeight l x y := by
  have hexp : Tendsto (Real.exp ∘ y) l atTop := Real.tendsto_exp_atTop.comp hy
  have h' : y =o[l] (Real.exp ∘ y) :=
    (log_littleO hexp).congr_left fun _ => Real.log_exp _
  refine ⟨⟨2, ?_⟩, Below.of_le ((eventually_lt h hx).mono fun _ h => h.le)⟩
  filter_upwards [hx.eventually_gt_atTop 0, eventually_lt (hlog.trans_isLittleO h') hexp]
    with a ha he
  exact (Real.log_le_iff_le_exp ha).mp he.le

namespace Frame

variable {f : Frame α} {d : α → ℝ}

/-- Expand a triangular relation with explicit coefficients and a
background affine in the ordinary coordinates. -/
theorem Valid.expansion (hf : f.Valid l) (hd : d ∈ f.dependent) :
    ∃ (c : (α → ℝ) → ℝ) (b : α → ℝ), (∀ y, c y ≠ 0 → y ∈ f.scales ∧ y =o[l] d) ∧
      b ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ))) ∧
      (∃ a, Tendsto b l (𝓝 a)) ∧ log d = (∑ y ∈ f.scales, c y • y) + b := by
  let T := f.scales.filter (fun y => y =o[l] d)
  let B := insert 1 (↑f.ordinary : Set (α → ℝ))
  have he : f.lower l d = ↑T ∪ B := by ext y; simp [lower, T, B]
  have ht := hf.triangular d hd
  rw [he, Submodule.span_union, Submodule.mem_sup] at ht
  obtain ⟨u, hu, b, hb, hsum⟩ := ht
  obtain ⟨c, hc, hcu⟩ := Submodule.mem_span_finset.mp hu
  have hcb : ∃ a, Tendsto b l (𝓝 a) := by
    refine tendsto_of_span ?_ hb
    rintro z (rfl | hz)
    · exact ⟨1, tendsto_const_nhds⟩
    · exact hf.ordinary z hz
  refine ⟨c, b, fun y hy => Finset.mem_filter.mp (hc hy), hb, hcb, ?_⟩
  rw [← hsum, ← hcu, Finset.sum_subset (Finset.filter_subset _ _)]
  intro y _ hy
  have hy' : c y = 0 := by by_contra hn; exact hy (hc hn)
  rw [hy', zero_smul]

theorem Valid.equation [l.NeBot] (hf : f.Valid l) {d} (hd : d ∈ f.dependent) :
    Nonempty (Equation f l d) := by
  obtain ⟨c, b, hs, hba, ⟨a, hb⟩, he⟩ := hf.expansion hd
  have hg := hf.scales.grows d (hf.dep hd)
  have hc : ∃ z ∈ f.scales, c z ≠ 0 := by
    by_contra! hh
    rw [Finset.sum_eq_zero (fun z hz => by rw [hh z hz, zero_smul]), zero_add] at he
    exact not_tendsto_nhds_of_tendsto_atTop (grows_log hg) _ (he.symm ▸ hb)
  obtain ⟨z, hz, hc', hlead, hr⟩ := hf.scales.leading c b
    (isBigO_const_of_tendsto hb one_ne_zero) hc
  rw [← he] at hr
  have hz' := hf.scales.grows z hz
  have hsmall := (hs z hc').2
  have hbound : log d =O[l] z := by
    have hh := hr.isBigO.add ((isBigO_refl z l).const_smul_left (c z))
    simpa only [Pi.sub_apply, sub_add_cancel] using hh
  exact ⟨⟨c, b, ⟨z,hz⟩, positive_coefficient (grows_log hg) hz' hc' hr,
    sameHeight_of_log hg hz' hsmall hbound, hsmall, hlead, hba, ⟨a,hb⟩, he, hr⟩⟩

/-- Lemma 4.3(c). A dependent node has a strictly smaller leading
child in the same block, and its logarithm has positive leading coefficient. -/
theorem Valid.leading_child [l.NeBot] (hf : f.Valid l) (hd : d ∈ f.dependent) :
    ∃ z ∈ f.scales, z =o[l] d ∧ SameHeight l d z ∧
      ∃ c : ℝ, 0 < c ∧ (log d - c • z) =o[l] z := by
  obtain ⟨p⟩ := hf.equation hd
  exact ⟨_, p.child.2, p.smaller, p.height, _, p.positive, p.remainder⟩

/-- Lemma 4.3(d). A last scale of a height block must be free. -/
theorem Valid.last_free [l.NeBot] (hf : f.Valid l) (hd : d ∈ f.scales)
    (hlast : ∀ z ∈ f.scales, SameHeight l d z → ¬ z =o[l] d) : d ∈ f.free := by
  refine Finset.mem_sdiff.mpr ⟨hd, fun h => ?_⟩
  obtain ⟨z, hz, hzd, hh, _⟩ := hf.leading_child h
  exact hlast _ hz hh hzd

end Frame
end Hilbert16.Flags
end -- module Hilbert16.Flags.Leading

section -- module Hilbert16.Flags.Layout



/-!
# Numbering the scales and their leading children

The paths are built from small to large. We number the scales in
that order, starting at zero. Thus index zero corresponds to the
last (smallest) scale of the manuscript.
-/

open Filter Asymptotics Set
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {S : Finset (α → ℝ)} {l : Filter α} {n : ℕ}

theorem Separated.enumerate [l.NeBot] (h : Separated l S) (hn : S.card = n) :
    ∃ e : Fin n ≃ S, ∀ i j, i < j ↔ (e i).val =o[l] (e j).val := by
  obtain ⟨a, ha⟩ := h.ordered
  let v := fun z : S => z.val a
  have hv : Function.Injective v := by
    intro x y he
    by_contra hn
    have hne : x.val ≠ y.val := fun h => hn (Subtype.ext h)
    rcases h.order x x.2 y y.2 hne with h | h
    · exact ((ha _ x.2 _ y.2).mp h).ne he
    · exact ((ha _ y.2 _ x.2).mp h).ne he.symm
  let ord : LinearOrder S := LinearOrder.lift' v hv
  let e := Fintype.orderIsoFinOfCardEq S (by simpa using hn : Fintype.card S = n)
  refine ⟨e.toEquiv, fun i j => ?_⟩
  change i < j ↔ (e i).val =o[l] (e j).val
  rw [ha _ (e i).2 _ (e j).2]
  exact (@OrderIso.lt_iff_lt _ _ _ ord.toPreorder e i j).symm

theorem Frame.Decided.heightOrder {f : Frame α} (hd : f.Decided l) : f.HeightOrder l :=
  fun x hx y hy k => (hd x hx y hy k).imp_left (fun h => ⟨k,h⟩)

theorem Frame.Valid.layout [l.NeBot] {f : Frame α} (hv : f.Valid l)
    (hs : f.Saturated l) (hd : f.Decided l) (hne : f.scales.Nonempty) :
    ∃ n, Nonempty (Layout f l n) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  obtain ⟨e, he⟩ := hv.scales.enumerate hn
  exact ⟨n, ⟨hv, hs, hd.heightOrder, e, he, fun _ h => Classical.choice (hv.equation h)⟩⟩

namespace Layout

variable {f : Frame α} (L : Layout f l n) {i j k : Fin (n+1)}

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Layout

section -- module Hilbert16.Flags.Structure



/-!
# Structural data for the paths

The estimates in Lemma 4.12 distinguish a logarithmic cap
within a height block from an exponential tower between blocks.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {l : Filter α} {x y : α → ℝ}

namespace Layout

variable {f : Frame α} {n : ℕ} (L : Layout f l n) {i j k d : Fin (n+1)}

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Structure

section -- module Hilbert16.Flags.Path



/-!
# Paths through the anchors

We translate the path variable by the real anchor height. In these
coordinates the anchor lies at zero, the common slow factor is
`exp s`, and the smallest logarithm is `anchorLog 0 * exp s`.
None of the defining formulas depends on a backstep.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i j k : Fin (n+1)}

variable {a : α} {b : Fin (n+1) → ℂ → ℂ}

theorem analyticAt_iterate_cexp (m : ℕ) (s : ℂ) : AnalyticAt ℂ (Complex.exp^[m]) s := by
  induction m with
  | zero => exact analyticAt_id
  | succ m ih => rw [iterate_succ']; exact ih.cexp

/-- The caps are the only possible poles in the recursive
holomorphic path. Only smaller scales are needed. -/
theorem path_analytic {s : ℂ} {p : Fin (n+1)} (hb : ∀ j ≤ p, L.dep j → AnalyticAt ℂ (b j) s)
    (hc : ∀ j ≤ p, L.capped j → L.denominator a b j s ≠ 0) :
    ∀ i ≤ p, AnalyticAt ℂ (L.path a b i) s := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hip
    have hprev : ∀ j < i, AnalyticAt ℂ (L.path a b j) s := fun j h => ih j h (h.le.trans hip)
    have hs : AnalyticAt ℂ (fun t => (L.slow i a : ℂ) * Complex.exp t) s :=
      analyticAt_const.mul analyticAt_cexp
    rw [show L.path a b i = fun t => L.rule a i (b i t) t (fun j => L.path a b j t)
      from funext (L.path_rule a b i)]
    unfold rule
    split_ifs with hd h0 hp hcap
    · refine (Finset.analyticAt_fun_sum _ fun j _ => ?_).add (hb i hip hd)
      by_cases hz : L.coeff i j = 0
      · simp [hz, analyticAt_const]
      · exact analyticAt_const.mul (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hd))).cexp'
    · exact hs
    · have hk := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      exact (((analyticAt_iterate_cexp _ _).comp (hk.cexp'.pow 2)).pow 2).add hs
    · have hy : AnalyticAt ℂ (fun t => (L.eta i a : ℂ) * Complex.exp (L.path a b (L.cap i) t)) s :=
        analyticAt_const.mul (hprev _ (L.cap_spec hcap).1).cexp'
      exact (hprev _ (prev_lt h0)).add ((hs.mul hy).div (hs.add hy) (hc i hip hcap))
    · exact (hprev _ (prev_lt h0)).add hs

theorem path_analytic_real (ha : L.Ready a) (u : ℝ) (hb : ∀ i, L.dep i → (b i u).im = 0)
    (hb' : ∀ i, L.dep i → AnalyticAt ℂ (b i) u) (i : Fin (n+1)) :
    AnalyticAt ℂ (L.path a b i) u := by
  refine L.path_analytic (fun j _ => hb' j) ?_ _ le_rfl
  intro j _ hj
  rw [denominator, L.path_real u hb]
  have hslow := ha.slow _ (L.cap_spec hj).2.1
  have heta := L.eta_pos j a
  norm_cast
  positivity

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Path

section -- module Hilbert16.Flags.Journey.Approach



/-! Recession may take place in the family of anchors
or along the forward ray of one prepared anchor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
variable {α β γ : Type*} {l : Filter α} {m : Filter β} {s : Filter γ}
  {f : Frame α} {n : ℕ} (L : Layout f l n)
  {a : β → α} {u v : β → ℝ} {π : γ → β}

lemma fixed_anchors [l.NeBot] : ∀ᶠ x in l,L.FixedAnchor x :=
  L.eventually_ready.and ((L.grows_anchorLog 0).eventually_ge_atTop 1)

variable {L} (h : L.Approach m a u)
include h

lemma Approach.anchors [l.NeBot] : ∀ᶠ x in m,L.FixedAnchor (a x) := by
  rcases h with h|⟨x,hx,he,_⟩
  · exact h.eventually L.fixed_anchors
  filter_upwards [he] with t ht
  rw [ht];exact hx

lemma Approach.comp (hp : Tendsto π s m) : L.Approach s (a ∘ π) (u ∘ π) := by
  rcases h with h|⟨x,hx,he,hu⟩
  · exact .inl (h.comp hp)
  exact .inr ⟨x,hx,hp.eventually he,hu.comp hp⟩

lemma Approach.shift (hp : Tendsto u m atTop → Tendsto v m atTop) : L.Approach m a v := by
  rcases h with h|⟨x,hx,he,hu⟩
  · exact .inl h
  exact .inr ⟨x,hx,he,hp hu⟩

lemma Approach.forward {C : ℝ} (hp : ∀ᶠ x in m,u x - C ≤ v x) : L.Approach m a v :=
  h.shift fun hu => tendsto_atTop_mono' _ hp (hu.atTop_add (tendsto_const_nhds (x := -C)))

lemma Approach.constant {b : ℝ} (he : ∀ᶠ x in m,u x ≤ b) : Tendsto a m l := by
  rcases h with h|⟨_,_,_,h⟩
  · exact h
  rcases m.eq_or_neBot with hm|hm
  · rw [hm];exact tendsto_bot
  obtain ⟨_,h₁,h₂⟩ := (he.and (h.eventually_gt_atTop b)).exists
  exact (h₂.not_ge h₁).elim

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Flags.Journey.Approach

section -- module Hilbert16.Flags.Growth



/-!
# Growth comparisons on the real ray

Uniformity is expressed using an arbitrary filter on test points.
In particular the test parameter can include both an anchor and
an arbitrary real point of its forward ray.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {x y : β → ℝ}

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j k : Fin (n+1)}

namespace Ray

variable (R : L.Ray g)

private theorem above_zero [l.NeBot] (i : Fin (n+1)) : R.F 0 ≤ᶠ[g] R.F i := by
  rcases (Fin.zero_le i).eq_or_lt with he|he
  · rw [← he]
  exact (((R.grows i).2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h

theorem cap_gap_small [l.NeBot] (hi : L.capped i) : R.G i =o[g] R.Z (L.cap i) :=
  R.cap_gap_at hi (R.above_zero _)

theorem below_last_dependent [l.NeBot] (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hg : Tendsto (R.F (L.child i)) g atTop) :
    R.F (prev i) =o[g] R.Z (L.child i) :=
  R.below_last_at hi hp (R.above_zero _) hg

theorem dep_ratio [l.NeBot] (hi : L.dep i) :
    Tendsto (fun a => R.F i a / R.Z (L.child i) a) g (𝓝 (L.coeff i (L.child i))) :=
  ratio_of_remainder (R.Z_grows _) (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1)

end Ray
end Layout
end Hilbert16.Flags




end
end -- module Hilbert16.Flags.Growth

section -- module Hilbert16.Flags.Differentiation



/-!
# Rates of the paths

The derivative of a cap is a weighted combination of the two
logarithmic rates. For the tower the chain rule introduces the
product of its proper levels.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

public def towerValue (m : ℕ) (x : ℝ) := Real.exp^[m] (Real.exp x ^ 2)

public def towerRate (m : ℕ) (x : ℝ) := 2 * ∏ k ∈ Finset.range m, towerValue k x

theorem towerValue_succ (m : ℕ) (x : ℝ) :
    towerValue (m+1) x = Real.exp (towerValue m x) := iterate_succ_apply' ..

theorem towerRate_succ (m : ℕ) (x : ℝ) :
    towerRate (m+1) x = towerRate m x * towerValue m x := by
  simp [towerRate, Finset.prod_range_succ, mul_assoc]

theorem towerValue_one_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ towerValue m x := by
  induction m with
  | zero => exact one_le_pow₀ (Real.one_le_exp_iff.mpr hx)
  | succ m ih => rw [towerValue_succ]; exact Real.one_le_exp_iff.mpr (zero_le_one.trans ih)

theorem towerRate_two_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 2 ≤ towerRate m x := by
  induction m with
  | zero => simp [towerRate]
  | succ m ih =>
    rw [towerRate_succ]
    exact ih.trans (le_mul_of_one_le_right (by linarith) (towerValue_one_le m hx))

theorem tower_deriv {F : ℝ → ℝ} {v u : ℝ} (hf : HasDerivAt F v u) (m : ℕ) :
    HasDerivAt (fun x => towerValue m (F x)) (towerValue m (F u) * towerRate m (F u) * v) u := by
  induction m with
  | zero =>
    simp only [towerValue, iterate_zero, id_eq, towerRate, Finset.range_zero, Finset.prod_empty,
      mul_one, pow_two]
    exact (hf.exp.fun_mul hf.exp).congr_deriv (by ring)
  | succ m ih =>
    simp only [towerValue_succ, towerRate_succ]
    convert ih.exp using 1
    ring

public def capRate (x y d : ℝ) := (y + x*d)/(x+y)

theorem capRate_bounds {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 1 ≤ d) :
    1 ≤ capRate x y d ∧ capRate x y d ≤ d := by
  unfold capRate
  rw [le_div_iff₀ (add_pos hx hy), div_le_iff₀ (add_pos hx hy)]
  constructor <;> nlinarith

theorem harmonic_deriv {X Y : ℝ → ℝ} {v u : ℝ}
    (hx : HasDerivAt X (X u) u) (hy : HasDerivAt Y (Y u * v) u)
    (h : X u + Y u ≠ 0) :
    HasDerivAt (fun x => harmonic (X x) (Y x)) (harmonic (X u) (Y u) * capRate (X u) (Y u) v) u := by
  convert (hx.mul hy).div (hx.add hy) h using 1 <;> try rfl
  simp only [harmonic, capRate, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {g : Filter β}
  (R : L.Ray g) {i j k : Fin (n+1)} {a : β}

public def towerD (j : Fin (n+1)) (a : β) :=
  towerRate (L.depth j - 1) (R.F (L.root j) a) * R.D (L.root j) a

public def rateRule (i : Fin (n+1)) (a : β) :=
  if L.dep i then (∑ j, L.coeff i j * R.W j a) + R.bgD i a
  else if i = 0 then R.X i a
  else if L.dep (prev i) then 2 * R.T (prev i) a ^ 2 * R.towerD (prev i) a + R.X i a
  else if L.capped i then
    R.D (prev i) a + R.G i a * capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)
  else R.D (prev i) a + R.X i a

/-- Only real background differentiability near the sample is
required for the real first-order formulas. -/
theorem hasDerivAt_path (ha : L.Ready (R.anchor a))
    (hb : ∀ᶠ x : ℝ in 𝓝 (R.height a), ∀ i, L.dep i → (R.test a i x).im = 0)
    (hd : ∀ i, L.dep i → DifferentiableAt ℝ (R.bgFn i a) (R.height a)) (i : Fin (n+1)) :
    HasDerivAt (R.realFn i a) (R.rateRule i a) (R.height a) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hprev : ∀ j < i, HasDerivAt (R.realFn j a) (R.D j a) (R.height a) :=
      fun j hj => (ih j hj).differentiableAt.hasDerivAt
    have heq : R.realFn i a =ᶠ[𝓝 (R.height a)] fun x =>
        L.realRule (R.anchor a) i (R.bgFn i a x) x (fun j => R.realFn j a x) :=
      hb.mono fun x hx => L.realPath_rule x hx i
    have hx : HasDerivAt (fun x => L.slow i (R.anchor a) * Real.exp x) (R.X i a) (R.height a) :=
      (Real.hasDerivAt_exp _).const_mul _
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    unfold rateRule realRule
    split_ifs with hdep h0 hp hc
    · refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_).add (hd i hdep).hasDerivAt
      by_cases hz : L.coeff i j = 0
      · simpa [hz] using (hasDerivAt_const (R.height a) (0 : ℝ))
      · exact (hprev j ((L.coeff_le_child hz).trans_lt (L.child_lt hdep))).exp.const_mul _
    · exact hx
    · have hr := hprev _ ((L.root_le _).trans_lt (prev_lt h0))
      have ht := ((tower_deriv hr (L.depth (prev i)-1)).pow 2).add hx
      convert ht using 1 <;> try rfl
      change _ = 2 * R.T (prev i) a ^ 1 * (R.T (prev i) a * _ * _) + _
      unfold towerD
      change _ = 2 * R.T (prev i) a ^ 1 * (R.T (prev i) a *
        towerRate (L.depth (prev i)-1) (R.F (L.root (prev i)) a) * R.D _ a) + R.X i a
      ring
    · let y := fun x => L.eta i (R.anchor a) * Real.exp (R.realFn (L.cap i) a x)
      have hy : HasDerivAt y (y (R.height a) * R.D (L.cap i) a) (R.height a) := by
        rw [show y (R.height a) * _ = L.eta i (R.anchor a) *
          (Real.exp (R.realFn (L.cap i) a (R.height a)) * R.D (L.cap i) a) from mul_assoc ..]
        exact (hprev _ (L.cap_spec hc).1).exp.const_mul _
      have hden : R.X i a + R.Y i a ≠ 0 :=
        (add_pos (mul_pos (ha.slow _ hdep) (Real.exp_pos _)) (R.Y_positive _ _)).ne'
      rw [R.eq_cap hc]
      exact (hprev _ (prev_lt h0)).add (harmonic_deriv hx hy hden)
    · exact (hprev _ (prev_lt h0)).add hx

theorem Smooth.eq_rule [l.NeBot] {R : L.Ray g} (h : R.Smooth) (i : Fin (n+1)) :
    R.D i =ᶠ[g] R.rateRule i := by
  filter_upwards [R.far.anchors.mono fun _ h => h.1, h.real, h.diff] with a ha hb hd
  exact (R.hasDerivAt_path ha hb hd i).deriv

end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Differentiation

section -- module Hilbert16.Flags.RateBounds



/-!
# Real first-order growth estimates

For the cosines at the sides it suffices to use a subquadratic upper
bound, in addition to the lower logarithmic derivative bound. This
upper bound is preserved even by a cap whose two terms are of very
different sizes.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {x y z d e : β → ℝ}

theorem square_bigO (h : x =O[g] y) : square x =O[g] square y := h.pow 2

theorem sq_exp_littleO (hx : Tendsto x g atTop) : square x =o[g] (Real.exp ∘ x) :=
  (Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto hx

theorem controls_of_remainder {c : ℝ} (hc : 0 < c) (hy : Tendsto y g atTop)
    (hr : (x - c • y) =o[g] y) :
    (∀ᶠ a in g, c/2 * y a ≤ x a ∧ x a ≤ 2*c * y a) ∧ y =O[g] x := by
  have h : ∀ᶠ a in g, c/2 * y a ≤ x a ∧ x a ≤ 2*c * y a := by
    filter_upwards [hy.eventually_gt_atTop 0, hr.bound (half_pos hc)] with a ha hb
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha] at hb
    obtain ⟨h1, h2⟩ := abs_le.mp hb
    constructor <;> linarith [mul_pos hc ha]
  refine ⟨h, IsBigO.of_bound (c/2)⁻¹ ?_⟩
  filter_upwards [hy.eventually_gt_atTop 0, h] with a ha hb
  rw [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ((mul_pos (half_pos hc) ha).trans_le hb.1).le]
  exact (le_inv_mul_iff₀ (half_pos hc)).mpr hb.1

namespace RateBounds

theorem rate_grows (h : RateBounds g x d) : Tendsto d g atTop :=
  tendsto_atTop_mono' g h.lower (h.grows.atTop_div_const (by norm_num : (0 : ℝ) < 2))

theorem rate_lt_exp (h : RateBounds g x d) : d =o[g] (Real.exp ∘ x) :=
  h.upper.trans (sq_exp_littleO h.grows)

theorem self (h : Tendsto x g atTop) : RateBounds g x x :=
  ⟨h, (h.eventually_gt_atTop 0).mono (fun _ h => half_le_self h.le), littleO_square h⟩

theorem congr_rate (h : RateBounds g x d) (he : d =ᶠ[g] e) : RateBounds g x e :=
  ⟨h.grows, (h.lower.and he).mono (fun _ h => h.2 ▸ h.1), h.upper.congr' he .rfl⟩

theorem add (h : RateBounds g x d) (k : RateBounds g y e) : RateBounds g (x+y) (d+e) := by
  have hx : x =O[g] (x+y) :=
    bigO_of_eventuallyLE h.grows ((k.grows.eventually_ge_atTop 0).mono fun _ h => le_add_of_nonneg_right h)
  have hy : y =O[g] (x+y) :=
    bigO_of_eventuallyLE k.grows ((h.grows.eventually_ge_atTop 0).mono fun _ h => le_add_of_nonneg_left h)
  refine ⟨h.grows.atTop_add_atTop k.grows, ?_,
    (h.upper.trans_isBigO (square_bigO hx)).add (k.upper.trans_isBigO (square_bigO hy))⟩
  filter_upwards [h.lower, k.lower] with a ha hb
  simpa [add_div] using add_le_add ha hb

theorem dependent {c : ℝ} (hc : 0 < c) (h : RateBounds g y e)
    (hx : (x - c • (Real.exp ∘ y)) =o[g] (Real.exp ∘ y))
    (hd : (d - c • ((Real.exp ∘ y) * e)) =o[g] ((Real.exp ∘ y) * e)) : RateBounds g x d := by
  let z := Real.exp ∘ y
  have hz : Tendsto z g atTop := Real.tendsto_exp_atTop.comp h.grows
  have hw : Tendsto (z * e) g atTop := hz.atTop_mul_atTop₀ h.rate_grows
  have hc1 := controls_of_remainder hc hz hx
  have hc2 := controls_of_remainder hc hw hd
  have hsmall : (z * e) =o[g] square z := by
    have hh := (isBigO_refl z g).mul_isLittleO h.rate_lt_exp
    exact hh.congr_right fun a => (pow_two _).symm
  refine ⟨grows_of_remainder hz hc hx, ?_,
    ((bound_of_remainder hd).trans_isLittleO hsmall).trans_isBigO (square_bigO hc1.2)⟩
  filter_upwards [hc1.1, hc2.1, h.rate_grows.eventually_ge_atTop 2] with a ha hb he
  calc
    x a / 2 ≤ c * z a := by linarith [ha.2]
    _ ≤ c/2 * (z * e) a := by
      change _ ≤ c/2 * (z a * e a)
      have hp : 0 ≤ c * z a := mul_nonneg hc.le (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left he hp]
    _ ≤ d a := hb.1

/-- The rate of the tower is negligible compared with its value. -/
theorem tower_rate (h : RateBounds g x d) (m : ℕ) :
    (fun a => towerRate m (x a) * d a) =o[g] (fun a => towerValue m (x a)) := by
  induction m with
  | zero =>
    have hi := h.rate_lt_exp.trans (littleO_square (Real.tendsto_exp_atTop.comp h.grows))
    simpa [towerValue,towerRate] using hi.const_mul_left 2
  | succ m ih =>
    let v := fun a => towerValue m (x a)
    have hv : Tendsto v g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp h.grows)
    have h' := (ih.mul_isBigO (isBigO_refl v g)).congr_right (fun a => (pow_two _).symm)
    have hh := h'.trans (sq_exp_littleO hv)
    simp only [towerRate_succ, towerValue_succ]
    exact hh.congr_left fun a => mul_right_comm ..

theorem tower_gap (h : RateBounds g y d) (hx : Tendsto x g atTop)
    (hy : y =o[g] x) (he : e =o[g] x) (hpos : ∀ᶠ a in g, 1 ≤ e a) :
    RateBounds g (square x - y) (fun a => 2 * x a ^ 2 * e a - d a) := by
  have hw := grows_square hx
  have hrem : ((square x - y) - (1 : ℝ) • square x) =o[g] square x := by
    rw [one_smul, sub_sub_cancel_left]
    exact (hy.trans (littleO_square hx)).neg_left
  have hq := controls_of_remainder one_pos hw hrem
  have hd : d =o[g] square x := h.upper.trans_isBigO (square_bigO hy.isBigO)
  refine ⟨grows_of_remainder hw one_pos hrem, ?_, ?_⟩
  · filter_upwards [hq.1, hd.bound one_pos, hpos] with a ha hb he
    rw [one_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs] at hb
    change (x a ^ 2 - y a)/2 ≤ 2 * x a ^ 2 * e a - d a
    change _ ∧ x a ^ 2 - y a ≤ 2 * 1 * x a ^ 2 at ha
    linarith [le_of_abs_le hb, mul_le_mul_of_nonneg_left he (sq_nonneg (x a))]
  · have hh : (fun a => 2 * x a ^ 2 * e a) =o[g] square (square x) := by
      have h1 := (isBigO_refl (square x) g).const_mul_left (2 : ℝ)
      exact (h1.mul_isLittleO (he.trans (littleO_square hx))).congr_right
        fun _ => (pow_two _).symm
    exact (hh.sub (hd.trans (littleO_square hw))).trans_isBigO (square_bigO hq.2)

theorem harmonic (h : RateBounds g z d) (hx : Tendsto x g atTop) (hy : Tendsto y g atTop)
    (hf : ∀ᶠ a in g, 3/4 * z a ≤ Real.log (y a)) :
    RateBounds g (fun a => Flags.harmonic (x a) (y a))
      (fun a => Flags.harmonic (x a) (y a) * capRate (x a) (y a) (d a)) := by
  let G := fun a => Flags.harmonic (x a) (y a)
  have hg : Tendsto G g atTop := harmonic_grows hx hy
  have he : d =o[g] y := by
    have hle : (fun a => Real.exp (3/4 * z a)) ≤ᶠ[g] y :=
      (hf.and (hy.eventually_gt_atTop 0)).mono fun _ h => (Real.le_log_iff_exp_le h.2).mp h.1
    have hb := bigO_of_eventuallyLE
      (Real.tendsto_exp_atTop.comp (h.grows.const_mul_atTop (by norm_num : (0:ℝ)<3/4))) hle
    exact (h.upper.trans ((isLittleO_pow_exp_pos_mul_atTop 2 (by norm_num : (0:ℝ)<3/4)).comp_tendsto
      h.grows)).trans_isBigO hb
  have hh : ∀ᶠ a in g, 0 < G a ∧ 1 ≤ capRate (x a) (y a) (d a) ∧
      capRate (x a) (y a) (d a) ≤ 1 + G a * (d a / y a) := by
    filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 0,
      h.rate_grows.eventually_ge_atTop 1, hg.eventually_gt_atTop 0] with a hp hq hr hs
    refine ⟨hs, (capRate_bounds hp hq hr).1, ?_⟩
    simp only [capRate, G, Flags.harmonic]
    field_simp
    linarith
  refine ⟨hg, ?_, isLittleO_iff.mpr fun c hc => ?_⟩
  · filter_upwards [hh] with a h
    exact (half_le_self h.1.le).trans (le_mul_of_one_le_right h.1.le h.2.1)
  filter_upwards [hh, (littleO_square hg).bound (half_pos hc),
    he.tendsto_div_nhds_zero.eventually (gt_mem_nhds (half_pos hc))] with a hp hq hr
  change ‖G a * capRate (x a) (y a) (d a)‖ ≤ c * ‖G a ^ 2‖
  rw [Real.norm_of_nonneg hp.1.le, Real.norm_of_nonneg (sq_nonneg _)] at hq
  rw [Real.norm_of_nonneg (mul_nonneg hp.1.le (zero_le_one.trans hp.2.1)),
    Real.norm_of_nonneg (sq_nonneg _)]
  linarith [mul_le_mul_of_nonneg_left hp.2.2 hp.1.le, mul_le_mul_of_nonneg_left hr.le (sq_nonneg (G a))]

end RateBounds
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.RateBounds

section -- module Hilbert16.Flags.Rates



/-!
# Separation of the real rates

We induct on the scales, retaining bounds on each logarithm and
each difference. In particular the derivative of a difference
is estimated even when the two logarithmic rates nearly coincide.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

omit [l.NeBot] in
theorem Rates.of_gap (h : Rates R (prev i)) (hg : RateBounds g (R.G i) (R.gapD i)) :
    Rates R i := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa only [G, gapD, sub_add_cancel] using hg.add h.logRate
  · rcases (le_prev hj).eq_or_lt with rfl | hlt
    · exact hg
    · simpa only [G, gapD, sub_add_sub_cancel] using hg.add (h.gaps j hlt)

theorem Rates.W_grows (h : Rates R i) : Tendsto (R.W i) g atTop :=
  (R.Z_grows i).atTop_mul_atTop₀ h.logRate.rate_grows

theorem Rates.W_small (h : Rates R i) (hj : Rates R j) (hlt : j < i) : R.W j =o[g] R.W i := by
  have hd := ((h.gaps j hlt).rate_grows.eventually_ge_atTop 0).mono fun _ he => sub_nonneg.mp he
  exact (R.Z_separated hlt).mul_isBigO (bigO_of_eventuallyLE hj.logRate.rate_grows hd)

namespace Smooth

variable (h : R.Smooth)
include h

theorem eq_dep (hi : L.dep i) : R.D i =ᶠ[g] (∑ j, L.coeff i j • R.W j) + R.bgD i := by
  filter_upwards [h.eq_rule i] with a ha
  simpa only [rateRule, hi, ↓reduceIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using ha

theorem eq_cap (hi : L.capped i) :
    R.gapD i =ᶠ[g] fun a => R.G i a * capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a) := by
  obtain ⟨hlt, hd, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  filter_upwards [h.eq_rule i] with a ha
  simp [gapD, ha, rateRule, hd, h0, hp, hi]

theorem cap_gapD_small (hi : L.capped i) (hr : Rates R (L.cap i)) :
    R.gapD i =o[g] R.W (L.cap i) := by
  have hh : (fun a => capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)) =O[g] R.D (L.cap i) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [(R.grows_X (L.cap_spec hi).2.1).eventually_gt_atTop 0,
      hr.logRate.rate_grows.eventually_ge_atTop 1] with a ha hb
    obtain ⟨hlo,hup⟩ := capRate_bounds ha (R.Y_positive i a) hb
    simpa [Real.norm_of_nonneg (zero_le_one.trans hlo), Real.norm_of_nonneg (zero_le_one.trans hb)]
  exact ((R.cap_gap_small hi).mul_isBigO hh).congr' (h.eq_cap hi).symm .rfl

theorem below_last_dependent (hi : L.dep i) (hp : ¬ L.dep (prev i))
    (hk : Rates R (L.child i)) : R.D (prev i) =o[g] R.W (L.child i) := by
  have hci := L.child_lt hi
  have he : ∀ j, L.child i ≤ j → j < i → R.D j =o[g] R.W (L.child i) := by
    intro j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hle hj
      rcases hle.eq_or_lt with rfl | hlt
      · have hs := (isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (R.Z_grows (L.child i))
        exact (hs.mul_isBigO (isBigO_refl (R.D (L.child i)) g)).congr_left fun _ => one_mul _
      · have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
        have hcap := (L.caps_range hi hp).2 j hlt hj
        have hh : Rates R (L.cap j) := by rwa [L.cap_eq hcap]
        have hgap := h.cap_gapD_small ⟨i, hcap⟩ hh
        rw [L.cap_eq hcap] at hgap
        have h' := hgap.add (ih _ hpre (le_prev hlt) (hpre.trans hj))
        simpa only [gapD, Pi.sub_apply, sub_add_cancel] using h'
  exact he _ (le_prev hci) (prev_lt ((Fin.zero_le _).trans_lt hci).ne')

theorem dep_remainder (hi : L.dep i) (hr : ∀ j < i, Rates R j) :
    (R.D i - L.coeff i (L.child i) • R.W (L.child i)) =o[g] R.W (L.child i) := by
  have hh := hr _ (L.child_lt hi)
  have he := (h.eq_dep hi).sub (EventuallyEq.rfl (f := L.coeff i (L.child i) • R.W (L.child i)))
  refine IsLittleO.congr' ?_ he.symm .rfl
  refine dominant_sum (littleO_of_bounded (h.bounded _ hi) hh.W_grows) ?_
  intro j hj hc
  have hlt := lt_of_le_of_ne (L.coeff_le_child hc) hj
  exact hh.W_small (hr _ (hlt.trans (L.child_lt hi))) hlt

theorem dep_difference (hi : L.dep i) (hj : L.dep j)
    (hk : ∀ t > k, L.coeff j t = L.coeff i t)
    (hr : ∀ y ≤ k, Rates R y) :
    (R.D i - R.D j - (L.coeff i k - L.coeff j k) • R.W k) =o[g] R.W k := by
  let c := fun u => L.coeff i u - L.coeff j u
  have he : R.D i - R.D j =ᶠ[g] (∑ u, c u • R.W u) + (R.bgD i - R.bgD j) := by
    refine ((h.eq_dep hi).sub (h.eq_dep hj)).trans (EventuallyEq.of_eq ?_)
    simp only [c, sub_smul, Finset.sum_sub_distrib]
    abel
  refine IsLittleO.congr' ?_ (he.sub (EventuallyEq.rfl (f := c k • R.W k))).symm .rfl
  refine dominant_sum (littleO_of_bounded ((h.bounded _ hi).sub (h.bounded _ hj))
    (hr _ le_rfl).W_grows) ?_
  intro y hne hc
  have hlt := (lt_or_gt_of_ne hne).resolve_right (fun hh => hc (sub_eq_zero.mpr (hk _ hh).symm))
  exact (hr _ le_rfl).W_small (hr _ hlt.le) hlt

theorem cap_bounds (hi : L.capped i) (hr : Rates R (L.cap i)) :
    RateBounds g (R.G i) (R.gapD i) := by
  have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
    rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
    · rw [← he]
    · exact ((hr.gaps _ he).grows.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hh := hr.logRate.harmonic (R.grows_X (L.cap_spec hi).2.1)
    (R.grows_Y he hr.logRate.grows) (R.cap_floor he)
  have hd := h.eq_cap hi
  rw [R.eq_cap hi] at hd ⊢
  exact hh.congr_rate hd.symm

theorem tower_bounds (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i))
    (hr : ∀ j < i, Rates R j) : RateBounds g (R.G i) (R.gapD i) := by
  have hc := L.chain (prev i)
  have hk := (hr _ ((L.root_le _).trans_lt (prev_lt h0))).logRate
  have hp := (hr _ (prev_lt h0)).logRate
  have hlt : R.F (prev i) =o[g] R.T (prev i) := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hd)
  have ht : Tendsto (R.T (prev i)) g atTop := headTower_grows _ (R.Z_grows _)
  have ht' : R.towerD (prev i) =o[g] R.T (prev i) := hk.tower_rate _
  have hpos : ∀ᶠ a in g, 1 ≤ R.towerD (prev i) a := by
    filter_upwards [hk.grows.eventually_ge_atTop 0, hk.rate_grows.eventually_ge_atTop 1] with a ha hb
    exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans (towerRate_two_le _ ha)) hb
  have hb := (hp.tower_gap ht hlt ht' hpos).add (RateBounds.self (R.grows_X hi))
  rw [G, R.eq_tower hi h0 hd, add_sub_right_comm]
  refine hb.congr_rate ?_
  filter_upwards [h.eq_rule i] with a ha
  simp only [gapD, Pi.sub_apply, Pi.add_apply, ha, rateRule, hi, h0, hd, ↓reduceIte]
  abel

theorem dependent_bounds (hi : L.dep i) (hr : ∀ j < i, Rates R j) :
    RateBounds g (R.G i) (R.gapD i) := by
  have h0 : i ≠ 0 := ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hp : L.dep (prev i)
  · obtain ⟨k, hk, hc, he⟩ := L.positive_difference hi hp (prev_lt h0)
    exact RateBounds.dependent (sub_pos.mpr hc) (hr k hk).logRate
      (R.dep_difference hi hp he (R.grows k).1 (R.grows k).2.1)
      (h.dep_difference hi hp he (fun j hj => hr j (hj.trans_lt hk)))
  · have hk := hr _ (L.child_lt hi)
    refine RateBounds.dependent (L.coeff_pos hi) hk.logRate ?_ ?_
    · rw [G, sub_right_comm]
      exact (R.dep_remainder hi hk.logRate.grows (R.grows _).2.1).sub
        (R.below_last_dependent hi hp hk.logRate.grows)
    · rw [gapD, sub_right_comm]
      exact (h.dep_remainder hi hr).sub (h.below_last_dependent hi hp hk)

/-- The rates and all rate gaps diverge uniformly and satisfy
the one-half lower bound in Proposition 4.17. The upper bound
here is little-o of the square, sufficient for the level-two
correction and for comparing the real parts of later scales. -/
theorem rates (i : Fin (n+1)) : R.Rates i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h0 : i = 0
    · subst i
      refine ⟨(RateBounds.self (R.grows 0).1).congr_rate ?_, fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      rw [R.eq_zero]
      filter_upwards [h.eq_rule 0] with a ha
      simp [ha, rateRule, L.zero_free]
    refine (ih _ (prev_lt h0)).of_gap ?_
    by_cases hi : L.dep i
    · exact h.dependent_bounds hi ih
    by_cases hp : L.dep (prev i)
    · exact h.tower_bounds hi h0 hp ih
    by_cases hc : L.capped i
    · exact h.cap_bounds hc (ih _ (L.cap_spec hc).1)
    rw [R.eq_slow hi h0 hp hc]
    refine (RateBounds.self (R.grows_X hi)).congr_rate ?_
    filter_upwards [h.eq_rule i] with a ha
    simp [gapD, ha, rateRule, hi, h0, hp, hc]

theorem D_grows (i : Fin (n+1)) : Tendsto (R.D i) g atTop := (h.rates i).logRate.rate_grows

theorem D_gap_grows (hj : j < i) : Tendsto (R.D i - R.D j) g atTop :=
  ((h.rates i).gaps j hj).rate_grows

theorem dep_D_ratio (hi : L.dep i) :
    Tendsto (fun a => R.D i a / R.W (L.child i) a) g (𝓝 (L.coeff i (L.child i))) :=
  ratio_of_remainder (h.rates _).W_grows (h.dep_remainder hi (fun j _ => h.rates j))

end Smooth
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.Rates

section -- module Hilbert16.Flags.Vertical



/-!
# Relative estimates on vertical segments

Using the derivative of a gap directly avoids dividing by the
difference of two nearly equal rates in error estimates. On a
vertical segment the mean value inequality converts relative errors
in this derivative into relative errors in the phase.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w : β → ℝ}

theorem slab_width : ∀ᶠ p in slab g w, |p.2| ≤ w p.1 :=
  slab_iff.mpr (Eventually.of_forall fun _ _ h => h)

@[simp] theorem point_zero (u : ℝ) : point u 0 = u := by simp [point]

theorem point_deriv (u v : ℝ) : HasDerivAt (point u) I v := by
  have h := ((hasDerivAt_id v).smul_const I).const_add (u : ℂ)
  simp only [id_eq, one_smul, real_smul] at h
  exact h

public def offset (d : β → ℝ) (p : β × ℝ) : ℂ := p.2 * base d p

namespace Vertical

variable {F G : VPath β} {x y d e : β → ℝ}

theorem normalized (h : Vertical g w F x d) :
    Tendsto (fun p => slope F p / base d p) (slab g w) (𝓝 I) := by
  have hh := h.error.tendsto_div_nhds_zero.add_const I
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [slab_fst.eventually h.pos] with p hp
  have he : base d p ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  simp [sub_div, he]

theorem of_normalized (hc : ∀ᶠ a in g, F a 0 = x a)
    (hd : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2) (hp : ∀ᶠ a in g, 0 < d a)
    (he : Tendsto (fun p => slope F p / base d p) (slab g w) (𝓝 I)) :
    Vertical g w F x d := by
  have hn : ∀ᶠ p in slab g w, base d p ≠ 0 :=
    (slab_fst.eventually hp).mono fun _ h => ofReal_ne_zero.mpr h.ne'
  refine ⟨hc, hd, hp, isLittleO_of_tendsto' (hn.mono fun _ h h' => (h h').elim) ?_⟩
  have hh := he.sub_const I
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hn] with p hp
  simp [sub_div, hp]

/-- The complex displacement differs from the vertical linearization
by little-o of the size of that linearization, also at zero height. -/
theorem displacement (h : Vertical g w F x d) :
    (sample F - base x - I • offset d) =o[slab g w] offset d := by
  refine isLittleO_iff.mpr fun c hc => slab_iff.mpr ?_
  filter_upwards [h.center, slab_iff.mp h.diff, slab_iff.mp (h.error.bound hc)] with a ha hd he v hv
  let P := fun t : ℝ => F a t - t • (I * (d a : ℂ))
  have hh : ∀ t ∈ Icc (-w a) (w a), HasDerivAt P (slope F (a,t) - I * (d a : ℂ)) t := by
    intro t ht
    have h' := (hd t (abs_le.mpr ht)).hasDerivAt.sub ((hasDerivAt_id t).smul_const (I * (d a : ℂ)))
    rw [one_smul] at h'
    exact h'
  have hw : 0 ≤ w a := (abs_nonneg _).trans hv
  have hbound : ∀ t ∈ Icc (-w a) (w a), ‖deriv P t‖ ≤ c * ‖(d a : ℂ)‖ := by
    intro t ht
    rw [(hh _ ht).deriv]
    exact he t (abs_le.mpr ht)
  have hle := (convex_Icc (-w a) (w a)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hh _ ht).differentiableAt) hbound
    (show (0 : ℝ) ∈ Icc _ _ from ⟨neg_nonpos.mpr hw, hw⟩) (abs_le.mp hv)
  change ‖F a v - (x a : ℂ) - I * ((v : ℂ) * (d a : ℂ))‖ ≤ c * ‖(v : ℂ) * (d a : ℂ)‖
  simp only [P, ha, sub_zero, real_smul, ofReal_zero, zero_mul, norm_mul, norm_real] at hle ⊢
  rw [sub_right_comm, mul_left_comm I]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hle

theorem offset_bound (d : β → ℝ) :
    offset d =O[slab g w] ((w * d) ∘ Prod.fst) := by
  refine IsBigO.of_bound' ?_
  filter_upwards [slab_width] with p hp
  simp only [offset, base, comp_apply, Pi.mul_apply, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_abs_self _)) (abs_nonneg _)

theorem absolute_error (h : Vertical g w F x d) (hb : (w * d) =O[g] fun _ => (1 : ℝ)) :
    Tendsto (sample F - base x - I • offset d) (slab g w) (𝓝 0) := by
  have he := (h.displacement.trans_isBigO (offset_bound d)).trans_isBigO (hb.comp_tendsto slab_fst)
  exact (isLittleO_one_iff ℝ).mp he

theorem real_error (h : Vertical g w F x d) (hb : (w * d) =O[g] fun _ => (1 : ℝ)) :
    Tendsto (fun p => (sample F p).re - x p.1) (slab g w) (𝓝 0) := by
  have hh := continuous_re.continuousAt.tendsto.comp (h.absolute_error hb)
  simpa [comp_def, base, offset] using hh

theorem small_displacement (h : Vertical g w F x d) (hb : Tendsto (w * d) g (𝓝 0)) :
    Tendsto (sample F - base x) (slab g w) (𝓝 0) := by
  have he := h.absolute_error (isBigO_const_of_tendsto hb one_ne_zero)
  have ht : Tendsto (offset d) (slab g w) (𝓝 0) :=
    (offset_bound d).trans_tendsto (hb.comp slab_fst)
  have hh := he.add (ht.const_mul I)
  simp only [mul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel] at hh
  exact hh

theorem base_bigO (h : x =O[g] y) : base x =O[slab g w] base y := by
  obtain ⟨c,hc⟩ := h.bound
  exact IsBigO.of_bound c ((slab_fst.eventually hc).mono fun _ he => by simpa [base] using he)

theorem base_littleO (h : x =o[g] y) : base x =o[slab g w] base y := by
  refine isLittleO_iff.mpr fun c hc => ?_
  exact (slab_fst.eventually (h.bound hc)).mono fun _ he => by simpa [base] using he

theorem congr (h : Vertical g w F x d) (hf : F =ᶠ[g] G) (hx : x =ᶠ[g] y) (hd : d =ᶠ[g] e) :
    Vertical g w G y e := by
  refine ⟨?_, ?_, ?_, h.error.congr' ?_ ?_⟩
  · filter_upwards [hf, hx, h.center] with a ha hb hc
    rwa [← ha, ← hb]
  · filter_upwards [slab_fst.eventually hf, h.diff] with p hp he
    rwa [← hp]
  · filter_upwards [hd, h.pos] with a ha hb; rwa [← ha]
  · filter_upwards [slab_fst.eventually hf, slab_fst.eventually hd] with p hp he
    simp only [Pi.sub_apply, Pi.smul_apply, base, slope, hp, he]
  · filter_upwards [slab_fst.eventually hd] with p hp
    simp only [base, hp]

theorem slope_bigO (h : Vertical g w F x d) : slope F =O[slab g w] base d := by
  have he := h.error.isBigO.add ((isBigO_refl (base d) (slab g w)).const_smul_left I)
  simpa only [Pi.sub_apply, sub_add_cancel] using he

theorem add (h : Vertical g w F x d) (h' : Vertical g w G y e) :
    Vertical g w (F+G) (x+y) (d+e) := by
  have hd : d =O[g] (d+e) ∧ e =O[g] (d+e) := by
    constructor <;> refine IsBigO.of_bound' ?_ <;>
      filter_upwards [h.pos, h'.pos] with a h1 h2 <;>
      simp only [Pi.add_apply, Real.norm_of_nonneg h1.le, Real.norm_of_nonneg h2.le,
        Real.norm_of_nonneg (add_pos h1 h2).le] <;> linarith
  have he := (h.error.trans_isBigO (base_bigO hd.1)).add (h'.error.trans_isBigO (base_bigO hd.2))
  refine ⟨?_, (h.diff.and h'.diff).mono fun _ h => h.1.add h.2,
    (h.pos.and h'.pos).mono fun _ h => add_pos h.1 h.2, he.congr' ?_ .rfl⟩
  · filter_upwards [h.center, h'.center] with a h1 h2; simp [h1, h2]
  · filter_upwards [h.diff, h'.diff] with p hp hp'
    simp only [slope, base, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ofReal_add, deriv_add hp hp']
    ring

theorem exp_ratio (h : Vertical g w F x d) (hb : Tendsto (w*d) g (𝓝 0)) :
    Tendsto (fun p => Complex.exp (sample F p) / (Real.exp (x p.1) : ℂ)) (slab g w) (𝓝 1) := by
  have he := Complex.continuous_exp.continuousAt.tendsto.comp (h.small_displacement hb)
  simpa only [comp_def, Pi.sub_apply, Complex.exp_sub, base, Complex.ofReal_exp, Complex.exp_zero]
    using he

theorem exp_norm_ratio (h : Vertical g w F x d) (hb : (w*d) =O[g] fun _ => (1:ℝ)) :
    Tendsto (fun p => ‖Complex.exp (sample F p)‖ / Real.exp (x p.1)) (slab g w) (𝓝 1) := by
  have he := Real.continuous_exp.continuousAt.tendsto.comp (h.real_error hb)
  simpa only [comp_def, Real.exp_sub, Complex.norm_exp, Real.exp_zero] using he

theorem exp (h : Vertical g w F x d) (hb : Tendsto (w*d) g (𝓝 0)) :
    Vertical g w (fun a t => Complex.exp (F a t)) (Real.exp ∘ x) ((Real.exp ∘ x)*d) := by
  refine of_normalized ?_ (h.diff.mono fun _ h => h.hasDerivAt.cexp.differentiableAt)
    (h.pos.mono fun _ h => mul_pos (Real.exp_pos _) h) ?_
  · filter_upwards [h.center] with a ha
    simp [ha]
  have he := (h.exp_ratio hb).mul h.normalized
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [h.diff] with p hp
  simp only [slope, base, Pi.mul_apply, comp_apply, sample, ofReal_mul,
    hp.hasDerivAt.cexp.deriv, div_mul_div_comm]

theorem mul_real (h : Vertical g w F x d) {c : β → ℝ} (hc : ∀ᶠ a in g, 0 < c a) :
    Vertical g w (fun a v => c a * F a v) (c*x) (c*d) := by
  refine of_normalized ?_ (h.diff.mono fun _ h => (h.hasDerivAt.const_mul _).differentiableAt)
    ((hc.and h.pos).mono fun _ h => mul_pos h.1 h.2) (h.normalized.congr' ?_)
  · filter_upwards [h.center] with a ha
    simp [ha]
  · filter_upwards [slab_fst.eventually hc, h.diff] with p hc hp
    simp only [slope, base, Pi.mul_apply, ofReal_mul, (hp.hasDerivAt.const_mul _).deriv]
    rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr hc.ne')]

end Vertical
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Vertical

section -- module Hilbert16.Flags.VerticalRules



/-! # Calculus of relative vertical errors -/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w x y d e : β → ℝ}

theorem Width.mono (h : Width g w d) (hd : e =O[g] d) : Width g w e :=
  ((isBigO_refl w g).mul hd).trans h

theorem Width.small (h : Width g w d) (hd : e =o[g] d) : Tendsto (w*e) g (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp (((isBigO_refl w g).mul_isLittleO hd).trans_isBigO h)

theorem Width.zero (h : Width g w d) (hd : Tendsto d g atTop) : Tendsto w g (𝓝 0) := by
  have hh := h.small ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto hd)
  exact hh.congr (fun _ => mul_one _)

theorem width_of_small (h : Tendsto (w*d) g (𝓝 0)) : Width g w d :=
  isBigO_const_of_tendsto h one_ne_zero

theorem littleO_mul_grows (d : β → ℝ) (hx : Tendsto x g atTop) : d =o[g] (x * d) :=
  (((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto hx).mul_isBigO
    (isBigO_refl d g)).congr_left fun _ => one_mul _

namespace Vertical

variable {F G : VPath β}

theorem sub (h : Vertical g w F x d) (h' : Vertical g w G y e)
    (hp : ∀ᶠ a in g, 0 < d a - e a) (hd : d =O[g] (d-e)) (he : e =O[g] (d-e)) :
    Vertical g w (F-G) (x-y) (d-e) := by
  have hh := (h.error.trans_isBigO (base_bigO hd)).sub (h'.error.trans_isBigO (base_bigO he))
  refine ⟨?_, (h.diff.and h'.diff).mono fun _ h => h.1.sub h.2, hp, hh.congr' ?_ .rfl⟩
  · filter_upwards [h.center, h'.center] with a h1 h2; simp [h1, h2]
  · filter_upwards [h.diff, h'.diff] with p hp hp'
    simp only [slope, base, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ofReal_sub, deriv_sub hp hp']
    ring

theorem sub_lower_order (h : Vertical g w F x d) (h' : Vertical g w G y e)
    (hd : Tendsto d g atTop) (he : e =o[g] d) : Vertical g w (F-G) (x-y) (d-e) := by
  have hh : ((d-e) - (1:ℝ) • d) =o[g] d := by
    rw [one_smul, sub_sub_cancel_left]
    exact he.neg_left
  have hb := (controls_of_remainder one_pos hd hh).2
  exact h.sub h' ((grows_sub_of_littleO hd he).eventually_gt_atTop 0) hb (he.isBigO.trans hb)

theorem squared (h : Vertical g w F x d) (hx : Tendsto x g atTop)
    (hs : Tendsto (w*d) g (𝓝 0)) :
    Vertical g w (fun a t => (F a t)^2) (square x) (fun a => 2 * x a * d a) := by
  have hx' := hx.eventually_gt_atTop 0
  refine of_normalized ?_ (h.diff.mono fun _ h => h.pow 2)
    ((hx'.and h.pos).mono fun _ h => mul_pos (mul_pos two_pos h.1) h.2) ?_
  · filter_upwards [h.center] with a ha
    simp [square, ha]
  have he : Tendsto (fun p => sample F p / base x p) (slab g w) (𝓝 1) := by
    have hz : Tendsto (fun p => (base x p)⁻¹) (slab g w) (𝓝 0) := by
      have hh := continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_inv_atTop_zero.comp hx).comp (slab_fst (w := w)))
      simpa only [comp_def, base, ofReal_inv, ofReal_zero] using hh
    have hh := ((h.small_displacement hs).mul hz).add_const 1
    rw [zero_mul, zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [slab_fst.eventually hx'] with p hp
    have hp' : base x p ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    simp [sub_mul, hp', div_eq_mul_inv]
  have hh := he.mul h.normalized
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.diff] with p hp
  simp only [slope, base, sample, (hp.hasDerivAt.fun_pow 2).deriv, ofReal_mul, ofReal_ofNat]
  ring

theorem phase (u : β → ℝ) : Vertical g w (fun a => point (u a)) u (fun _ => (1 : ℝ)) := by
  refine of_normalized (Eventually.of_forall fun _ => point_zero _)
    (Eventually.of_forall fun _ => (point_deriv _ _).differentiableAt)
    (Eventually.of_forall fun _ => one_pos) ?_
  simpa [slope, base, (point_deriv _ _).deriv] using
    (tendsto_const_nhds : Tendsto (fun _ : β × ℝ => I) (slab g w) (𝓝 I))

theorem slow {u c : β → ℝ} (hw : Tendsto w g (𝓝 0)) (hc : ∀ᶠ a in g, 0 < c a) :
    Vertical g w (fun a v => c a * Complex.exp (point (u a) v))
      (c * (Real.exp ∘ u)) (c * (Real.exp ∘ u)) := by
  have h : Tendsto (w * (fun _ => (1 : ℝ))) g (𝓝 0) := hw.congr (fun _ => (mul_one _).symm)
  have hv := ((phase u).exp h).mul_real hc
  exact hv.congr .rfl .rfl (Eventually.of_forall fun _ => by simp)

public def complexTower (m : ℕ) (x : ℂ) := Complex.exp^[m] (Complex.exp x ^ 2)

theorem tower (h : Vertical g w F x d) (hx : Tendsto x g atTop) (m : ℕ)
    (hw : Width g w (fun a => towerValue m (x a) * (towerRate m (x a) * d a))) :
    Vertical g w (fun a v => complexTower m (F a v)) (fun a => towerValue m (x a))
      (fun a => towerValue m (x a) * (towerRate m (x a) * d a)) := by
  induction m with
  | zero =>
    have hx' := Real.tendsto_exp_atTop.comp hx
    have he : ((Real.exp ∘ x) * d) =o[g]
        (fun a => towerValue 0 (x a) * (towerRate 0 (x a) * d a)) := by
      have hh := littleO_mul_grows ((Real.exp ∘ x) * d) (hx'.const_mul_atTop two_pos)
      refine hh.congr_right fun a => ?_
      simp [towerValue, towerRate]; ring
    have h' := h.exp (hw.small ((littleO_mul_grows d hx').trans he))
    have hs := h'.squared hx' (hw.small he)
    refine hs.congr .rfl .rfl (Eventually.of_forall fun a => ?_)
    simp [towerValue, towerRate]; ring
  | succ m ih =>
    let V := fun a => towerValue m (x a)
    let D := fun a => V a * (towerRate m (x a) * d a)
    have hv : Tendsto V g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp hx)
    have he : (Real.exp ∘ V) * D =
        (fun a => towerValue (m+1) (x a) * (towerRate (m+1) (x a) * d a)) := by
      ext a
      simp only [Pi.mul_apply, comp_apply, D, V, towerRate_succ, towerValue_succ]
      ring
    rw [← he] at hw
    have hd := hw.small (littleO_mul_grows D (Real.tendsto_exp_atTop.comp hv))
    have hh := (ih (width_of_small hd)).exp hd
    exact hh.congr (Eventually.of_forall fun _ => funext fun _ => (iterate_succ_apply' ..).symm)
      (Eventually.of_forall fun _ => (towerValue_succ ..).symm) (EventuallyEq.of_eq he)

theorem dominated (h : Vertical g w G y e) {c : ℝ} (hc : 0 < c) (he : Tendsto e g atTop)
    (hd : (d - c • e) =o[g] e) (h0 : ∀ᶠ a in g, F a 0 = x a)
    (hf : ∀ᶠ p in slab g w, DifferentiableAt ℝ (F p.1) p.2)
    (hs : (slope F - (c : ℂ) • slope G) =o[slab g w] base e) :
    Vertical g w F x d := by
  have hh := (hs.add (h.error.const_smul_left (c : ℂ))).sub
    ((base_littleO (w := w) hd).const_smul_left I)
  refine ⟨h0, hf, (grows_of_remainder he hc hd).eventually_gt_atTop 0, ?_⟩
  refine (hh.trans_isBigO (base_bigO (controls_of_remainder hc he hd).2)).congr_left ?_
  intro p
  simp only [Pi.sub_apply, Pi.smul_apply, base, smul_eq_mul, ofReal_mul, ofReal_sub]
  ring

theorem affine {ι : Type*} [Fintype ι] {k : ι} {c : ι → ℝ} {V : ι → VPath β}
    {X D : ι → β → ℝ} {B : VPath β}
    (hc : 0 < c k) (hk : Tendsto (D k) g atTop)
    (hd : (d - c k • D k) =o[g] D k) (h0 : ∀ᶠ a in g, F a 0 = x a)
    (hv : ∀ j, c j ≠ 0 → Vertical g w (V j) (X j) (D j))
    (hj : ∀ j, c j ≠ 0 → j ≠ k → D j =o[g] D k)
    (hb : ∀ᶠ p in slab g w, DifferentiableAt ℝ (B p.1) p.2)
    (hs : slope B =o[slab g w] base (D k))
    (he : F = fun a v => (∑ j, (c j : ℂ) * V j a v) + B a v) :
    Vertical g w F x d := by
  classical
  have hf : ∀ᶠ p in slab g w, HasDerivAt (F p.1)
      ((∑ j, (c j : ℂ) * slope (V j) p) + slope B p) p.2 := by
    have hd' : ∀ᶠ p in slab g w, ∀ j, HasDerivAt (fun t => (c j : ℂ) * V j p.1 t)
        ((c j : ℂ) * slope (V j) p) p.2 := by
      refine eventually_all.mpr fun j => ?_
      by_cases h : c j = 0
      · simp only [h, ofReal_zero, zero_mul]
        exact Eventually.of_forall fun _ => hasDerivAt_const _ _
      exact (hv j h).diff.mono fun _ hd => hd.hasDerivAt.const_mul _
    rw [he]
    filter_upwards [hd', hb] with p hd hb
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd j).add hb.hasDerivAt
  refine (hv k hc.ne').dominated hc hk hd h0 (hf.mono fun _ h => h.differentiableAt) ?_
  have hr : (∑ j ∈ Finset.univ.erase k, (c j : ℂ) • slope (V j)) =o[slab g w] base (D k) := by
    refine IsLittleO.sum fun j hm => ?_
    by_cases h : c j = 0
    · rw [h, ofReal_zero, zero_smul]
      exact isLittleO_zero _ _
    exact ((hv j h).slope_bigO.trans_isLittleO
      (base_littleO (hj j h (Finset.mem_erase.mp hm).1))).const_smul_left _
  refine (hr.add hs).congr' ?_ .rfl
  filter_upwards [hf] with p hp
  have he' : slope F p = _ := hp.deriv
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he']
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  abel

end Vertical
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.VerticalRules

section -- module Hilbert16.Flags.VerticalCap



/-!
# Vertical control through a harmonic cap

The relative change in the ratio of the two summands need not be small.
Multiplying it by the weight of the slow summand in the denominator, or
by its weight in the differentiated numerator, gives a vanishing error.
This proves pole avoidance and relative control even through the transition.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Vertical

variable {β : Type*} {g : Filter β} {w z d x y : β → ℝ} {F : VPath β}

theorem exp_difference_bigO {f : β → ℂ} (h : f =O[g] fun _ => (1:ℝ)) :
    (fun a => Complex.exp (f a) - 1) =O[g] f := by
  obtain ⟨C,hC⟩ := h.bound
  refine IsBigO.of_bound (Real.exp C) ?_
  filter_upwards [hC] with a ha
  simp only [norm_one, mul_one] at ha
  have hh : ‖Complex.exp (f a) - 1‖ ≤ ‖f a‖ * Real.exp ‖f a‖ := by
    simpa using norm_exp_sub_sum_le_norm_mul_exp (f a) 1
  exact hh.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha)
    (norm_nonneg _)).trans_eq (mul_comm ..))

theorem displacement_bigO (h : Vertical g w F z d) :
    (sample F - base z) =O[slab g w] offset d := by
  have he := h.displacement.isBigO.add ((isBigO_refl (offset d) (slab g w)).const_smul_left I)
  exact he.congr_left fun _ => sub_add_cancel ..

public def turning (v : ℝ) : ℂ := Complex.exp (point 0 v)

public def relative (F : VPath β) (z : β → ℝ) (a : β) (v : ℝ) : ℂ :=
  Complex.exp (F a v - (z a : ℂ))

public def deviation (F : VPath β) (z : β → ℝ) (p : β × ℝ) : ℂ :=
  turning p.2 / sample (relative F z) p - 1

theorem deviation_bigO (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hw : Width g w d) : deviation F z =O[slab g w] offset d := by
  have h1 : (fun p : β × ℝ => point 0 p.2) =O[slab g w] offset d := by
    refine IsBigO.of_bound' ?_
    filter_upwards [slab_fst.eventually (hd.eventually_ge_atTop 1)] with p hp
    simp only [point, ofReal_zero, zero_add, offset, base, norm_mul, norm_I, norm_real, mul_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (hp.trans (le_abs_self _))
  have ht := h1.sub h.displacement_bigO
  have hb := (ht.trans (offset_bound d)).trans (hw.comp_tendsto slab_fst)
  refine ((exp_difference_bigO hb).trans ht).congr_left ?_
  intro p
  exact congrArg (· - 1) (Complex.exp_sub ..)

theorem weighted_deviation {e : β → ℝ} (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hw : Width g w d) (he : Tendsto (w * (e*d)) g (𝓝 0)) :
    Tendsto (base e * deviation F z) (slab g w) (𝓝 0) := by
  have ht := (isBigO_refl (base e) (slab g w)).mul (h.deviation_bigO hd hw)
  have h' : (base e * deviation F z) =O[slab g w] offset (e*d) := by
    refine ht.congr_right ?_
    intro p
    simp only [offset, base, Pi.mul_apply, ofReal_mul]
    ring
  exact (h'.trans (offset_bound (e*d))).trans_tendsto (he.comp slab_fst)

private theorem weight_bounds {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 1 ≤ d) :
    0 ≤ weight x y ∧ weight x y ≤ weight (x*d) y ∧
      weight (x*d) y ≤ 1 ∧ weight (x*d) y*d ≤ harmonic x y * (d^2 / y) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hh : x ≤ x*d := le_mul_of_one_le_right hx.le hd
  unfold weight
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hh hy.le]
  calc
    _ ≤ x*d / (y+x) * d := by gcongr
    _ = _ := by unfold harmonic; field_simp; ring

private theorem weight_small {e : β → ℝ} (hx : ∀ᶠ a in g, 0 < x a)
    (hy : ∀ᶠ a in g, 0 < y a) (hd : Tendsto d g atTop) (hs : square d =o[g] y)
    (he : ∀ᶠ a in g, 0 ≤ e a ∧ e a ≤ weight (x a*d a) (y a)) :
    (e*d) =o[g] (fun a => harmonic (x a) (y a)) := by
  refine isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [hx, hy, hd.eventually_ge_atTop 1, he, hs.bound hc] with a hx hy hd he hs
  have hd0 : 0 < d a := zero_lt_one.trans_le hd
  have hg : 0 ≤ harmonic (x a) (y a) := by unfold harmonic; positivity
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg he.1 hd0.le), Real.norm_of_nonneg hg]
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hy.le] at hs
  exact ((mul_le_mul_of_nonneg_right he.2 hd0.le).trans (weight_bounds hx hy hd).2.2.2).trans
    ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mpr hs) hg).trans_eq (mul_comm ..))

public def capX (x : β → ℝ) (a : β) (v : ℝ) := (x a : ℂ) * turning v

public def capY (y : β → ℝ) (F : VPath β) (z : β → ℝ) (a : β) (v : ℝ) :=
  (y a : ℂ) * relative F z a v

public def parallel (A B : VPath β) (a : β) (v : ℝ) := A a v * B a v / (A a v + B a v)

theorem parallel_deriv {f k : ℝ → ℂ} {v : ℝ} {H : ℂ}
    (hf : HasDerivAt f (f v * I) v) (hk : HasDerivAt k (k v * H) v)
    (hn : f v + k v ≠ 0) :
    HasDerivAt (fun t => f t * k t / (f t + k t))
      (f v * k v * (I * k v + f v * H) / (f v + k v)^2) v := by
  have hh := (hf.fun_mul hk).fun_div (hf.fun_add hk) hn
  exact hh.congr_deriv (by ring)

private theorem denom_eq (X Y A B : ℂ) (hs : Y + X ≠ 0) (hb : B ≠ 0) :
    X*A+Y*B = (Y+X)*B*(1 + X/(Y+X)*(A/B-1)) := by
  field_simp; ring

private theorem cap_algebra (X Y D A B H : ℂ) (hx : X ≠ 0) (hy : Y ≠ 0) (hd : D ≠ 0)
    (hs : Y+X ≠ 0) (ht : Y+X*D ≠ 0) (hb : B ≠ 0)
    (he : 1 + X/(Y+X)*(A/B-1) ≠ 0) :
    A / (1 + X/(Y+X)*(A/B-1))^2 *
      (I + X*D/(Y+X*D)*(H/D-I) + X*D/(Y+X*D)*(A/B-1)*(H/D)) =
      (X*A * (Y*B) * (I*(Y*B)+X*A*H) / (X*A+Y*B)^2) /
        (X*Y/(X+Y) * ((Y+X*D)/(X+Y))) := by
  have hn : I + X*D/(Y+X*D)*(H/D-I) + X*D/(Y+X*D)*(A/B-1)*(H/D) =
      (I*(Y*B)+X*A*H)/((Y+X*D)*B) := by field_simp; ring
  rw [hn, denom_eq _ _ _ _ hs hb, add_comm X Y]
  generalize 1 + X/(Y+X)*(A/B-1) = S at he ⊢
  field_simp

theorem cap (h : Vertical g w F z d) (hd : Tendsto d g atTop)
    (hx : ∀ᶠ a in g, 0 < x a) (hy : ∀ᶠ a in g, 0 < y a) (hs : square d =o[g] y)
    (hw : Width g w d) (hg : Width g w (fun a => harmonic (x a) (y a))) :
    (∀ᶠ p in slab g w, sample (capX x) p + sample (capY y F z) p ≠ 0) ∧
      Vertical g w (parallel (capX x) (capY y F z)) (fun a => harmonic (x a) (y a))
        (fun a => harmonic (x a) (y a) * capRate (x a) (y a) (d a)) := by
  let e := fun a => weight (x a) (y a)
  let r := fun a => weight (x a*d a) (y a)
  let Δ := deviation F z
  let S := fun p => 1 + base e p * Δ p
  let H := fun p => slope F p / base d p
  let N := fun p => I + base r p * (H p - I) + base r p * Δ p * H p
  have he : ∀ᶠ a in g, 0 ≤ e a ∧ e a ≤ r a ∧ r a ≤ 1 := by
    filter_upwards [hx, hy, hd.eventually_ge_atTop 1] with a hx hy hd
    obtain ⟨h1,h2,h3,_⟩ := weight_bounds hx hy hd
    exact ⟨h1,h2,h3⟩
  have hs' : Tendsto S (slab g w) (𝓝 1) := by
    have hh := weight_small hx hy hd hs (he.mono fun _ h => ⟨h.1,h.2.1⟩)
    have hv := (h.weighted_deviation hd hw (hg.small hh)).const_add 1
    rw [add_zero] at hv
    exact hv
  have hn : Tendsto N (slab g w) (𝓝 I) := by
    have hh := weight_small hx hy hd hs (he.mono fun _ h => ⟨h.1.trans h.2.1,le_rfl⟩)
    have hv := h.weighted_deviation hd hw (hg.small hh)
    have hr : (fun p => base r p * (H p - I)) =O[slab g w] (fun p => H p - I) := by
      refine IsBigO.of_bound' ?_
      filter_upwards [slab_fst.eventually he] with p hp
      rw [norm_mul, base, norm_real, Real.norm_of_nonneg (hp.1.trans hp.2.1)]
      exact mul_le_of_le_one_left (norm_nonneg _) hp.2.2
    have hz := h.normalized.sub_const I
    rw [sub_self] at hz
    have ht := ((hr.trans_tendsto hz).const_add I).add (hv.mul h.normalized)
    rw [zero_mul, add_zero, add_zero] at ht
    exact ht
  have hs0 := hs'.eventually_ne one_ne_zero
  let A := capX x
  let B := capY y F z
  have hden : ∀ᶠ p in slab g w, sample A p + sample B p ≠ 0 := by
    filter_upwards [slab_fst.eventually hx, slab_fst.eventually hy, hs0] with p hx hy he
    have hh : (y p.1 : ℂ) + (x p.1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy hx).ne'
    have hb : relative F z p.1 p.2 ≠ 0 := Complex.exp_ne_zero _
    simp only [S, base, e, weight, ofReal_div, ofReal_add, Δ, deviation, sample] at he
    unfold sample A B capX capY
    rw [denom_eq _ _ _ _ hh hb]
    exact mul_ne_zero (mul_ne_zero hh hb) he
  have hdiff : ∀ᶠ p in slab g w, HasDerivAt (parallel A B p.1)
      (sample A p * sample B p * (I * sample B p + sample A p * slope F p) /
        (sample A p + sample B p)^2) p.2 := by
    filter_upwards [h.diff, hden] with p hf hn
    have ha := ((point_deriv 0 p.2).cexp).const_mul (x p.1 : ℂ)
    have hb := ((hf.hasDerivAt.sub_const (z p.1 : ℂ)).cexp).const_mul (y p.1 : ℂ)
    rw [← mul_assoc] at ha hb
    exact parallel_deriv ha hb hn
  refine ⟨hden, of_normalized ?_ (hdiff.mono fun _ h => h.differentiableAt) ?_ ?_⟩
  · filter_upwards [h.center] with a ha
    simp [parallel, capX, capY, harmonic, turning, relative, ha]
  · filter_upwards [hx, hy, h.pos] with a hx hy hd
    unfold harmonic capRate
    positivity
  have ha : Tendsto (fun p : β × ℝ => turning p.2) (slab g w) (𝓝 1) := by
    have hh := (phase (fun _ : β => (0 : ℝ))).exp_ratio
      ((hw.zero hd).congr (fun _ => (mul_one _).symm))
    simpa only [turning, sample, Real.exp_zero, ofReal_one, div_one] using hh
  have ht := (ha.div (hs'.pow 2) (pow_ne_zero _ one_ne_zero)).mul hn
  rw [one_pow, div_one, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hdiff, hs0, slab_fst.eventually hx, slab_fst.eventually hy,
    slab_fst.eventually h.pos] with p hp he hx hy hd
  have hh : (y p.1 : ℂ) + (x p.1 : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy hx).ne'
  have hh' : (y p.1 : ℂ) + (x p.1 : ℂ) * (d p.1 : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos hy (mul_pos hx hd)).ne'
  have hv : slope (parallel A B) p = _ := hp.deriv
  rw [hv]
  simp only [S, N, H, base, e, r, weight, harmonic, capRate, ofReal_div, ofReal_mul,
    ofReal_add, Δ, deviation, sample, A, B, capX, capY, Pi.div_apply] at he ⊢
  exact cap_algebra _ _ _ _ _ _ (ofReal_ne_zero.mpr hx.ne') (ofReal_ne_zero.mpr hy.ne')
    (ofReal_ne_zero.mpr hd.ne') hh hh' (Complex.exp_ne_zero _) he

end Hilbert16.Flags.Vertical
end
end -- module Hilbert16.Flags.VerticalCap

section -- module Hilbert16.Flags.Angular



/-!
# Angular estimates along the saturated path

We differentiate the path vertically on segments whose width times
the rate of their top logarithm is bounded. The induction controls
each logarithm and each pairwise difference relative to its own rate.
-/

open Filter Asymptotics Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β}

theorem RateBounds.log_bigO {x d : β → ℝ} (h : RateBounds g x d) : x =O[g] d := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h.grows.eventually_ge_atTop 0, h.lower] with a ha hd
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg (by linarith : 0 ≤ d a)]
  linarith

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j k : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)

public def cX (i : Fin (n+1)) : VPath β :=
  fun a v => L.slow i (R.anchor a) * Complex.exp (point (R.height a) v)

public def cY (i : Fin (n+1)) : VPath β :=
  fun a v => L.eta i (R.anchor a) * Complex.exp (R.P (L.cap i) a v)

public def cT (i : Fin (n+1)) : VPath β :=
  fun a v => Vertical.complexTower (L.depth i-1) (R.P (L.root i) a v)

theorem P_center (i : Fin (n+1)) (a : β) : R.P i a 0 = R.F i a := by
  rw [P, point_zero, L.path_real _ (R.real a)]
  rfl

theorem P_rule (i : Fin (n+1)) (a : β) (v : ℝ) :
    R.P i a v = L.rule (R.anchor a) i (R.B i a v) (point (R.height a) v)
      (fun j => R.P j a v) := L.path_rule ..

theorem P_dep (hi : L.dep i) :
    R.P i = fun a v => (∑ j, (L.coeff i j : ℂ) * Complex.exp (R.P j a v)) + R.B i a v := by
  funext a v
  rw [R.P_rule, rule, if_pos hi]

theorem P_cap (hi : L.capped i) :
    R.P i - R.P (prev i) = Vertical.parallel (R.cX i) (R.cY i) := by
  obtain ⟨hlt, hd, hp, _⟩ := L.cap_spec hi
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  funext a v
  simp only [Pi.sub_apply]
  rw [R.P_rule, rule, if_neg hd, if_neg h0, if_neg hp, if_pos hi,
    add_sub_cancel_left]
  rfl

theorem cX_eq (i : Fin (n+1)) : R.cX i = Vertical.capX (R.X i) := by
  funext a v
  simp [cX, X, point, Complex.exp_add, Vertical.capX, Vertical.turning, mul_assoc]

theorem cY_eq (i : Fin (n+1)) :
    R.cY i = Vertical.capY (R.Y i) (R.P (L.cap i)) (R.F (L.cap i)) := by
  funext a v
  simp only [cY, Y, Z, Vertical.capY, Vertical.relative, comp_apply, Complex.ofReal_mul,
    Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, add_sub_cancel]

variable {R}

theorem Controlled.mono (h : R.Controlled w i) (he : j ≤ i) : R.Controlled w j :=
  ⟨fun k hk => h.diff k (hk.trans he), fun k hk => h.bound k (hk.trans he)⟩

theorem Angular.of_gap (h : R.Angular w (prev i))
    (hg : Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i)) :
    R.Angular w i := by
  refine ⟨?_, fun j hj => ?_⟩
  · simpa only [G, gapD, sub_add_cancel] using hg.add h.value
  · rcases (le_prev hj).eq_or_lt with rfl | hlt
    · exact hg
    · simpa only [G, gapD, sub_add_sub_cancel] using hg.add (h.gaps j hlt)

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem D_bigO (hj : j ≤ i) : R.D j =O[g] R.D i := by
  rcases hj.eq_or_lt with rfl | hj
  · exact isBigO_refl _ _
  exact bigO_of_eventuallyLE (h.D_grows j)
    (((h.D_gap_grows hj).eventually_ge_atTop 0).mono (fun _ he => sub_nonneg.mp he))

theorem gap_bigO (hj : j < i) : (R.D i - R.D j) =O[g] R.D i := by
  exact (isBigO_refl (R.D i) g).sub (h.D_bigO hj.le)

theorem cap_rate_squared (i : Fin (n+1)) : square (R.D (L.cap i)) =o[g] R.Y i := by
  have hr := h.rates (L.cap i)
  have he : R.F 0 ≤ᶠ[g] R.F (L.cap i) := by
    rcases (Fin.zero_le (L.cap i)).eq_or_lt with he | he
    · rw [← he]
    · exact ((hr.gaps _ he).grows.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hf := hr.logRate.grows
  have hb : (fun a => Real.exp (3/4 * R.F (L.cap i) a)) ≤ᶠ[g] R.Y i :=
    (R.cap_floor he).mono fun a hh => (Real.le_log_iff_exp_le (R.Y_positive i a)).mp hh
  have hb' := bigO_of_eventuallyLE
    (Real.tendsto_exp_atTop.comp (hf.const_mul_atTop (by norm_num : (0:ℝ)<3/4))) hb
  have hh : square (R.D (L.cap i)) =O[g] (fun a => R.F (L.cap i) a ^ 4) :=
    (square_bigO hr.logRate.upper.isBigO).congr_right fun a => (pow_mul _ 2 2).symm
  exact (hh.trans_isLittleO ((isLittleO_pow_exp_pos_mul_atTop 4
    (by norm_num : (0:ℝ)<3/4)).comp_tendsto hf)).trans_isBigO hb'

theorem angular_cap (hi : L.capped i) (hw : Width g w (R.D i)) (hv : R.Angular w (L.cap i)) :
    (∀ᶠ p in slab g w,
      L.denominator (R.anchor p.1) (R.test p.1) i (point (R.height p.1) p.2) ≠ 0) ∧
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  obtain ⟨hlt,hd,hp,_⟩ := L.cap_spec hi
  have hpre := prev_lt ((Fin.zero_le _).trans_lt hlt).ne'
  have hb := ((h.rates i).gaps _ hpre).log_bigO.trans (h.gap_bigO hpre)
  have hg : Width g w (R.G i) := hw.mono hb
  rw [R.eq_cap hi] at hg
  have hh := hv.value.cap (h.D_grows _) ((R.grows_X hd).eventually_gt_atTop 0)
    (Eventually.of_forall (R.Y_positive i)) (h.cap_rate_squared i) (hw.mono (h.D_bigO hlt.le)) hg
  rw [← R.cX_eq, ← R.cY_eq, ← R.P_cap hi] at hh
  have he := h.eq_cap hi
  rw [R.eq_cap hi] at he ⊢
  exact ⟨hh.1, hh.2.congr .rfl .rfl he.symm⟩

theorem angular_slow (hi : ¬ L.dep i) (hw : Width g w (R.D i)) :
    Vertical g w (R.cX i) (R.X i) (R.X i) :=
  Vertical.slow (hw.zero (h.D_grows i)) (R.far.anchors.mono fun _ h => h.1.slow _ hi)

theorem angular_affine {c : Fin (n+1) → ℝ} {V B : VPath β} {x d : β → ℝ}
    (hc : 0 < c k) (hk : ∀ t, c t ≠ 0 → t ≤ k)
    (hd : (d - c k • R.W k) =o[g] R.W k) (hw : Width g w d)
    (h0 : ∀ᶠ a in g, V a 0 = x a) (hv : ∀ j ≤ k, R.Angular w j)
    (hb : ∀ᶠ p in slab g w, DifferentiableAt ℝ (B p.1) p.2)
    (hs : slope B =O[slab g w] (fun _ => (1:ℝ)))
    (he : V = fun a v => (∑ j, (c j : ℂ) * Complex.exp (R.P j a v)) + B a v) :
    Vertical g w V x d := by
  have hg := (h.rates k).W_grows
  have hd' := (controls_of_remainder hc hg hd).2
  have hdk := (littleO_mul_grows (R.D k) (R.Z_grows k)).trans_isBigO hd'
  refine Vertical.affine (X := R.Z) (D := R.W) (V := fun j a v => Complex.exp (R.P j a v))
    hc hg hd h0 ?_ ?_ hb ?_ he
  · intro j hj
    exact (hv j (hk j hj)).value.exp (hw.small ((h.D_bigO (hk j hj)).trans_isLittleO hdk))
  · intro j hj hne
    exact (h.rates k).W_small (h.rates j) (lt_of_le_of_ne (hk j hj) hne)
  · have hh := hs.trans_isLittleO
      ((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto (hg.comp (slab_fst (w := w))))
    refine isLittleO_iff.mpr fun c hc => (hh.bound hc).mono fun p hp => ?_
    simpa [base] using hp

theorem angular_dependent (hi : L.dep i) (hw : Width g w (R.D i))
    (hb : R.Controlled w i) (hv : ∀ j < i, R.Angular w j) :
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    let c := fun t => L.coeff i t - L.coeff (prev i) t
    have htop : ∀ t, c t ≠ 0 → t ≤ k :=
      fun t ht => le_of_not_gt (fun h => ht (sub_eq_zero.mpr (he _ h).symm))
    have hd := h.dep_difference hi hj he (fun t _ => h.rates t)
    have hi' := hb.diff _ le_rfl hi
    have hj' := hb.diff _ hp.le hj
    refine h.angular_affine (B := R.B i - R.B (prev i)) (c := c) (sub_pos.mpr hc) htop hd
      (hw.mono (h.gap_bigO hp)) ?_ (fun t ht => hv _ (ht.trans_lt hk))
      ((hi'.and hj').mono fun _ h => h.1.sub h.2) ?_ ?_
    · exact Eventually.of_forall fun a => by simp [G, R.P_center]
    · refine ((hb.bound _ le_rfl hi).sub (hb.bound _ hp.le hj)).congr' ?_ .rfl
      filter_upwards [hi', hj'] with p hf hg
      exact (deriv_sub hf hg).symm
    · funext a v
      simp only [Pi.sub_apply, c, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
      rw [congrFun (congrFun (R.P_dep hi) a) v, congrFun (congrFun (R.P_dep hj) a) v]
      abel
  have hd := h.dep_remainder hi (fun j _ => h.rates j)
  have hh := h.angular_affine (L.coeff_pos hi) (fun _ => L.coeff_le_child) hd hw
    (Eventually.of_forall (R.P_center i)) (fun t ht => hv t (ht.trans_lt (L.child_lt hi)))
    (hb.diff _ le_rfl hi) (hb.bound _ le_rfl hi) (R.P_dep hi)
  have hs := h.below_last_dependent hi hj (h.rates _)
  exact hh.sub_lower_order (hv _ hp).value (h.D_grows i)
    (hs.trans_isBigO (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows hd).2)

theorem angular_tower (hi : ¬ L.dep i) (h0 : i ≠ 0) (hp : L.dep (prev i))
    (hw : Width g w (R.D i)) (hv : ∀ j < i, R.Angular w j) :
    Vertical g w (R.P i - R.P (prev i)) (R.G i) (R.gapD i) := by
  let p := prev i
  let k := L.root p
  have hk : k < i := (L.root_le p).trans_lt (prev_lt h0)
  have ht : Tendsto (R.T p) g atTop := headTower_grows _ (R.Z_grows _)
  let d := R.T p * R.towerD p
  have hd : ∀ᶠ a in g, 1 ≤ R.towerD p a := by
    filter_upwards [(R.grows k).1.eventually_ge_atTop 0, (h.D_grows k).eventually_ge_atTop 1]
      with a ha hb
    exact one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans (towerRate_two_le _ ha)) hb
  have he : (fun a => 2 * R.T p a * d a) + R.X i =ᶠ[g] R.D i := by
    filter_upwards [h.eq_rule i] with a ha
    simp only [ha, rateRule, hi, h0, hp, ↓reduceIte, Pi.add_apply, d, Pi.mul_apply, p]
    ring
  have hs : (R.T p * d) =O[g] R.D i := by
    refine IsBigO.of_bound' ?_
    filter_upwards [ht.eventually_ge_atTop 0, hd, he, (R.grows_X hi).eventually_ge_atTop 0]
      with a ht hd he hx
    have hd' : 0 ≤ d a := mul_nonneg ht (zero_le_one.trans hd)
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg ht hd'), ← he, Pi.add_apply,
      Real.norm_of_nonneg (by positivity)]
    nlinarith only [mul_nonneg ht hd', hx]
  have hsm := hw.small ((littleO_mul_grows d ht).trans_isBigO hs)
  have hz : Vertical g w (R.cT p) (R.T p) d :=
    (hv k hk).value.tower (R.grows k).1 (L.depth p-1) (width_of_small hsm)
  have hu := (hz.squared ht hsm).add (h.angular_slow hi hw)
  have hr : Vertical g w (R.P i) (R.F i) (R.D i) := by
    refine hu.congr (Eventually.of_forall fun a => funext fun v => ?_)
      (EventuallyEq.of_eq (R.eq_tower hi h0 hp).symm) he
    rw [R.P_rule, rule, if_neg hi, if_neg h0, if_pos hp]
    rfl
  have hc := L.chain p
  have hlt : R.F p =o[g] R.T p := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hp)
  have hh : square (R.T p) =O[g] (R.T p * d) := by
    refine bigO_of_eventuallyLE (grows_square ht) ?_
    filter_upwards [hd] with a ha
    simp only [square, d, Pi.mul_apply, ← mul_assoc, ← pow_two]
    exact le_mul_of_one_le_right (sq_nonneg _) ha
  exact hr.sub_lower_order (hv p (prev_lt h0)).value (h.D_grows i)
    ((h.rates p).logRate.upper.trans_isBigO ((square_bigO hlt.isBigO).trans (hh.trans hs)))

/-- First-order estimates of Proposition 4.18, including controlled determinations. -/
theorem angular (i : Fin (n+1)) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.Angular w i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : ∀ j < i, R.Angular w j :=
      fun j hj => ih j hj (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
    by_cases h0 : i = 0
    · subst i
      refine ⟨?_, fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      refine (h.angular_slow L.zero_free hw).congr ?_ (EventuallyEq.of_eq R.eq_zero.symm) ?_
      · refine Eventually.of_forall fun a => funext fun v => ?_
        rw [R.P_rule, rule, if_neg L.zero_free, if_pos rfl]
        rfl
      · filter_upwards [h.eq_rule 0] with a ha
        simp [ha, rateRule, L.zero_free]
    refine (hv _ (prev_lt h0)).of_gap ?_
    by_cases hi : L.dep i
    · exact h.angular_dependent hi hw hb hv
    by_cases hp : L.dep (prev i)
    · exact h.angular_tower hi h0 hp hw hv
    by_cases hc : L.capped i
    · exact (h.angular_cap hc hw (hv _ (L.cap_spec hc).1)).2
    refine (h.angular_slow hi hw).congr ?_ (EventuallyEq.of_eq (R.eq_slow hi h0 hp hc).symm) ?_
    · refine Eventually.of_forall fun a => funext fun v => ?_
      simp only [Pi.sub_apply]
      rw [R.P_rule, rule, if_neg hi, if_neg h0, if_neg hp, if_neg hc,
        add_sub_cancel_left]
      rfl
    · filter_upwards [h.eq_rule i] with a ha
      simp [gapD, ha, rateRule, hi, h0, hp, hc]

theorem no_poles (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, ∀ j ≤ i, L.capped j →
      L.denominator (R.anchor p.1) (R.test p.1) j (point (R.height p.1) p.2) ≠ 0 := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j ≤ i ∧ L.capped j
  · have hk := (L.cap_spec hj.2).1.le.trans hj.1
    have hv := h.angular _ (hw.mono (h.D_bigO hk)) (hb.mono hk)
    exact (h.angular_cap hj.2 (hw.mono (h.D_bigO hj.1)) hv).1.mono fun _ he _ _ => he
  exact Eventually.of_forall fun _ he hc => (hj ⟨he,hc⟩).elim

theorem analytic_slab (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ha : ∀ᶠ p in slab g w, ∀ j ≤ i, L.dep j →
      AnalyticAt ℂ (R.test p.1 j) (point (R.height p.1) p.2)) :
    ∀ᶠ p in slab g w, ∀ j ≤ i,
      AnalyticAt ℂ (L.path (R.anchor p.1) (R.test p.1) j) (point (R.height p.1) p.2) := by
  filter_upwards [ha, h.no_poles hw hb] with p ha hc
  exact L.path_analytic ha hc

theorem width (C : ℝ) (i : Fin (n+1)) : Width g (fun a => C / R.D i a) (R.D i) := by
  refine IsBigO.of_bound ‖C‖ ?_
  filter_upwards [(h.D_grows i).eventually_gt_atTop 0] with a ha
  simp [ha.ne']

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Angular

section -- module Hilbert16.Flags.Adjacent



/-!
# The speed of an adjacent gap

This estimate is needed even for gaps much larger than the
smaller logarithm. At a tower step the logarithmic derivative
of the tower is negligible compared with the smaller rate.
-/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

theorem Z_child (R : L.Ray g) (hi : L.dep i) : R.Z (L.child i) =O[g] R.F i :=
  (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _)
    (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1)).2

theorem F_bigO (R : L.Ray g) (hj : j ≤ i) : R.F j =O[g] R.F i := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact isBigO_refl _ _
  exact bigO_of_eventuallyLE (R.grows _).1
    ((((R.grows _).2.1 j hlt).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h)

theorem tower_terms (R : L.Ray g) (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i)) :
    square (R.T (prev i)) =O[g] R.G i ∧ R.X i =O[g] R.G i ∧ R.F (prev i) =O[g] R.G i := by
  let p := prev i
  have hc := L.chain p
  have ht := headTower_grows (L.depth p-1) (R.Z_grows (L.root p))
  have hp : R.F p =o[g] R.T p := hc.lt_tower
    (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hc.endpoints.2.2.2 hd)
  have hs : R.F p =o[g] square (R.T p) := hp.trans (littleO_square ht)
  have hh : ∀ᶠ a in g, R.T p a ^ 2 ≤ 2 * R.G i a ∧ R.X i a ≤ R.G i a := by
    filter_upwards [hs.bound (by norm_num : (0:ℝ)<1/2), (R.grows_X hi).eventually_ge_atTop 0]
      with a ha hx
    rw [Real.norm_of_nonneg (sq_nonneg _)] at ha
    have he := le_of_abs_le ha
    have hg : R.G i a = R.T p a ^ 2 + R.X i a - R.F p a := by rw [G,R.eq_tower hi h0 hd]; rfl
    exact ⟨by linarith,by linarith [sq_nonneg (R.T p a)]⟩
  have hz : square (R.T p) =O[g] R.G i := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hh] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ha.1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le)
  exact ⟨hz,bigO_of_eventuallyLE (R.grows_X hi) (hh.mono fun _ h => h.2),hs.isBigO.trans hz⟩

namespace Smooth

variable (h : R.Smooth)
include h

theorem W_child (hi : L.dep i) : R.W (L.child i) =O[g] R.D i :=
  (controls_of_remainder (L.coeff_pos hi) (h.rates _).W_grows
    (h.dep_remainder hi (fun j _ => h.rates j))).2

theorem tower_below {m : ℕ} (hc : L.Chain i k m) (hm : 0 < m) :
    (fun a => towerValue (m-1) (R.F k a)) =o[g] R.Z i ∧
    (fun a => towerRate (m-1) (R.F k a) * R.D k a) =o[g] R.D i := by
  induction hc with
  | free _ => exact (lt_irrefl _ hm).elim
  | @step i k m hd hc ih =>
    simp only [Nat.add_sub_cancel]
    cases m with
    | zero =>
      cases hc
      have hs := (square_bigO (R.Z_child hd)).trans_isLittleO (sq_exp_littleO (R.grows i).1)
      have hr := (littleO_mul_grows (R.D (L.child i)) (R.Z_grows _)).trans_isBigO (h.W_child hd)
      exact ⟨hs,(hr.const_mul_left (2:ℝ)).congr_left fun _ => by simp [towerRate]⟩
    | succ m =>
      obtain ⟨ht,hr⟩ := ih (Nat.succ_pos _)
      simp only [Nat.add_sub_cancel] at ht hr
      have hh := exp_littleO (grows_sub_of_littleO (R.grows i).1 (ht.trans_isBigO (R.Z_child hd)))
      refine ⟨hh.congr_left (fun _ => (towerValue_succ ..).symm),?_⟩
      refine ((ht.mul_isBigO hr.isBigO).trans_isBigO (h.W_child hd)).congr_left fun a => ?_
      rw [towerRate_succ]
      ring

theorem towerD_small (hd : L.dep i) : R.towerD i =o[g] R.D i :=
  (h.tower_below (L.chain i) ((L.chain i).endpoints.2.2.2 hd)).2

/-- The last estimate of (4.3), used at central targets in §5. -/
theorem adjacent_rate (h0 : i ≠ 0) : R.gapD i =O[g] (R.G i * R.D (prev i)) := by
  have hp := prev_lt h0
  have hg : Tendsto (R.G i) g atTop := (R.grows i).2.1 _ hp
  have hmul : R.G i =O[g] (R.G i * R.D (prev i)) := by
    rw [mul_comm]
    exact (littleO_mul_grows _ (h.D_grows _)).isBigO
  by_cases hi : L.dep i
  · have hdep : ∃ k < i, R.gapD i =O[g] R.W k ∧ R.Z k =O[g] R.G i := by
      by_cases he : L.dep (prev i)
      · obtain ⟨k,hk,hc,hh⟩ := L.positive_difference hi he hp
        exact ⟨k,hk,bound_of_remainder (h.dep_difference hi he hh (fun t _ => h.rates t)),
          (controls_of_remainder (sub_pos.mpr hc) (R.Z_grows k)
            (R.dep_difference hi he hh (R.grows _).1 (R.grows _).2.1)).2⟩
      have hh : (R.G i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
        rw [G,sub_right_comm]
        exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub
          (R.below_last_dependent hi he (R.grows _).1)
      exact ⟨_,L.child_lt hi,(h.gap_bigO hp).trans
        (bound_of_remainder (h.dep_remainder hi (fun j _ => h.rates j))),
        (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _) hh).2⟩
    obtain ⟨k,hk,hd,hz⟩ := hdep
    exact hd.trans (hz.mul (h.D_bigO (le_prev hk)))
  by_cases hd : L.dep (prev i)
  · obtain ⟨hv,hx,_⟩ := R.tower_terms hi h0 hd
    have hh := ((hv.const_mul_left (2:ℝ)).mul (h.towerD_small hd).isBigO).add (hx.trans hmul)
    have hp' := (littleO_mul_grows (R.D (prev i)) hg).isBigO
    refine (hh.sub hp').congr' ?_ .rfl
    filter_upwards [h.eq_rule i] with a ha
    simp only [gapD,Pi.sub_apply,ha,rateRule,hi,h0,hd,↓reduceIte,square]
  by_cases hc : L.capped i
  · have hl := (h.D_bigO (le_prev (L.cap_spec hc).1))
    have hh : (fun a => capRate (R.X i a) (R.Y i a) (R.D (L.cap i) a)) =O[g] R.D (L.cap i) := by
      refine IsBigO.of_bound' ?_
      filter_upwards [(R.grows_X hi).eventually_gt_atTop 0, (h.D_grows (L.cap i)).eventually_ge_atTop 1]
        with a hx hd
      obtain ⟨hlo,hup⟩ := capRate_bounds hx (R.Y_positive i a) hd
      simpa only [Real.norm_of_nonneg (zero_le_one.trans hlo),Real.norm_of_nonneg (zero_le_one.trans hd)]
    exact ((isBigO_refl (R.G i) g).mul (hh.trans hl)).congr' (h.eq_cap hc).symm .rfl
  refine hmul.congr' ?_ .rfl
  filter_upwards [h.eq_rule i] with a ha
  simp [gapD,R.eq_slow hi h0 hd hc,ha,rateRule,hi,h0,hd,hc]

end Smooth
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.Adjacent

section -- module Hilbert16.Flags.Jet



/-!
# Uniform finite-order jets

We keep separate bounds for the size and the derivative multiplier.
The latter is raised to the order of differentiation. The product
rule then respects both bounds. For exponentials and reciprocals
we use recursion in the order of differentiation.
-/

open Filter Asymptotics Function
open scoped Topology ContDiff

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y d e : β → ℝ} {F G : VPath β} {m k : ℕ}

namespace Jet

theorem at_order (h : Jet m g t F x d) (hk : k ≤ m) :
    ∀ᶠ a in g, ContDiffAt ℝ k (F a) (t a) :=
  h.smooth.mono fun _ ha => ha.of_le (by exact_mod_cast hk)

theorem mono (h : Jet m g t F x d) (hx : x =O[g] y) (hd : d =O[g] e) :
    Jet m g t F y e :=
  ⟨h.smooth,fun k hk => (h.bound k hk).trans (hx.mul (hd.pow k))⟩

theorem congr (h : Jet m g t F x d) (he : ∀ᶠ a in g, G a =ᶠ[𝓝 (t a)] F a) :
    Jet m g t G x d := by
  refine ⟨(h.smooth.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2,fun k hk => ?_⟩
  exact (h.bound k hk).congr' (he.mono fun _ h => (h.iteratedDeriv_eq k).symm) .rfl

theorem add (h : Jet m g t F x d) (h' : Jet m g t G x d) : Jet m g t (F+G) x d := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ h => h.1.add h.2,fun k hk => ?_⟩
  refine ((h.bound k hk).add (h'.bound k hk)).congr' ?_ .rfl
  filter_upwards [h.at_order hk, h'.at_order hk] with a ha hb
  exact (iteratedDeriv_add ha hb).symm

theorem neg (h : Jet m g t F x d) : Jet m g t (-F) x d := by
  refine ⟨h.smooth.mono fun _ h => h.neg, fun k hk => ?_⟩
  exact (h.bound k hk).neg_left.congr_left fun a => by simp [jet]

theorem sub (h : Jet m g t F x d) (h' : Jet m g t G x d) : Jet m g t (F-G) x d := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem const_mul {c : β → ℂ} (h : Jet m g t F x d) (hc : c =O[g] y) :
    Jet m g t (fun a v => c a * F a v) (y*x) d := by
  refine ⟨h.smooth.mono fun _ h => contDiffAt_const.mul h,fun k hk => ?_⟩
  refine (hc.mul (h.bound k hk)).congr ?_ (fun _ => (mul_assoc ..).symm)
  exact fun a => (iteratedDeriv_const_mul_field (c a) (F a)).symm

theorem scaled (h : Jet m g t F x d) (c : ℂ) :
    Jet m g t (fun a v => c * F a v) x d := by
  have hc : (fun _ : β => c) =O[g] (1 : β → ℝ) :=
    isBigO_const_of_tendsto tendsto_const_nhds one_ne_zero
  simpa only [one_mul] using h.const_mul hc

theorem zero (m : ℕ) (g : Filter β) (t x d : β → ℝ) : Jet m g t 0 x d := by
  refine ⟨Eventually.of_forall fun _ => contDiffAt_const,fun k _ => ?_⟩
  exact (isBigO_zero (cost x d k) g).congr_left fun a => by simp [jet]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → VPath β}
    (h : ∀ j ∈ s, Jet m g t (F j) x d) : Jet m g t (∑ j ∈ s, F j) x d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m g t x d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

private theorem term {i : ℕ} (hi : i ≤ k) (hf : jet t F i =O[g] cost x d i)
    (hg : jet t G (k-i) =O[g] cost y d (k-i)) :
    (fun a => k.choose i * jet t F i a * jet t G (k-i) a) =O[g] cost (x*y) d k := by
  refine ((hf.const_mul_left (k.choose i : ℂ)).mul hg).congr_right fun a => ?_
  simp only [cost, Pi.mul_apply]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hi]

theorem mul (h : Jet m g t F x d) (h' : Jet m g t G y d) : Jet m g t (F*G) (x*y) d := by
  refine ⟨(h.smooth.and h'.smooth).mono fun _ h => h.1.mul h.2,fun k hk => ?_⟩
  have hs : (∑ i ∈ Finset.range (k+1),
      fun a => k.choose i * jet t F i a * jet t G (k-i) a) =O[g] cost (x*y) d k := by
    refine IsBigO.sum fun i hi => ?_
    have hl := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact term hl (h.bound _ (hl.trans hk)) (h'.bound _ ((Nat.sub_le ..).trans hk))
  refine hs.congr' ?_ .rfl
  filter_upwards [h.at_order hk,h'.at_order hk] with a ha hb
  rw [Finset.sum_apply]
  exact (iteratedDeriv_mul ha hb).symm

theorem squared (h : Jet m g t F x d) : Jet m g t (fun a v => F a v ^ 2) (square x) d := by
  have he : (fun a v => F a v ^ 2) = F*F := by ext; simp [pow_two]
  have he' : square x = x*x := by ext; simp [square,pow_two]
  rw [he,he']
  exact h.mul h

theorem exp_of (h : ∀ᶠ a in g, ContDiffAt ℝ m (F a) (t a))
    (hb : ∀ k, 0 < k → k ≤ m → jet t F k =O[g] (fun a => d a ^ k))
    (he : (fun a => Complex.exp (F a (t a))) =O[g] x) :
    Jet m g t (fun a v => Complex.exp (F a v)) x d := by
  let E := fun a v => Complex.exp (F a v)
  let H := fun a => deriv (F a)
  have hc : ∀ᶠ a in g, ContDiffAt ℝ m (E a) (t a) := h.mono fun _ ha => ha.cexp
  refine ⟨hc,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact he.congr (fun _ => rfl) (fun _ => by simp [cost])
    | succ k =>
      have hkm : (k:ℕ∞ω) + 1 ≤ m := by exact_mod_cast hk
      have hH : Jet k g t H d d := by
        refine ⟨h.mono fun _ ha => ha.derivWithin hkm,fun i hi => ?_⟩
        refine (hb (i+1) (by omega) (by omega)).congr ?_ (fun _ => pow_succ' ..)
        exact fun a => congrFun (iteratedDeriv_succ' (f := F a) (n := i)) _
      have hE : Jet k g t E x d :=
        ⟨hc.mono fun _ ha => ha.of_le (by exact_mod_cast show k ≤ m by omega),
          fun i hi => ih _ (by omega) (by omega)⟩
      refine ((hE.mul hH).bound k le_rfl).congr' ?_ (Eventually.of_forall fun _ => by
        simp only [cost,Pi.mul_apply,pow_succ',mul_assoc])
      filter_upwards [h] with a ha
      have hd : ContDiffAt ℝ 1 (F a) (t a) := ha.of_le (by exact_mod_cast show 1 ≤ m by omega)
      have hEq : E a * H a =ᶠ[𝓝 (t a)] deriv (E a) :=
        (hd.eventually (by simp)).mono fun _ hd =>
          (hd.differentiableAt one_ne_zero).hasDerivAt.cexp.deriv.symm
      change iteratedDeriv k (E a * H a) (t a) = iteratedDeriv (k+1) (E a) (t a)
      rw [iteratedDeriv_succ']
      exact hEq.iteratedDeriv_eq k

theorem inv (h : Jet m g t F x d) (hn : ∀ᶠ a in g, F a (t a) ≠ 0)
    (he : (fun a => (F a (t a))⁻¹) =O[g] y) (hy : (y*x) =O[g] (1 : β → ℝ)) :
    Jet m g t F⁻¹ y d := by
  let H := fun a => deriv (F a)
  have hc : ∀ᶠ a in g, ContDiffAt ℝ m ((F a)⁻¹) (t a) :=
    (h.smooth.and hn).mono fun _ h => h.1.inv h.2
  refine ⟨hc,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact he.congr (fun _ => rfl) (fun _ => by simp [cost])
    | succ k =>
      have hkm : (k:ℕ∞ω) + 1 ≤ m := by exact_mod_cast hk
      have hH : Jet k g t H (x*d) d := by
        refine ⟨h.smooth.mono fun _ ha => ha.derivWithin hkm,fun i hi => ?_⟩
        refine (h.bound (i+1) (by omega)).congr ?_ ?_
        · exact fun a => congrFun (iteratedDeriv_succ' (f := F a) (n := i)) _
        · exact fun _ => by simp [cost,pow_succ',mul_assoc]
      have hE : Jet k g t F⁻¹ y d :=
        ⟨hc.mono fun _ ha => ha.of_le (by exact_mod_cast show k ≤ m by omega),
          fun i hi => ih _ (by omega) (by omega)⟩
      have hb : (y*y*(x*d)) =O[g] (y*d) := by
        refine (hy.mul (isBigO_refl (y*d) g)).congr ?_ (fun _ => one_mul _)
        intro a; simp only [Pi.mul_apply]; ring
      have hh := (((hE.neg.mul hE).mul hH).mono hb (isBigO_refl d g)).bound k le_rfl
      refine hh.congr' ?_ (Eventually.of_forall fun _ => by
        simp only [cost,Pi.mul_apply,pow_succ',mul_assoc])
      filter_upwards [h.at_order (by omega : 1 ≤ m),hn] with a ha hn
      have hEq : -(F a)⁻¹ * (F a)⁻¹ * H a =ᶠ[𝓝 (t a)] deriv (F a)⁻¹ := by
        filter_upwards [ha.eventually (by simp),ha.continuousAt.eventually_ne hn] with v hd hn
        rw [(hd.differentiableAt one_ne_zero).hasDerivAt.inv hn |>.deriv]
        simp only [Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,H]
        ring
      change iteratedDeriv k (-(F a)⁻¹ * (F a)⁻¹ * H a) (t a) =
        iteratedDeriv (k+1) (F a)⁻¹ (t a)
      rw [iteratedDeriv_succ']
      exact hEq.iteratedDeriv_eq k

end Jet
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Jet

section -- module Hilbert16.Flags.LogJets



/-! # Polylogarithmic losses for jets -/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y d : β → ℝ} {F G : VPath β} {m k : ℕ}

theorem loss_grows (hx : Tendsto x g atTop) : Tendsto (loss x) g atTop :=
  grows_square (Real.tendsto_log_atTop.comp hx)

theorem loss_mono (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) (hh : x =O[g] y) :
    loss x =O[g] loss y := by
  refine square_bigO ?_
  obtain ⟨c,hc⟩ := hh.bound
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hc, hx.eventually_ge_atTop 1, hy.eventually_ge_atTop (max c 1)]
    with a hh hx hy
  obtain ⟨hc,hy⟩ := max_le_iff.mp hy
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  rw [Real.norm_of_nonneg hx'.le,Real.norm_of_nonneg hy'.le] at hh
  have hp := Real.log_le_log hx' (hh.trans (mul_le_mul_of_nonneg_right hc hy'.le))
  rw [Real.log_mul hy'.ne' hy'.ne'] at hp
  simp only [comp_apply,Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.log_nonneg hy)]
  linarith

theorem loss_small (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    (fun a => loss x a ^ k) =o[g] (fun a => x a ^ ε) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (↑(2*k):ℝ) he).comp_tendsto hx
  exact hh.congr_left fun a => by simp only [comp_apply, loss, square, Real.rpow_natCast, pow_mul]

theorem cost_small (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (k : ℕ) :
    cost x (loss x) k =o[g] (fun a => x a ^ (1+ε)) := by
  refine ((isBigO_refl x g).mul_isLittleO (loss_small hx he k)).congr' .rfl ?_
  filter_upwards [hx.eventually_gt_atTop 0] with a ha
  rw [Real.rpow_add ha,Real.rpow_one]

namespace LogJet

theorem weigh (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hy : Tendsto y g atTop)
    (hxy : x =O[g] y) : LogJet m g t F y :=
  h.mono hxy (loss_mono hx hy hxy)

theorem join (h : LogJet m g t F x) (h' : LogJet m g t G y)
    (hx : Tendsto x g atTop) (hy : Tendsto y g atTop) :
    LogJet m g t (F+G) (x+y) := by
  have hz := hx.atTop_add_atTop hy
  have hl := bigO_of_eventuallyLE hx ((hy.eventually_ge_atTop 0).mono
    fun a h => le_add_of_nonneg_right (a := x a) h)
  have hr := bigO_of_eventuallyLE hy ((hx.eventually_ge_atTop 0).mono
    fun a h => le_add_of_nonneg_left (a := y a) h)
  exact (h.weigh hx hz hl).add (h'.weigh hy hz hr)

theorem of_bounded (h : Jet m g t F 1 1) (hy : Tendsto y g atTop) : LogJet m g t F y :=
  h.mono ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto hy).isBigO
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows hy)).isBigO

theorem small (h : LogJet m g t F x) (hx : Tendsto x g atTop) {ε : ℝ} (he : 0 < ε) (hk : k ≤ m) :
    jet t F k =o[g] (fun a => x a ^ (1+ε)) :=
  (h.bound k hk).trans_isLittleO (cost_small hx he k)

theorem rough (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hk : k ≤ m) :
    jet t F k =O[g] square x := by
  refine (h.small hx one_pos hk).isBigO.congr_right fun a => ?_
  norm_num [square]

theorem exp_size (h : LogJet m g t F x) (hx : Tendsto x g atTop)
    (he : (fun a => Complex.exp (F a (t a))) =O[g] y) :
    Jet m g t (fun a v => Complex.exp (F a v)) y (square x) := by
  refine Jet.exp_of h.smooth (fun k hk hkm => (h.rough hx hkm).trans ?_) he
  refine bigO_of_eventuallyLE (grows_square hx) ?_
  filter_upwards [(grows_square hx).eventually_ge_atTop 1] with a ha
  simpa only [pow_one] using pow_le_pow_right₀ ha hk

theorem exp (h : LogJet m g t F x) (hx : Tendsto x g atTop)
    (he : (fun a => Complex.exp (F a (t a))) =O[g] (Real.exp ∘ x)) :
    LogJet m g t (fun a v => Complex.exp (F a v)) (Real.exp ∘ x) := by
  have heq : loss (Real.exp ∘ x) = square x := by ext; simp [loss,square]
  unfold LogJet
  rw [heq]
  exact h.exp_size hx he

theorem square_bound (h : LogJet m g t F x) (hx : Tendsto x g atTop) :
    LogJet m g t (fun a v => F a v ^ 2) (square x) :=
  h.squared.mono (isBigO_refl _ _) (loss_mono hx (grows_square hx) (littleO_square hx).isBigO)

theorem affine {ι : Type*} [Fintype ι] {c : ι → ℂ} {V : ι → VPath β} {X : ι → β → ℝ}
    (hx : Tendsto x g atTop) (hj : ∀ j, c j ≠ 0 → LogJet m g t (V j) (X j))
    (hg : ∀ j, c j ≠ 0 → Tendsto (X j) g atTop) (hb : ∀ j, c j ≠ 0 → X j =O[g] x)
    (hf : Jet m g t F 1 1) :
    LogJet m g t (fun a v => (∑ j, c j * V j a v) + F a v) x := by
  have hh : LogJet m g t (∑ j, fun a v => c j * V j a v) x := by
    refine Jet.sum fun j _ => ?_
    by_cases h : c j = 0
    · simp only [h,zero_mul]
      exact Jet.zero ..
    exact ((hj j h).weigh (hg _ h) hx (hb _ h)).scaled _
  refine (hh.add (of_bounded hf hx)).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
  simp only [Pi.add_apply,Finset.sum_apply]

end LogJet
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.LogJets

section -- module Hilbert16.Flags.CapJets



/-!
# Jets at a harmonic transition

In reciprocal coordinates the slow and fast terms add. Either the
logarithm of the harmonic gap controls the lower logarithm, or the
small weight of the fast term absorbs any fixed power of it.
-/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {t x y z d : β → ℝ} {F G : VPath β} {m : ℕ}

theorem cap_cost (hx : Tendsto x g atTop) (hz : Tendsto z g atTop)
    (hxy : x ≤ᶠ[g] y) (hy : ∀ᶠ a in g, 3/4*z a ≤ Real.log (y a)) (k : ℕ) :
    cost y⁻¹ (square z) k =O[g] cost x⁻¹ (loss x) k := by
  have hpow := ((isLittleO_pow_exp_pos_mul_atTop (2*k) (by norm_num : (0:ℝ)<3/8)).comp_tendsto
    hz).bound one_pos
  refine IsBigO.of_bound (9^k) ?_
  filter_upwards [hx.eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp hx).eventually_ge_atTop 1,
    hz.eventually_ge_atTop 0, hxy, hy, hpow] with a hx hl hz hxy hy hp
  have hy' := hx.trans_le hxy
  change 1 ≤ Real.log (x a) at hl
  simp only [cost,square,loss,comp_apply,Pi.inv_apply]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_eq_div,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ hy' hx]
  by_cases hh : y a ≤ x a ^ 2
  · have hle := Real.log_le_log hy' hh
    rw [Real.log_pow] at hle
    norm_num only [Nat.cast_ofNat] at hle
    have hz' : z a ≤ 3*Real.log (x a) := by linarith
    have hb : z a ^ 2 ≤ 9 * Real.log (x a)^2 := by nlinarith
    rw [← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hb _) hxy hx.le (by positivity)
  have he : Real.exp (3/8*z a)^2 ≤ y a := by
    rw [pow_two,← Real.exp_add,show 3/8*z a+3/8*z a = 3/4*z a by ring]
    exact (Real.le_log_iff_exp_le hy').mp hy
  change ‖z a^(2*k)‖ ≤ 1*‖Real.exp (3/8*z a)‖ at hp
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,pow_mul] at hp
  have hb : Real.exp (3/8*z a) * x a ≤ y a := by
    nlinarith only [he,not_le.mp hh,sq_nonneg (Real.exp (3/8*z a)-x a)]
  refine ((mul_le_mul_of_nonneg_right hp hx.le).trans hb).trans ?_
  apply le_mul_of_one_le_left hy'.le
  rw [← mul_pow]
  exact one_le_pow₀ (by nlinarith)

theorem inv_cost {x y : β → ℝ} (hx : Tendsto x g atTop) (hle : x ≤ᶠ[g] y) :
    y⁻¹ =O[g] x⁻¹ := by
  refine IsBigO.of_bound' ?_
  filter_upwards [hx.eventually_gt_atTop 0,hle] with a ha hb
  have hc := ha.trans_le hb
  simp only [Pi.inv_apply, norm_inv, Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hc.le]
  exact inv_anti₀ ha hb

theorem size_times_inv (x : β → ℝ) (g : Filter β) :
    (x*x⁻¹) =O[g] (1 : β → ℝ) := by
  refine IsBigO.of_bound' (Eventually.of_forall fun a => ?_)
  by_cases hx : x a = 0 <;> simp [hx]

theorem Jet.reciprocal (h : Jet m g t F x d) (hx : Tendsto x g atTop)
    (he : ∀ᶠ a in g, x a / 2 ≤ ‖F a (t a)‖) : Jet m g t F⁻¹ x⁻¹ d := by
  have hh := (hx.eventually_gt_atTop 0).and he
  have hn := hh.mono fun _ h => norm_pos_iff.mp ((half_pos h.1).trans_le h.2)
  refine h.inv hn (IsBigO.of_bound 2 ?_) (by rw [mul_comm]; exact size_times_inv x g)
  filter_upwards [hh] with a ha
  simp only [Pi.inv_apply,norm_inv,Real.norm_of_nonneg ha.1.le]
  exact (inv_anti₀ (half_pos ha.1) ha.2).trans_eq (by ring)

private theorem inv_sum {X Y : ℂ} (hx : X ≠ 0) (hy : Y ≠ 0) :
    X⁻¹ + Y⁻¹ = (X+Y)/(X*Y) := by field_simp; ring

theorem LogJet.cap {h : β → ℝ} (hf : Jet m g t F x 1) (hg : Jet m g t G y (square z))
    (hh : Tendsto h g atTop) (hz : Tendsto z g atTop) (hx : h ≤ᶠ[g] x) (hy : h ≤ᶠ[g] y)
    (hfloor : ∀ᶠ a in g, 3/4*z a ≤ Real.log (y a))
    (hF : ∀ᶠ a in g, x a/2 ≤ ‖F a (t a)‖) (hG : ∀ᶠ a in g, y a/2 ≤ ‖G a (t a)‖)
    (hden : ∀ᶠ a in g, F a (t a) + G a (t a) ≠ 0)
    (hsize : (fun a => Vertical.parallel F G a (t a)) =O[g] h) :
    LogJet m g t (Vertical.parallel F G) h := by
  have hx' := tendsto_atTop_mono' _ hx hh
  have hy' := tendsto_atTop_mono' _ hy hh
  have hi := (hf.reciprocal hx' hF).mono (inv_cost hh hx)
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows hh)).isBigO
  have hj := hg.reciprocal hy' hG
  have hj' : Jet m g t G⁻¹ h⁻¹ (loss h) :=
    ⟨hj.smooth,fun k hk => (hj.bound k hk).trans (cap_cost hh hz hy hfloor k)⟩
  have hpos : ∀ᶠ a in g, F a (t a) ≠ 0 ∧ G a (t a) ≠ 0 := by
    filter_upwards [hx'.eventually_gt_atTop 0,hy'.eventually_gt_atTop 0,hF,hG] with a hx hy hF hG
    exact ⟨norm_pos_iff.mp ((half_pos hx).trans_le hF),norm_pos_iff.mp ((half_pos hy).trans_le hG)⟩
  let Q := F⁻¹ + G⁻¹
  have hn : ∀ᶠ a in g, Q a (t a) ≠ 0 := by
    filter_upwards [hpos,hden] with a ha hb
    simp only [Q,Pi.add_apply,Pi.inv_apply,inv_sum ha.1 ha.2]
    exact div_ne_zero hb (mul_ne_zero ha.1 ha.2)
  have he : ∀ᶠ a in g, Vertical.parallel F G a =ᶠ[𝓝 (t a)] Q⁻¹ a := by
    filter_upwards [hpos,hf.smooth,hg.smooth] with a ha hf hg
    filter_upwards [hf.continuousAt.eventually_ne ha.1,hg.continuousAt.eventually_ne ha.2]
      with v hf hg
    simp only [Vertical.parallel,Q,Pi.add_apply,Pi.inv_apply,inv_sum hf hg,inv_div]
  have hs : (fun a => (Q a (t a))⁻¹) =O[g] h :=
    hsize.congr' (he.mono fun _ ha => ha.eq_of_nhds) .rfl
  exact ((hi.add hj').inv hn hs (size_times_inv h g)).congr he

end Hilbert16.Flags
end
end -- module Hilbert16.Flags.CapJets

section -- module Hilbert16.Flags.Phase



/-!
# Relative phases and nesting

The common vertical coordinate cancels from the comparison. The
constants are absolute even when two rates are asymptotically equal.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

theorem signed_sub (v t u : ℝ) : signed v (t-u) = signed v t - signed v u := by
  unfold signed
  split <;> ring

theorem signed_eq_abs {v t : ℝ} (h : 0 ≤ signed v t) : signed v t = |t| := by
  by_cases hv : 0 ≤ v
  · simp only [signed, hv, ↓reduceIte] at h ⊢
    exact (abs_of_nonneg h).symm
  simp only [signed, hv, ↓reduceIte] at h ⊢
  exact (abs_of_nonpos (neg_nonneg.mp h)).symm

theorem Vertical.phase_error (h : Vertical g w F x d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in slab g w, |(sample F p).im - p.2 * d p.1| ≤ ε * (|p.2| * d p.1) := by
  filter_upwards [h.displacement.bound he, slab_fst.eventually h.pos] with p hp hd
  have hh := (Complex.abs_im_le_norm _).trans hp
  simpa [base, offset, abs_of_pos hd, Real.norm_of_nonneg hd.le] using hh

theorem Vertical.phase_size (h : Vertical g w F x d) :
    ∀ᶠ p in slab g w, 0 ≤ signed p.2 (sample F p).im ∧
      |p.2| * d p.1 / 2 ≤ signed p.2 (sample F p).im ∧
      signed p.2 (sample F p).im ≤ 2 * (|p.2| * d p.1) := by
  filter_upwards [h.phase_error (by norm_num : (0:ℝ)<1/2), slab_fst.eventually h.pos]
    with p hp hd
  rw [abs_le] at hp
  have hh := mul_nonneg (abs_nonneg p.2) hd.le
  by_cases hv : 0 ≤ p.2
  · simp only [signed, hv, ↓reduceIte, abs_of_nonneg hv] at hp hh ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  simp only [signed, hv, ↓reduceIte, abs_of_neg (lt_of_not_ge hv)] at hp hh ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

theorem phaseComparison {θ φ D d v : ℝ} (hd : 0 ≤ d) (hle : d ≤ D)
    (hv : 0 ≤ v) (ht : |θ| ≤ Real.pi/2)
    (hθ : v*D/2 ≤ |θ| ∧ |θ| ≤ 2*(v*D))
    (hgap : v*(D-d)/2 ≤ |θ|-|φ| ∧ |θ|-|φ| ≤ 2*(v*(D-d))) :
    PhaseComparison θ φ D d := by
  have hD := hd.trans hle
  have hp : |φ| ≤ |θ| := sub_nonneg.mp
    ((div_nonneg (mul_nonneg hv (sub_nonneg.mpr hle)) two_pos.le).trans hgap.1)
  have ht' := cos_right_angle (abs_nonneg θ) ht
  have hp' := cos_right_angle (abs_nonneg φ) (hp.trans ht)
  rw [Real.cos_abs] at ht' hp'
  have htc : 0 ≤ Real.cos θ := by linarith
  have hDθ := mul_nonneg hD htc
  refine ⟨hp, ?_, ?_⟩
  · by_cases hsmall : |θ| ≤ Real.pi/4
    · have hh : (1:ℝ)/4 ≤ Real.cos φ := by linarith [Real.two_le_pi]
      linarith only [mul_le_mul_of_nonneg_left hh hD,
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hD, hd, hD]
    have hh : (1:ℝ)/4 ≤ v*D := by linarith [Real.two_le_pi]
    have hc : Real.cos θ + v*(D-d)/2 ≤ 2*Real.cos φ := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hD,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hle), hDθ]
  · have hh : v*D ≤ 4 := by linarith [Real.pi_le_four]
    have hc : Real.cos φ ≤ 2*Real.cos θ + 2*(v*(D-d)) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hc hD,
      mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hle), hDθ]

theorem PhaseComparison.small {θ φ D d : ℝ} (h : PhaseComparison θ φ D d)
    (he : |θ| ≤ Real.pi/4) : Real.sqrt 2 / 2 ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_four, ← Real.cos_abs φ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (h.le.trans he)

theorem PhaseComparison.nesting {θ φ D d : ℝ} (h : PhaseComparison θ φ D d)
    (ht : |θ| ≤ Real.pi/2) (hd : 0 < d) (hle : d < D) :
    min d (D-d) ≤ 32 * (d * Real.cos φ) := by
  have hh : 0 ≤ Real.cos θ := by
    rw [← Real.cos_abs]
    exact (div_nonneg (sub_nonneg.mpr ht) two_pos.le).trans (cos_right_angle (abs_nonneg _) ht).1
  have hD := hd.trans hle
  have hc : D-d ≤ 16*D*Real.cos φ := by linarith [mul_nonneg hD.le hh, h.lower]
  have hcp : 0 < Real.cos φ := pos_of_mul_pos_right ((sub_pos.mpr hle).trans_le hc) (by positivity)
  by_cases he : d ≤ D/2
  · have h1 : 1 ≤ 32*Real.cos φ := by
      apply le_of_mul_le_mul_left _ hD
      linarith
    exact (min_le_left ..).trans (by linarith [mul_le_mul_of_nonneg_left h1 hd.le])
  exact (min_le_right ..).trans (by nlinarith only [hc, not_le.mp he, hcp])

namespace Layout.Ray

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} (R : L.Ray g)

omit [l.NeBot] in
theorem in_sector : ∀ᶠ p in R.sector w i, |R.angle i p| ≤ Real.pi/2 :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

variable {R}

namespace Smooth

variable (h : R.Smooth)
include h

/-- Lemma 4.22, in a form requiring no division by the rate gap. -/
theorem relative_phase (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, PhaseComparison (R.angle i p) (R.angle j p) (R.D i p.1) (R.D j p.1) := by
  have hi := h.angular i hw hb
  have hj' := h.angular j (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
  have he := hi.gaps j hj
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hi.value.phase_size, hj'.value.phase_size, he.phase_size,
    slab_fst.eventually hj'.value.pos, slab_fst.eventually he.pos] with p hi hj he hd hg ht
  have hs : signed p.2 (R.angle i p) = |R.angle i p| := signed_eq_abs hi.1
  rw [signed_eq_abs hi.1] at hi
  simp only [sample, Pi.sub_apply, Complex.sub_im, signed_sub] at he
  change _ ∧ _ ≤ signed p.2 (R.angle i p) - signed p.2 (R.angle j p) ∧
    signed p.2 (R.angle i p) - signed p.2 (R.angle j p) ≤ _ at he
  rw [hs, show signed p.2 (R.angle j p) = _ from signed_eq_abs hj.1] at he
  exact phaseComparison hd.le (sub_pos.mp hg).le (abs_nonneg p.2) ht hi.2 he.2

theorem sector_le (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.sector w i ≤ R.sector w j := by
  refine le_inf inf_le_left (le_principal_iff.mpr ?_)
  filter_upwards [R.in_sector, h.relative_phase hj hw hb] with p hp hc
  exact hc.le.trans hp

/-- Proposition 4.23(iv) on the whole first sector. -/
theorem nesting (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    Tendsto (fun p => R.D j p.1 * Real.cos (R.angle j p)) (R.sector w i) atTop := by
  have hf : Tendsto Prod.fst (R.sector w i) g := slab_fst.mono_left inf_le_left
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [R.in_sector, h.relative_phase hj hw hb,
    hf.eventually ((h.D_grows j).eventually_gt_atTop (max 0 (32*M))),
    hf.eventually ((h.D_gap_grows hj).eventually_gt_atTop (max 0 (32*M)))] with p hp hc hd he
  obtain ⟨hd,hd'⟩ := max_lt_iff.mp hd
  obtain ⟨he,he'⟩ := max_lt_iff.mp he
  have hh := (le_min hd'.le he'.le).trans (hc.nesting hp hd (sub_pos.mp he))
  linarith

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Phase

section -- module Hilbert16.Flags.Buffer



/-!
# Ordering of the real parts of the scales

Inside the good contour the rate gap times the smaller scale
is negligible. Nesting gives the same estimate between any two
smaller scales throughout the first sector of the top scale.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem PhaseComparison.ratio {θ φ D d ε : ℝ} (h : PhaseComparison θ φ D d)
    (he : 0 < ε) (hd : 0 < D) (hh : d ≤ D) (ht : ε ≤ D*Real.cos θ) :
    Real.cos φ ≤ 8*(1 + (D-d)/ε)*Real.cos θ := by
  have hi : D-d ≤ (D-d)/ε*(D*Real.cos θ) := by
    calc
      D-d = (D-d)/ε * ε := (div_mul_cancel₀ _ he.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [hi, h.upper]

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i j k : Fin (n+1)} {w : β → ℝ} {ε : ℝ} (R : L.Ray g)

public def V (i : Fin (n+1)) (a : β) := R.Z i a / R.D i a

public def contour (w : β → ℝ) (i : Fin (n+1)) (ε : ℝ) :=
  R.sector w i ⊓ 𝓟 {p | R.D i p.1 * Real.cos (R.angle i p) = ε}

theorem contour_le_inside : R.contour w i ε ≤ R.inside w i ε :=
  inf_le_inf_left _ (principal_mono.mpr fun _ h => h.ge)

theorem in_inside : ∀ᶠ p in R.inside w i ε, ε ≤ R.D i p.1 * Real.cos (R.angle i p) :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem on_contour : ∀ᶠ p in R.contour w i ε, R.D i p.1 * Real.cos (R.angle i p) = ε :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)

theorem Z_pos (i : Fin (n+1)) (a : β) : 0 < R.Z i a := Real.exp_pos _

theorem realZ_eq (i : Fin (n+1)) (p : β × ℝ) :
    R.realZ i p = ‖sample (R.cZ i) p‖ * Real.cos (R.angle i p) := by
  simp only [realZ, cZ, sample, Complex.norm_exp, Complex.exp_re, angle]

theorem sector_fst : Tendsto Prod.fst (R.sector w i) g := slab_fst.mono_left inf_le_left

theorem inside_fst : Tendsto Prod.fst (R.inside w i ε) g := R.sector_fst.mono_left inf_le_left

theorem cos_nonneg : ∀ᶠ p in R.sector w i, 0 ≤ Real.cos (R.angle i p) :=
  R.in_sector.mono fun _ hp => Real.cos_nonneg_of_mem_Icc (abs_le.mp hp)

theorem realZ_nonneg : ∀ᶠ p in R.sector w i, 0 ≤ R.realZ i p := by
  filter_upwards [R.cos_nonneg] with p hp
  rw [R.realZ_eq]
  positivity

variable {R}
namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem sector_le_inside (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ε : ℝ) : R.sector w i ≤ R.inside w j ε :=
  le_inf (h.sector_le hj hw hb) (le_principal_iff.mpr ((h.nesting hj hw hb).eventually_ge_atTop ε))

theorem amplitude (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, R.Z i p.1 / 2 ≤ ‖sample (R.cZ i) p‖ ∧
      ‖sample (R.cZ i) p‖ ≤ 2 * R.Z i p.1 := by
  have hr := (h.angular _ hw hb).value.exp_norm_ratio hw
  filter_upwards [hr.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1) one_lt_two)]
    with p hp
  change 1/2 ≤ ‖sample (R.cZ i) p‖ / R.Z i p.1 ∧ _ at hp
  exact ⟨by linarith only [(le_div_iff₀ (R.Z_pos _ _)).mp hp.1],
    (div_le_iff₀ (R.Z_pos _ _)).mp hp.2⟩

theorem realZ_bounds (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, R.Z i p.1 / 2 * Real.cos (R.angle i p) ≤ R.realZ i p ∧
      R.realZ i p ≤ 2 * R.Z i p.1 * Real.cos (R.angle i p) := by
  filter_upwards [(h.amplitude hw hb).filter_mono inf_le_left, R.cos_nonneg] with p hp hc
  rw [R.realZ_eq]
  exact ⟨mul_le_mul_of_nonneg_right hp.1 hc, mul_le_mul_of_nonneg_right hp.2 hc⟩

theorem inside_lower (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.inside w i ε, ε/2 * R.V i p.1 ≤ R.realZ i p := by
  filter_upwards [R.in_inside, (h.realZ_bounds hw hb).filter_mono inf_le_left,
    R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0)] with p hp hc hd
  refine le_trans ?_ hc.1
  have hh := mul_le_mul_of_nonneg_left hp (R.Z_pos i p.1).le
  unfold V
  field_simp
  nlinarith only [hh]

theorem V_grows (i : Fin (n+1)) : Tendsto (R.V i) g atTop := by
  refine tendsto_atTop.mpr fun C => ?_
  have he := ((h.rates i).logRate.rate_lt_exp.const_mul_left C).bound one_pos
  filter_upwards [he, (h.D_grows i).eventually_gt_atTop 0] with a he hd
  apply (le_div_iff₀ hd).mpr
  change ‖C * R.D i a‖ ≤ 1 * ‖R.Z i a‖ at he
  rw [one_mul, Real.norm_of_nonneg (R.Z_pos _ _).le] at he
  exact (le_abs_self _).trans he

theorem gap_scale_small (hj : j < i) (ε : ℝ) :
    (fun a => (1 + (R.D i a-R.D j a)/ε)*R.Z j a) =o[g] R.Z i := by
  have he := ((h.rates i).gaps _ hj).rate_lt_exp
  have hh : (fun a => (R.D i a - R.D j a)*R.Z j a) =o[g] R.Z i := by
    refine (he.mul_isBigO (isBigO_refl (R.Z j) g)).congr_right fun a => ?_
    simp only [Z, comp_apply, Pi.sub_apply, ← Real.exp_add, sub_add_cancel]
  refine ((R.Z_separated hj).add (hh.const_mul_left ε⁻¹)).congr_left fun a => ?_
  ring

theorem inside_order (hj : j < i) (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ j =o[R.inside w i ε] R.realZ i := by
  have hm : R.inside w i ε ≤ R.sector w j := inf_le_left.trans (h.sector_le hj hw hb)
  have hi := h.realZ_bounds hw hb
  have hj' := h.realZ_bounds (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
  refine isLittleO_iff.mpr fun c hc => ?_
  have hx := (h.gap_scale_small hj ε).bound (by positivity : 0 < c/32)
  filter_upwards [hi.filter_mono inf_le_left, hj'.filter_mono hm, R.in_inside,
    R.cos_nonneg.filter_mono inf_le_left, R.realZ_nonneg.filter_mono hm,
    (h.relative_phase hj hw hb).filter_mono inf_le_left, R.inside_fst.eventually hx,
    R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0),
    R.inside_fst.eventually ((h.D_gap_grows hj).eventually_ge_atTop 0)]
    with p hi hj hp ht hj0 hcomp hsmall hd hgap
  have hjp := R.Z_pos j p.1
  have hip := R.Z_pos i p.1
  change 0 ≤ R.D i p.1 - R.D j p.1 at hgap
  have hc' := hcomp.ratio he hd (sub_nonneg.mp hgap) hp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hip.le] at hsmall
  have hip' : 0 ≤ R.realZ i p := (mul_nonneg (half_pos hip).le ht).trans hi.1
  rw [Real.norm_of_nonneg hj0, Real.norm_of_nonneg hip']
  nlinarith only [mul_le_mul_of_nonneg_left hc' hjp.le,
    mul_le_mul_of_nonneg_right hsmall ht, hj.2, mul_le_mul_of_nonneg_left hi.1 hc.le]

/-- Proposition 4.23(iii), throughout the full first sector. -/
theorem later_order (hj : j < i) (hk : k < j) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ k =o[R.sector w i] R.realZ j :=
  (h.inside_order hk one_pos (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).mono
    (h.sector_le_inside hj hw hb 1)

/-- Polynomial buffer for every smaller scale, also at the right angle. -/
theorem later_buffer (hj : j < i) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, R.Z j p.1 / R.F j p.1 ^ 2 ≤ R.realZ j p := by
  have hh := (h.inside_lower (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).filter_mono
    (h.sector_le_inside hj hw hb 2)
  filter_upwards [hh, R.sector_fst.eventually ((h.D_grows j).eventually_gt_atTop 0),
    R.sector_fst.eventually ((h.rates j).logRate.upper.bound one_pos)] with p hp hd he
  rw [div_self two_ne_zero, one_mul] at hp
  rw [Real.norm_of_nonneg hd.le, one_mul, Real.norm_of_nonneg (sq_nonneg _)] at he
  exact (div_le_div_of_nonneg_left (R.Z_pos _ _).le hd he).trans hp

/-- Proposition 4.23(v). -/
theorem contour_ratio (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    Tendsto (fun p => R.realZ i p / R.V i p.1) (R.contour w i ε) (𝓝 ε) := by
  have hm : R.contour w i ε ≤ slab g w := inf_le_left.trans inf_le_left
  have hr := (((h.angular _ hw hb).value.exp_norm_ratio hw).mono_left hm).mul_const ε
  rw [one_mul] at hr
  refine hr.congr' ?_
  filter_upwards [R.on_contour] with p hp
  rw [R.realZ_eq, ← hp, V]
  change ‖sample (R.cZ i) p‖ / R.Z i p.1 * _ = _
  rw [div_div_eq_mul_div]
  ring

theorem contour_order (hj : j < i) (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    R.realZ j =o[R.contour w i ε] (R.V i ∘ Prod.fst) := by
  have hm : R.contour w i ε ≤ R.sector w i := inf_le_left
  refine ((h.inside_order hj he hw hb).mono R.contour_le_inside).trans_isBigO
    (IsBigO.of_bound (2*ε) ?_)
  filter_upwards [(h.realZ_bounds hw hb).filter_mono hm, R.on_contour,
    R.realZ_nonneg.filter_mono hm, (R.sector_fst.mono_left hm).eventually
    ((h.D_grows i).eventually_gt_atTop 0)] with p hp he hn hd
  rw [comp_apply, Real.norm_of_nonneg hn, V, Real.norm_of_nonneg (div_pos (R.Z_pos _ _) hd).le]
  refine hp.2.trans_eq ?_
  rw [← he]
  field_simp

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Buffer

section -- module Hilbert16.Flags.Correction



/-!
# Uniform side corrections

Real exponents are allowed to vary in a fixed interval. We compare
two exponents by the Lipschitz bound for cosine and the tangent
inequality for the exponential, avoiding differentiation in the exponent.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem correction_eq (K : ℝ) {z : ℂ} (hz : z ≠ 0) :
    correction K z = Complex.exp z / z ^ (K : ℂ) := by
  rw [correction, Complex.exp_sub, Complex.cpow_def_of_ne_zero hz, mul_comm]

theorem correction_analytic {z : ℂ} (hz : 0 < z.re) (K : ℝ) :
    AnalyticAt ℂ (correction K) z :=
  (analyticAt_id.sub (analyticAt_const.mul (analyticAt_clog (Or.inl hz)))).cexp

theorem correction_deriv {v : ℝ} {F : ℝ → ℂ} {H : ℂ} (hf : HasDerivAt F H v)
    (hz : 0 < (F v).re) (K : ℝ) :
    HasDerivAt (fun t => correction K (F t))
      (correction K (F v) * (1 - K / F v) * H) v := by
  have h := (hf.sub ((hf.clog_real (Or.inl hz)).const_mul (K:ℂ))).cexp
  convert h using 1 <;> simp only [correction, Pi.sub_apply]
  ring

theorem norm_correction (K : ℝ) {z : ℂ} (hz : 0 < ‖z‖) :
    ‖correction K z‖ = ‖Complex.exp z‖ / ‖z‖^K := by
  simp [correction, Complex.norm_exp, Complex.log_re, Real.rpow_def_of_pos hz,
    Real.exp_sub, mul_comm]

theorem re_correction (K : ℝ) (z : ℂ) :
    (correction K z).re = ‖correction K z‖ * Real.cos (z.im - K*z.arg) := by
  simp [correction, Complex.norm_exp, Complex.exp_re, Complex.log_im]

/-- Quantitative positivity up to and including the vertical direction. -/
theorem shifted_cosine {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K : ℝ} (hk : 2 ≤ K) (hs : 2*K ≤ ‖z‖) :
    |z.arg| ≤ Real.cos (z.im-K*z.arg) ∧ 1 ≤ 2*‖z‖*Real.cos (z.im-K*z.arg) := by
  have hn : 0 < ‖z‖ := by linarith
  have ha := Complex.abs_arg_le_pi_div_two_iff.mpr hz.le
  have hsin : |Real.sin z.arg| = |z.im| / ‖z‖ := by rw [Complex.sin_arg, abs_div, abs_of_pos hn]
  have hlo : |z.im| ≤ |z.arg| * ‖z‖ := by
    rw [← div_le_iff₀ hn, ← hsin]
    exact Real.abs_sin_le_abs
  have hhi : |z.arg| * ‖z‖ ≤ 2 * |z.im| := by
    have hh : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    have hp := (mul_le_mul_of_nonneg_right hh (abs_nonneg z.arg)).trans (Real.mul_abs_le_abs_sin ha)
    rw [hsin, le_div_iff₀ hn] at hp
    linarith
  have hK : 0 ≤ K*|z.arg| := mul_nonneg (by linarith) (abs_nonneg _)
  have hle : K*|z.arg| ≤ |z.im| := by
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.arg)]
  have he : Real.cos (z.im-K*z.arg) = Real.cos (|z.im|-K*|z.arg|) := by
    by_cases h : 0 ≤ z.im
    · rw [abs_of_nonneg h, abs_of_nonneg (Complex.arg_nonneg_iff.mpr h)]
    rw [abs_of_neg (not_le.mp h), abs_of_neg (Complex.arg_neg_iff.mpr (not_le.mp h)),
      show -z.im - K*(-z.arg) = -(z.im-K*z.arg) by ring, Real.cos_neg]
  have hc := (cos_right_angle (sub_nonneg.mpr hle) ((sub_le_self _ hK).trans ht)).1
  rw [← he] at hc
  have hu : |z.arg| ≤ Real.cos (z.im-K*z.arg) := by
    linarith [mul_le_mul_of_nonneg_right hk (abs_nonneg z.arg)]
  refine ⟨hu, ?_⟩
  by_cases he : 1/2 ≤ |z.im|
  · linarith [mul_le_mul_of_nonneg_right hu hn.le]
  have hcos : 1/4 ≤ Real.cos (z.im-K*z.arg) := by linarith [Real.two_le_pi]
  linarith [mul_le_mul_of_nonneg_left hcos hn.le]

theorem correction_lower {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K : ℝ} (hk : 2 ≤ K) (hs : 2*K ≤ ‖z‖) :
    ‖Complex.exp z‖ / (2*‖z‖^(K+1)) ≤ (correction K z).re := by
  have hn : 0 < ‖z‖ := by linarith
  have hh := (shifted_cosine hz ht hk hs).2
  have hp : 0 < ‖z‖ ^ K := Real.rpow_pos_of_pos hn K
  rw [re_correction, norm_correction K hn, Real.rpow_add hn, Real.rpow_one]
  field_simp
  exact hh

theorem correction_compare {z : ℂ} (hz : 0 < z.re) (ht : |z.im| ≤ Real.pi/2)
    {K K' : ℝ} (hk : 2 ≤ K) (hle : K ≤ K') (hs : 2*K' ≤ ‖z‖) (hl : 2 ≤ Real.log ‖z‖) :
    (1+2*(K'-K)) * (correction K' z).re ≤ (1+(K'-K)) * (correction K z).re := by
  have hn : 0 < ‖z‖ := by linarith
  have hδ := sub_nonneg.mpr hle
  have hbase := (shifted_cosine hz ht hk (by linarith)).1
  have hc : Real.cos (z.im-K'*z.arg) ≤ (1+(K'-K))*Real.cos (z.im-K*z.arg) := by
    have hh := Real.abs_cos_sub_cos_le (z.im-K'*z.arg) (z.im-K*z.arg)
    rw [show z.im-K'*z.arg-(z.im-K*z.arg) = -(K'-K)*z.arg by ring,
      abs_mul, abs_neg, abs_of_nonneg hδ] at hh
    linarith only [le_of_abs_le hh, mul_le_mul_of_nonneg_left hbase hδ]
  have hp : (1+2*(K'-K)) * ‖z‖^K ≤ ‖z‖^K' := by
    have he : 1+2*(K'-K) ≤ ‖z‖^(K'-K) := by
      rw [Real.rpow_def_of_pos hn]
      linarith [Real.add_one_le_exp (Real.log ‖z‖ * (K'-K)), mul_le_mul_of_nonneg_right hl hδ]
    calc
      _ ≤ ‖z‖^(K'-K) * ‖z‖^K := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by rw [← Real.rpow_add hn, sub_add_cancel]
  have hh : (1+2*(K'-K)) * ‖correction K' z‖ ≤ ‖correction K z‖ := by
    rw [norm_correction _ hn, norm_correction _ hn]
    field_simp
    exact hp
  have hc' : 0 ≤ Real.cos (z.im-K'*z.arg) :=
    (abs_nonneg _).trans (shifted_cosine hz ht (hk.trans hle) hs).1
  rw [re_correction, re_correction]
  linarith only [mul_le_mul_of_nonneg_right hh hc',
    mul_le_mul_of_nonneg_left hc (norm_nonneg (correction K z))]

theorem Vertical.norm_bounds {β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}
    (h : Vertical g w F x d) (hx : Tendsto x g atTop) (hw : Width g w d) (M : ℝ) :
    ∀ᶠ p in slab g w, M ≤ (sample F p).re ∧ x p.1/2 ≤ ‖sample F p‖ ∧ ‖sample F p‖ ≤ 2*x p.1 := by
  obtain ⟨C,hC⟩ := ((h.displacement_bigO.trans (offset_bound d)).trans
    (hw.comp_tendsto slab_fst)).bound
  filter_upwards [hC, slab_fst.eventually (hx.eventually_ge_atTop (max (2*|C|) (M+C)))]
    with p hp hx
  change ‖sample F p - base x p‖ ≤ C*‖(1:ℝ)‖ at hp
  rw [norm_one, mul_one] at hp
  have hh := (Complex.abs_re_le_norm _).trans hp
  simp only [Complex.sub_re, base, Complex.ofReal_re, abs_le] at hh
  have hl : (sample F p).re ≤ ‖sample F p‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  obtain ⟨hx,hx'⟩ := max_le_iff.mp hx
  have hx0 : 0 ≤ x p.1 := by linarith [abs_nonneg C]
  have hu := (norm_sub_norm_le (sample F p) (base x p)).trans hp
  simp only [base, Complex.norm_real, Real.norm_of_nonneg hx0] at hu
  exact ⟨by linarith, by linarith [le_abs_self C], by linarith [le_abs_self C]⟩

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {i : Fin (n+1)} {w : β → ℝ} (R : L.Ray g)

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem correction_upper (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, ∀ K : ℝ, 2 ≤ K →
      ‖sample (R.corr i K) p‖ ≤ 8*R.Z i p.1 / R.F i p.1^2 := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh, h.amplitude hw hb, slab_fst.eventually ((R.grows i).1.eventually_ge_atTop 2)]
    with p hp ha hf K hk
  let z := sample (R.P i) p
  have hn : 1 ≤ ‖z‖ := (by linarith : 1 ≤ R.F i p.1/2).trans hp.2.1
  have hpow : (R.F i p.1/2)^2 ≤ ‖z‖^K := by
    calc
      _ ≤ ‖z‖^2 := pow_le_pow_left₀ (by linarith) hp.2.1 _
      _ = ‖z‖^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ ‖z‖^K := Real.rpow_le_rpow_of_exponent_le hn hk
  change ‖correction K z‖ ≤ _
  rw [norm_correction _ (zero_lt_one.trans_le hn)]
  calc
    _ ≤ (2*R.Z i p.1)/(R.F i p.1/2)^2 := div_le_div₀ (by exact mul_nonneg two_pos.le (R.Z_pos _ _).le)
      ha.2 (by positivity) hpow
    _ = _ := by ring

theorem correction_buffer (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U,
      0 < R.margin i U p.1 ∧ R.margin i U p.1 ≤ (sample (R.corr i K) p).re := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh.filter_mono inf_le_left, (h.amplitude hw hb).filter_mono inf_le_left,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop (4*U)), R.in_sector]
    with p hp ha hf ht K hk
  let z := sample (R.P i) p
  have hz : 0 < z.re := zero_lt_one.trans_le hp.1
  have hs : 2*K ≤ ‖z‖ := (by linarith [hk.2] : 2*K ≤ R.F i p.1/2).trans hp.2.1
  have hn : 1 ≤ ‖z‖ := (by linarith [hk.1] : 1 ≤ 2*K).trans hs
  have hf' : 1 ≤ 2*R.F i p.1 := hn.trans hp.2.2
  have hpow : ‖z‖^(K+1) ≤ (2*R.F i p.1)^(U+1) :=
    (Real.rpow_le_rpow (norm_nonneg z) hp.2.2 (by linarith [hk.1])).trans
      (Real.rpow_le_rpow_of_exponent_le hf' (by linarith [hk.2]))
  have he := R.Z_pos i p.1
  unfold margin
  refine ⟨by positivity, ?_⟩
  calc
    _ = (R.Z i p.1 / 2) / (2*(2*R.F i p.1)^(U+1)) := by ring
    _ ≤ ‖Complex.exp z‖ / (2*‖z‖^(K+1)) :=
      div_le_div₀ (norm_nonneg _) ha.1 (by positivity) (by linarith)
    _ ≤ _ := correction_lower hz ht hk.1 hs

theorem correction_drop (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K K' : ℝ, 2 ≤ K → K ≤ K' → K' ≤ U →
      (K'-K) / (1+2*(K'-K)) * (sample (R.corr i K) p).re ≤
        (sample (R.corr i K) p).re - (sample (R.corr i K') p).re := by
  have hh := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hh.filter_mono inf_le_left, R.in_sector,
    R.sector_fst.eventually ((R.grows i).1.eventually_ge_atTop (max (4*U) (2*Real.exp 2)))]
    with p hp ht hf K K' hk hle hu
  let z := sample (R.P i) p
  obtain ⟨hf,hf'⟩ := max_le_iff.mp hf
  have hz : 0 < z.re := zero_lt_one.trans_le hp.1
  have hs : 2*K' ≤ ‖z‖ := (by linarith : 2*K' ≤ R.F i p.1/2).trans hp.2.1
  have he : Real.exp 2 ≤ ‖z‖ := (by linarith : Real.exp 2 ≤ R.F i p.1/2).trans hp.2.1
  have hc := correction_compare hz ht hk hle hs
    ((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he)
  change (K'-K) / (1+2*(K'-K)) * (correction K z).re ≤ (correction K z).re - (correction K' z).re
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith only [hc]

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Correction

section -- module Hilbert16.Flags.Side



/-!
# The buffered side function

Its real part has opposite signs on the good contour and at
the right angle. Its positive locus in the sector has a common
buffer for a whole range of exponents.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

theorem sideFn_analytic {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {s : ℂ}
    (ha : ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) s) (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    AnalyticAt ℂ (L.sideFn a b i A K) s := by
  have hi := ha i le_rfl
  exact (hi.cexp.sub (analyticAt_const.mul (Finset.analyticAt_fun_sum _
    (fun j hj => (ha j (Finset.mem_Iio.mp hj).le).cexp)))).sub ((correction_analytic hp K).comp hi)

namespace Ray

variable {L} {g : Filter β} {i j : Fin (n+1)} {w : β → ℝ} {ε A U : ℝ} (R : L.Ray g)

theorem side_eq (i : Fin (n+1)) (A K : ℝ) :
    R.side i A K = R.cZ i - R.later i A - R.corr i K := rfl

theorem later_re (i : Fin (n+1)) (A : ℝ) (p : β × ℝ) :
    (sample (R.later i A) p).re = A * ∑ j ∈ Finset.Iio i, R.realZ j p := by
  simp [sample, later, realZ]

theorem side_re (i : Fin (n+1)) (A K : ℝ) (p : β × ℝ) :
    (sample (R.side i A K) p).re =
      R.realZ i p - (sample (R.later i A) p).re - (sample (R.corr i K) p).re := rfl

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem later_nonneg (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, ∀ j < i, 0 ≤ R.realZ j p := by
  refine eventually_all.mpr fun j => ?_
  by_cases hj : j < i
  · exact (R.realZ_nonneg.filter_mono (h.sector_le hj hw hb)).mono fun _ hr _ => hr
  exact Eventually.of_forall fun _ he => (hj he).elim

theorem later_sum_nonneg (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in R.sector w i, 0 ≤ ∑ j ∈ Finset.Iio i, R.realZ j p :=
  (h.later_nonneg hw hb).mono fun _ he => Finset.sum_nonneg fun _ hj => he _ (Finset.mem_Iio.mp hj)

theorem later_small (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    (fun p => (sample (R.later i A) p).re) =o[R.inside w i ε] R.realZ i := by
  have hr : (∑ j ∈ Finset.Iio i, R.realZ j) =o[R.inside w i ε] R.realZ i :=
    IsLittleO.sum (fun _ hj => h.inside_order (Finset.mem_Iio.mp hj) he hw hb)
  refine (hr.const_mul_left A).congr_left fun p => ?_
  rw [R.later_re, Finset.sum_apply]

theorem correction_small (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in R.inside w i ε, ∀ K : ℝ, 2 ≤ K →
      ‖sample (R.corr i K) p‖ ≤ δ * R.realZ i p := by
  have hm : R.inside w i ε ≤ slab g w := inf_le_left.trans inf_le_left
  have hh := (h.rates i).logRate.upper.bound (by positivity : 0 < δ*ε/16)
  filter_upwards [(h.correction_upper hw hb).filter_mono hm, h.inside_lower hw hb,
    R.inside_fst.eventually hh, R.inside_fst.eventually ((h.D_grows i).eventually_gt_atTop 0),
    R.inside_fst.eventually ((R.grows i).1.eventually_gt_atTop 0)] with p hp hl hh hr hf K hk
  rw [Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (sq_nonneg _)] at hh
  refine (hp K hk).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl hd.le))
  have hz := R.Z_pos i p.1
  unfold V
  field_simp
  linarith only [hh]

/-- Positive with a large margin everywhere on and below the good contour. -/
theorem side_inside (he : 0 < ε) (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    ∀ᶠ p in R.inside w i ε, ∀ K : ℝ, 2 ≤ K →
      0 < R.realZ i p / 2 ∧ R.realZ i p / 2 ≤ (sample (R.side i A K) p).re := by
  have hd : (0:ℝ) < 1/4 := by norm_num
  filter_upwards [(h.later_small he hw hb A).bound hd, h.correction_small he hw hb hd,
    h.inside_lower hw hb, R.inside_fst.eventually ((h.V_grows i).eventually_gt_atTop 0)]
    with p hp hc hl hv K hk
  have hh : 0 < R.realZ i p := (mul_pos (half_pos he) hv).trans_le hl
  rw [Real.norm_of_nonneg hh.le] at hp
  rw [R.side_re]
  refine ⟨half_pos hh, ?_⟩
  linarith only [le_of_abs_le hp, le_of_abs_le ((Complex.abs_re_le_norm _).trans (hc K hk))]

theorem side_right (hw : Width g w (R.D i)) (hb : R.Controlled w i) (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ p in R.sector w i, |R.angle i p| = Real.pi/2 → ∀ K ∈ Icc 2 U,
      (sample (R.side i A K) p).re ≤ -R.margin i U p.1 ∧ -R.margin i U p.1 < 0 := by
  filter_upwards [h.later_sum_nonneg hw hb, h.correction_buffer hw hb U] with p hp hc ht K hk
  rw [R.side_re, R.realZ_eq, ← Real.cos_abs, ht, Real.cos_pi_div_two, mul_zero, R.later_re]
  exact ⟨by linarith only [mul_nonneg ha hp, (hc K hk).2], neg_neg_of_pos (hc K hk).1⟩

/-- Proposition 4.23(ii), with the common top-level margin in Lemma 4.24(i). -/
theorem side_buffer (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, 0 ≤ (sample (R.side i A K) p).re →
      A * (∑ j ∈ Finset.Iio i, R.realZ j p) + R.margin i U p.1 ≤ R.realZ i p := by
  filter_upwards [h.correction_buffer hw hb U] with p hp K hk he
  rw [R.side_re, R.later_re] at he
  linarith only [(hp K hk).2, he]

/-- Monotonicity with a quantitative margin for going to an outer exponent. -/
theorem side_margin (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U V : ℝ) :
    ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U, ∀ K' ∈ Icc K V, ∀ A A' : ℝ, A' ≤ A →
      (K'-K)/(1+2*(K'-K)) * R.margin i U p.1 + (sample (R.side i A K) p).re ≤
        (sample (R.side i A' K') p).re := by
  filter_upwards [h.later_sum_nonneg hw hb, h.correction_buffer hw hb U,
    h.correction_drop hw hb V] with p hp hc hd K hk K' hk' A A' ha
  have hδ : 0 ≤ K' - K := sub_nonneg.mpr hk'.1
  have hq : 0 ≤ (K'-K)/(1+2*(K'-K)) := by positivity
  have hh := (mul_le_mul_of_nonneg_left (hc K hk).2 hq).trans (hd _ _ hk.1 hk'.1 hk'.2)
  rw [R.side_re, R.side_re, R.later_re, R.later_re]
  linarith only [hh, mul_le_mul_of_nonneg_right ha hp]

end Smooth
end Ray
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Side

section -- module Hilbert16.Flags.SideSlope



/-!
# Transversality of the side

The leading vertical derivative is the scale times its angular
velocity. The tail and the correction have negligible derivatives
uniformly on the slab, including both sides of the right angle.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

theorem Vertical.slope_bounds (h : Vertical g w F x d) :
    ∀ᶠ p in slab g w, d p.1/2 ≤ (slope F p).im ∧ ‖slope F p‖ ≤ 2*d p.1 := by
  filter_upwards [h.error.bound (by norm_num : (0:ℝ)<1/2), slab_fst.eventually h.pos] with p hp hd
  change ‖slope F p - I * base d p‖ ≤ 1/2 * ‖base d p‖ at hp
  have hh := (abs_im_le_norm _).trans hp
  have he := (norm_sub_norm_le _ _).trans hp
  simp [base, Real.norm_of_nonneg hd.le, abs_le] at hh he
  exact ⟨by linarith, by linarith⟩

theorem sin_middle {θ : ℝ} (hlo : Real.pi/4 ≤ θ) (hhi : θ ≤ 3*Real.pi/4) :
    1/2 ≤ Real.sin θ := by
  have hh : ∀ t : ℝ, Real.pi/4 ≤ t → t ≤ Real.pi/2 → 1/2 ≤ Real.sin t := by
    intro t ht ht'
    refine le_trans ?_ (Real.mul_le_sin (by linarith [Real.pi_pos]) ht')
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    linarith
  by_cases hc : θ ≤ Real.pi/2
  · exact hh θ hlo hc
  rw [← Real.sin_pi_sub]
  exact hh _ (by linarith) (by linarith)

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {δ : ℝ} {R : L.Ray g}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem cZ_bigO (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    sample (R.cZ i) =O[slab g w] base (R.Z i) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h.amplitude hw hb] with p hp
  rw [base, norm_real, Real.norm_of_nonneg (R.Z_pos _ _).le]
  exact hp.2

theorem cZ_deriv (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    ∀ᶠ p in slab g w, HasDerivAt (R.cZ i p.1) (sample (R.cZ i) p * slope (R.P i) p) p.2 :=
  (h.angular _ hw hb).value.diff.mono fun _ hp => hp.hasDerivAt.cexp

theorem cZ_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    slope (R.cZ i) =O[slab g w] base (R.W i) := by
  refine ((h.cZ_bigO hw hb).mul (h.angular _ hw hb).value.slope_bigO).congr' ?_ ?_
  · exact (h.cZ_deriv hw hb).mono fun _ hp => hp.deriv.symm
  · exact Eventually.of_forall fun _ => (ofReal_mul ..).symm

theorem cZ_slope_error (hw : Width g w (R.D i)) (hb : R.Controlled w i) :
    (slope (R.cZ i) - sample (R.cZ i) * (I • base (R.D i))) =o[slab g w] base (R.W i) := by
  refine ((h.cZ_bigO hw hb).mul_isLittleO (h.angular _ hw hb).value.error).congr' ?_ ?_
  · filter_upwards [h.cZ_deriv hw hb] with p hp
    simp only [slope, Pi.sub_apply, Pi.mul_apply, hp.deriv, mul_sub]
  · exact Eventually.of_forall fun _ => (ofReal_mul ..).symm

theorem later_deriv (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    ∀ᶠ p in slab g w, HasDerivAt (R.later i A p.1)
      (A * ∑ j ∈ Finset.Iio i, slope (R.cZ j) p) p.2 := by
  have he : ∀ᶠ p in slab g w, ∀ j ∈ Finset.Iio i, DifferentiableAt ℝ (R.cZ j p.1) p.2 := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact (h.cZ_deriv (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)).mono
        fun _ hp _ => hp.differentiableAt
    exact Eventually.of_forall fun _ hh => (hj (Finset.mem_Iio.mp hh)).elim
  filter_upwards [he] with p hp
  exact (HasDerivAt.fun_sum (u := Finset.Iio i) fun j hj => (hp j hj).hasDerivAt).const_mul _

theorem later_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A : ℝ) :
    slope (R.later i A) =o[slab g w] base (R.W i) := by
  have hh : (∑ j ∈ Finset.Iio i, slope (R.cZ j)) =o[slab g w] base (R.W i) := by
    refine IsLittleO.sum fun j hj => ?_
    have hji := Finset.mem_Iio.mp hj
    exact (h.cZ_slope (hw.mono (h.D_bigO hji.le)) (hb.mono hji.le)).trans_isLittleO
      (Vertical.base_littleO ((h.rates i).W_small (h.rates j) hji))
  refine (hh.const_mul_left (A:ℂ)).congr' ?_ .rfl
  filter_upwards [h.later_deriv hw hb A] with p hp
  rw [Finset.sum_apply]
  exact hp.deriv.symm

theorem correction_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (U : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.corr i K p.1) p.2 ∧
      ‖slope (R.corr i K) p‖ ≤ δ*R.W i p.1 := by
  have hv := (h.angular _ hw hb).value
  have hm := hv.norm_bounds (R.grows i).1 hw 1
  filter_upwards [hv.diff, hm, hv.slope_bounds, h.correction_upper hw hb, slab_fst.eventually hv.pos,
    slab_fst.eventually ((R.grows i).1.eventually_ge_atTop (2*U)),
    slab_fst.eventually ((grows_square (R.grows i).1).eventually_ge_atTop (32/δ))]
    with p hp hm hs hc hr hf hf' K hk
  let z := sample (R.P i) p
  have hz : 0 < z.re := zero_lt_one.trans_le hm.1
  have hnorm : K ≤ ‖z‖ := (by linarith [hk.2] : K ≤ R.F i p.1/2).trans hm.2.1
  have hk0 : 0 < K := by linarith [hk.1]
  have he : ‖(1:ℂ)-K/z‖ ≤ 2 := by
    have hn : ‖(K:ℂ)/z‖ ≤ 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hk0.le, div_le_one (hk0.trans_le hnorm)]
      exact hnorm
    have hh := norm_sub_le (1:ℂ) (K/z)
    rw [norm_one] at hh
    linarith
  have hderiv : HasDerivAt (R.corr i K p.1) (sample (R.corr i K) p*(1-K/z)*slope (R.P i) p) p.2 :=
    correction_deriv hp.hasDerivAt hz K
  have hz' := R.Z_pos i p.1
  have hf0 : 0 < R.F i p.1 := by linarith [hk.2]
  refine ⟨hderiv.differentiableAt, ?_⟩
  rw [slope, hderiv.deriv, norm_mul, norm_mul]
  calc
    _ ≤ (8*R.Z i p.1/R.F i p.1^2)*2*(2*R.D i p.1) := by
      gcongr
      · exact hc K hk.1
      · exact hs.2
    _ ≤ _ := by
      rw [div_le_iff₀ hd] at hf'
      simp only [W, Pi.mul_apply]
      field_simp
      linarith only [hf']

theorem side_slope (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) (hd : 0 < δ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.side i A K p.1) p.2 ∧
      ‖slope (R.side i A K) p - sample (R.cZ i) p * (I * base (R.D i) p)‖ ≤ δ*R.W i p.1 := by
  have hh := (h.cZ_slope_error hw hb).sub (h.later_slope hw hb A)
  filter_upwards [h.cZ_deriv hw hb, h.later_deriv hw hb A, hh.bound (half_pos hd),
    h.correction_slope hw hb U (half_pos hd), slab_fst.eventually
    ((h.rates i).W_grows.eventually_ge_atTop 0)] with p hi hj he hc hw K hk
  obtain ⟨hc,hc'⟩ := hc K hk
  have hs : HasDerivAt (R.side i A K p.1)
      (slope (R.cZ i) p - slope (R.later i A) p - slope (R.corr i K) p) p.2 :=
    (hi.differentiableAt.hasDerivAt.sub hj.differentiableAt.hasDerivAt).sub hc.hasDerivAt
  refine ⟨hs.differentiableAt, ?_⟩
  rw [show slope (R.side i A K) p = _ from hs.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, base, norm_real,
    Real.norm_of_nonneg hw] at he
  rw [sub_right_comm, sub_right_comm (slope (R.cZ i) p)]
  exact (norm_sub_le ..).trans ((add_le_add he hc').trans_eq (by ring))

theorem side_slope_bounds (hw : Width g w (R.D i)) (hb : R.Controlled w i) (A U : ℝ) :
    ∀ᶠ p in slab g w, ∀ K ∈ Icc 2 U, DifferentiableAt ℝ (R.side i A K p.1) p.2 ∧
      ‖slope (R.side i A K) p‖ ≤ 3*R.W i p.1 ∧
      (Real.pi/4 ≤ R.angle i p → R.angle i p ≤ 3*Real.pi/4 →
        (slope (R.side i A K) p).re ≤ -R.W i p.1 / 4) := by
  have hv := (h.angular _ hw hb).value
  have he := (hv.exp_norm_ratio hw).eventually
    (Icc_mem_nhds (by norm_num : (3:ℝ)/4 < 1) one_lt_two)
  filter_upwards [he, h.side_slope hw hb A U (by norm_num : (0:ℝ)<1/8), slab_fst.eventually hv.pos]
    with p he hh hd K hk
  obtain ⟨hf,hf'⟩ := hh K hk
  have hz := R.Z_pos i p.1
  have hl : 3/4 * R.Z i p.1 ≤ ‖sample (R.cZ i) p‖ := (le_div_iff₀ hz).mp he.1
  have hu : ‖sample (R.cZ i) p‖ ≤ 2 * R.Z i p.1 := (div_le_iff₀ hz).mp he.2
  refine ⟨hf, ?_, fun hlo hhi => ?_⟩
  · have hh := (norm_sub_norm_le _ _).trans hf'
    simp only [norm_mul, norm_I, one_mul, base, norm_real, Real.norm_of_nonneg hd.le, W, Pi.mul_apply]
      at hh ⊢
    linarith only [hh, mul_le_mul_of_nonneg_right hu hd.le, mul_nonneg hz.le hd.le]
  have hsin := sin_middle hlo hhi
  have him : (sample (R.cZ i) p).im = ‖sample (R.cZ i) p‖ * Real.sin (R.angle i p) := by
    simp only [cZ, sample, angle, Complex.exp_im, Complex.norm_exp]
  have hb' : 3/8 * R.Z i p.1 ≤ (sample (R.cZ i) p).im := by
    rw [him]
    linarith only [mul_le_mul hl hsin (by norm_num) (norm_nonneg _)]
  have hh := le_of_abs_le ((abs_re_le_norm _).trans hf')
  simp only [base, sub_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
    one_mul, zero_add, sub_zero, zero_sub, W, Pi.mul_apply] at hh ⊢
  linarith only [hh, mul_le_mul_of_nonneg_right hb' hd.le]

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SideSlope

section -- module Hilbert16.Flags.Segment



/-!
# Good contours and side heights

We use the first nonnegative crossing, so enlarging a strip does
not change a height already constructed on a narrower strip.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {θ S : ℝ → ℝ} {C D y : ℝ}

namespace Turning

variable (h : Turning θ C D)
include h

end Turning

variable {ε : ℝ}

namespace SideSegment
variable (h : SideSegment θ S C D ε)
include h

theorem sign {t : ℝ} (ht : t ∈ Icc 0 (min C 2/D)) :
    (0 < S t ↔ t < sideHeight S) ∧ (S t < 0 ↔ sideHeight S < t) := by
  obtain ⟨⟨hg,hr⟩,hz⟩ := h.graph
  by_cases hlo : t ≤ goodHeight θ D ε
  · have hpos := h.sign_below ht.1 hlo
    have hlt := hlo.trans_lt hg
    simp only [hpos,hlt,hpos.not_gt,hlt.not_gt,iff_self,and_self]
  have ht' : t ∈ Icc (goodHeight θ D ε) (min C 2/D) := ⟨(not_le.mp hlo).le,ht.2⟩
  have hs : sideHeight S ∈ Icc (goodHeight θ D ε) (min C 2/D) := ⟨hg.le,hr.le.trans h.interval.2.2.le⟩
  have h1 := h.anti.lt_iff_gt hs ht'
  have h2 := h.anti.lt_iff_gt ht' hs
  rw [hz] at h1 h2
  exact ⟨h1,h2⟩

end SideSegment
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Segment

section -- module Hilbert16.Flags.Graph



/-! # Contour and side graphs along the saturated path -/

open Filter Set Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {w x d : β → ℝ} {F : VPath β}

theorem Vertical.angle_error (h : Vertical g w F x d) (hw : Width g w d) :
    Tendsto (fun p => (sample F p).im - p.2*d p.1) (slab g w) (𝓝 0) := by
  have hh := continuous_im.continuousAt.tendsto.comp (h.absolute_error hw)
  simpa [comp_def, base, offset] using hh

theorem Vertical.angle_at (h : Vertical g w F x d) (hw : Width g w d) (C : ℝ)
    (hc : ∀ᶠ a in g, |C / d a| ≤ w a) :
    Tendsto (fun a => (F a (C / d a)).im) g (𝓝 C) := by
  have hh := ((h.angle_error hw).comp (slab_graph hc)).add_const C
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [h.pos] with a ha
  simp only [comp_apply, sample, div_mul_cancel₀ _ ha.ne', sub_add_cancel]

theorem Vertical.turns {C : ℝ} (h : Vertical g (fun a => C/d a) F x d)
    (hw : Width g (fun a => C/d a) d) (hc : Real.pi/2 < C) :
    ∀ᶠ a in g, Turning (fun t => (F a t).im) C (d a) := by
  have hl : Real.pi/2 < min C 2 := lt_min hc (by linarith [Real.pi_lt_four])
  have hu : min C 2 < 3*Real.pi/4 := (min_le_right ..).trans_lt (by linarith [Real.pi_gt_three])
  have hh : ∀ᶠ a in g, |min C 2 / d a| ≤ C / d a := by
    filter_upwards [h.pos] with a ha
    rw [abs_of_pos (div_pos ((half_pos Real.pi_pos).trans hl) ha)]
    exact div_le_div_of_nonneg_right (min_le_left ..) ha.le
  have he := (h.angle_at hw (min C 2) hh).eventually (Ioo_mem_nhds hl hu)
  filter_upwards [he, h.center, h.pos, slab_iff.mp h.diff, slab_iff.mp h.slope_bounds]
    with a he h0 hd hf hs
  have hder : ∀ t ∈ Icc 0 (C/d a), HasDerivAt (fun t => (F a t).im) (slope F (a,t)).im t :=
    fun t ht => imCLM.hasFDerivAt.comp_hasDerivAt t
      (hf _ (by rw [abs_of_nonneg ht.1]; exact ht.2)).hasDerivAt
  refine ⟨hc,hd,by simp [h0],fun t ht => (hder t ht).differentiableAt,?_,he.1,he.2.le⟩
  intro t ht
  rw [(hder t ht).deriv]
  exact (hs t (by rw [abs_of_nonneg ht.1]; exact ht.2)).1

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {ε A U C : ℝ} (R : L.Ray g)

public abbrev right (i : Fin (n+1)) (a : β) := rightHeight (R.phaseFn i a)

public abbrev boundary (i : Fin (n+1)) (A K : ℝ) (a : β) := sideHeight (R.profile i A K a)

variable {R}

namespace Smooth

variable [l.NeBot] (h : R.Smooth)
include h

theorem turning (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) :
    ∀ᶠ a in g, Turning (R.phaseFn i a) C (R.D i a) :=
  (h.angular i (h.width C i) hb).value.turns (h.width C i) hc

/-- The signs and crossing heights of Proposition 4.23(i) hold
simultaneously for all exponents in the chosen finite range. -/
theorem side_segment (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i)
    (he : 0 < ε) (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ a in g, ∀ K ∈ Icc 2 U, SideSegment (R.phaseFn i a) (R.profile i A K a) C (R.D i a) ε := by
  have hw := h.width C i
  have hs := slab_iff.mp (h.side_slope_bounds hw hb A U)
  have hr := slab_iff.mp (eventually_inf_principal.mp (h.side_right hw hb ha U))
  have hi := slab_iff.mp (eventually_inf_principal.mp
    (eventually_inf_principal.mp (h.side_inside he hw hb A)))
  filter_upwards [h.turning hc hb, (h.D_grows i).eventually_ge_atTop (4*ε),
    (h.rates i).W_grows.eventually_gt_atTop 0, hs,hr,hi] with a ht hd hW hs hr hi K hk
  have hg := goodAngle_bounds he hd
  have hw' : ∀ t ∈ Icc 0 (C/R.D i a), |t| ≤ C/R.D i a :=
    fun t h => by rw [abs_of_nonneg h.1]; exact h.2
  have hf : ∀ t ∈ Icc 0 (C/R.D i a), HasDerivAt (R.profile i A K a) (slope (R.side i A K) (a,t)).re t :=
    fun t h => reCLM.hasFDerivAt.comp_hasDerivAt _ (hs _ (hw' _ h) K hk).1.hasDerivAt
  refine ⟨ht,he,hd,fun t h => (hf t h).differentiableAt,?_,?_,?_⟩
  · intro t hm hle
    have hn := ht.angle_nonneg hm
    have hsector : |R.phaseFn i a t| ≤ Real.pi/2 := by
      rw [abs_of_nonneg hn]; exact hle.trans hg.2.1.le
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hn (hg.2.1.le.trans
      (half_le_self Real.pi_pos.le)) hle
    have hin := hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hcos ht.rate.le)
    obtain ⟨hl,hu⟩ := hi _ (hw' _ hm) hsector hin K hk.1
    exact hl.trans_le hu
  · intro t hm he
    have hr' : |R.angle i (a,t)| = Real.pi/2 := by
      change |R.phaseFn i a t| = _
      rw [he, abs_of_pos (half_pos Real.pi_pos)]
    obtain ⟨hl,hu⟩ := hr t (hw' _ hm) hr'.le hr' K hk
    exact hl.trans_lt hu
  · intro t hm hlo hhi
    rw [(hf t hm).deriv]
    exact ((hs _ (hw' _ hm) K hk).2.2 hlo hhi).trans_lt (by linarith)

theorem crossing_height {y : β → ℝ} {Y : ℝ} (hc : Real.pi/2 < C)
    (hb : R.Controlled (R.strip i C) i) (hy : ∀ᶠ a in g, y a ∈ Ioc 0 (Real.pi/2))
    (he : Tendsto y g (𝓝 Y)) :
    Tendsto (fun a => crossing (R.phaseFn i a) (y a)*R.D i a) g (𝓝 Y) := by
  let v := fun a => crossing (R.phaseFn i a) (y a)
  have hh : ∀ᶠ a in g, |v a| ≤ R.strip i C a ∧ R.phaseFn i a (v a) = y a := by
    filter_upwards [h.turning hc hb, hy] with a ht hy
    have hv := ht.hit_mem hy
    exact ⟨(abs_of_nonneg hv.1).trans_le hv.2,(ht.hit hy).2⟩
  have hw := h.width C i
  have hv := (h.angular _ hw hb).value.angle_error hw
  have ha := he.sub (hv.comp (slab_graph (hh.mono fun _ h => h.1)))
  rw [sub_zero] at ha
  refine ha.congr' ?_
  filter_upwards [hh] with a ha
  change y a - (R.phaseFn i a (v a) - v a*R.D i a) = v a*R.D i a
  rw [ha.2,sub_sub_cancel]

theorem right_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) :
    Tendsto (fun a => R.right i a * R.D i a) g (𝓝 (Real.pi/2)) :=
  h.crossing_height hc hb (Eventually.of_forall fun _ => rightAngle_mem) tendsto_const_nhds

theorem good_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) (he : 0 < ε) :
    Tendsto (fun a => R.good i ε a * R.D i a) g (𝓝 (Real.pi/2)) := by
  refine h.crossing_height hc hb (((h.D_grows i).eventually_ge_atTop (4*ε)).mono
    fun _ hd => goodAngle_mem he hd) ?_
  have hh := Real.continuous_arccos.continuousAt.tendsto.comp
    (tendsto_const_nhds.div_atTop (h.D_grows i) (a := ε))
  rwa [Real.arccos_zero] at hh

theorem side_height (hc : Real.pi/2 < C) (hb : R.Controlled (R.strip i C) i) (ha : 0 ≤ A)
    {K : β → ℝ} (hk : ∀ᶠ a in g, K a ∈ Icc 2 U) :
    Tendsto (fun a => R.boundary i A (K a) a * R.D i a) g (𝓝 (Real.pi/2)) := by
  have hs := h.side_segment hc hb one_pos ha U
  refine (h.good_height hc hb one_pos).squeeze' (h.right_height hc hb) ?_ ?_
  · filter_upwards [hs,hk] with a hs hk
    exact mul_le_mul_of_nonneg_right (hs _ hk).graph.1.1.le (hs _ hk).turn.rate.le
  · filter_upwards [hs,hk] with a hs hk
    exact mul_le_mul_of_nonneg_right (hs _ hk).graph.1.2.le (hs _ hk).turn.rate.le

end Smooth
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Graph

section -- module Hilbert16.Flags.Holomorphic



/-!
# Uniformity for holomorphic tests

Samples include arbitrary real heights in the entire forward range
and arbitrary background tests satisfying the same bounds. The filter
on samples only requires their anchors to recede.
-/

open Filter Asymptotics Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

theorem hasDerivAt_point {f : ℂ → ℂ} {u v : ℝ} (h : DifferentiableAt ℂ f (point u v)) :
    HasDerivAt (fun t => f (point u t)) (I * deriv f (point u v)) v :=
  h.hasDerivAt.scomp v (point_deriv u v)

theorem correction_conj {z : ℂ} (hz : 0 < z.re) (K : ℝ) :
    correction K (conj z) = conj (correction K z) := by
  have ha := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have h : z.arg ≠ Real.pi := ne_of_lt (lt_of_le_of_lt (le_abs_self _)
    (ha.trans (by linarith [Real.pi_pos])))
  simp [correction, ← exp_conj, log_conj _ h]

namespace Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i : Fin (n+1)} {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ} {s : ℂ}

private theorem iter_conj (m : ℕ) (x : ℂ) :
    (Complex.exp^[m]) (conj x) = conj ((Complex.exp^[m]) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih, exp_conj]

theorem rule_conj (a : α) (i : Fin (n+1)) (b s : ℂ) (F : Fin (n+1) → ℂ) :
    L.rule a i (conj b) (conj s) (conj ∘ F) = conj (L.rule a i b s F) := by
  unfold rule
  split_ifs <;> simp [← exp_conj, ← iter_conj]

theorem path_conj (a : α) (hb : ∀ i, L.dep i → b i (conj s) = conj (b i s)) (i : Fin (n+1)) :
    L.path a b i (conj s) = conj (L.path a b i s) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [L.path_rule a b i (conj s), L.path_rule a b i s, ← L.rule_conj]
    exact L.rule_congr (hb i) fun j hj _ => ih j hj

theorem sideFn_conj (a : α) (hb : ∀ i, L.dep i → b i (conj s) = conj (b i s))
    (hp : 0 < (L.path a b i s).re) (A K : ℝ) :
    L.sideFn a b i A K (conj s) = conj (L.sideFn a b i A K s) := by
  simp [sideFn, L.path_conj a hb, exp_conj, correction_conj hp K]

theorem packets_iff {P : L.Packet B M → Prop} :
    (∀ᶠ p in L.packets B M, P p) ↔
      ∀ᶠ a in l, ∀ b (h : L.Holo B M b) u (hu : -B ≤ u), P (a,⟨b,h⟩,⟨u,hu⟩) := by
  rw [packets, eventually_comap]
  constructor
  · exact fun h => h.mono fun a ha b hb u hu => ha (a,⟨b,hb⟩,⟨u,hu⟩) rfl
  intro h
  filter_upwards [h] with a ha
  rintro ⟨a',⟨b,hb⟩,⟨u,hu⟩⟩ rfl
  exact ha b hb u hu

theorem forward_smooth (B M : ℝ) : (L.forward B M).Smooth := by
  let R := L.forward B M
  have hd : ∀ p : L.Packet B M, ∀ i, L.dep i →
      HasDerivAt (R.bgFn i p) (deriv (R.test p i) (R.height p)).re (R.height p) :=
    fun p i hi => (p.2.1.2.analytic _ (real_mem_window p.2.2.2) i hi).differentiableAt.hasDerivAt.real_of_complex
  refine ⟨Eventually.of_forall fun p => ?_,
    Eventually.of_forall fun p i hi => (hd _ _ hi).differentiableAt, fun i hi => ?_⟩
  · have hu : -B-1 < R.height p := (real_mem_window p.2.2.2).1
    exact (eventually_gt_nhds hu).mono fun u hu => p.2.1.2.real (by simpa [window] using hu)
  refine IsBigO.of_bound M (Eventually.of_forall fun p => ?_)
  rw [Ray.bgD, (hd p i hi).deriv, norm_one, mul_one]
  exact (abs_re_le_norm _).trans (p.2.1.2.rate _ (real_mem_window p.2.2.2) i hi)

theorem forward_window [l.NeBot] {w : L.Packet B M → ℝ}
    (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    ∀ᶠ p in slab (L.packets B M) w, point ((L.forward B M).height p.1) p.2 ∈ window B := by
  have hh := hw.zero ((L.forward_smooth B M).D_grows i)
  filter_upwards [slab_width, slab_fst.eventually (hh.eventually (gt_mem_nhds one_pos))]
    with p hp hw
  rw [window, mem_ofPred_eq, point_re, point_im]
  exact ⟨(real_mem_window p.1.2.2.2).1,hp.trans_lt hw⟩

theorem forward_controlled [l.NeBot] {w : L.Packet B M → ℝ}
    (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    (L.forward B M).Controlled w i := by
  let R := L.forward B M
  have hh : ∀ᶠ p in slab (L.packets B M) w, ∀ j, L.dep j →
      DifferentiableAt ℝ (R.B j p.1) p.2 ∧ ‖slope (R.B j) p‖ ≤ M := by
    filter_upwards [L.forward_window hw] with p hp j hj
    have hd := hasDerivAt_point (p.1.2.1.2.analytic _ hp j hj).differentiableAt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [show slope (R.B j) p = _ from hd.deriv, norm_mul, norm_I, one_mul]
    exact p.1.2.1.2.rate _ hp j hj
  refine ⟨fun j _ hj => hh.mono fun _ hp => (hp j hj).1, fun j _ hj => IsBigO.of_bound M ?_⟩
  filter_upwards [hh] with p hp
  rw [norm_one, mul_one]
  exact (hp j hj).2

/-- Uniformly along the forward ray and in the tests. -/
theorem holomorphic_strip [l.NeBot] (B M C : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ v, |v| ≤ C / L.rate a b i u →
      point u v ∈ window B ∧ 0 < (L.path a b i (point u v)).re ∧
        ∀ j ≤ i, AnalyticAt ℂ (L.path a b j) (point u v) := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  have hs := L.forward_window hw
  have ha := h.analytic_slab hw hb (hs.mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hp := (h.angular _ hw hb).value.norm_bounds (R.grows i).1 hw 1
  have hh := L.packets_iff.mp (slab_iff.mp (hs.and (hp.and ha)))
  filter_upwards [hh] with a ha b hb u hu v hv
  obtain ⟨hs,hp,ha⟩ := ha b hb u hu v hv
  exact ⟨hs,zero_lt_one.trans_le hp.1,ha⟩

theorem holomorphic_sides [l.NeBot] (B M : ℝ) {C A ε : ℝ} (hc : Real.pi/2 < C)
    (ha : 0 ≤ A) (he : 0 < ε) (U : ℝ) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ K ∈ Icc 2 U,
      SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε := by
  have h := L.forward_smooth B M
  exact L.packets_iff.mp (h.side_segment hc (L.forward_controlled (h.width C i)) he ha U)

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Holomorphic

section -- module Hilbert16.Flags.Slice



/-!
# Jets on lines through strip points

A slice differentiates in a fixed direction at each sample.
In particular vertical and real derivatives use the same induction.
-/

open Filter Asymptotics Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β γ : Type*} {g : Filter β} {q : Filter γ} {t : γ → ℝ}
  {w x d : β → ℝ} {m : ℕ}

theorem ofReal_bigO (f : β → ℝ) (g : Filter β) : (fun a => (f a : ℂ)) =O[g] f :=
  IsBigO.of_bound' (Eventually.of_forall fun _ => (norm_real _).le)

theorem exp_line_deriv (z e : ℂ) (u : ℝ) (k : ℕ) :
    iteratedDeriv k (fun v : ℝ => Complex.exp (z + e * (v-u))) =
      fun v : ℝ => e^k * Complex.exp (z + e*(v-u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext v
    have hh := ((((ofRealCLM.hasFDerivAt (x := v)).hasDerivAt.sub_const (u:ℂ)).const_mul e).const_add z).cexp
    have hd := (hh.const_mul (e^k)).deriv
    simp only [ofRealCLM_apply, ofReal_one, mul_one] at hd
    rw [hd,pow_succ]
    ring

namespace Vertical

variable {F : VPath β} {G : VPath γ} {r : γ → β × ℝ}

theorem exp_order (h : Vertical g w F x d) (hw : Width g w d) :
    (fun p => Complex.exp (sample F p)) =O[slab g w] (fun p => Real.exp (x p.1)) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(h.exp_norm_ratio hw).eventually (gt_mem_nhds one_lt_two)] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hp.le

theorem exp_jet (h : Vertical g w F x d) (hw : Width g w d) (hx : Tendsto x g atTop)
    (hr : Tendsto r q (slab g w)) (hj : LogJet m q t G (fun a => x (r a).1))
    (he : ∀ a, G a (t a) = sample F (r a)) :
    LogJet m q t (fun a v => Complex.exp (G a v)) (fun a => Real.exp (x (r a).1)) := by
  refine hj.exp (hx.comp (slab_fst.comp hr)) ?_
  exact ((h.exp_order hw).comp_tendsto hr).congr_left fun a => congrArg Complex.exp (he a).symm

theorem tower_jet (h : Vertical g w F x d) (hw : Width g w d) (hx : Tendsto x g atTop)
    (hr : Tendsto r q (slab g w)) (hj : LogJet m q t G (fun a => x (r a).1))
    (he : ∀ a, G a (t a) = sample F (r a)) (k : ℕ)
    (hwt : Width g w (fun a => towerValue k (x a) * (towerRate k (x a)*d a))) :
    LogJet m q t (fun a v => complexTower k (G a v)) (fun a => towerValue k (x (r a).1)) := by
  induction k with
  | zero =>
    exact (h.exp_jet hw hx hr hj he).square_bound
      ((Real.tendsto_exp_atTop.comp hx).comp (slab_fst.comp hr))
  | succ k ih =>
    let V := fun a => towerValue k (x a)
    let D := fun a => V a * (towerRate k (x a) * d a)
    have hv : Tendsto V g atTop := Layout.headTower_grows _ (Real.tendsto_exp_atTop.comp hx)
    have hh : (Real.exp ∘ V)*D =
        (fun a => towerValue (k+1) (x a) * (towerRate (k+1) (x a)*d a)) := by
      ext a
      simp only [Pi.mul_apply,comp_apply,V,D,towerValue_succ,towerRate_succ]
      ring
    rw [← hh] at hwt
    have hd := hwt.mono (littleO_mul_grows D (Real.tendsto_exp_atTop.comp hv)).isBigO
    have hh := (h.tower hx k hd).exp_jet hd hv hr (ih hd) (fun a => congrArg (complexTower k) (he a))
    simpa only [complexTower,iterate_succ_apply',towerValue_succ] using hh

end Vertical

namespace Layout.Ray

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {R : L.Ray g}
  {i : Fin (n+1)}

namespace Slice

variable (S : R.Slice w q)

@[simp] theorem line_time (a : γ) : S.line a (S.time a) = S.atPt a := by simp [line]

theorem tends : Tendsto S.idx q g := slab_fst.comp S.far

public def slow (i : Fin (n+1)) : VPath γ :=
  fun a v => L.slow i (R.anchor (S.idx a)) * Complex.exp (S.line a v)

public def fast (i : Fin (n+1)) : VPath γ :=
  fun a v => L.eta i (R.anchor (S.idx a)) * Complex.exp (S.path (L.cap i) a v)

theorem path_time (i : Fin (n+1)) (a : γ) : S.path i a (S.time a) = sample (R.P i) (S.samplePt a) := by
  simp only [path,line_time]; rfl

theorem slow_time (i : Fin (n+1)) (a : γ) : S.slow i a (S.time a) = sample (R.cX i) (S.samplePt a) := by
  simp only [slow,line_time]; rfl

theorem fast_time (i : Fin (n+1)) (a : γ) : S.fast i a (S.time a) = sample (R.cY i) (S.samplePt a) := by
  simp only [fast,path_time]; rfl

theorem rule (i : Fin (n+1)) (a : γ) (v : ℝ) :
    S.path i a v = L.rule (R.anchor (S.idx a)) i (S.test i a v) (S.line a v)
      (fun j => S.path j a v) := L.path_rule ..

theorem norm_slow (i : Fin (n+1)) (a : γ) : ‖S.slow i a (S.time a)‖ = ‖R.X i (S.idx a)‖ := by
  simp [slow,atPt,Complex.norm_exp,X,abs_of_pos (Real.exp_pos _)]

theorem slow_jet (m : ℕ) (i : Fin (n+1)) : Jet m q S.time (S.slow i) (R.X i ∘ S.idx) 1 := by
  have hs (a : γ) : ContDiffAt ℝ m (S.line a) (S.time a) :=
    contDiffAt_const.add (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.sub contDiffAt_const))
  refine ⟨Eventually.of_forall fun a => contDiffAt_const.mul (hs a).cexp,fun k _ => ?_⟩
  refine IsBigO.of_bound ‖S.direction^k‖ (Eventually.of_forall fun a => ?_)
  have hh : jet S.time (S.slow i) k a = S.direction^k * S.slow i a (S.time a) := by
    unfold jet slow line
    rw [iteratedDeriv_const_mul_field,exp_line_deriv]
    ring
  simp only [hh,norm_mul,norm_slow,cost,Pi.one_apply,one_pow,mul_one,comp_apply,le_refl]

end Slice
end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Slice

section -- module Hilbert16.Flags.SliceBounds



/-! # Propagation of jet bounds through the flag -/

open Filter Asymptotics Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout.Ray

variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j k : Fin (n+1)}

theorem Smooth.tower_width (h : R.Smooth) (hi : ¬ L.dep i) (h0 : i ≠ 0) (hd : L.dep (prev i))
    (hw : Width g w (R.D i)) : Width g w (R.T (prev i)*R.towerD (prev i)) := by
  let p := prev i
  have hk := (h.rates (L.root p)).logRate
  have ht := headTower_grows (L.depth p-1) (R.Z_grows (L.root p))
  refine hw.mono (IsBigO.of_bound' ?_)
  filter_upwards [ht.eventually_ge_atTop 1, hk.grows.eventually_ge_atTop 0,
    hk.rate_grows.eventually_ge_atTop 0, (R.grows_X hi).eventually_ge_atTop 0, h.eq_rule i]
    with a ht hk hr hx he
  have hd' : 0 ≤ R.towerD p a := mul_nonneg (zero_le_two.trans (towerRate_two_le _ hk)) hr
  change 1 ≤ R.T p a at ht
  have ht0 : 0 ≤ R.T p a := zero_le_one.trans ht
  simp only [rateRule,hi,h0,hd,↓reduceIte] at he
  change R.D i a = 2*R.T p a ^ 2*R.towerD p a+R.X i a at he
  have hh := mul_le_mul_of_nonneg_right (show R.T p a ≤ 2*R.T p a ^ 2 by nlinarith) hd'
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg ht0 hd'),he,Real.norm_of_nonneg (by positivity)]
  exact hh.trans (le_add_of_nonneg_right hx)

namespace Slice

variable (S : R.Slice w q) (h : R.Smooth)

theorem of_gap (h0 : i ≠ 0) (hp : S.Bounds m (prev i))
    (hg : LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx)) :
    S.Bounds m i := by
  have ht : Tendsto (R.G i ∘ S.idx) q atTop := ((R.grows i).2.1 _ (prev_lt h0)).comp S.tends
  refine ⟨?_,fun j hj => ?_⟩
  · have he : R.G i ∘ S.idx + R.F (prev i) ∘ S.idx = R.F i ∘ S.idx := by ext; simp [G]
    simpa only [he,sub_add_cancel] using hg.join hp.value ht ((R.grows _).1.comp S.tends)
  rcases (le_prev hj).eq_or_lt with rfl | hlt
  · exact hg
  have he : R.G i ∘ S.idx + (R.F (prev i)-R.F j) ∘ S.idx = (R.F i-R.F j) ∘ S.idx := by
    ext; simp [G]
  simpa only [he,sub_add_sub_cancel] using
    hg.join (hp.gaps j hlt) ht (((R.grows _).2.1 _ hlt).comp S.tends)

theorem slow_bound (hi : ¬ L.dep i) : LogJet m q S.time (S.slow i) (R.X i ∘ S.idx) :=
  (S.slow_jet m i).mono (isBigO_refl _ _)
    ((isLittleO_const_id_atTop (1:ℝ)).comp_tendsto (loss_grows ((R.grows_X hi).comp S.tends))).isBigO

include h

theorem exp_bound (hw : Width g w (R.D i)) (hb : R.Controlled w i) (hi : S.Bounds m i) :
    LogJet m q S.time (fun a v => Complex.exp (S.path i a v)) (R.Z i ∘ S.idx) :=
  (h.angular _ hw hb).value.exp_jet hw (R.grows _).1 S.far hi.value (S.path_time i)

theorem cap_bounds (hc : L.capped i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hj : S.Bounds m (L.cap i)) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  obtain ⟨hlt,hi,hp,_⟩ := L.cap_spec hc
  have h0 := ((Fin.zero_le _).trans_lt hlt).ne'
  let j := L.cap i
  have hw' := hw.mono (h.D_bigO hlt.le)
  have hb' := hb.mono hlt.le
  have hz := S.exp_bound h hw' hb' hj
  have heq : loss (R.Z j ∘ S.idx) = square (R.F j ∘ S.idx) := by ext; simp [loss,square,Z]
  have hy : Jet m q S.time (S.fast i) (R.Y i ∘ S.idx) (square (R.F j ∘ S.idx)) := by
    rw [← heq]
    exact hz.const_mul (ofReal_bigO (fun a => L.eta i (R.anchor (S.idx a))) q)
  have hh : R.G i ≤ᶠ[g] R.X i ∧ R.G i ≤ᶠ[g] R.Y i := by
    have hs : ∀ᶠ a in g, R.G i a ≤ min (R.X i a) (R.Y i a) := by
      filter_upwards [(R.grows_X hi).eventually_gt_atTop 0] with a ha
      rw [R.eq_cap hc]
      exact (harmonic_bounds ha (R.Y_positive _ _)).2
    exact ⟨hs.mono fun _ h => h.trans (min_le_left ..),hs.mono fun _ h => h.trans (min_le_right ..)⟩
  have he : R.F 0 ≤ᶠ[g] R.F j := by
    rcases (Fin.zero_le j).eq_or_lt with he | he
    · rw [← he]
    exact (((R.grows j).2.1 _ he).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h
  have hgap : S.path i-S.path (prev i) = Vertical.parallel (S.slow i) (S.fast i) := by
    funext a v
    simp only [Pi.sub_apply]
    rw [S.rule,Layout.rule,if_neg hi,if_neg h0,if_neg hp,if_pos hc,
      add_sub_cancel_left]
    rfl
  rw [hgap]
  have hg := (R.grows i).2.1 _ (prev_lt h0)
  refine LogJet.cap (S.slow_jet m i) hy (hg.comp S.tends) ((R.grows j).1.comp S.tends)
    (S.tends.eventually hh.1) (S.tends.eventually hh.2) (S.tends.eventually (R.cap_floor he))
    ?_ ?_ ?_ ?_
  · filter_upwards [S.tends.eventually ((R.grows_X hi).eventually_ge_atTop 0)] with a ha
    rw [S.norm_slow,Real.norm_of_nonneg ha]
    exact half_le_self ha
  · filter_upwards [S.far.eventually (h.amplitude hw' hb')] with a ha
    have hp := L.eta_pos i (R.anchor (S.idx a))
    simp only [fast,norm_mul,norm_real,Real.norm_of_nonneg hp.le,path_time,comp_apply,Y,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha.1 hp.le
  · filter_upwards [S.far.eventually (h.no_poles hw hb)] with a ha
    rw [S.slow_time,S.fast_time]
    exact ha i le_rfl hc
  · have hv := (h.angular i hw hb).gaps _ (prev_lt h0)
    have hd := hv.norm_bounds hg (hw.mono (h.gap_bigO (prev_lt h0))) 1
    rw [← hgap]
    refine IsBigO.of_bound 2 ?_
    filter_upwards [S.far.eventually hd,S.tends.eventually (hg.eventually_ge_atTop 0)] with a ha hh
    simp only [comp_apply,Pi.sub_apply,path_time]
    rw [G,Real.norm_of_nonneg hh]
    exact ha.2.2

theorem tower_bounds (hi : ¬ L.dep i) (h0 : i ≠ 0) (hp : L.dep (prev i))
    (hw : Width g w (R.D i)) (hb : R.Controlled w i) (hv : ∀ j < i, S.Bounds m j) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  let p := prev i
  let k := L.root p
  have hk : k < i := (L.root_le _).trans_lt (prev_lt h0)
  have hw' := hw.mono (h.D_bigO hk.le)
  have ha := (h.angular _ hw' (hb.mono hk.le)).value
  have ht := ha.tower_jet hw' (R.grows k).1 S.far (hv _ hk).value (S.path_time k) (L.depth p-1)
    (h.tower_width hi h0 hp hw)
  have ht' : Tendsto (R.T p ∘ S.idx) q atTop :=
    (headTower_grows _ (R.Z_grows _)).comp S.tends
  have hga : Tendsto (R.G i ∘ S.idx) q atTop := ((R.grows i).2.1 _ (prev_lt h0)).comp S.tends
  obtain ⟨h1,h2,h3⟩ := R.tower_terms hi h0 hp
  have hu := (ht.square_bound ht').weigh (grows_square ht') hga (h1.comp_tendsto S.tends)
  have hs := (S.slow_bound (m := m) hi).weigh ((R.grows_X hi).comp S.tends) hga (h2.comp_tendsto S.tends)
  have hr := (hv _ (prev_lt h0)).value.weigh ((R.grows _).1.comp S.tends) hga (h3.comp_tendsto S.tends)
  refine ((hu.add hs).sub hr).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [S.rule,Layout.rule,if_neg hi,if_neg h0,if_pos hp]
  rfl

theorem affine_bound {c : Fin (n+1) → ℝ} {B : VPath γ} {x : β → ℝ}
    (hk : k < i) (hc : ∀ j, c j ≠ 0 → j ≤ k) (hx : Tendsto x g atTop)
    (he : R.Z k =O[g] x) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hv : ∀ j < i, S.Bounds m j) (hd : Jet m q S.time B 1 1) :
    LogJet m q S.time (fun a v => (∑ j, (c j:ℂ)*Complex.exp (S.path j a v)) + B a v)
      (x ∘ S.idx) := by
  have hl : ∀ j, (c j : ℂ) ≠ 0 → j ≤ k := fun j hj => hc j (ofReal_ne_zero.mp hj)
  refine LogJet.affine (c := fun j => (c j:ℂ)) (X := fun j => R.Z j ∘ S.idx)
    (V := fun j a v => Complex.exp (S.path j a v)) (hx.comp S.tends)
    ?_ (fun j _ => (R.Z_grows j).comp S.tends) ?_ hd
  · intro j hj
    have hh := (hl _ hj).trans_lt hk
    exact S.exp_bound h (hw.mono (h.D_bigO hh.le)) (hb.mono hh.le) (hv _ hh)
  intro j hj
  rcases (hl j hj).eq_or_lt with rfl | hlt
  · exact he.comp_tendsto S.tends
  exact ((R.Z_separated hlt).isBigO.trans he).comp_tendsto S.tends

theorem dependent_bounds (hi : L.dep i) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (hv : ∀ j < i, S.Bounds m j) (ht : ∀ j ≤ i, L.dep j → Jet m q S.time (S.test j) 1 1) :
    LogJet m q S.time (S.path i-S.path (prev i)) (R.G i ∘ S.idx) := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  have hg : Tendsto (R.G i) g atTop := (R.grows i).2.1 _ hp
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    let c := fun j => L.coeff i j - L.coeff (prev i) j
    have htop : ∀ j, c j ≠ 0 → j ≤ k :=
      fun _ h => le_of_not_gt fun hh => h (sub_eq_zero.mpr (he _ hh).symm)
    have hs := (controls_of_remainder (sub_pos.mpr hc) (R.Z_grows k)
      (R.dep_difference hi hj he (R.grows _).1 (R.grows _).2.1)).2
    have hh := S.affine_bound h hk htop hg hs hw hb hv ((ht _ le_rfl hi).sub (ht _ hp.le hj))
    refine hh.congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply,c,ofReal_sub,sub_mul,Finset.sum_sub_distrib]
    rw [S.rule i,S.rule (prev i),Layout.rule,Layout.rule,if_pos hi,if_pos hj]
    abel
  have hk := L.child_lt hi
  have hs := R.below_last_dependent hi hj (R.grows _).1
  have hd : (R.G i - L.coeff i (L.child i) • R.Z (L.child i)) =o[g] R.Z (L.child i) := by
    rw [G,sub_right_comm]
    exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub hs
  have hz := (controls_of_remainder (L.coeff_pos hi) (R.Z_grows _) hd).2
  have hh := S.affine_bound h hk (fun _ => L.coeff_le_child) hg hz hw hb hv (ht _ le_rfl hi)
  have he := (hv _ hp).value.weigh ((R.grows _).1.comp S.tends) (hg.comp S.tends)
    ((hs.isBigO.trans hz).comp_tendsto S.tends)
  refine (hh.sub he).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
  simp only [Pi.sub_apply]
  rw [S.rule i,Layout.rule,if_pos hi]

/-- The logarithms and every gap have order-`k` jets bounded
by the real value times the `2k`-th power of its logarithm. -/
theorem bounds (i : Fin (n+1)) (hw : Width g w (R.D i)) (hb : R.Controlled w i)
    (ht : ∀ j ≤ i, L.dep j → Jet m q S.time (S.test j) 1 1) : S.Bounds m i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : ∀ j < i, S.Bounds m j :=
      fun j hj => ih j hj (hw.mono (h.D_bigO hj.le)) (hb.mono hj.le)
        (fun k hk => ht k (hk.trans hj.le))
    by_cases h0 : i = 0
    · subst i
      refine ⟨?_,fun _ h => (h.not_ge (Fin.zero_le _)).elim⟩
      rw [R.eq_zero]
      refine (S.slow_bound L.zero_free).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
      rw [S.rule,Layout.rule,if_neg L.zero_free,if_pos rfl]
      rfl
    refine S.of_gap h0 (hv _ (prev_lt h0)) ?_
    by_cases hi : L.dep i
    · exact S.dependent_bounds h hi hw hb hv ht
    by_cases hp : L.dep (prev i)
    · exact S.tower_bounds h hi h0 hp hw hb hv
    by_cases hc : L.capped i
    · exact S.cap_bounds h hc hw hb (hv _ (L.cap_spec hc).1)
    rw [R.eq_slow hi h0 hp hc]
    refine (S.slow_bound hi).congr (Eventually.of_forall fun a => Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply]
    rw [S.rule,Layout.rule,if_neg hi,if_neg h0,if_neg hp,if_neg hc,
      add_sub_cancel_left]
    rfl

end Slice
end Hilbert16.Flags.Layout.Ray
end
end -- module Hilbert16.Flags.SliceBounds

section -- module Hilbert16.Flags.HoloJets



/-!
# Jets for holomorphic tests

Cauchy's estimate on fixed small discs supplies the test bounds.
The derivative along a line agrees with the complex derivative
multiplied by the appropriate power of the direction.
-/

open Filter Asymptotics Function Set Complex Metric
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

theorem iteratedDeriv_line {f : ℂ → ℂ} {s : ℝ → ℂ} {e : ℂ} {v : ℝ}
    (hs : ∀ t, HasDerivAt s e t) (hf : AnalyticAt ℂ f (s v)) (k : ℕ) :
    iteratedDeriv k (f ∘ s) v = e^k * iteratedDeriv k f (s v) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have he : deriv (f ∘ s) =ᶠ[𝓝 v] (fun t => e * (deriv f ∘ s) t) := by
      filter_upwards [(hs v).continuousAt.eventually hf.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasDerivAt.scomp _ (hs t)).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',he.iteratedDeriv_eq,
      iteratedDeriv_const_mul_field,ih hf.deriv,pow_succ',mul_assoc]

theorem iteratedDeriv_re {f : ℝ → ℂ} {v : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f v) :
    iteratedDeriv k (fun t => (f t).re) v = (iteratedDeriv k f v).re := by
  change iteratedDeriv k (reCLM ∘ f) v = _
  rw [iteratedDeriv_eq_iteratedFDeriv,reCLM.iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem disc_in_window {B : ℝ} {z : ℂ} (hu : -B ≤ z.re) (hv : |z.im| ≤ 1/2) :
    closedBall z (1/4) ⊆ window B := by
  intro s hs
  rw [mem_closedBall,dist_eq_norm] at hs
  have hre := (abs_re_le_norm _).trans hs
  have him := (abs_im_le_norm _).trans hs
  simp only [sub_re,sub_im,abs_le] at hre him hv
  exact ⟨by linarith, abs_lt.mpr ⟨by linarith,by linarith⟩⟩

namespace Layout

variable {α β γ : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {i j : Fin (n+1)}
  {B M : ℝ} {b : Fin (n+1) → ℂ → ℂ}

theorem Holo.cauchy (h : L.Holo B M b) (hi : L.dep i) {z : ℂ}
    (hu : -B ≤ z.re) (hv : |z.im| ≤ 1/2) (k : ℕ) :
    ‖iteratedDeriv k (b i) z‖ ≤ k.factorial * M / (1/4:ℝ)^k := by
  have hh := disc_in_window hu hv
  have hf : DifferentiableOn ℂ (b i) (window B) :=
    fun s hs => (h.analytic s hs i hi).differentiableAt.differentiableWithinAt
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
    (hf.diffContOnCl_ball hh) (fun s hs => h.bounded s (hh (sphere_subset_closedBall hs)) i hi)

namespace Ray

theorem horizontal_line (R : L.Ray g) (a : β) (v : ℝ) : R.horizontal.line a v = v := by
  simp [Slice.line,Slice.atPt,Slice.idx,horizontal]

theorem vertical_line (R : L.Ray g) (p : β × ℝ) (v : ℝ) :
    (R.vertical w).line p v = point (R.height p.1) v := by
  simp only [Slice.line,Slice.atPt,Slice.idx,vertical,id_eq,point]
  ring

namespace Slice

variable (S : R.Slice w q)

theorem line_deriv (a : γ) (v : ℝ) : HasDerivAt (S.line a) S.direction v := by
  have hh := (((ofRealCLM.hasFDerivAt (x := v)).hasDerivAt.sub_const
    (S.time a : ℂ)).const_mul S.direction).const_add (S.atPt a)
  simp only [ofRealCLM_apply,ofReal_one,mul_one] at hh
  exact hh

theorem line_analytic (a : γ) (v : ℝ) : AnalyticAt ℝ (S.line a) v :=
  analyticAt_const.add (analyticAt_const.mul ((ofRealCLM.analyticAt _).sub analyticAt_const))

theorem holo_at {B : β → ℝ} (hh : ∀ᶠ a in g, L.Holo (B a) M (R.test a) ∧ -B a ≤ R.height a)
    (hw : Tendsto w g (𝓝 0)) (hi : L.dep i) (m : ℕ) : Jet m q S.time (S.test i) 1 1 := by
  have hu : ∀ᶠ a in q, L.Holo (B (S.idx a)) M (R.test (S.idx a)) ∧
      -B (S.idx a) ≤ (S.atPt a).re ∧ |(S.atPt a).im| ≤ 1/2 := by
    filter_upwards [S.tends.eventually hh,S.far.eventually slab_width,
      S.tends.eventually (hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))]
      with a ha hv hw
    simp only [atPt,point_re,point_im]
    exact ⟨ha.1,ha.2,hv.trans hw.le⟩
  have he : ∀ᶠ a in q, AnalyticAt ℂ (R.test (S.idx a) i) (S.line a (S.time a)) := by
    filter_upwards [hu] with a ha
    rw [line_time]
    exact ha.1.analytic _ ((disc_in_window ha.2.1 ha.2.2) (mem_closedBall_self (by norm_num))) i hi
  refine ⟨he.mono (fun a ha => ((ha.restrictScalars (𝕜 := ℝ)).comp
    (S.line_analytic a _)).contDiffAt),fun k _ => ?_⟩
  refine IsBigO.of_bound (‖S.direction^k‖ * (k.factorial*M / (1/4:ℝ)^k)) ?_
  filter_upwards [he,hu] with a he hu
  change ‖iteratedDeriv k (R.test (S.idx a) i ∘ S.line a) (S.time a)‖ ≤ _
  simp only [iteratedDeriv_line (S.line_deriv a) he,line_time,norm_mul,cost,
    Pi.one_apply,one_pow,mul_one,norm_one]
  exact mul_le_mul_of_nonneg_left (hu.1.cauchy hi hu.2.1 hu.2.2 k) (norm_nonneg _)

theorem holo_test (hh : ∀ᶠ a in g, L.Holo B M (R.test a) ∧ -B ≤ R.height a)
    (hw : Tendsto w g (𝓝 0)) (hi : L.dep i) (m : ℕ) : Jet m q S.time (S.test i) 1 1 :=
  S.holo_at (B := fun _ => B) hh hw hi m

end Slice
end Ray

variable (L)

theorem forward_bounds [l.NeBot] {w : L.Packet B M → ℝ}
    (S : (L.forward B M).Slice w q) (m : ℕ) (hw : Width (L.packets B M) w ((L.forward B M).D i)) :
    S.Bounds m i := by
  have h := L.forward_smooth B M
  refine S.bounds h i hw (L.forward_controlled hw) (fun j _ hj => ?_)
  exact S.holo_test (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
    (hw.zero (h.D_grows i)) hj m

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.HoloJets

section -- module Hilbert16.Flags.RealJets



/-!
# Real estimates for transport

The polylogarithmic losses in the first two derivatives can be
absorbed by the eighth root of the respective logarithm or gap.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {t x d : β → ℝ} {F : VPath β} {m k : ℕ}

theorem zero_width (g : Filter β) (x : β → ℝ) : Width g 0 x := by
  rw [Width,zero_mul]
  exact isBigO_zero _ _

theorem LogJet.real (h : LogJet m g t F x) (hk : k ≤ m) :
    (fun a => iteratedDeriv k (realPart F a) (t a)) =O[g] cost x (loss x) k := by
  refine IsBigO.trans ?_ (h.bound k hk)
  refine IsBigO.of_bound' ?_
  filter_upwards [h.at_order hk] with a ha
  rw [show iteratedDeriv k (realPart F a) (t a) = _ from iteratedDeriv_re ha]
  exact abs_re_le_norm _

theorem LogJet.real_upper (h : LogJet m g t F x) (hx : Tendsto x g atTop) (hk : k ≤ m) :
    ∀ᶠ a in g, |iteratedDeriv k (realPart F a) (t a)| ≤ x a ^ (9/8:ℝ) := by
  have he := ((h.real hk).trans_isLittleO (cost_small hx (by norm_num : (0:ℝ)<1/8) k)).bound one_pos
  filter_upwards [he,hx.eventually_gt_atTop 0] with a he ha
  rw [show (1:ℝ)+1/8 = 9/8 by norm_num,one_mul,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _)] at he
  exact he

theorem LogJet.point_rate (h : LogJet 2 g t F x) (hr : RateBounds g x d)
    (hx : ∀ a, realPart F a (t a) = x a) (hd : ∀ᶠ a in g, deriv (realPart F a) (t a) = d a) :
    ∀ᶠ a in g, PointRate (realPart F a) (t a) := by
  filter_upwards [h.smooth,hd,hr.grows.eventually_ge_atTop 16,hr.lower,
    h.real_upper hr.grows (by omega : 1 ≤ 2),h.real_upper hr.grows le_rfl] with a hf hd hg hl hu ha
  have hf' : ContDiffAt ℝ 2 (realPart F a) (t a) := reCLM.contDiff.contDiffAt.comp _ hf
  have hd' : ContDiffAt ℝ 1 (deriv (realPart F a)) (t a) := hf'.derivWithin (by norm_num)
  rw [iteratedDeriv_one] at hu
  rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at ha
  refine ⟨(hf'.differentiableAt (by norm_num)).hasDerivAt,
    (hd'.differentiableAt one_ne_zero).hasDerivAt,?_,?_,?_,?_⟩
  · rwa [hx]
  · rwa [hx,hd]
  · rw [hx]; exact le_of_abs_le hu
  · rwa [hx]

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i j : Fin (n+1)} {R : L.Ray g}

namespace Ray

theorem realPart_horizontal (R : L.Ray g) (i : Fin (n+1)) :
    realPart (R.horizontal.path i) = R.realFn i := by
  funext a u
  simp only [realPart,Slice.path,horizontal_line]
  rfl

theorem realPart_gap (R : L.Ray g) (i j : Fin (n+1)) :
    realPart (R.horizontal.path i - R.horizontal.path j) = R.realFn i - R.realFn j := by
  rw [← R.realPart_horizontal,← R.realPart_horizontal]
  rfl

theorem Slice.Bounds.real_value [l.NeBot] (b : R.horizontal.Bounds 2 i) (h : R.Smooth) :
    ∀ᶠ a in g, PointRate (R.realFn i a) (R.height a) := by
  have he : LogJet 2 g R.height (R.horizontal.path i) (R.F i) := b.value
  rw [← R.realPart_horizontal]
  refine he.point_rate (h.rates _).logRate ?_ ?_
  · rw [R.realPart_horizontal]; exact fun _ => rfl
  · rw [R.realPart_horizontal]; exact Eventually.of_forall fun _ => rfl

theorem Slice.Bounds.real_gap [l.NeBot] (b : R.horizontal.Bounds 2 i) (h : R.Smooth)
    (hj : j < i) (b' : R.horizontal.Bounds 2 j) :
    ∀ᶠ a in g, PointRate (R.realFn i a - R.realFn j a) (R.height a) := by
  have he : LogJet 2 g R.height (R.horizontal.path i - R.horizontal.path j) (R.F i - R.F j) :=
    b.gaps j hj
  change ∀ᶠ a in g, PointRate ((R.realFn i - R.realFn j) a) (R.height a)
  rw [← R.realPart_gap]
  refine he.point_rate ((h.rates _).gaps j hj) ?_ ?_
  · rw [R.realPart_gap]; exact fun _ => rfl
  · rw [R.realPart_gap]
    filter_upwards [b.real_value h,b'.real_value h] with a hi hj
    exact (hi.first.sub hj.first).deriv

theorem Smooth.adjacent_upper [l.NeBot] (h : R.Smooth) (h0 : i ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ a in g, R.gapD i a ≤ K * R.G i a * R.D (prev i) a := by
  obtain ⟨K,hK⟩ := (h.adjacent_rate h0).bound
  refine ⟨max 1 K,le_max_left ..,?_⟩
  filter_upwards [hK,((R.grows i).2.1 _ (prev_lt h0)).eventually_ge_atTop 0,
    (h.D_grows (prev i)).eventually_ge_atTop 0] with a ha hg hd
  have hh : 0 ≤ R.G i a * R.D (prev i) a := mul_nonneg hg hd
  rw [Pi.mul_apply,Real.norm_of_nonneg hh] at ha
  rw [mul_assoc]
  exact (le_of_abs_le ha).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hh)

end Ray

variable [l.NeBot] (L) (B M : ℝ)

/-- The real estimates of (F1), uniformly on the entire ray and in the tests. -/
theorem forward_rates :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u → ∀ i,
      PointRate (L.realPath a b i) u ∧ ∀ j < i, PointRate (L.realPath a b i - L.realPath a b j) u := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  have hb (i : Fin (n+1)) : R.horizontal.Bounds 2 i :=
    L.forward_bounds R.horizontal 2 (zero_width _ _)
  have hp : ∀ᶠ p in L.packets B M, ∀ i, PointRate (R.realFn i p) (R.height p) ∧
      ∀ j < i, PointRate (R.realFn i p - R.realFn j p) (R.height p) := by
    refine eventually_all.mpr fun i => ((hb i).real_value h).and (eventually_all.mpr fun j => ?_)
    by_cases hj : j < i
    · exact ((hb i).real_gap h hj (hb j)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ he => (hj he).elim
  exact L.packets_iff.mp hp

theorem forward_adjacent (h0 : i ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        K * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u := by
  obtain ⟨K,hK,h⟩ := (L.forward_smooth B M).adjacent_upper h0
  exact ⟨K,hK,L.packets_iff.mp h⟩

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.RealJets

section -- module Hilbert16.Defects.Vertical



/-! The vertical Taylor bound (5.8) for cutoff defects. A dependent
logarithm is evaluated on the slab of its leading scale. This slab can
be much wider than the one determined by the logarithm's own rate. -/

noncomputable section

open Filter Asymptotics Function Set Complex Topology

namespace Hilbert16.Flags

lemma even_taylor {f : ℝ → ℝ} {v C : ℝ} (he : (fun x => f (-x)) =ᶠ[𝓝 0] f)
    (hf : ∀ x, |x| ≤ |v| → ContDiffAt ℝ 2 f x ∧ |iteratedDeriv 2 f x| ≤ C) :
    |f v - f 0| ≤ C * v ^ 2 := by
  have hz := he.deriv_eq
  rw [deriv_comp_neg, neg_zero] at hz
  have h₀ : deriv f 0 = 0 := by linarith
  let S := Icc (-|v|) |v|
  have hs : Convex ℝ S := convex_Icc _ _
  have h0 : 0 ∈ S := abs_le.mp (by simp)
  have hv : v ∈ S := abs_le.mp le_rfl
  have hp (x) (hx : x ∈ S) := hf _ (abs_le.mpr hx)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hp _ h0).2
  have hd (x) (hx : x ∈ S) : DifferentiableAt ℝ (deriv f) x :=
    ((hp x hx).1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb (x) (hx : x ∈ S) : ‖deriv (deriv f) x‖ ≤ C := by
    have hh := (hp x hx).2
    rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hh
    exact hh
  have hu (x) (hx : x ∈ S) : ‖deriv f x‖ ≤ C * |v| := by
    have h := hs.norm_image_sub_le_of_norm_deriv_le hd hb h0 hx
    rw [h₀, sub_zero, sub_zero, Real.norm_eq_abs x] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hC)
  have h := hs.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hp x hx).1.differentiableAt (by norm_num)) hu h0 hv
  simpa only [sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] using h

namespace Layout.Ray

variable {α β γ : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {q : Filter γ} {R : L.Ray g} {w : β → ℝ} {m : ℕ} {r : Fin (n+1)}

lemma Slice.child_jet (S : R.Slice w q) (h : R.Smooth) (hr : L.dep r)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r))
    (ht : ∀ i, L.dep i → Jet m q S.time (S.test i) 1 1) :
    LogJet m q S.time (S.path r) (R.F r ∘ S.idx) := by
  have hc := (controls_of_remainder (L.coeff_pos hr) (R.Z_grows _)
    (R.dep_remainder hr (R.grows _).1 (R.grows _).2.1)).2
  have hl : ∀ i, (L.coeff r i : ℂ) ≠ 0 → i ≤ L.child r :=
    fun _ h => L.coeff_le_child (ofReal_ne_zero.mp h)
  have he : S.path r = fun a v =>
      (∑ i, (L.coeff r i : ℂ) * Complex.exp (S.path i a v)) + S.test r a v := by
    funext a v
    rw [S.rule, Layout.rule, if_pos hr]
  rw [he]
  refine LogJet.affine (c := fun i => (L.coeff r i : ℂ)) (X := fun i => R.Z i ∘ S.idx)
    (V := fun i a v => Complex.exp (S.path i a v)) ((R.grows _).1.comp S.tends)
    ?_ (fun i _ => (R.Z_grows i).comp S.tends) ?_ (ht r hr)
  · intro i hi
    have hw' := hw.mono (h.D_bigO (hl i hi))
    have hb' := hb.mono (hl i hi)
    exact S.exp_bound h hw' hb' (S.bounds h i hw' hb' (fun j _ => ht j))
  intro i hi
  rcases (hl i hi).eq_or_lt with rfl | hlt
  · exact hc.comp_tendsto S.tends
  exact ((R.Z_separated hlt).isBigO.trans hc).comp_tendsto S.tends

omit [l.NeBot] in
lemma vertical_path_sample (R : L.Ray g) (w : β → ℝ) (r : Fin (n+1)) (p : β × ℝ) :
    (R.vertical w).path r p = R.P r p.1 := by
  funext v
  unfold Slice.path
  rw [R.vertical_line]
  rfl

lemma Smooth.child_taylor (h : R.Smooth) (hr : L.dep r)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r))
    (ht : ∀ i, L.dep i → Jet 2 (slab g w) Prod.snd ((R.vertical w).test i) 1 1)
    (he : ∀ᶠ a in g, (fun v => (R.P r a (-v)).re) =ᶠ[𝓝 0] realPart (R.P r) a) :
    ∀ᶠ p in slab g w, |(sample (R.P r) p).re - R.F r p.1| ≤ R.F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  have hu := (R.vertical w).child_jet h hr hw hb ht
  have hc := hu.real_upper ((R.grows r).1.comp (R.vertical w).tends) le_rfl
  have hd : ∀ᶠ p in slab g w, ContDiffAt ℝ 2 (realPart (R.P r) p.1) p.2 ∧
      |iteratedDeriv 2 (realPart (R.P r) p.1) p.2| ≤ R.F r p.1 ^ (9/8:ℝ) := by
    filter_upwards [hu.smooth,hc] with p h₁ h₂
    rw [R.vertical_path_sample] at h₁
    change |iteratedDeriv 2 (fun v => ((R.vertical w).path r p v).re) p.2| ≤ _ at h₂
    rw [R.vertical_path_sample] at h₂
    exact ⟨reCLM.contDiff.contDiffAt.comp _ h₁,h₂⟩
  refine slab_iff.mpr ?_
  filter_upwards [he,slab_iff.mp hd] with a ha h₁ v hv
  have hh := even_taylor (f := realPart (R.P r) a) ha (fun x hx => h₁ x (hx.trans hv))
  simpa only [sample,realPart,R.P_center,ofReal_re] using hh

end Layout.Ray

namespace Layout

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ}
  (L : Layout f l n) {B M : ℝ} {r : Fin (n+1)} {w : L.Packet B M → ℝ}

lemma forward_taylor (hr : L.dep r) (hw : Width (L.packets B M) w ((L.forward B M).D (L.child r))) :
    ∀ᶠ p in slab (L.packets B M) w, |(sample ((L.forward B M).P r) p).re - (L.forward B M).F r p.1|
      ≤ (L.forward B M).F r p.1 ^ (9/8:ℝ) * p.2 ^ 2 := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  refine h.child_taylor hr hw (L.forward_controlled hw) (fun i hi => ?_) ?_
  · exact (R.vertical w).holo_test (Eventually.of_forall fun p => ⟨p.2.1.2,p.2.2.2⟩)
      (hw.zero (h.D_grows _)) hi 2
  refine Eventually.of_forall fun a => ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos] with v hv
  have hu : point (R.height a) v ∈ window B := by
    have ht : -B ≤ R.height a := a.2.2.2
    simp only [window,mem_ofPred_eq,point_re,point_im,abs_lt]
    exact ⟨by linarith,hv⟩
  have he := L.path_conj (R.anchor a) (a.2.1.2.symmetric _ hu) r
  change (L.path (R.anchor a) (R.test a) r (point (R.height a) (-v))).re = _
  rw [point_neg]
  exact (congrArg Complex.re he).trans (conj_re _)

end Layout
end Hilbert16.Flags

end
end -- module Hilbert16.Defects.Vertical

section -- module Hilbert16.Defects.Track



/-! The comparison estimates in increasing order of scale. The current
logarithm is indexed by the predecessor of i. -/

noncomputable section

namespace Hilbert16.Defects

open Set Filter Topology Flags Flags.Layout

variable {S : Set ℝ} {M K : ℝ} {n : ℕ} {i j : Fin (n+1)}

namespace Track

variable {F : Fin (n+1) → ℝ → ℝ} (E : Track S M F i) {k : Fin (n+1)} {u : ℝ}

include E

lemma le (h : k ≤ j) (hu : u ∈ S) : F k u ≤ F j u := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  exact sub_nonneg.mp ((E.between h).pos hu).le

end Track

variable {F : Fin (n+1) → ℝ → ℝ} {E : Track S M F i}

namespace Site

variable (Q : Site E j K) {k l : Fin (n+1)}

lemma D_pos (k) : 0 < Q.D k := (E.log k).speed_pos Q.hu
lemma X_pos (k) : 0 < Q.X k := (E.log k).pos Q.hu
lemma X_one (k) : 1 ≤ Q.X k := le_trans (by norm_num) ((E.log k).large Q.u Q.hu)
lemma D_le (h : k ≤ l) : Q.D k ≤ Q.D l := sub_nonneg.mp (E.sub_rate h Q.hu).1
lemma X_le (h : k ≤ l) : Q.X k ≤ Q.X l := E.le h Q.hu
lemma D_upper (k) : Q.D k ≤ Q.X k ^ 2 := (E.log k).upper_sq Q.hu
lemma in_sector (hk : k ≤ j) : |(Q.z k).im| ≤ Real.pi/2 := by
  rcases hk.eq_or_lt with rfl | h
  · exact Q.sector
  exact (Q.phases j le_rfl _ h).le.trans Q.sector

lemma η_nonneg (hk : k ≤ j) : 0 ≤ Q.η k :=
  Real.cos_nonneg_of_mem_Icc (abs_le.mp (Q.in_sector hk))

lemma η_mono (hl : l ≤ k) (hk : k ≤ j) : Q.η k ≤ Q.η l := by
  rcases hl.eq_or_lt with rfl | h
  · exact le_rfl
  rw [η,η,← Real.cos_abs (Q.z k).im,← Real.cos_abs (Q.z l).im]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    ((Q.in_sector hk).trans (half_le_self Real.pi_pos.le)) (Q.phases k hk _ h).le

lemma top : Q.point.T = Q.X i := by
  change F (prev i) Q.u + (F i Q.u - F (prev i) Q.u) = F i Q.u
  ring

lemma speed : Q.point.g.speed Q.point.u = Q.D i - Q.D (prev i) := E.speed Q.hu

lemma tube : Q.point.V = Real.exp (Q.X i) / Q.D i := by
  rw [Point.V, Q.top,Q.speed]
  change _ / (Q.D (prev i) + (Q.D i - Q.D (prev i))) = _
  ring

end Site
end Hilbert16.Defects

end
end -- module Hilbert16.Defects.Track

section -- module Hilbert16.Defects.Forms



/-! The two forms of defect weight. -/

noncomputable section

namespace Hilbert16.Defects.Site

open Set Filter Topology Flags Flags.Layout

variable {S : Set ℝ} {M K : ℝ} {n N : ℕ} {F : Fin (n+1) → ℝ → ℝ}
  {i j k l r s : Fin (n+1)} {E : Track S M F i} (Q : Site E j K)

lemma ge_next {k : Fin (n+1)} (hk : prev i < k) : i ≤ k :=
  le_of_not_gt fun h => hk.not_ge (le_prev h)

lemma earlier (hN : 2 ≤ N) (hk : i ≤ k) (hr : k ≤ r) {β : ℝ}
    (hβ : 1 ≤ K * β * Q.D k)
    (hη : Q.η (prev i) ≤ K * β * (1 + (Q.D k - Q.D (prev i)))) :
    Secondary Q.point N (Q.X r) β := by
  have hp : 0 ≤ K * β := (pos_of_mul_pos_left (zero_lt_one.trans_le hβ) (Q.D_pos k).le).le
  have hD : Q.D k ≤ Q.X r ^ N := (Q.D_upper k).trans ((pow_le_pow_left₀ (Q.X_pos k).le
    (Q.X_le hr) 2).trans (pow_le_pow_right₀ (Q.X_one r) hN))
  refine ⟨Q.top.trans_le (Q.X_le (hk.trans hr)), hβ.trans (mul_le_mul_of_nonneg_left hD hp),
    Q.X k - Q.X i, Q.D k - Q.D i, sub_nonneg.mpr (Q.X_le hk), ?_, (E.sub_rate hk Q.hu).2, ?_⟩
  · rw [Q.top]
    linarith [Q.X_le hr]
  rw [Q.speed]
  convert hη using 1 <;> first | rfl | ring

/-- The collar condition on a junction only needs an upper bound for
the cosine times the junction rate. -/
lemma junction (hN : 2 ≤ N) (hj : i ≤ j) (hc : 8 * (1 + Q.D j * Q.η j) ≤ K) :
    ∃ H : Weight Q.point N, H.Valid M ∧ H.R = Q.X j ∧ H.U = Real.exp (Q.X j) / Q.D j := by
  have hp := Q.D_pos j
  have h₁ := (Q.phases j le_rfl _ ((prev_lt E.nz).trans_le hj)).upper
  change Q.D j * Q.η (prev i) ≤ 8 * (Q.D j * Q.η j + (Q.D j - Q.D (prev i))) at h₁
  have hh : 8 ≤ K := by linarith [mul_nonneg hp.le (Q.η_nonneg le_rfl)]
  have h₂ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (Q.D_le Q.current))
  have h : Secondary Q.point N (Q.X j) (1 / Q.D j) := by
    apply Q.earlier hN hj le_rfl <;> field_simp <;> linarith
  refine ⟨⟨Q.X j,Q.X j,1 / Q.D j,h⟩, .inl rfl,rfl,?_⟩
  unfold Weight.U
  ring

namespace Buffer

variable {Q} (b : Q.Buffer N)
include b

lemma outer_scale (hr : i ≤ r) {β : ℝ} (ha : Q.η (prev i) ≤ β) :
    Secondary Q.point N (Q.X r) β := by
  have hK := Q.point.K_pos
  have hp : 0 ≤ β := Q.angle.le.trans ha
  have hx := Q.X_pos (prev i)
  refine Secondary.outer (Q.top.trans_le (Q.X_le hr)) (b.outer.trans ?_) ha
  gcongr
  exact Q.X_le ((prev_lt E.nz).le.trans hr)

lemma scale (hk : k ≤ j) (hr : i ≤ r) (hr' : k ≤ r) :
    Secondary Q.point N (Q.X r) (Q.η k) := by
  rcases le_or_gt k (prev i) with h | h
  · exact b.outer_scale hr (Q.η_mono h Q.current)
  have hi := ge_next h
  have hβ := b.inner k hi hk
  apply Q.earlier b.order hi hr' (by linarith)
  have h₁ := (Q.phases k hk _ h).upper
  change Q.D k * Q.η (prev i) ≤ 8 * (Q.D k * Q.η k + (Q.D k - Q.D (prev i))) at h₁
  apply le_of_mul_le_mul_left _ (Q.D_pos k)
  linarith only [h₁, mul_le_mul_of_nonneg_right b.const (mul_nonneg (Q.D_pos k).le (Q.η_nonneg hk)),
    mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr (Q.D_le h.le))]

lemma leading (hs : s ≤ j) : ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ q ≤ 16 * Q.η s ∧
    Leading Q.point N (E.log s) q := by
  rcases lt_trichotomy (prev i) s with h | rfl | h
  · have hi := ge_next h
    have ht := b.scale hs hi le_rfl
    exact ⟨Q.η s,ht.pos,Q.η_le _,by linarith [ht.pos],.early ht.lower ht.loss⟩
  · have ht : 0 < Q.η (prev i) := Q.angle
    exact ⟨_, ht,Q.η_le _, by linarith,.equal rfl le_rfl b.outer⟩
  let q := max (Q.η (prev i)) ((Q.D (prev i) - Q.D s) / Q.D (prev i))
  have hp := Q.D_pos (prev i)
  have ht : 0 < Q.η (prev i) := Q.angle
  have hq : q ≤ 1 := max_le (Q.η_le _) ((div_le_one hp).mpr (sub_le_self _ (Q.D_pos s).le))
  have hc := (Q.phases (prev i) Q.current _ h).lower
  change Q.D (prev i) * Q.η (prev i) + (Q.D (prev i) - Q.D s) ≤ 16 * Q.D (prev i) * Q.η s at hc
  have ha : q ≤ 16 * Q.η s := max_le (by linarith [Q.η_mono h.le Q.current])
    ((div_le_iff₀ hp).mpr (by linarith [mul_pos hp ht]))
  refine ⟨q,ht.trans_le (le_max_left _ _),hq,ha,.later (E.between h) ?_ ?_ (le_max_left _ _) ?_⟩
  · intro v _
    change F (prev i) v = F s v + (F (prev i) v - F s v)
    ring
  · change Q.D (prev i) = Q.D s + (E.between h).speed Q.u
    rw [E.diff_speed h Q.hu]
    unfold D
    ring
  change (E.between h).speed Q.u ≤ q * Q.D (prev i)
  rw [E.diff_speed h Q.hu]
  exact (div_le_iff₀ hp).mp (le_max_right _ _)

end Buffer

/-- Real and complex estimates for a dependent scale with leading index s. -/
public structure Dominant (Q : Site E j K) (r s : Fin (n+1)) : Prop where
  order : j < r
  lead : s ≤ j
  upper : ∀ v ∈ S, F r v ≤ M * Real.exp (F s v)
  lower : Real.exp (Q.X s) ≤ M * Q.X r
  real : 16 * Q.η s * Real.exp (Q.X s) ≤ M * (Q.z r).re
  taylor : Q.X r - (Q.z r).re ≤ Q.X r ^ (9/8:ℝ) * Q.t ^ 2

lemma cutoff (b : Q.Buffer N) (h : Q.Dominant r s)
    (k : Option (Fin (n+1))) (hk : ∀ l ∈ k, l ≤ j) :
    ∃ H : Weight Q.point N, H.Valid M ∧ H.R = (Q.z r).re ∧
      H.U = Real.exp (Q.z r).re * secondary Q.z k := by
  have hi := ge_next (Q.current.trans_lt h.order)
  have hb : Secondary Q.point N (Q.X r) (secondary Q.z k) := by
    cases k with
    | none => exact b.outer_scale hi (Q.η_le _)
    | some k =>
      have he := hk k (by simp)
      exact b.scale he hi (he.trans h.order.le)
  let H : Weight Q.point N := ⟨Q.X r, (Q.z r).re, secondary Q.z k, hb⟩
  obtain ⟨q,hq,hq',ha,hl⟩ := b.leading h.lead
  have hh := (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans h.real
  have hp : 0 < (Q.z r).re := pos_of_mul_pos_right
    ((mul_pos hq (Real.exp_pos _)).trans_le hh) (by linarith [E.fixed])
  refine ⟨H, .inr ⟨⟨E.log s, q, hq, hq', hl, ?_, ?_, ?_, ?_, fun _ => hh, .inr ?_⟩⟩, rfl, rfl⟩
  · exact (h.upper Q.u Q.hu).trans (mul_le_mul_of_nonneg_right Q.const (Real.exp_pos _).le)
  · exact h.lower.trans (mul_le_mul_of_nonneg_right Q.const (Q.X_pos r).le)
  · intro v hv
    exact ((sub_le_self (F i v) ((E.log (prev i)).pos hv).le).trans (E.le hi hv)).trans (h.upper v hv)
  · exact hh.trans (mul_le_mul_of_nonneg_right Q.const hp.le)
  · exact h.taylor.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
      (Real.rpow_nonneg (Q.X_pos r).le _) (by linarith [b.const])) (sq_nonneg _))

end Hilbert16.Defects.Site

end
end -- module Hilbert16.Defects.Forms

section -- module Hilbert16.Flags.UniformRate



/-!
# A common adjacent-gap constant

The threshold may depend on the tests and backstep. The
constant multiplying the smaller rate is absolute.
-/

open Filter Asymptotics Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i j k : Fin (n+1)}

namespace Ray.Smooth

variable (h : R.Smooth)
include h

theorem rate_order (hj : j ≤ i) : R.D j ≤ᶠ[g] R.D i := by
  rcases hj.eq_or_lt with rfl | hlt
  · exact Eventually.of_forall fun _ => le_rfl
  exact ((h.D_gap_grows hlt).eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h

theorem leading_gap (hi : L.dep i) :
    ∃ k < i, ∃ c : ℝ, 0 < c ∧ (R.G i - c • R.Z k) =o[g] R.Z k ∧
      (R.gapD i - c • R.W k) =o[g] R.W k := by
  have hp := prev_lt ((Fin.zero_le _).trans_lt (L.child_lt hi)).ne'
  by_cases hj : L.dep (prev i)
  · obtain ⟨k,hk,hc,he⟩ := L.positive_difference hi hj hp
    exact ⟨k,hk,_,sub_pos.mpr hc,R.dep_difference hi hj he (R.grows k).1 (R.grows k).2.1,
      h.dep_difference hi hj he (fun t _ => h.rates t)⟩
  refine ⟨_,L.child_lt hi,_,L.coeff_pos hi,?_,?_⟩
  · rw [G,sub_right_comm]
    exact (R.dep_remainder hi (R.grows _).1 (R.grows _).2.1).sub
      (R.below_last_dependent hi hj (R.grows _).1)
  rw [gapD,sub_right_comm]
  exact (h.dep_remainder hi (fun t _ => h.rates t)).sub (h.below_last_dependent hi hj (h.rates _))

theorem adjacent_eight (h0 : i ≠ 0) : ∀ᶠ a in g, R.gapD i a ≤ 8 * R.G i a * R.D (prev i) a := by
  have hp := prev_lt h0
  have hg : ∀ᶠ a in g, 0 ≤ R.G i a := ((R.grows i).2.1 _ hp).eventually_ge_atTop 0
  have hd := (h.D_grows (prev i)).eventually_ge_atTop 1
  by_cases hi : L.dep i
  · obtain ⟨k,hk,c,hc,hx,hy⟩ := h.leading_gap hi
    have hx := (controls_of_remainder hc (R.Z_grows k) hx).1
    have hy := (controls_of_remainder hc (h.rates k).W_grows hy).1
    filter_upwards [hx,hy,h.rate_order (le_prev hk),hd,hg] with a hx hy hl hd hg
    calc
      _ ≤ 2*c*R.W k a := hy.2
      _ ≤ (2*c*R.Z k a)*R.D (prev i) a := by
        rw [W,Pi.mul_apply,← mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (mul_nonneg (by positivity) (R.Z_pos _ _).le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by linarith)
  by_cases hj : L.dep (prev i)
  · let p := prev i
    have hch := L.chain p
    have ht : Tendsto (R.T p) g atTop := headTower_grows _ (R.Z_grows _)
    have hlt : R.F p =o[g] R.T p := hch.lt_tower
      (fun j _ => (R.grows j).1) (fun j _ => (R.grows j).2.2) (hch.endpoints.2.2.2 hj)
    have he := (hlt.trans (littleO_square ht)).bound (by norm_num : (0:ℝ)<1/2)
    filter_upwards [hd,hg,he,(h.towerD_small hj).bound one_pos,h.eq_rule i,
      (R.grows_X hi).eventually_ge_atTop 0] with a hd hg he ht hr hx
    change ‖R.F (prev i) a‖ ≤ 1/2 * ‖R.T (prev i) a^2‖ at he
    rw [Real.norm_of_nonneg (sq_nonneg _)] at he
    have hd0 := zero_le_one.trans hd
    rw [one_mul,Real.norm_of_nonneg hd0] at ht
    have heq : R.G i a = R.T (prev i) a ^ 2 + R.X i a - R.F (prev i) a := by
      rw [G,R.eq_tower hi h0 hj]; rfl
    have ht' : R.T (prev i) a^2 ≤ 2 * R.G i a := by linarith [le_of_abs_le he]
    have hx' : R.X i a ≤ R.G i a := by linarith [le_of_abs_le he,sq_nonneg (R.T (prev i) a)]
    simp only [gapD,Pi.sub_apply,hr,rateRule,hi,h0,hj,↓reduceIte]
    have hh := mul_le_mul_of_nonneg_left (le_of_abs_le ht) (sq_nonneg (R.T (prev i) a))
    have hu := mul_le_mul_of_nonneg_right ht' hd0
    linarith only [hh,hu,hx',hd0,hg,le_mul_of_one_le_right hg hd]
  by_cases hc : L.capped i
  · filter_upwards [hg,hd,h.eq_cap hc,(R.grows_X hi).eventually_gt_atTop 0,
      (h.D_grows (L.cap i)).eventually_ge_atTop 1,h.rate_order (le_prev (L.cap_spec hc).1)]
      with a hg hd he hx hk hl
    rw [he]
    have hh := (capRate_bounds hx (R.Y_positive i a) hk).2.trans hl
    linarith only [mul_le_mul_of_nonneg_left hh hg,mul_nonneg hg (zero_le_one.trans hd)]
  filter_upwards [hg,hd,h.eq_rule i] with a hg hd he
  have hh : R.gapD i a = R.G i a := by simp [gapD,R.eq_slow hi h0 hj hc,he,rateRule,hi,h0,hj,hc]
  rw [hh]
  linarith only [le_mul_of_one_le_right hg hd,hg]

end Ray.Smooth

theorem forward_adjacent_eight (L : Layout f l n) (B M : ℝ) (h0 : i ≠ 0) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ u, -B ≤ u →
      L.rate a b i u - L.rate a b (prev i) u ≤
        8 * (L.realPath a b i u - L.realPath a b (prev i) u) * L.rate a b (prev i) u :=
  L.packets_iff.mp ((L.forward_smooth B M).adjacent_eight h0)

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.UniformRate

section -- module Hilbert16.Defects.Dominance



/-! The fixed flag constants in the leading-term comparison. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Asymptotics

variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {i j k r : Fin (n+1)} {M A : ℝ} (L : Layout f l n)

theorem exists_fixed : ∃ M, L.Fixed M := by
  have hf : ∀ᶠ M : ℝ in atTop, ∀ r, L.dep r →
      128 ≤ M * L.coeff r (L.child r) ∧ 2 * L.coeff r (L.child r) ≤ M ∧
        ∀ k, -2 * L.coeff r k ≤ M * L.coeff r (L.child r) := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · have h := L.coeff_pos hr
      have ht := tendsto_id.atTop_mul_const h
      filter_upwards [ht.eventually_ge_atTop 128, eventually_ge_atTop (2 * L.coeff r (L.child r)),
        eventually_all.mpr fun k => ht.eventually_ge_atTop (-2 * L.coeff r k)] with M h₁ h₂ h₃ _
      exact ⟨h₁,h₂,h₃⟩
    exact Eventually.of_forall fun _ he => (hr he).elim
  obtain ⟨M,h₁,h₂⟩ := ((eventually_ge_atTop 8).and hf).exists
  exact ⟨M,h₁,fun r h => (h₂ r h).1,fun r h => (h₂ r h).2.1,fun r h => (h₂ r h).2.2⟩

variable {L} (H : L.Fixed M) {R : L.Ray g}

include H in
lemma Fixed.pos : 0 < M := by linarith [H.large]

include H in
lemma Fixed.real_bounds [l.NeBot] (hr : L.dep r) :
    ∀ᶠ a in g, R.F r a ≤ M * R.Z (L.child r) a ∧ R.Z (L.child r) a ≤ M * R.F r a := by
  have hc := controls_of_remainder (L.coeff_pos hr) (R.Z_grows _)
    (R.dep_remainder hr (R.grows _).1 (R.grows _).2.1)
  filter_upwards [hc.1] with a ha
  have hp := R.Z_pos (L.child r) a
  refine ⟨ha.2.trans (mul_le_mul_of_nonneg_right (H.upper r hr) hp.le),?_⟩
  linarith [mul_le_mul_of_nonneg_left ha.1 H.pos.le, mul_le_mul_of_nonneg_right (H.lower r hr) hp.le]

include H in
lemma Fixed.real_sum (hr : L.dep r) (hA : M ≤ A) (z : Fin (n+1) → ℝ)
    (hz : ∀ k < L.child r, 0 ≤ z k) (hb : A * (∑ k ∈ Finset.Iio (L.child r), z k) ≤ z (L.child r)) :
    L.coeff r (L.child r) / 2 * z (L.child r) ≤ ∑ k, L.coeff r k * z k := by
  let s := L.child r
  let c := L.coeff r s
  have hc : 0 < c := L.coeff_pos hr
  have he : ∑ k, L.coeff r k * z k =
      (∑ k ∈ Finset.Iio s, L.coeff r k * z k) + c * z s := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    congr 1
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_Iio.mp hk).ne, Finset.mem_univ _⟩
    intro k hk hks
    have h : L.coeff r k = 0 := by
      by_contra hh
      exact hks (Finset.mem_Iio.mpr (lt_of_le_of_ne (L.coeff_le_child hh) (Finset.mem_erase.mp hk).1))
    rw [h,zero_mul]
  have hh : -(A*c/2) * (∑ k ∈ Finset.Iio s, z k) ≤ ∑ k ∈ Finset.Iio s, L.coeff r k * z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (hz k (Finset.mem_Iio.mp hk))
    have h : -2 * L.coeff r k ≤ M*c := H.signed r hr k
    linarith [mul_le_mul_of_nonneg_right hA hc.le]
  rw [he]
  change c/2 * z s ≤ _
  change A * _ ≤ z s at hb
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

namespace Ray

variable {w : β → ℝ} {N : ℕ} {U : ℝ}

lemma margin_power [l.NeBot] (R : L.Ray g) (i : Fin (n+1)) (hN : U+1 < (N : ℝ)) :
    ∀ᶠ a in g, R.Z i a / R.F i a ^ N ≤ R.margin i U a := by
  have ht := (R.grows i).1
  filter_upwards [ht.eventually (Defects.rpow_major (4 * (2:ℝ) ^ (U+1)) hN),
    ht.eventually_gt_atTop 0] with a ha hp
  unfold margin
  refine div_le_div_of_nonneg_left (R.Z_pos _ _).le (by positivity) ?_
  rw [Real.mul_rpow two_pos.le hp.le, ← mul_assoc, ← Real.rpow_natCast]
  exact ha

lemma margin_grows [l.NeBot] (R : L.Ray g) (i : Fin (n+1)) (U : ℝ) :
    Tendsto (R.margin i U) g atTop := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [R.margin_power i hN,(R.grows i).1.eventually_gt_atTop 0,
    (R.grows i).1.eventually (Defects.poly_exp B N one_pos)] with a h₁ h₂ h₃
  rw [one_mul] at h₃
  exact ((le_div_iff₀ (by positivity)).mpr h₃).trans h₁

variable [l.NeBot] (h : R.Smooth)
include h

/-- On the buffered side one can control all the signed lower terms
at once. A bound for the background affects only the threshold. -/
lemma Smooth.dep_dominant (H : L.Fixed M) (hA : M ≤ A) (hr : L.dep r) (B U : ℝ)
    (hw : Width g w (R.D (L.child r))) (hb : R.Controlled w (L.child r)) :
    ∀ᶠ p in R.sector w (L.child r), ∀ K ∈ Icc 2 U,
      0 ≤ (sample (R.side (L.child r) A K) p).re → -B ≤ (sample (R.B r) p).re →
      16 * Real.cos (R.angle (L.child r) p) * R.Z (L.child r) p.1 ≤ M * (sample (R.P r) p).re := by
  let s := L.child r
  let c := L.coeff r s
  have hc : 0 < c := L.coeff_pos hr
  filter_upwards [h.side_buffer hw hb A U,h.later_nonneg hw hb, h.realZ_bounds hw hb,
    R.sector_fst.eventually ((R.margin_grows s U).eventually_ge_atTop (max 0 (4*B/c)))]
    with p hp hn hh hm K hK hside hbg
  have hd := hp K hK hside
  have hp' : 0 ≤ A * (∑ k ∈ Finset.Iio s, R.realZ k p) :=
    mul_nonneg (H.pos.le.trans hA) (Finset.sum_nonneg fun k hk => hn _ (Finset.mem_Iio.mp hk))
  change A * (∑ k ∈ Finset.Iio s, R.realZ k p) + R.margin s U p.1 ≤ R.realZ s p at hd
  have h₁ : R.margin s U p.1 ≤ R.realZ s p := by linarith
  have h₂ : 0 ≤ R.margin s U p.1 := (le_max_left _ _).trans hm
  have h₃ := (div_le_iff₀ hc).mp ((le_max_right _ _).trans (hm.trans h₁))
  have hs := H.real_sum hr hA (fun k => R.realZ k p) hn ((le_add_of_nonneg_right h₂).trans hd)
  have he : (sample (R.P r) p).re =
      (∑ k, L.coeff r k * R.realZ k p) + (sample (R.B r) p).re := by
    unfold sample
    rw [R.P_dep hr]
    simp [realZ,cZ,sample]
  change c/2 * R.realZ s p ≤ _ at hs
  have hz : c/4 * R.realZ s p ≤ (sample (R.P r) p).re := by linarith
  have h₄ : 128 ≤ M*c := H.lower r hr
  have hh' : R.Z s p.1 / 2 * Real.cos (R.angle s p) ≤ R.realZ s p := hh.1
  change 16 * Real.cos (R.angle s p) * R.Z s p.1 ≤ _
  linarith only [hh',mul_le_mul_of_nonneg_right h₄ (h₂.trans h₁),mul_le_mul_of_nonneg_left hz H.pos.le]

end Ray
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Dominance


section -- module Hilbert16.Defects.Strip



/-! Uniform estimates on the first sector of each strip. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology

variable {α β : Type*} {l : Filter α} {g : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {j k r : Fin (n+1)} {M A U ε : ℝ} {N : ℕ}

namespace Ray

variable [l.NeBot] {R : L.Ray g} {w : β → ℝ} (h : R.Smooth)
include h

lemma Smooth.side_poly (hA : 0 ≤ A) (hN : U+1 < (N : ℝ))
    (hw : Width g w (R.D j)) (hb : R.Controlled w j) :
    ∀ᶠ p in R.sector w j, ∀ K ∈ Icc 2 U, (sample (R.side j A K) p).re ≤ R.realZ j p ∧
      (0 ≤ (sample (R.side j A K) p).re → 1 ≤ 2 * Real.cos (R.angle j p) * R.F j p.1 ^ N) := by
  filter_upwards [h.later_sum_nonneg hw hb,h.correction_buffer hw hb U,h.realZ_bounds hw hb,
    R.sector_fst.eventually (R.margin_power j hN),R.sector_fst.eventually
      ((R.grows j).1.eventually_gt_atTop 0)] with p hp hc hr hm hF K hK
  have hh := hc K hK
  have hd : (sample (R.side j A K) p).re + R.margin j U p.1 ≤ R.realZ j p := by
    rw [R.side_re,R.later_re]
    linarith only [mul_nonneg hA hp,hh.2]
  refine ⟨by linarith [hh.1],fun hz => ?_⟩
  have hu := (div_le_iff₀ (pow_pos hF N)).mp
    (hm.trans ((le_add_of_nonneg_left hz).trans (hd.trans hr.2)))
  apply le_of_mul_le_mul_left _ (R.Z_pos j p.1)
  linarith only [hu]

end Ray

variable [l.NeBot] (H : L.Fixed M) {B Y C : ℝ}

include H in
lemma Fixed.forward_strip (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) (j : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → ∀ u, -B ≤ u → ∀ t, |t| ≤ C / L.rate a b j u →
    |L.phase a b j u t| ≤ Real.pi/2 → L.Strip M U ε N j t (fun k => L.realPath a b k u)
      (fun k => L.rate a b k u) (fun k => L.path a b k (point u t))
      (fun k p => L.sideRe a b k A p u t) := by
  let R := L.forward B Y
  let w := fun a => C / R.D j a
  have h := L.forward_smooth B Y
  have hw : Width (L.packets B Y) w (R.D j) := h.width C j
  have hb := L.forward_controlled hw
  have h₁ : ∀ᶠ p in R.sector w j, ∀ k < j,
      PhaseComparison (R.angle j p) (R.angle k p) (R.D j p.1) (R.D k p.1) ∧
        max 1 ε ≤ R.D k p.1 * Real.cos (R.angle k p) := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k < j
    · exact ((h.relative_phase hk hw hb).and
        ((h.nesting hk hw hb).eventually_ge_atTop _)).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (hk hh).elim
  have h₂ : ∀ᶠ p in R.sector w j, ∀ r, L.dep r → L.child r = j →
      (∀ K ∈ Icc 2 U, 0 ≤ (sample (R.side j A K) p).re →
        16 * Real.cos (R.angle j p) * R.Z j p.1 ≤ M * (sample (R.P r) p).re) ∧
      R.F r p.1 - (sample (R.P r) p).re ≤ R.F r p.1 ^ (9/8:ℝ) * p.2^2 := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r ∧ L.child r = j
    · obtain ⟨hr,rfl⟩ := hr
      filter_upwards [h.dep_dominant H hA hr Y U hw hb,(L.forward_taylor hr hw).filter_mono inf_le_left,
        (L.forward_window hw).filter_mono inf_le_left] with p hp ht hz _ _
      have hg := p.1.2.1.2.bounded _ hz r hr
      exact ⟨fun K hK hs => hp K hK hs (neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hg)),
        by rw [abs_sub_comm] at ht; exact le_of_abs_le ht⟩
    exact Eventually.of_forall fun _ h h' => (hr ⟨h,h'⟩).elim
  have h₃ : ∀ᶠ p in R.sector w j, L.Strip M U ε N j p.2
      (fun k => R.F k p.1) (fun k => R.D k p.1) (fun k => sample (R.P k) p)
      (fun k K => (sample (R.side k A K) p).re) := by
    have hv := (h.angular j hw hb).value
    have hv' := (hv.real_error hw).eventually (Icc_mem_nhds (by norm_num : -(1:ℝ)<0) one_pos)
    filter_upwards [R.in_sector,h₁,h₂,h.realZ_bounds hw hb,h.side_poly (H.pos.le.trans hA) hN hw hb,
      eventually_inf_principal.mp (h.side_inside he hw hb A),
      hv.phase_size.filter_mono inf_le_left,hv'.filter_mono inf_le_left] with p ht hp hd ha hs hl hi hr
    rw [signed_eq_abs hi.1] at hi
    exact ⟨ht,hi.2.2,abs_le.mpr hr,fun k hk => (hp k hk).1,fun k hk => (hp k hk).2,ha,fun K hK => (hs K hK).1,
      fun K hK he => (hl he K hK.1).2,fun K hK => (hs K hK).2,
      fun r hr hh => (hd r hr hh).1,fun r hr hh => (hd r hr hh).2⟩
  exact L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp h₃))

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Strip

section -- module Hilbert16.Defects.Along



/-! Simultaneous quantitative bounds on a forward ray with a bounded
holomorphic test. Uniformity includes the whole real interval. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M A B C U ε : ℝ} {N : ℕ}

variable {L a b} {T Y : ℝ} (H : L.Fixed M)

include H in
theorem Fixed.along [l.NeBot] (hi : i ≠ 0) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → L.Along a b M A B C U ε N i T := by
  let R := L.forward B Y
  have hd : ∀ᶠ p in L.packets B Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (H.forward_strip (B := B) (Y := Y) (C := C) hA hN he)
  filter_upwards [L.forward_rates B Y, L.forward_adjacent_eight B Y hi, L.packets_iff.mp hd,
    L.packets_iff.mp hg, (L.grows_anchorLog 0).eventually_ge_atTop 1,hs]
    with a ha hb hd hg hf hs b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real (real_mem_window hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁

namespace Along

variable (D : L.Along a b M A B C U ε N i T) {z : ℂ}
include D

lemma smaller (hk : k < j) (hz : L.FirstSector a b B C j z) {p : ℝ} (hp : p ∈ Icc 2 U) :
    0 < L.reScale a b k z ∧ L.reScale a b k z / 2 ≤ (L.sideFn a b k A p z).re := by
  have hc := (D.strip j z hz).nest k hk
  have hh := D.strip k z (D.nest hk.le hz)
  have hη := pos_of_mul_pos_right ((zero_lt_one.trans_le (le_max_left _ _)).trans_le hc)
    ((D.track.log k).speed_pos hz.1).le
  exact ⟨(mul_pos (half_pos (Real.exp_pos _)) hη).trans_le hh.amplitude.1,
    hh.lower p hp ((le_max_right _ _).trans hc)⟩

lemma current (hj : prev i ≤ j) (hz : L.FirstSector a b B C j z) {p : ℝ}
    (hp : p ∈ Icc 2 U) (hs : j = prev i → 0 ≤ (L.sideFn a b j A p z).re) :
    1 ≤ 2 * L.cosine a b (prev i) z * L.realPath a b (prev i) z.re ^ N := by
  apply (D.strip _ _ (D.nest hj hz)).poly p hp
  rcases hj.eq_or_lt with rfl | h
  · exact hs rfl
  have hh := D.smaller h hz hp
  exact (half_pos hh.1).le.trans hh.2

end Along
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Along

section -- module Hilbert16.Defects.Realization



/-! Realization of the two weight forms on forward flag paths. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M K A B C U ε J T X W : ℝ} {N : ℕ}

lemma exists_request (M C U ε J : ℝ) (hU : 2 ≤ U) (he : 0 < ε) :
    ∃ K N, Request M C U ε J K N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  obtain ⟨K,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop (2*C)).and
    ((eventually_ge_atTop 8).and ((eventually_ge_atTop (8*(1+J))).and (eventually_ge_atTop (8/ε)))))).exists
  exact ⟨K,N,h₁,h₂,hU,hN,by exact_mod_cast (show (2:ℝ) ≤ N by linarith),h₃,h₄,(div_le_iff₀ he).mp h₅⟩

variable {L a b} {z : ℂ}

namespace Along

variable (D : L.Along a b M A B C U ε N i T)
  (P : Request M C U ε J K N) (hj : prev i ≤ j) (hz : L.FirstSector a b B C j z)
  (h : L.DefectForm a b A U ε J i j z X W)

include D P hj hz h in
lemma polynomial : 1 ≤ 2 * L.cosine a b (prev i) z * L.realPath a b (prev i) z.re ^ N := by
  cases h with
  | junction hi _ =>
    exact D.current hj hz ⟨le_rfl,P.upper⟩ (fun he => (((prev_lt D.track.nz).trans_le hi).ne' he).elim)
  | cutoff _ _ _ _ _ _ hb _ =>
    obtain ⟨p,hp,hs⟩ := hb
    exact D.current hj hz hp (fun _ => hs)

include D P hj hz h in
lemma angle_pos : 0 < L.cosine a b (prev i) z :=
  pos_of_mul_pos_right (pos_of_mul_pos_left (zero_lt_one.trans_le (D.polynomial P hj hz h))
    (pow_nonneg ((D.track.log _).pos hz.1).le _)) two_pos.le

/-- The comparison uses the real part of the whole scale. It therefore
also applies to the uncorrected side and the growth factors of §5.19. -/
public def site : Site D.track j K where
  current := hj
  const := P.fixed
  u := z.re
  hu := hz.1
  t := z.im
  width := by
    have hh := (D.track.value (prev i) _ hz.1).lower
    have hw := (D.nest hj hz).2.1
    linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg z.im),hw,P.height]
  z m := L.path a b m z
  phases k hk := (D.strip k z (D.nest hk hz)).phases
  sector := hz.2.2
  angle := D.angle_pos P hj hz h
  x := L.reScale a b (prev i) z
  nonneg := (mul_nonneg (half_pos (Real.exp_pos _)).le (D.angle_pos P hj hz h).le).trans
    (D.strip _ z (D.nest hj hz)).amplitude.1
  upper := (D.strip _ z (D.nest hj hz)).amplitude.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right D.track.fixed (Real.exp_pos _).le) (D.angle_pos P hj hz h).le)

lemma site_buffer (he : i ≤ j → ε ≤ L.rate a b j z.re * L.cosine a b j z) :
    (D.site P hj hz h).Buffer N := by
  let Q := D.site P hj hz h
  refine ⟨P.order,(D.polynomial P hj hz h).trans ?_,?_,P.large⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [P.large]) Q.angle.le) (pow_nonneg (Q.X_pos _).le _)
  intro k hk hk'
  have h₁ : ε ≤ Q.D k * Q.η k := by
    rcases hk'.eq_or_lt with rfl | hlt
    · exact he hk
    exact (le_max_right _ _).trans ((D.strip j z hz).nest k hlt)
  exact P.margin.trans (by rw [mul_assoc,mul_comm (Q.η k)]; gcongr; linarith [P.large])

lemma dominant (hr : L.dep r) (ho : j < r) (hl : L.child r ≤ j)
    {p : ℝ} (hp : p ∈ Icc 2 U) (hs : 0 ≤ (L.sideFn a b j A p z).re) :
    (D.site P hj hz h).Dominant r (L.child r) := by
  have hs' : 0 ≤ (L.sideFn a b (L.child r) A p z).re := by
    rcases hl.eq_or_lt with he | h'
    · rwa [he]
    have hh := D.smaller h' hz hp
    exact (half_pos hh.1).le.trans hh.2
  have hd := D.strip _ z (D.nest hl hz)
  exact ⟨ho,hl,fun v hv => (D.dep r hr v hv).1,(D.dep r hr _ hz.1).2,
    hd.leading r hr rfl p hp hs',hd.taylor r hr rfl⟩

lemma valid : ∃ H : Weight (D.site P hj hz h).point N, H.Valid M ∧ H.R = X ∧ H.U = W := by
  let Q := D.site P hj hz h
  cases h with
  | junction hi hc =>
    have h₁ : 8 * (1 + Q.D j * Q.η j) ≤ K := by
      change 8 * (1 + L.rate a b j z.re * L.cosine a b j z) ≤ K
      linarith [P.collar]
    exact Q.junction P.order hi h₁
  | cutoff r k hr ho hl hk hp he =>
    obtain ⟨p,hp,hs⟩ := hp
    exact Q.cutoff (D.site_buffer P hj hz _ he) (D.dominant P hj hz _ hr ho hl hp hs) k hk

end Along
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Realization

section -- module Hilbert16.Defects.Geometry



/-! Size of collar and central targets (§5.4) and geometry of the
large-slope tube (§5.14). -/

noncomputable section

namespace Hilbert16.Flags.Layout.Along

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T p c : ℝ} {N : ℕ} {z : ℂ}
  (D : L.Along a b M A B C U ε N i T)

include D

/-- The lower bound only needs membership in the first sector at i.
It holds throughout the collar and the transition to the side. -/
lemma collar_size (hp : p ∈ Icc 2 U) (hz : L.FirstSector a b B C i z) :
    (1/64:ℝ) * Real.exp (L.realPath a b (prev i) z.re) * L.speedAt a b i z.re /
      L.rate a b i z.re ≤ (L.sideFn a b (prev i) A p z).re := by
  have hi := prev_lt D.track.nz
  have ht := D.strip i z hz
  have hs := D.strip (prev i) z (D.nest hi.le hz)
  have hr : 0 < L.rate a b i z.re := (D.track.log _).speed_pos hz.1
  have hh := (ht.phases _ hi).lower
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp ht.sector)
  have h₁ : L.speedAt a b i z.re ≤ 16*L.rate a b i z.re*L.cosine a b (prev i) z :=
    (le_add_of_nonneg_left (mul_nonneg hr.le hc)).trans hh
  have h₂ := (D.smaller hi hz hp).2
  rw [div_le_iff₀ hr]
  have h₃ : Real.exp (L.realPath a b (prev i) z.re) * L.cosine a b (prev i) z ≤
      4 * (L.sideFn a b (prev i) A p z).re := by
    unfold cosine
    unfold reScale at h₂
    linarith only [hs.amplitude.1,h₂]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (L.realPath a b (prev i) z.re)).le,
    mul_le_mul_of_nonneg_left h₃ hr.le]

lemma collar_upper (hz : L.FirstSector a b B C i z) (hJ : 0 ≤ J)
    (hc : L.rate a b i z.re * L.cosine a b i z ≤ J) :
    L.reScale a b (prev i) z ≤ 16*(1+J)*Real.exp (L.realPath a b (prev i) z.re)*
      L.speedAt a b i z.re / L.rate a b i z.re := by
  have hi := prev_lt D.track.nz
  have ht := D.strip i z hz
  have hs := D.strip (prev i) z (D.nest hi.le hz)
  have hr : 0 < L.rate a b i z.re := (D.track.log _).speed_pos hz.1
  have hh := (ht.phases _ hi).upper
  have hg : 1 ≤ L.speedAt a b i z.re := by
    have hg := D.track.g.fast hz.1
    rwa [D.track.speed hz.1] at hg
  have h₁ : L.rate a b i z.re * L.cosine a b (prev i) z ≤ 8*(1+J)*L.speedAt a b i z.re := by
    change L.rate a b i z.re * L.cosine a b (prev i) z ≤
      8*(L.rate a b i z.re * L.cosine a b i z + L.speedAt a b i z.re) at hh
    linarith only [hh,hc,mul_le_mul_of_nonneg_left hg hJ]
  have h₂ : L.reScale a b (prev i) z ≤ 2 * Real.exp (L.realPath a b (prev i) z.re) *
      L.cosine a b (prev i) z := hs.amplitude.2
  rw [le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (L.realPath a b (prev i) z.re)).le,
    mul_le_mul_of_nonneg_right h₂ hr.le]

lemma central_size (hz : L.FirstSector a b B C (prev i) z) (hp : p ∈ Icc 2 U)
    (hc : 0 < c) (hT : ε ≤ 2*c*T) (hη : 4*c ≤ L.cosine a b (prev i) z) :
    c * Real.exp (L.realPath a b (prev i) z.re) ≤ (L.sideFn a b (prev i) A p z).re ∧
      L.reScale a b (prev i) z / 2 ≤ (L.sideFn a b (prev i) A p z).re := by
  have hs := D.strip (prev i) z hz
  have hr : 0 < L.rate a b (prev i) z.re := (D.track.log _).speed_pos hz.1
  have ht : T ≤ 2 * L.rate a b (prev i) z.re :=
    (D.large _ hz.1).1.trans (by linarith [(D.track.value (prev i) _ hz.1).lower])
  have h₁ : ε ≤ L.rate a b (prev i) z.re * L.cosine a b (prev i) z := by
    linarith only [hT,mul_le_mul_of_nonneg_left hη hr.le,mul_le_mul_of_nonneg_left ht hc.le]
  have hh := hs.lower p hp h₁
  refine ⟨?_,hh⟩
  have h₂ : Real.exp (L.realPath a b (prev i) z.re) / 2 * L.cosine a b (prev i) z ≤
      L.reScale a b (prev i) z := hs.amplitude.1
  exact (show c * Real.exp (L.realPath a b (prev i) z.re) ≤ L.reScale a b (prev i) z / 2 by
    linarith [mul_le_mul_of_nonneg_left hη (Real.exp_pos (L.realPath a b (prev i) z.re)).le]).trans hh

/-- The adjacent phase may already be outside its first sector in the tube. -/
lemma tube_size (hz : L.FirstSector a b B C (prev i) z) (hK : 8 ≤ K)
    (hw : 2 * |z.im| * L.rate a b i z.re ≤ K)
    (hs : 4 * |z.im| * L.rate a b (prev i) z.re ≤ 1) :
    1 ≤ K * L.cosine a b (prev i) z ∧ |z.im| * L.realPath a b i z.re ≤ K := by
  have hh := D.strip (prev i) z hz
  have h₁ := (cos_right_angle (abs_nonneg _) hz.2.2).1
  rw [Real.cos_abs] at h₁
  have hp : 1/4 ≤ L.cosine a b (prev i) z := by
    unfold cosine
    linarith only [h₁,hh.phase,hs,Real.two_le_pi]
  have h₂ := mul_le_mul_of_nonneg_left (D.track.value i _ hz.1).lower (abs_nonneg z.im)
  exact ⟨by nlinarith, by linarith⟩

end Hilbert16.Flags.Layout.Along

end
end -- module Hilbert16.Defects.Geometry

section -- module Hilbert16.Defects.Forward



/-! Defect comparisons on the forward ray. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

variable {L a b} (P : Request M C U ε J K N)

include P in
theorem Request.comparisons (hM : 0 < M) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ T, ε ≤ 2*c*T ∧ ∀ {a b i B}, L.Along a b M A B C U ε N i T →
      L.Comparisons a b M K A B C U ε J c ρ R q Y i := by
  obtain ⟨T,hT⟩ := Weight.estimates hM hc hρ (show 2 ≤ K by linarith [P.large]) P.order
    hR hq (show 0 ≤ Y+1 by linarith)
  let t := max T (ε / (2*c))
  have ht : T ≤ t := le_max_left _ _
  have he : ε ≤ 2*c*t := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  refine ⟨t,he,?_⟩
  intro a b i B D j hj z hz X W form
  let Q := D.site P hj hz form
  obtain ⟨H,h,HX,HW⟩ := D.valid P hj hz form
  have hs := D.nest hj hz
  have hv := D.large _ hz.1
  have h₀ := hT Q.point H (ht.trans hv.1) h
  have hg : T ≤ Q.point.g.val Q.point.u := ht.trans hv.2
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact ((Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (D.floor _ hz.1) two_pos.le)).trans
      h₀.envelope).trans_eq HW
  · have h₁ := h₀.growth hg
    rw [HW] at h₁
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by linarith [Q.point.nonneg,Q.point.one_le_τ] : 0 ≤ 1 + Q.point.x + Q.point.τ.val Q.point.u)).trans h₁
  · have h₁ := h₀.difference hg
    rw [HX] at h₁
    change Y+1 ≤ X - L.realPath a b (prev i) z.re at h₁
    linarith [(abs_le.mp (D.strip _ z hs).real_error).2]
  · intro hw hh
    obtain ⟨hp,hf⟩ := D.tube_size hs P.large hw hh
    have h₁ := h₀.tube hp (by rw [Q.top]; exact hf)
    rw [Q.tube,HW] at h₁
    exact h₁
  · intro v hv' hh y hy hr
    have hd : Q.point.g.speed v = L.speedAt a b i v := D.track.speed hv'
    have hu : Q.point.g.speed v + Q.point.τ.speed v = L.rate a b i v := by
      rw [hd]
      exact sub_add_cancel _ _
    have h₁ := h₀.collar v hv' (ht.trans (D.large _ hv').1) (by rw [hd]; exact hh)
      y (by rw [hu,hd]; exact hy) hr
    rw [HW,Rate.weight,hd] at h₁
    exact h₁
  · intro v hv' y hy hr
    have h₁ := h₀.central D.track.adj Q.upper v hv' (ht.trans (D.large _ hv').2) y hy hr
    rw [HW] at h₁
    exact h₁

/-- Comparison of the uncorrected weights (B1)–(B4), with a central
exponent fixed before the finite request. -/
theorem Fixed.forward_comparisons [l.NeBot] (H : L.Fixed M) (hi : i ≠ 0) (hA : M ≤ A)
    (P : Request M C U ε J K N) (he : 0 < ε) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) (D : ℝ) :
    ∃ T, ε ≤ 2*c*T ∧ ∀ᶠ a in l, ∀ b, L.Holo B D b →
      L.Along a b M A B C U ε N i T ∧ L.Comparisons a b M K A B C U ε J c ρ R q Y i := by
  obtain ⟨T,h₁,h₂⟩ := P.comparisons (L := L) (A := A) H.pos hc hρ hR hq hY
  refine ⟨T,h₁,?_⟩
  filter_upwards [H.along (B := B) (C := C) (T := T) (Y := D) hi hA P.polynomial he] with a ha b hb
  exact ⟨ha b hb,h₂ (ha b hb)⟩

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Forward

section -- module Hilbert16.Flags.Regularity



/-!
# Regularity of the contour and side functions

The implicit function agrees with the first crossing by uniqueness
on the vertical segment. No prior continuity of the selected root
is needed.
-/

open Filter Set Function Complex
open scoped Topology ContDiff

noncomputable section

namespace Hilbert16.Flags

theorem smooth_root {m : ℕ∞ω} (hm : m ≠ 0) {F : ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {u : ℝ}
    (hw : ContinuousAt w u) (hv : v u ∈ Ioo 0 (w u)) (hz : F (u,v u) = 0)
    (hu : ∀ᶠ x in 𝓝 u, ∀ t ∈ Ioo 0 (w x), F (x,t) = 0 → t = v x)
    (hf : ContDiffAt ℝ m F (u,v u)) (hs : deriv (fun t => F (u,t)) (v u) ≠ 0) :
    ContDiffAt ℝ m v u := by
  have hi : ((fderiv ℝ F (u,v u)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
    have hd := ((hf.differentiableAt hm).hasFDerivAt.comp (v u) (hasFDerivAt_prodMk_right u (v u)))
    rw [← hd.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hs), by
      ext
      change (1:ℝ) * deriv (fun t => F (u,t)) (v u) = _
      rw [one_mul]
      rfl⟩
  let f := hf.implicitFunction hm hi
  have he : f u = v u := hf.implicitFunction_apply_self hm hi
  have hreg : ContDiffAt ℝ m f u := hf.contDiffAt_implicitFunction hm hi
  have hc := hreg.continuousAt
  have heq : f =ᶠ[𝓝 u] v := by
    filter_upwards [hu, hf.eventually_apply_implicitFunction hm hi,
      hc.eventually (lt_mem_nhds (he.symm ▸ hv.1)), hc.eventually_lt hw (he.symm ▸ hv.2)]
      with x hu hx hl hh
    exact hu (f x) ⟨hl,hh⟩ (hx.trans hz)
  exact hreg.congr_of_eventuallyEq heq.symm

theorem analytic_point (p : ℝ × ℝ) : AnalyticAt ℝ (fun p => point p.1 p.2) p := by
  exact ((ofRealCLM.analyticAt _).comp analyticAt_fst).add
    (((ofRealCLM.analyticAt _).comp analyticAt_snd).mul analyticAt_const)

theorem analytic_re {f : ℂ → ℂ} {p : ℝ × ℝ} (h : AnalyticAt ℂ f (point p.1 p.2)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => (f (point p.1 p.2)).re) p :=
  (reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (x := p) (analytic_point p))

theorem analytic_im {f : ℂ → ℂ} {p : ℝ × ℝ} (h : AnalyticAt ℂ f (point p.1 p.2)) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => (f (point p.1 p.2)).im) p :=
  (imCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (x := p) (analytic_point p))

theorem analytic_re_real {f : ℂ → ℂ} {u : ℝ} (h : AnalyticAt ℂ f u) :
    AnalyticAt ℝ (fun t : ℝ => (f t).re) u :=
  (reCLM.analyticAt _).comp ((h.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt u))

variable {θ S : ℝ → ℝ → ℝ} {d y : ℝ → ℝ} {u C ε : ℝ}

theorem smooth_crossing {m : ℕ∞ω} (hm : m ≠ 0) (hd : ContinuousAt d u)
    (ht : ∀ᶠ x in 𝓝 u, Turning (θ x) C (d x)) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (hf : ContDiffAt ℝ m (uncurry θ) (u,crossing (θ u) (y u))) (he : ContDiffAt ℝ m y u) :
    ContDiffAt ℝ m (fun x => crossing (θ x) (y x)) u := by
  have ht' := ht.self_of_nhds
  have hy' := hy.self_of_nhds
  have hh := ht'.hit hy'
  refine smooth_root (F := fun p => θ p.1 p.2 - y p.1) (w := fun x => min C 2/d x)
    hm (continuousAt_const.div hd ht'.rate.ne') hh.1 (sub_eq_zero.mpr hh.2) ?_
    (hf.sub (he.comp _ contDiffAt_fst)) ?_
  · filter_upwards [ht,hy] with x ht hy t ht' he
    exact ht.mono.injOn ⟨ht'.1.le,ht'.2.le.trans ht.end_le⟩ (ht.hit_mem hy)
      ((sub_eq_zero.mp he).trans (ht.hit hy).2.symm)
  change deriv (fun t => θ u t - y u) _ ≠ 0
  rw [deriv_sub_const]
  exact ((half_pos ht'.rate).trans_le (ht'.slope _ (ht'.hit_mem hy'))).ne'

theorem smooth_side {m : ℕ∞ω} (hm : m ≠ 0) (hd : ContinuousAt d u)
    (hs : ∀ᶠ x in 𝓝 u, SideSegment (θ x) (S x) C (d x) ε)
    (hf : ContDiffAt ℝ m (uncurry S) (u,sideHeight (S u))) :
    ContDiffAt ℝ m (fun x => sideHeight (S x)) u := by
  have h := hs.self_of_nhds
  have hh := h.graph
  have hl := h.interval.1.trans hh.1.1
  have hu := hh.1.2.trans h.interval.2.2
  have ht : sideHeight (S u) ∈ Icc 0 (C/d u) := ⟨hl.le,hu.le.trans h.turn.end_le⟩
  refine smooth_root (F := uncurry S) (w := fun x => min C 2/d x) hm
    (continuousAt_const.div hd h.turn.rate.ne') ⟨hl,hu⟩ hh.2 ?_ hf ?_
  · filter_upwards [hs] with x h t ht he
    obtain ⟨h₁,h₂⟩ := h.sign (Ioo_subset_Icc_self ht)
    change S x t = 0 at he
    exact le_antisymm (le_of_not_gt fun e => (h₂.mpr e).ne he)
      (le_of_not_gt fun e => (h₁.mpr e).ne' he)
  have hy := goodAngle_mem h.epsilon h.large
  have he := h.turn.mono (h.turn.hit_mem hy) ht hh.1.1
  rw [(h.turn.hit hy).2] at he
  have hr := (h.turn.compare rightAngle_mem ht).2.mpr hh.1.2
  exact (h.slope _ ht ((goodAngle_bounds h.epsilon h.large).1.trans he.le)
    (hr.le.trans (by linarith [Real.pi_pos]))).ne

end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Regularity

section -- module Hilbert16.Flags.Domain



/-!
# The connected buffered domain

The side is a zero barrier along the entire ray. This identifies
its component even when the original strip extends far beyond
the first right angle and contains other positive regions.
-/

open Filter Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

theorem region_preconnected {B : ℝ} {v : ℝ → ℝ} (hv : ∀ u, -B ≤ u → 0 < v u)
    (hc : ContinuousOn v (Ici (-B))) : IsPreconnected (region B v) := by
  let X := Ici (-B) ×ˢ Ioo (-1:ℝ) 1
  let f := fun p : ℝ × ℝ => point p.1 (p.2*v p.1)
  have he : f '' X = region B v := by
    ext z
    constructor
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
      have hp := hv u hu
      simp only [region, mem_ofPred_eq, f, point_re, point_im, abs_mul, abs_of_pos hp]
      exact ⟨hu, mul_lt_of_lt_one_left hp (abs_lt.mpr ht)⟩
    rintro ⟨hu,ht⟩
    have hp := hv _ hu
    refine ⟨(z.re,z.im/v z.re), ⟨hu,abs_lt.mp ?_⟩, ?_⟩
    · rw [abs_div, abs_of_pos hp, div_lt_one hp]
      exact ht
    simp [f, hp.ne']
  rw [← he]
  have hf : ContinuousOn (fun p : ℝ × ℝ => v p.1) X :=
    hc.comp continuous_fst.continuousOn fun _ hp => hp.1
  refine (isPreconnected_Ici.prod isPreconnected_Ioo).image f ?_
  exact (continuous_ofReal.comp continuous_fst).continuousOn.add
    ((continuous_ofReal.comp_continuousOn (continuous_snd.continuousOn.mul hf)).mul continuousOn_const)

theorem region_component {B : ℝ} {v : ℝ → ℝ} {X : Set ℂ}
    (hv : ∀ u, -B ≤ u → 0 < v u) (hc : ContinuousOn v (Ici (-B)))
    (hsub : region B v ⊆ X) (hsep : ∀ s ∈ X, -B ≤ s.re ∧ |s.im| ≠ v s.re) :
    connectedComponentIn X (-B : ℝ) = region B v := by
  let b : ℂ := (-B : ℝ)
  have hb : b ∈ region B v := by simpa [region,b] using hv _ le_rfl
  refine Subset.antisymm ?_ ((region_preconnected hv hc).subset_connectedComponentIn hb hsub)
  have hsep' : ∀ s ∈ connectedComponentIn X b, -B ≤ s.re ∧ |s.im| ≠ v s.re :=
    fun s hs => hsep s (connectedComponentIn_subset _ _ hs)
  intro s hs
  refine ⟨(hsep' _ hs).1,lt_of_not_ge fun hge => ?_⟩
  obtain ⟨t,ht,he⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
    (mem_connectedComponentIn (hsub hb)) hs continuous_im.abs.continuousOn
    (hc.comp continuous_re.continuousOn (fun t ht => (hsep' t ht).1)) hb.2.le hge
  exact (hsep' t ht).2 he

namespace Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)

public def rightLevel (u : ℝ) := rightHeight (L.phase a b i u)

variable {C A ε}

theorem holomorphic_geometry [l.NeBot] (M U : ℝ)
    (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, L.Geometry a b i B C A K ε := by
  filter_upwards [L.holomorphic_strip (B+1) M C i, L.holomorphic_sides (B+1) M hc ha he U i]
    with a hstrip hside b hb K hk
  exact ⟨fun u hu => hside b hb u hu K hk,
    fun u hu v hv => (hstrip b hb u hu v hv).2,
    fun u hu v hv => hb.symmetric _ (hstrip b hb u hu v hv).1⟩

namespace Geometry

variable {L a b i B K} (h : L.Geometry a b i B C A K ε) {u v : ℝ}
include h

theorem at_height (hu : -B ≤ u) :
    SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε :=
  h.segment u (by linarith)

theorem near_height (hu : -B ≤ u) :
    ∀ᶠ x in 𝓝 u, SideSegment (L.phase a b i x) (L.sideRe a b i A K x) C (L.rate a b i x) ε :=
  (eventually_gt_nhds (by linarith : -(B+1) < u)).mono fun x hx => h.segment x hx.le

theorem location (hu : -B ≤ u) :
    0 < L.goodLevel a b i ε u ∧ L.goodLevel a b i ε u < L.sideLevel a b i A K u ∧
      L.sideLevel a b i A K u < L.rightLevel a b i u ∧ L.rightLevel a b i u < min C 2 / L.rate a b i u :=
  let ht := h.at_height hu
  ⟨ht.interval.1,ht.graph.1.1,ht.graph.1.2,ht.interval.2.2⟩

theorem side_pos (hu : -B ≤ u) : 0 < L.sideLevel a b i A K u :=
  (h.location hu).1.trans (h.location hu).2.1

theorem side_lt (hu : -B ≤ u) : L.sideLevel a b i A K u < min C 2 / L.rate a b i u :=
  (h.location hu).2.2.1.trans (h.location hu).2.2.2

theorem rate_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.rate a b i) u := by
  have ht := (h.at_height hu).turn
  have hp := (h.strip u (by linarith) 0 (by rw [abs_zero]; exact ht.end_pos.le.trans ht.end_le)).2 i le_rfl
  rw [point_zero] at hp
  exact (analytic_re_real hp).deriv

theorem side_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.sideLevel a b i A K) u := by
  let v := L.sideLevel a b i A K u
  have hv := (h.side_lt hu).le.trans (h.at_height hu).turn.end_le
  have hv' := (abs_of_pos (h.side_pos hu)).trans_le hv
  obtain ⟨hp,hf⟩ := h.strip u (by linarith) v hv'
  have hc := analytic_re (p := (u,v)) (L.sideFn_analytic hf hp A K)
  exact (smooth_side top_ne_bot (h.rate_analytic hu).continuousAt (h.near_height hu)
    hc.contDiffAt).analyticAt

theorem phase_analytic {y : ℝ → ℝ} (hu : -B ≤ u) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (ha : AnalyticAt ℝ y u) :
    AnalyticAt ℝ (fun t => crossing (L.phase a b i t) (y t)) u := by
  let v := crossing (L.phase a b i u) (y u)
  have ht := (h.at_height hu).turn
  have hm := ht.hit_mem hy.self_of_nhds
  have hp := (h.strip u (by linarith) v ((abs_of_nonneg hm.1).trans_le hm.2)).2 i le_rfl
  have hc := analytic_im (p := (u,v)) hp
  exact (smooth_crossing top_ne_bot (h.rate_analytic hu).continuousAt
    ((h.near_height hu).mono fun _ ht => ht.turn) hy hc.contDiffAt ha.contDiffAt).analyticAt

theorem right_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.rightLevel a b i) u :=
  h.phase_analytic hu (Eventually.of_forall fun _ => rightAngle_mem) analyticAt_const

theorem good_analytic (hu : -B ≤ u) : AnalyticAt ℝ (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos hs.epsilon hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large,hs.epsilon])
  refine h.phase_analytic hu ((h.near_height hu).mono fun _ hs => goodAngle_mem hs.epsilon hs.large) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).analyticAt.comp (x := u)
    (analyticAt_const.div (h.rate_analytic hu) hd.ne')

theorem even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.sideRe a b i A K u |v| = L.sideRe a b i A K u v := by
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  have hu' : -(B+1) ≤ u := by linarith
  rw [abs_of_nonpos he, sideRe, point_neg,
    L.sideFn_conj a (h.symmetric _ hu' _ hv) (h.strip _ hu' _ hv).1, conj_re]

theorem phase_even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.phase a b i u |v| = |L.phase a b i u v| := by
  have hh := (h.at_height hu).turn.angle_nonneg ⟨abs_nonneg _,hv⟩
  rw [← abs_of_nonneg hh]
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  rw [abs_of_nonpos he, phase, point_neg, L.path_conj a (h.symmetric _ (by linarith) _ hv), conj_im,
    abs_neg]

theorem sign (hu : -B ≤ u) (hv : |v| ≤ min C 2/L.rate a b i u) :
    (0 < L.sideRe a b i A K u v ↔ |v| < L.sideLevel a b i A K u) ∧
    (L.sideRe a b i A K u v < 0 ↔ L.sideLevel a b i A K u < |v|) := by
  rw [← h.even hu (hv.trans (h.at_height hu).turn.end_le)]
  exact (h.at_height hu).sign ⟨abs_nonneg _,hv⟩

/-- Equality with the entire component, without restricting the strip constant above. -/
theorem domain_eq : L.domain a b i B C A K = region B (L.sideLevel a b i A K) := by
  refine region_component (fun _ hu => h.side_pos hu)
    (fun _ hu => (h.side_analytic hu).continuousAt.continuousWithinAt) ?_ ?_
  · rintro z ⟨hu,hv⟩
    have hh := (hv.trans (h.side_lt hu)).le
    have hp := (h.sign hu hh).1.mpr hv
    rw [sideRe, point_re_im] at hp
    exact ⟨⟨hu,hh.trans (h.at_height hu).turn.end_le⟩,hp⟩
  rintro z ⟨⟨hu,_⟩,hp⟩
  refine ⟨hu, fun he => ?_⟩
  have hh := (h.sign hu (he.trans_le (h.side_lt hu).le)).1
  rw [sideRe,point_re_im] at hh
  exact (hh.mp hp).ne he

theorem closed_sector {s : ℂ} (hs : s ∈ closedRegion B (L.sideLevel a b i A K)) :
    s ∈ L.angularStrip a b i B C ∧ |(L.path a b i s).im| < Real.pi/2 ∧
      0 ≤ (L.sideFn a b i A K s).re := by
  obtain ⟨hu,hv⟩ := hs
  have ht := h.at_height hu
  have he := hv.trans (h.side_lt hu).le
  have he' := he.trans ht.turn.end_le
  have hh := (ht.turn.compare rightAngle_mem ⟨abs_nonneg _,he'⟩).2.mpr
    (hv.trans_lt (h.location hu).2.2.1)
  rw [h.phase_even hu he',phase,point_re_im] at hh
  have hp := (h.sign hu he).2
  rw [sideRe,point_re_im] at hp
  exact ⟨⟨hu,he'⟩,hh,le_of_not_gt fun h => (hp.mp h).not_ge hv⟩

theorem closure_subset : closure (L.domain a b i B C A K) ⊆ closedRegion B (L.sideLevel a b i A K) := by
  rw [h.domain_eq]
  have he : IsClosed {z : ℂ | -B ≤ z.re} := isClosed_le continuous_const continuous_re
  have hh : ContinuousOn (fun s : ℂ => L.sideLevel a b i A K s.re) {s | -B ≤ s.re} :=
    fun s hs => ((h.side_analytic hs).continuousAt.comp continuous_re.continuousAt).continuousWithinAt
  have hc : IsClosed (closedRegion B (L.sideLevel a b i A K)) :=
    he.isClosed_le continuous_im.abs.continuousOn hh
  exact closure_minimal (fun _ hs => ⟨hs.1,hs.2.le⟩) hc

end Geometry

/-- Lemma 4.24(iv), including the left edge and the sides. -/
theorem outer_domain [l.NeBot] (M U : ℝ) {A' : ℝ}
    (hc : Real.pi/2 < C) (ha : 0 ≤ A') (haa : A' ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ K' ∈ Ioc K U,
      closure (L.domain a b i B C A K) ⊆ L.domain a b i B C A' K' := by
  have hs := L.forward_smooth (B+1) M
  have hw := hs.width C i
  have hb := L.forward_controlled hw
  have he := (hs.side_margin hw hb U U).and (hs.correction_buffer hw hb U)
  have hu := L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp he))
  filter_upwards [hu,L.holomorphic_geometry i B M U hc (ha.trans haa) one_pos,
    L.holomorphic_geometry i B M U hc ha one_pos] with a hu hin hout b hb K hk K' hk' z hz
  have hi := hin b hb K hk
  have ho := hout b hb K' ⟨hk.1.trans hk'.1.le,hk'.2⟩
  have hm := hi.closure_subset hz
  obtain ⟨ht,hp,hr⟩ := hi.closed_sector hm
  have hB : -(B+1) ≤ z.re := by linarith [hm.1]
  have hp' : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using hp.le
  obtain ⟨hh,hbuf⟩ := hu b hb z.re hB z.im ht.2 hp'
  have hd : 0 < K'-K := sub_pos.mpr hk'.1
  have hq : 0 < (K'-K)/(1+2*(K'-K)) := by positivity
  have hg := hh K hk K' ⟨hk'.1.le,hk'.2⟩ A A' haa
  have hh' : 0 ≤ L.sideRe a b i A K z.re z.im := by simpa [sideRe] using hr
  have hh'' : 0 < L.sideRe a b i A' K' z.re z.im :=
    (add_pos_of_pos_of_nonneg (mul_pos hq (hbuf K hk).1) hh').trans_le hg
  rw [ho.domain_eq]
  exact ⟨hm.1, (ho.sign hm.1 (hm.2.trans (hi.side_lt hm.1).le)).1.mp hh''⟩

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Domain

section -- module Hilbert16.Flags.Ordinary



/-!
# Ordinary paths and the affine background tests

In anchored coordinates the ordinary displacement from its center
is multiplied by a decaying exponential. Affine evaluation commutes
with this interpolation, so the same formula applies to every flag
background. The bounds include arbitrarily small positive decay rates.
-/

open Filter Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

@[simp] theorem relax_anchor (c x δ : ℝ) : relax c x δ 0 = x := by simp [relax]

theorem relax_analytic (c x δ : ℝ) (s : ℂ) : AnalyticAt ℂ (relax c x δ) s :=
  analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)

theorem relax_conj (c x δ : ℝ) (s : ℂ) : relax c x δ (conj s) = conj (relax c x δ s) := by
  simp [relax,← exp_conj]

theorem relax_real (c x δ u : ℝ) : relax c x δ u = (↑(c + (x-c)*Real.exp (-δ*u)) : ℂ) := by
  simp [relax]

theorem relax_return (c x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun u : ℝ => relax c x δ u) atTop (𝓝 c) := by
  have hh := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop hd))).const_mul (x-c)
  have he := continuous_ofReal.continuousAt.tendsto.comp (hh.const_add c)
  simpa only [comp_def,id_eq,relax_real,neg_mul,mul_zero,add_zero] using he

theorem relax_size (c x δ : ℝ) (s : ℂ) :
    ‖relax c x δ s - c‖ = |x-c| * Real.exp (-δ*s.re) := by
  simp [relax,Complex.norm_exp,← ofReal_sub]

theorem relax_bound (c x : ℝ) {D B δ : ℝ} (hd : δ ∈ Icc 0 D) {s : ℂ} (hs : -B ≤ s.re) :
    ‖relax c x δ s - c‖ ≤ |x-c| * Real.exp (D*|B|) := by
  rw [relax_size]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ δ * |B| := by
      have hh : -s.re ≤ |B| := (by linarith : -s.re ≤ B).trans (le_abs_self B)
      linarith only [mul_le_mul_of_nonneg_left hh hd.1]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)

theorem relax_deriv (c x δ : ℝ) (s : ℂ) :
    HasDerivAt (relax c x δ) (-(δ:ℂ)*(relax c x δ s-c)) s := by
  have h := (((((hasDerivAt_id s).const_mul (-(δ:ℂ))).cexp).const_mul
    ((x:ℂ)-c)).const_add (c:ℂ))
  exact h.congr_deriv (by simp only [relax,id_eq,mul_one]; ring)

theorem relax_jet (c x δ : ℝ) (k : ℕ) (s : ℂ) :
    iteratedDeriv (k+1) (relax c x δ) s = (-(δ:ℂ))^(k+1) * (relax c x δ s - c) := by
  induction k generalizing s with
  | zero => simpa using (relax_deriv c x δ s).deriv
  | succ k ih =>
    rw [iteratedDeriv_succ,funext ih]
    have hd := (((relax_deriv c x δ s).sub_const (c:ℂ)).const_mul ((-(δ:ℂ))^(k+1))).deriv
    rw [hd,pow_succ]
    ring

theorem relax_jet_bound (c x : ℝ) {D B δ : ℝ} (hd : δ ∈ Icc 0 D) {s : ℂ} (hs : -B ≤ s.re)
    (k : ℕ) :
    ‖iteratedDeriv (k+1) (relax c x δ) s‖ ≤ δ * D^k * |x-c| * Real.exp (D*|B|) := by
  rw [relax_jet,norm_mul,norm_pow,norm_neg,norm_real,Real.norm_of_nonneg hd.1,pow_succ']
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1 hd.2 k) hd.1
  exact (mul_le_mul hp (relax_bound c x hd hs) (norm_nonneg _)
    (mul_nonneg hd.1 (pow_nonneg (hd.1.trans hd.2) _))).trans_eq (by ring)

theorem relax_affine {ι : Type*} (s : Finset ι) (c x a : ι → ℝ) (b δ : ℝ) (z : ℂ) :
    relax (b + ∑ j ∈ s, a j * c j) (b + ∑ j ∈ s, a j * x j) δ z =
      b + ∑ j ∈ s, (a j : ℂ) * relax (c j) (x j) δ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [relax]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [add_left_comm (b:ℂ),← ih]
    simp only [relax,ofReal_add,ofReal_mul]
    ring

namespace Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)

theorem tends_center (i : Fin (n+1)) : Tendsto (L.background i) l (𝓝 (L.center i)) :=
  (L.background_converges i).choose_spec

theorem ordinary_anchor [l.NeBot] :
    ∀ᶠ a in l, ∀ δ i, L.path a (L.ordinary a δ) i 0 = L.anchorLog i a :=
  L.eventually_ready.mono fun _ ha _ i => L.path_anchor ha (fun _ _ => relax_anchor ..) i

theorem ordinary_holo (B D : ℝ) :
    ∃ M : ℝ, ∀ᶠ a in l, ∀ δ ∈ Icc 0 D, L.Holo B M (L.ordinary a δ) := by
  let E := Real.exp (D*|B+1|)
  let C := ∑ i, |L.center i|
  have hc : ∀ i, |L.center i| ≤ C :=
    fun i => Finset.single_le_sum (fun j _ => abs_nonneg (L.center j)) (Finset.mem_univ i)
  have hb : ∀ᶠ a in l, ∀ i, |L.background i a - L.center i| ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    have hh := (L.tends_center i).sub_const (L.center i)
    rw [sub_self] at hh
    exact (hh.eventually (Icc_mem_nhds neg_one_lt_zero one_pos)).mono fun _ h => abs_le.mpr h
  have he : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨max (C+E) (D*E),?_⟩
  filter_upwards [hb] with a hb δ hd
  have hh : ∀ z ∈ window B, ∀ i, ‖L.ordinary a δ i z - L.center i‖ ≤ E := by
    intro z hz i
    have hu : -(B+1) ≤ z.re := by linarith [hz.1]
    exact (relax_bound _ _ hd hu).trans (mul_le_of_le_one_left he (hb i))
  refine ⟨fun _ _ _ _ => relax_analytic ..,fun _ _ _ _ => relax_conj ..,?_,?_⟩
  · intro z hz i _
    have hl := (norm_sub_norm_le _ _).trans (hh z hz i)
    rw [norm_real,Real.norm_eq_abs] at hl
    exact le_trans (by linarith [hc i]) (le_max_left ..)
  intro z hz i _
  have h := hh z hz i
  rw [ordinary,(relax_deriv ..).deriv,norm_mul,norm_neg,norm_real,Real.norm_of_nonneg hd.1]
  exact (mul_le_mul hd.2 h (norm_nonneg _) (hd.1.trans hd.2)).trans (le_max_right ..)

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Ordinary

section -- module Hilbert16.Flags.FixedPath



/-! # Fixed-anchor growth and the backstep -/

open Filter Function Set Asymptotics
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {F : ℝ → ℝ} {A : ℝ}

namespace PointRate

variable (h : ∀ u, A ≤ u → PointRate F u)
include h

theorem exp_mono : MonotoneOn (fun u => Real.exp (-u/2)*F u) (Ici A) := by
  have hd (u : ℝ) (hu : A ≤ u) : HasDerivAt (fun u => Real.exp (-u/2)*F u)
      (Real.exp (-u/2)*(deriv F u-F u/2)) u := by
    have hh := (((hasDerivAt_id u).neg.div_const 2).exp).mul (h u hu).first
    exact hh.congr_deriv (by simp only [id_eq,Pi.neg_apply]; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Ici A)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  rw [(hd u (interior_subset hu)).deriv]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (h u (interior_subset hu)).lower)

theorem exp_growth {u v : ℝ} (hu : A ≤ u) (hv : u ≤ v) :
    Real.exp ((v-u)/2)*F u ≤ F v := by
  have hh := mul_le_mul_of_nonneg_left (exp_mono h hu (hu.trans hv) hv) (Real.exp_pos (v/2)).le
  simp only [← mul_assoc,← Real.exp_add,show v/2 + -v/2 = 0 by ring,Real.exp_zero,one_mul,
    show v/2 + -u/2 = (v-u)/2 by ring] at hh
  exact hh

theorem grows : Tendsto F atTop atTop := by
  have ha := (h A le_rfl).large
  refine tendsto_atTop.mpr fun C => ?_
  filter_upwards [eventually_ge_atTop (max A (2*C+A))] with u hu
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  have he := exp_growth h le_rfl hu
  have hh := Real.add_one_le_exp ((u-A)/2)
  nlinarith [Real.exp_pos ((u-A)/2)]

theorem rate_grows : Tendsto (deriv F) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop A).mono fun _ hu => (h _ hu).lower)
    ((grows h).atTop_div_const two_pos)

end PointRate

theorem acceleration_negligible {β : Type*} {g : Filter β} {f : β → ℝ → ℝ} {t : β → ℝ}
    (hp : ∀ᶠ a in g, PointRate (f a) (t a)) (hx : Tendsto (fun a => f a (t a)) g atTop) :
    (fun a => deriv (deriv (f a)) (t a)) =o[g] (fun a => deriv (f a) (t a)^2) := by
  have ha : (fun a => deriv (deriv (f a)) (t a)) =O[g] (fun a => f a (t a)^(9/8:ℝ)) :=
    IsBigO.of_bound' (hp.mono fun _ h => h.acceleration.trans (le_abs_self _))
  have hb : (fun a => f a (t a)) =O[g] (fun a => deriv (f a) (t a)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hp] with a ha
    rw [Real.norm_of_nonneg (by linarith [ha.large]),Real.norm_of_nonneg (by linarith [ha.large,ha.lower])]
    linarith [ha.lower]
  have hs : (fun a => f a (t a)^(9/8:ℝ)) =o[g] (fun a => f a (t a)^2) := by
    have he := littleO_mul_grows (fun a => f a (t a)^(9/8:ℝ))
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/8)).comp hx)
    refine he.congr' .rfl ?_
    filter_upwards [hx.eventually_gt_atTop 0] with a ha
    simp only [Pi.mul_apply,comp_apply,← Real.rpow_add ha]
    norm_num
  exact (ha.trans_isLittleO hs).trans_isBigO (square_bigO hb)

namespace Layout

variable {α : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} (L : Layout f l n)
  (B M : ℝ)

theorem fixed_growth :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ i,
      Tendsto (L.realPath a b i) atTop atTop ∧ Tendsto (L.rate a b i) atTop atTop ∧
        ∀ j < i, Tendsto (L.realPath a b i - L.realPath a b j) atTop atTop := by
  filter_upwards [L.forward_rates B M] with a ha b hb i
  have hi := fun u hu => (ha b hb u hu i).1
  exact ⟨PointRate.grows hi,PointRate.rate_grows hi,
    fun j hj => PointRate.grows (fun u hu => (ha b hb u hu i).2 j hj)⟩

theorem backstep (hB : 0 ≤ B) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ i,
      L.anchorLog 0 a * Real.exp (-B) ≤ L.realPath a b i (-B) ∧
        L.realPath a b i (-B) ≤ Real.exp (-B/2)*L.realPath a b i 0 := by
  filter_upwards [L.forward_rates B M] with a ha b hb i
  have h0 : L.realPath a b 0 (-B) = L.anchorLog 0 a * Real.exp (-B) := by
    rw [L.realPath_rule _ (hb.real (real_mem_window le_rfl))]
    simp [realRule,slow,L.zero_free]
  refine ⟨?_,?_⟩
  · rw [← h0]
    rcases (Fin.zero_le i).eq_or_lt with rfl | hi
    · exact le_rfl
    have hh := ((ha b hb _ le_rfl i).2 0 hi).large
    exact sub_nonneg.mp (by linarith : 0 ≤ (L.realPath a b i - L.realPath a b 0) (-B))
  have hh := PointRate.exp_growth (fun u hu => (ha b hb u hu i).1) le_rfl (neg_nonpos.mpr hB)
  have he := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-B/2)).le
  simpa only [← mul_assoc,← Real.exp_add,show -B/2 + (0 - -B)/2 = 0 by ring,
    Real.exp_zero,one_mul] using he

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.FixedPath

section -- module Hilbert16.Defects.FixedPath



/-! Fixed-path version of the defect estimates. The starting point on
the ray may change when the positive defect rate is specified. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T T' X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

namespace Along

variable (D : L.Along a b M A B C U ε N i T)
include D

lemma grows (j : Fin (n+1)) : Tendsto (L.realPath a b j) atTop atTop :=
  PointRate.grows (D.track.value j)

lemma gap_grows : Tendsto (L.gapAt a b i) atTop atTop :=
  PointRate.grows (D.track.gap _ _ (prev_lt D.track.nz))

/-- Increasing the threshold while retaining the entire tail of the path. -/
lemma shift (T' : ℝ) : ∃ B' ≤ B, L.Along a b M A B' C U ε N i T' := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (((D.grows (prev i)).eventually_ge_atTop T').and
    ((D.gap_grows.eventually_ge_atTop T').and (eventually_ge_atTop (-B))))
  have he (v) (hv : - -d ≤ v) : -B ≤ v := (hd v (by linarith)).2.2
  refine ⟨-d,by linarith [(hd d le_rfl).2.2],?_,fun u hu => D.floor u (he _ hu),?_,
    fun r hr u hu => D.dep r hr u (he _ hu),fun j z hz => D.strip j z ⟨he _ hz.1,hz.2⟩⟩
  · exact ⟨convex_Ici _,D.track.nz,D.track.fixed,fun j u hu => D.track.value j u (he _ hu),
      fun j k hk u hu => D.track.gap j k hk u (he _ hu),fun u hu => D.track.adjacent u (he _ hu)⟩
  intro u hu
  obtain ⟨h₁,h₂,_⟩ := hd u (by linarith)
  exact ⟨h₁,h₂⟩

/-- Along every such fixed path, all four comparisons hold on a tail. -/
theorem fixed_comparisons (P : Request M C U ε J K N) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ B' ≤ B, ∃ T', ε ≤ 2*c*T' ∧ L.Along a b M A B' C U ε N i T' ∧
      L.Comparisons a b M K A B' C U ε J c ρ R q Y i := by
  obtain ⟨T',he,hT'⟩ := P.comparisons (L := L) (A := A) (by linarith [D.track.fixed]) hc hρ hR hq hY
  obtain ⟨B',hB,D'⟩ := D.shift T'
  exact ⟨B',hB,T',he,D',hT' D'⟩

lemma target_grows : Tendsto (L.targetWeight a b i) atTop atTop := by
  have ht := (Real.tendsto_exp_atTop.comp (D.gap_grows.atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with v hv
  have h := D.track.g.exp_weight hv
  rw [Rate.weight,D.track.speed hv] at h
  exact (div_le_iff₀ (by norm_num)).mpr (h.trans_eq (mul_comm _ _))

lemma junction_grows (j : Fin (n+1)) : Tendsto (L.junctionWeight a b j) atTop atTop := by
  have ht := (Real.tendsto_exp_atTop.comp ((D.grows j).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with v hv
  exact (div_le_iff₀ (by norm_num)).mpr (((D.track.log j).exp_weight hv).trans_eq (mul_comm _ _))

end Along

lemma CostBounds.exponential (h : L.CostBounds a b M K B c ρ R q Y i z X W) :
    Real.exp (z.re/2) ≤ W :=
  (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp z.re])).trans h.envelope

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.FixedPath

section -- module Hilbert16.Gluing.Defect



/-!
# Finite lists of defects with separate supports

A cofactor is estimated only where the defect it multiplies
is active. Rates can be weakened and lists combined even when
two of their supports coincide.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing

variable {X : Type*}

theorem Term.bound_nonneg (T : Term X) (c : ℝ) (x : X) : 0 ≤ T.bound c x :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem envelope_nonneg (D : Terms X) (c : ℝ) (x : X) : 0 ≤ envelope D c x :=
  Finset.sum_nonneg (fun _ _ => Term.bound_nonneg _ _ _)

variable {l : Filter X} {D E : Terms X} {f g : X → ℂ} {c d : ℝ}

theorem Control.congr (h : Control l D f) (he : f =ᶠ[l] g) : Control l D g := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h,he] with x hx he
  rwa [← he]

theorem Control.mono (h : Control l D f) (hi : D ⊆ E) : Control l E f := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,h.mono fun x hx => hx.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hi fun _ _ _ => Term.bound_nonneg _ _ _)⟩

theorem Grows.weaken (h : Grows l D) (hd : d < c) (B : ℝ) :
    ∀ᶠ x in l, B * envelope D c x ≤ envelope D d x := by
  have he : ∀ᶠ x in l, ∀ T ∈ D, B * T.bound c x ≤ T.bound d x := by
    refine (eventually_all_finset _).mpr fun T hT => ?_
    have ht := Real.tendsto_exp_atTop.comp ((h T hT).const_mul_atTop (sub_pos.mpr hd))
    have hu := eventually_inf_principal.mp (ht.eventually (eventually_ge_atTop B))
    filter_upwards [hu] with x hx
    unfold Term.bound
    by_cases hi : x ∈ T.support
    · rw [indicator_of_mem hi,indicator_of_mem hi]
      calc
        _ ≤ Real.exp ((c-d)*T.cost x) * Real.exp (-c*T.cost x) :=
          mul_le_mul_of_nonneg_right (hx hi) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · simp only [indicator_of_notMem hi,mul_zero,le_refl]
  filter_upwards [he] with x hx
  unfold envelope
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hx

theorem Control.add (hf : Control l D f) (hg : Control l D g) (h : Grows l D) :
    Control l D (f+g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  let c := min a b / 2
  have hc := half_lt_self (lt_min ha hb)
  refine ⟨c,half_pos (lt_min ha hb),?_⟩
  filter_upwards [hf,hg,h.weaken (hc.trans_le (min_le_left a b)) 2,
    h.weaken (hc.trans_le (min_le_right a b)) 2] with x hx hy h₁ h₂
  change ‖f x + g x‖ ≤ envelope D (min a b / 2) x
  linarith [norm_add_le (f x) (g x)]

theorem Control.mul (hf : Control l D f) (hg : Cofactor l D g) (h : Grows l D) :
    Control l D (g*f) := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a/2,half_pos ha,?_⟩
  have hh : ∀ᶠ x in l, ∀ T ∈ D, ‖g x‖ * T.bound a x ≤ T.bound (a/2) x := by
    refine (eventually_all_finset _).mpr fun T hT => ?_
    have he := (hg _ hT (a/4) (by linarith)).absorb (h _ hT) (d := -(a/2)) (by linarith)
    filter_upwards [eventually_inf_principal.mp he] with x hx
    unfold Term.bound
    by_cases hi : x ∈ T.support
    · rw [indicator_of_mem hi,indicator_of_mem hi]
      apply (mul_le_mul_of_nonneg_right (hx hi) (Real.exp_pos _).le).trans_eq
      rw [← Real.exp_add]
      congr 1
      ring
    · simp only [indicator_of_notMem hi,mul_zero,le_refl]
  filter_upwards [hf,hh] with x hx hh
  rw [Pi.mul_apply,norm_mul]
  apply (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
  unfold envelope
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hh

theorem Control.single {T : Term X} (hg : Tendsto T.cost (l ⊓ 𝓟 T.support) atTop)
    (h : Expansion.Decays (l ⊓ 𝓟 T.support) T.cost f)
    (hz : ∀ᶠ x in l, x ∉ T.support → f x = 0) : Control l {T} f := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [eventually_inf_principal.mp (h.absorb hg (half_lt_self hc)),hz] with x hx hz
  unfold envelope
  rw [Finset.sum_singleton,Term.bound]
  by_cases hi : x ∈ T.support
  · rw [indicator_of_mem hi]
    exact hx hi
  · rw [indicator_of_notMem hi,hz hi,norm_zero]

end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Defect

section -- module Hilbert16.Gluing.Interpolation



/-!
# Gluing neighbouring realizations (Definition 5.23)

A branch is required to be smooth only where its cutoff is
not identically zero in a neighbourhood.
-/

noncomputable section
open Filter Complex Topology
namespace Hilbert16.Gluing
open CauchyGreen

variable {f g : ℂ → ℂ} {z : ℂ}

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  unfold dbar
  rw [h.fderiv_eq]

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun v => f v + g v) z = dbar f z + dbar g z := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => f v + g v) z = _ at h
  unfold dbar
  rw [h]
  simp only [add_apply]
  ring

theorem dbar_one_sub (hf : DifferentiableAt ℝ f z) :
    dbar (fun v => 1 - f v) z = - dbar f z := by
  have h := (hf.hasFDerivAt.const_sub 1).fderiv
  unfold dbar
  rw [h]
  simp only [neg_apply]
  ring

theorem dbar_exp (hf : DifferentiableAt ℝ f z) :
    dbar (fun v => exp (f v)) z = exp (f z) * dbar f z := by
  have h := hf.hasFDerivAt.cexp.fderiv
  unfold dbar
  rw [h]
  simp only [smul_apply, smul_eq_mul]
  ring

variable {χ Z G S : ℂ → ℂ}

theorem glue_inner (h : χ z = 1) : glue χ Z G S z = exp (Z z) * G z := by
  simp [glue,h]

theorem glue_outer (h : χ z = 0) : glue χ Z G S z = S z := by
  simp [glue,h]

theorem JunctionAt.formula (h : JunctionAt χ Z G S z) :
    ContDiffAt ℝ 1 (glue χ Z G S) z ∧
    dbar (glue χ Z G S) z = χ z * exp (Z z) * dbar G z +
      χ z * exp (Z z) * G z * dbar Z z + (1 - χ z) * dbar S z +
      dbar χ z * (exp (Z z) * G z - S z) := by
  rcases h.inner with hi | ⟨hZ,hG⟩
  · have hv : χ z = 0 := hi.eq_of_nhds
    have hd : dbar χ z = 0 := (dbar_congr hi).trans (dbar_eq_zero (differentiableAt_const _))
    have he : glue χ Z G S =ᶠ[𝓝 z] S := hi.mono fun _ hx => glue_outer hx
    rcases h.outer with ho | hS
    · exact (zero_ne_one (hv.symm.trans ho.eq_of_nhds)).elim
    exact ⟨hS.congr_of_eventuallyEq he,by simp [dbar_congr he,hv,hd]⟩
  have hz := hZ.differentiableAt one_ne_zero
  have hg := hG.differentiableAt one_ne_zero
  rcases h.outer with ho | hS
  · have hv : χ z = 1 := ho.eq_of_nhds
    have hd : dbar χ z = 0 := (dbar_congr ho).trans (dbar_eq_zero (differentiableAt_const _))
    have he : glue χ Z G S =ᶠ[𝓝 z] fun v => exp (Z v) * G v :=
      ho.mono fun _ hx => glue_inner hx
    refine ⟨(hZ.cexp.mul hG).congr_of_eventuallyEq he,?_⟩
    rw [dbar_congr he,dbar_mul hz.cexp hg,dbar_exp hz,hv,hd]
    ring
  have hc := h.cutoff.differentiableAt one_ne_zero
  have hs := hS.differentiableAt one_ne_zero
  have h₁ : ContDiffAt ℝ 1 (fun v => χ v * exp (Z v) * G v) z :=
    (h.cutoff.mul hZ.cexp).mul hG
  have h₂ : ContDiffAt ℝ 1 (fun v => (1-χ v) * S v) z :=
    (contDiffAt_const.sub h.cutoff).mul hS
  refine ⟨h₁.add h₂,?_⟩
  have hce : DifferentiableAt ℝ (fun v => χ v * exp (Z v)) z := hc.mul hz.cexp
  have hcs : DifferentiableAt ℝ (fun v => 1-χ v) z := (differentiableAt_const _).sub hc
  unfold glue
  rw [dbar_add (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero),
    dbar_mul hce hg,dbar_mul hc hz.cexp,dbar_mul hcs hs,dbar_one_sub hc,dbar_exp hz]
  ring

end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Interpolation

section -- module Hilbert16.Expansion.Normalization



/-!
# Changing normalization on a junction collar (§6.25)

The coefficient can vary with the target. Convergence and boundedness
are relative to a filter of receding targets. Boundedness of the two
functions being interpolated is deduced from that of the glued one.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g c E u χ W : X → ℂ}

theorem Decays.tendsto (h : Decays l V f) (hv : Tendsto V l atTop) :
    Tendsto f l (𝓝 0) := by
  obtain ⟨d,hd,h⟩ := h
  refine squeeze_zero_norm' (h.absorb hv (half_lt_self hd)) ?_
  exact Real.tendsto_exp_atBot.comp (hv.const_mul_atTop_of_neg (by linarith))

theorem Approaches.bounded (h : Approaches l f c) (hb : Bounded l c) : Bounded l f := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨B+1,?_⟩
  filter_upwards [hB,(Metric.tendsto_nhds.mp h) 1 one_pos] with x hx he
  rw [dist_zero_right] at he
  linarith [norm_sub_norm_le (f x) (c x)]

theorem Approaches.trans (h : Approaches l f g) (h' : Approaches l g c) :
    Approaches l f c := by
  unfold Approaches at *
  simpa only [sub_add_sub_cancel,add_zero] using h.add h'

theorem Bounded.mul_small (hb : Bounded l f) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun x => g x * f x) l (𝓝 0) :=
  hg.zero_mul_isBoundedUnder_le hb

theorem perturb (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0)) (hb : Bounded l f) :
    Approaches l g f := by
  have h : Tendsto (fun x => u x - 1) l (𝓝 0) := by simpa using hu.sub_const 1
  have h₁ : Tendsto (fun x => (u x - 1) * f x + E x) l (𝓝 0) := by
    simpa using (hb.mul_small h).add hE
  exact h₁.congr' (he.mono fun x hx => by dsimp; rw [hx]; ring)

theorem unperturb (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0)) (hb : Bounded l g) :
    Approaches l f g := by
  have h : Tendsto (fun x => (u x)⁻¹) l (𝓝 1) := by simpa using hu.inv₀ one_ne_zero
  have h' : Tendsto (fun x => -(u x)⁻¹ * E x) l (𝓝 0) := by simpa using h.neg.mul hE
  refine perturb ?_ h h' hb
  filter_upwards [he,hu.eventually_ne one_ne_zero] with x hx hn
  rw [hx]
  field_simp
  ring

/-- The isolated error with all later multipliers restored. -/
theorem change_background {F G Z Z' : X → ℂ} (h : Decays l V (F-G))
    (hV : Tendsto V l atTop) (hZ : Subexponential l V (fun x => Complex.exp (Z x)))
    (he : Approaches l Z Z') :
    ∃ (u E : X → ℂ), Tendsto u l (𝓝 1) ∧ Tendsto E l (𝓝 0) ∧
      ∀ x, F x * Complex.exp (Z x) = u x * (G x * Complex.exp (Z' x)) + E x := by
  let u := fun x => Complex.exp (Z x - Z' x)
  let e := fun x => (F x-G x) * Complex.exp (Z x)
  have hu : Tendsto u l (𝓝 1) := by simpa only [Complex.exp_zero] using he.cexp
  refine ⟨u,e,hu,(h.mul_subexponential hZ).tendsto hV,fun x => ?_⟩
  have he' : u x * Complex.exp (Z' x) = Complex.exp (Z x) := by
    unfold u
    rw [← Complex.exp_add,sub_add_cancel]
  rw [mul_left_comm (u x),he']
  unfold e
  ring

/-- The cutoff need only be bounded. The interpolated function
controls both unglued expressions. -/
theorem junction_limits (he : ∀ᶠ x in l, g x = u x * f x + E x)
    (hu : Tendsto u l (𝓝 1)) (hE : Tendsto E l (𝓝 0))
    (hw : ∀ᶠ x in l, W x = χ x * g x + (1-χ x) * f x)
    (hχ : Bounded l χ) (hc : Bounded l c) (hW : Approaches l W c) :
    Approaches l f c ∧ Approaches l g c := by
  have h₁ : Tendsto (fun x => u x - 1) l (𝓝 0) := by simpa using hu.sub_const 1
  have h₂ : Tendsto (fun x => 1 + (u x - 1) * χ x) l (𝓝 1) := by
    simpa using (hχ.mul_small h₁).const_add 1
  have h₃ : ∀ᶠ x in l, W x = (1 + (u x - 1) * χ x) * f x + E x * χ x := by
    filter_upwards [he,hw] with x hx hw
    rw [hw,hx]
    ring
  have hf := (unperturb h₃ h₂ (hχ.mul_small hE) (hW.bounded hc)).trans hW
  exact ⟨hf,(perturb he hu hE (hf.bounded hc)).trans hf⟩

end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Normalization

section -- module Hilbert16.Gluing.Isolation



/-! Stability of isolation under a change of background (§5.23). -/

noncomputable section
open Filter Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {f g S Z W : X → ℂ}

theorem Bounded.subexp (h : Bounded l f) (hv : ∀ᶠ x in l, 0 ≤ V x) :
    Subexponential l V f := by
  obtain ⟨B,h⟩ := h
  intro c hc
  refine ⟨B,?_⟩
  filter_upwards [h,hv] with x hx hv
  exact hx.trans ((by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B).trans
    (Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le hv])))

theorem Decays.exp_sub_one (h : Decays l V f) (hv : Tendsto V l atTop) :
    Decays l V (fun x => Complex.exp (f x) - 1) := by
  have hu := (Metric.tendsto_nhds.mp (h.tendsto hv)) 1 one_pos
  obtain ⟨c,hc,B,h⟩ := h
  refine ⟨c,hc,Real.log 2+B,?_⟩
  filter_upwards [hu,h] with x hx hy
  rw [dist_zero_right] at hx
  refine (Complex.norm_exp_sub_one_le hx.le).trans ?_
  rw [add_sub_assoc,Real.exp_add,Real.exp_log (by norm_num)]
  exact mul_le_mul_of_nonneg_left hy (by norm_num)

/-- Isolation survives the exponential normalization by the glued
scale. The outer branch may grow subexponentially in the cost. -/
theorem Decays.correct_exponent (hv : Tendsto V l atTop)
    (h : Decays l V (fun x => Complex.exp (Z x) * g x - S x))
    (he : Decays l V (W-Z)) (hs : Subexponential l V S) :
    Decays l V (fun x => Complex.exp (W x) * g x - S x) := by
  let u := fun x => Complex.exp (W x - Z x)
  have hh : Decays l V (u-1) := he.exp_sub_one hv
  have hu : Approaches l u 1 := hh.tendsto hv
  have hb := hu.bounded ⟨1,Eventually.of_forall fun x => by simp⟩
  have h₀ := hv.eventually (eventually_ge_atTop 0)
  have hx := (h.mul_subexponential (hb.subexp h₀)).add (hh.mul_subexponential hs) h₀
  have eqn : (fun x => Complex.exp (Z x) * g x - S x) * u + (u-1)*S =
      (fun x => Complex.exp (W x) * g x - S x) := by
    ext x
    have hm : u x * Complex.exp (Z x) = Complex.exp (W x) := by
      unfold u
      rw [← Complex.exp_add,sub_add_cancel]
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,← hm]
    ring
  rwa [eqn] at hx

end Hilbert16.Expansion
end
end -- module Hilbert16.Gluing.Isolation

section -- module Hilbert16.Gluing.Step



/-!
# Defects of one junction

The three inherited lists account for the inner realization, the
glued exponent and the outer realization. The fourth defect is
supported where the cutoff varies. Its cost is the isolation scale.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Gluing
open CauchyGreen Expansion

variable {X : Type*} {l : Filter X} {D E : Terms X} {f g : X → ℂ}

theorem Grows.restrict (h : Grows l D) (hi : E ⊆ D) (s : Set X) :
    Grows (l ⊓ 𝓟 s) E :=
  fun T ht => (h T (hi ht)).mono_left (inf_le_inf_right _ inf_le_left)

theorem Control.extend {s : Set X} (hf : Control (l ⊓ 𝓟 s) D f)
    (hz : ∀ᶠ x in l, x ∉ s → f x = 0) : Control l D f := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_inf_principal.mp hf,hz] with x hx hz
  by_cases hi : x ∈ s
  · exact hx hi
  rw [hz hi,norm_zero]
  exact envelope_nonneg _ _ _

theorem Control.zero (h : f =ᶠ[l] 0) : Control l D f :=
  ⟨1,one_pos,h.mono fun x hx => by
    rw [hx,Pi.zero_apply,norm_zero]
    exact envelope_nonneg _ _ _⟩

/-- The cofactor and the input are only estimated in the active region. -/
public def Multiplies (l : Filter X) (D : Terms X) (s : Set X) (g f : X → ℂ) : Prop :=
  ∃ E ⊆ D, Control (l ⊓ 𝓟 s) E f ∧ Cofactor (l ⊓ 𝓟 s) E g

theorem Multiplies.control {s : Set X} (h : Multiplies l D s g f) (hd : Grows l D)
    (hz : ∀ x ∉ s, g x = 0) : Control l D (g*f) := by
  obtain ⟨E,he,hf,hg⟩ := h
  apply Control.mono _ he
  exact (hf.mul hg (hd.restrict he s)).extend
    (Eventually.of_forall fun x hx => by simp [hz x hx])

theorem Multiplies.of_zero {s : Set X} (hz : f =ᶠ[l ⊓ 𝓟 s] 0) :
    Multiplies l D s g f :=
  ⟨∅, Finset.empty_subset _, Control.zero hz, by simp [Cofactor]⟩

/-- The induction step of Proposition 5.25(i). Here Z is the glued
exponent and W is the exponent from the incoming band. -/
theorem control_glue {l : Filter ℂ} {D : Terms ℂ} {χ Z W G S : ℂ → ℂ}
    {T : Term ℂ} (ht : T ∈ D) (hd : Grows l D)
    (h : ∀ᶠ z in l, JunctionAt χ Z G S z)
    (hg : Multiplies l D {z | χ z ≠ 0} (fun z => χ z * Complex.exp (Z z)) (dbar G))
    (hz : Multiplies l D {z | χ z ≠ 0} (fun z => χ z * Complex.exp (Z z) * G z) (dbar Z))
    (hs : Multiplies l D {z | χ z ≠ 1} (fun z => 1-χ z) (dbar S))
    (hχ : ∀ᶠ z in l, z ∉ T.support → dbar χ z = 0)
    (hcut : Subexponential (l ⊓ 𝓟 T.support) T.cost (dbar χ))
    (hout : Subexponential (l ⊓ 𝓟 T.support) T.cost S)
    (hexp : Decays (l ⊓ 𝓟 T.support) T.cost (Z-W))
    (hiso : Decays (l ⊓ 𝓟 T.support) T.cost (fun z => Complex.exp (W z) * G z - S z)) :
    Control l D (dbar (glue χ Z G S)) := by
  have h₁ := hg.control hd (by simp +contextual)
  have h₂ := hz.control hd (by simp +contextual)
  have h₃ := hs.control hd (by simp +contextual)
  have hv := hd T ht
  have hi := (Decays.correct_exponent hv hiso hexp hout).mul_subexponential hcut
  have h₄ := (Control.single hv hi
    (hχ.mono fun z hz' hn => by simp [hz' hn])).mono (Finset.singleton_subset_iff.mpr ht)
  apply (((h₁.add h₂ hd).add h₃ hd).add h₄ hd).congr
  filter_upwards [h] with z hj
  simp only [hj.formula.2,Pi.add_apply,Pi.mul_apply,mul_comm (dbar χ z)]

end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Step

section -- module Hilbert16.Gluing.Costs



/-!
# Passing defect lists to the weighted maximum theorem

All thresholds are fixed on the reference band before taking an
arbitrary subdomain. Each cost retains its own support.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Gluing
open CauchyGreen

theorem eventually_far {O : Set ℂ} {P : ℂ → Prop} :
    (∀ᶠ z in far O, P z) ↔ ∃ b : ℝ, ∀ z ∈ O, b ≤ z.re → P z := by
  rw [far,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun z hz hb => h z.re hb z rfl hz⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun u hu z he hz => h z hz (he.symm ▸ hu)⟩

variable {O Ω : Set ℂ} {D : Terms ℂ} {G L : ℂ → ℂ} {c k : ℝ}

theorem Exponential.grows (h : Exponential O D c k) (hc : 0 < c) (hk : 0 < k) :
    Grows (far O) D := by
  intro T hT
  have hu : Tendsto Complex.re (far O ⊓ 𝓟 T.support) atTop :=
    tendsto_comap.mono_left (le_trans inf_le_left inf_le_left)
  exact tendsto_atTop_mono' _ (h T hT)
    ((Real.tendsto_exp_atTop.comp (hu.const_mul_atTop hc)).const_mul_atTop hk)

theorem Control.defects (h : Control (far O) D (dbar G))
    (hu : Exponential O D c k) (hc : 0 < c) (hk : 0 < k) :
    ∃ r > 0, ∃ b : ℝ, ∀ Ω ⊆ O, (∀ z ∈ Ω, b ≤ z.re) →
      ∃ E : Defects Ω G, Represents D r E ∧ E.c = c ∧ E.k = r*k := by
  classical
  obtain ⟨a,ha,h⟩ := h
  let r := a/2
  have hr := half_pos ha
  have hu' : ∀ᶠ z in far O, ∀ T ∈ D, z ∈ T.support → k * Real.exp (c * z.re) ≤ T.cost z :=
    (eventually_all_finset _).mpr fun T ht => eventually_inf_principal.mp (hu T ht)
  obtain ⟨b,hb⟩ := eventually_far.mp (h.and hu')
  refine ⟨r,hr,b,fun Ω hi hh => ?_⟩
  let e := D.equivFin.symm
  let T := fun i => (e i).val
  have he (z) : ∑ i, (T i).bound a z = envelope D a z :=
    (e.sum_comp (fun t => t.val.bound a z)).trans
      (Finset.sum_coe_sort D (fun t => t.bound a z))
  let E : Defects Ω G := {
    q := D.card
    support := fun i => (T i).support
    cost := fun i z => r * (T i).cost z
    c := c
    k := r*k
    hc := hc
    hk := mul_pos hr hk
    exponential := by
      intro i z hz ht
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hb z (hi hz) (hh z hz)).2 (T i) (e i).property ht) hr.le
    defect := by
      intro z hz
      have hneg : -2*r = -a := by unfold r; ring
      simp only [← mul_assoc,hneg]
      exact ((hb z (hi hz) (hh z hz)).1).trans_eq (he z).symm }
  exact ⟨E,⟨rfl,fun i => ⟨T i,(e i).property,rfl,rfl⟩⟩,rfl,rfl⟩

theorem Represents.dominates {r : ℝ} (hr : 0 < r) {E : Defects Ω G}
    (he : Represents D r E) (hi : Ω ⊆ O)
    (hh : ∀ T ∈ D, ∀ H : ℝ, 0 < H →
      ∀ᶠ z in far O ⊓ 𝓟 T.support, 0 < (L z).re → H * (L z).re ≤ T.cost z) :
    E.Dominates L := by
  intro i H hH
  obtain ⟨T,ht,hs,hc⟩ := he.listed i
  obtain ⟨b,hb⟩ := eventually_far.mp (eventually_inf_principal.mp
    (hh T ht (H/r) (div_pos hH hr)))
  rw [hs,hc]
  refine ⟨b,fun z hz ht hu hx => ?_⟩
  have h := hb z (hi hz) hu ht hx
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_comm _ r] at h
  exact h

end Hilbert16.Gluing
end
end -- module Hilbert16.Gluing.Costs

section -- module Hilbert16.Defects.Gluing



/-! Exponential coercivity and subexponential factors for finite defect lists. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {G : ℂ → ℂ}

variable {L a b}

namespace DefectList

variable (h : L.DefectList a b A B C U ε J i O S)
  (D : L.Along a b M A B C U ε N i T) (P : Request M C U ε J K N)
include h D P

theorem estimates (hc : 0 < c) (hρ : 0 < ρ) (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ B' ≤ B, ∃ T', ε ≤ 2*c*T' ∧ L.Along a b M A B' C U ε N i T' ∧
      ∀ᶠ z in far O, ∀ t ∈ S, z ∈ t.support → L.FirstSector a b B' C (prev i) z ∧
        ∃ X, L.CostBounds a b M K B' c ρ R q Y i z X (t.cost z) := by
  obtain ⟨B',hB,T',hT,D',h'⟩ := D.fixed_comparisons P hc hρ hR hq hY
  refine ⟨B',hB,T',hT,D',(eventually_all_finset S).mpr fun t ht => ?_⟩
  have hu := eventually_far.mpr (show ∃ d, ∀ z ∈ O, d ≤ z.re → -B' ≤ z.re from ⟨-B',fun _ _ h => h⟩)
  filter_upwards [hu,eventually_inf_principal.mp (h t ht)] with z hz hh he
  obtain ⟨j,X,hj,hs,hf⟩ := hh he
  have h₁ : L.FirstSector a b B' C j z := ⟨hz,hs.2⟩
  exact ⟨D'.nest hj h₁,X,h' j hj z h₁ _ _ hf⟩

theorem exponential : Exponential O S (1/2) 1 := by
  obtain ⟨_,_,_,_,_,hE⟩ := h.estimates D P one_pos one_pos (le_refl 0) one_pos (le_refl 0)
  intro t ht
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hE] with z hz hi
  obtain ⟨_,X,hX⟩ := hz t ht hi
  rw [one_mul,one_div_mul_eq_div]
  exact hX.exponential

lemma growth (hq : 0 < q) (hY : 0 ≤ Y) (t : Term ℂ) (ht : t ∈ S) :
    ∀ᶠ z in far O ⊓ 𝓟 t.support, L.FirstSector a b B C (prev i) z ∧
      Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re) ≤ q * t.cost z := by
  obtain ⟨B',hB,_,_,_,hE⟩ := h.estimates D P one_pos one_pos (le_refl 0) hq hY
  refine eventually_inf_principal.mpr ?_
  filter_upwards [hE] with z hz hi
  obtain ⟨hs,X,hX⟩ := hz t ht hi
  exact ⟨⟨(neg_le_neg hB).trans hs.1,hs.2⟩,hX.growth⟩

/-- Whole-band growth factors (§5.19) are absorbable on the
individual supports, including the points on the old side. -/
theorem cofactor (hY : 0 ≤ Y) (hG : ∀ t ∈ S, ∀ᶠ z in far O ⊓ 𝓟 t.support,
    ‖G z‖ ≤ Real.exp (Y * (1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re))) :
    Cofactor (far O) S G := by
  intro t ht c hc
  refine ⟨0,?_⟩
  filter_upwards [hG t ht,h.growth D P hc hY t ht] with z hg hz
  simpa using hg.trans (Real.exp_le_exp.mpr hz.2)

theorem dominates {p r : ℝ} (hp : p ∈ Icc 2 U) (hr : 0 < r)
    {E : CauchyGreen.Defects Ω G} (hE : Represents S r E) (ho : Ω ⊆ O) :
    E.Dominates (L.sideFn a b (prev i) A p) := by
  refine hE.dominates hr ho fun t ht H hH => ?_
  filter_upwards [h.growth D P one_pos hH.le t ht] with z hz _
  have hh := (D.strip _ z hz.1).upper p hp
  have hu := D.floor _ hz.1.1
  have hw : (L.sideFn a b (prev i) A p z).re ≤
      1 + L.reScale a b (prev i) z + L.realPath a b (prev i) z.re := by
    unfold reScale
    linarith [Real.exp_pos z.re]
  exact (mul_le_mul_of_nonneg_left hw hH.le).trans (by simpa only [one_mul] using hz.2)

/-- Formula-based cost criterion for the weighted maximum principle. -/
theorem defects (hG : Control (far O) S (CauchyGreen.dbar G)) :
    ∃ r > 0, ∃ d : ℝ, ∀ Ω ⊆ O, (∀ z ∈ Ω, d ≤ z.re) →
      ∃ E : CauchyGreen.Defects Ω G, Represents S r E ∧ E.c = 1/2 ∧ E.k = r ∧
        ∀ p ∈ Icc 2 U, E.Dominates (L.sideFn a b (prev i) A p) := by
  obtain ⟨r,hr,d,hd⟩ := hG.defects (h.exponential D P) (by norm_num) one_pos
  refine ⟨r,hr,d,fun Ω hΩ hh => ?_⟩
  obtain ⟨E,he,hc,hk⟩ := hd Ω hΩ hh
  rw [mul_one] at hk
  exact ⟨E,he,hc,hk,fun _ hp => h.dominates D P hp hr he hΩ⟩

end DefectList
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Defects.Gluing

section -- module Hilbert16.Defects



/-! The degree-independent, flag-specific weight comparisons of §§5.4–5.19
and their application to the finite lists in §6. -/

end -- module Hilbert16.Defects

section -- module Hilbert16.Flags.Estimates



/-!
# Holomorphic angular bounds

This packages the estimates on a strip in the original path and
anchor variables. The jet constant is independent of the relative
error tolerance. For any finite request the constants can be
maximized over its finitely many indices and orders.
-/

open Filter Function Set Asymptotics Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

variable {α β : Type*} {g : Filter β} {w x d t : β → ℝ} {k : ℕ}

theorem estimate {f : β → ℂ → ℂ} (hw : Width g w d) (hr : RateBounds g x d)
    (ha : ∀ᶠ p in slab g w, AnalyticAt ℂ (f p.1) (point (t p.1) p.2))
    (hv : Vertical g w (scan f t) x d)
    (hj : LogJet k (slab g w) Prod.snd (scan f t ∘ Prod.fst) (x ∘ Prod.fst)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ p in slab g w,
      Estimate (f p.1) (point (t p.1) p.2) (x p.1) (d p.1) k K ε := by
  obtain ⟨K,hK⟩ := (hj.bound k le_rfl).bound
  refine ⟨max 1 K,one_pos.trans_le (le_max_left ..),fun ε he => ?_⟩
  filter_upwards [ha,hK,slab_fst.eventually (hr.grows.eventually_ge_atTop 1),
    slab_fst.eventually hr.lower,hv.phase_error he,hv.error.bound he,
    (hv.real_error hw).eventually (Icc_mem_nhds (neg_neg_of_pos he) he)]
    with p ha hj hx hd hi hs hre
  have hd0 : 0 ≤ d p.1 := by linarith
  refine ⟨ha,hx,hd,abs_le.mpr hre,?_,?_,?_⟩
  · rw [point_im]; exact hi
  · have heq : slope (scan f t) p = I * deriv (f p.1) (point (t p.1) p.2) :=
      (hasDerivAt_point ha.differentiableAt).deriv
    simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,base,heq,← mul_sub,norm_mul,norm_I,
      one_mul,norm_real,Real.norm_of_nonneg hd0] using hs
  change ‖iteratedDeriv k (f p.1 ∘ point (t p.1)) p.2‖ ≤
    K * ‖x p.1 * (Real.log (x p.1)^2)^k‖ at hj
  have hp : 0 ≤ x p.1 * (Real.log (x p.1)^2)^k := by positivity
  rw [iteratedDeriv_line (point_deriv _) ha,norm_mul,norm_pow,norm_I,one_pow,one_mul,
    Real.norm_of_nonneg hp] at hj
  rw [pow_mul,mul_assoc]
  exact hj.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

namespace Layout

variable {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n} {i j r : Fin (n+1)}

namespace Ray

theorem vertical_path (R : L.Ray g) (i : Fin (n+1)) :
    (R.vertical w).path i = scan (R.pathAt i) R.height ∘ Prod.fst := by
  funext p v
  simp only [Slice.path,vertical_line]
  rfl

theorem vertical_diff (R : L.Ray g) (i j : Fin (n+1)) :
    (R.vertical w).path i - (R.vertical w).path j =
      scan (R.pathAt i - R.pathAt j) R.height ∘ Prod.fst := by
  rw [vertical_path,vertical_path]
  rfl

end Ray

variable [l.NeBot] (L) (B M C : ℝ) (k : ℕ)

theorem forward_estimate (hi : i ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ a in l, ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i) s (L.realPath a b i s.re) (L.rate a b i s.re) k K ε := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).value
  have hj := (L.forward_bounds (R.vertical w) k hw).value
  rw [R.vertical_path] at hj
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i) (t := R.height) hw (h.rates i).logRate
    (ha.mono fun _ ha => ha i le_rfl) hd hj
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [L.packets_iff.mp (slab_iff.mp (he ε hε))] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh

theorem forward_gap_estimate (hi : i ≤ r) (hj : j < i) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε > 0, ∀ᶠ a in l, ∀ b, L.Holo B M b →
      ∀ s ∈ L.angularStrip a b r B C,
        Estimate (L.path a b i - L.path a b j) s (L.realPath a b i s.re - L.realPath a b j s.re)
          (L.rate a b i s.re - L.rate a b j s.re) k K ε := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have hd := (h.angular _ hw hb).gaps j hj
  have hk := (L.forward_bounds (R.vertical w) k hw).gaps j hj
  rw [R.vertical_diff] at hk
  obtain ⟨K,hK,he⟩ := estimate (f := R.pathAt i - R.pathAt j) (t := R.height)
    (hw.mono (h.gap_bigO hj)) ((h.rates i).gaps j hj)
    (ha.mono fun _ ha => (ha i le_rfl).sub (ha j hj.le)) hd hk
  refine ⟨K,hK,fun ε hε => ?_⟩
  filter_upwards [L.packets_iff.mp (slab_iff.mp (he ε hε))] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change Estimate (L.path a b i - L.path a b j) (point s.re s.im) _ _ _ _ _ at hh
  rwa [point_re_im] at hh

theorem forward_scale_estimate (hi : i ≤ r) :
    ∀ᶠ a in l, ∀ b, L.Holo B M b → ∀ s ∈ L.angularStrip a b r B C,
      ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) s‖ ≤ Real.exp (2*L.realPath a b i s.re) := by
  let R := L.forward B M
  have h := L.forward_smooth B M
  let w := R.strip r C
  have hw : Width (L.packets B M) w (R.D i) := (h.width C r).mono (h.D_bigO hi)
  have hb := L.forward_controlled hw
  have ha := h.analytic_slab hw hb
    ((L.forward_window hw).mono fun p hp j _ hj => p.1.2.1.2.analytic _ hp j hj)
  have he := (R.vertical w).exp_bound h hw hb (L.forward_bounds (R.vertical w) k hw)
  have hh := (he.small ((R.Z_grows i).comp (R.vertical w).tends) one_pos le_rfl).bound one_pos
  rw [R.vertical_path] at hh
  have hd : ∀ᶠ p in slab (L.packets B M) w,
      ‖iteratedDeriv k (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2)‖ ≤
        Real.exp (2 * R.F i p.1) := by
    filter_upwards [ha,hh] with p ha hh
    change ‖iteratedDeriv k ((Complex.exp ∘ R.pathAt i p.1) ∘ point (R.height p.1)) p.2‖ ≤
      1 * ‖Real.exp (R.F i p.1)^(1+1:ℝ)‖ at hh
    have hc : AnalyticAt ℂ (Complex.exp ∘ R.pathAt i p.1) (point (R.height p.1) p.2) :=
      (ha i le_rfl).cexp
    rw [iteratedDeriv_line (point_deriv _) hc,norm_mul,norm_pow,norm_I,one_pow,one_mul,
      one_mul,one_add_one_eq_two,Real.rpow_two,pow_two,← Real.exp_add,← two_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    exact hh
  filter_upwards [L.packets_iff.mp (slab_iff.mp hd)] with a ha b hb s hs
  have hh := ha b hb _ hs.1 _ hs.2
  change ‖iteratedDeriv k (Complex.exp ∘ L.path a b i) (point s.re s.im)‖ ≤ _ at hh
  rwa [point_re_im] at hh

end Layout
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Estimates

section -- module Hilbert16.Flags.DomainBounds



/-!
# Buffers and nesting on the closed domain

The closed domain of a larger scale is strictly inside the
good contour of any smaller scale. The ordering estimate also
applies on this closure.
-/

open Filter Set Function Complex
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {i j k : Fin (n+1)} {C A ε : ℝ} (B M U : ℝ)

public def scaleRe (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (z : ℂ) :=
  (Complex.exp (L.path a b i z)).re

public def realMargin (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (U u : ℝ) :=
  Real.exp (L.realPath a b i u) / (4*(2*L.realPath a b i u)^(U+1))

theorem packets_sector {P : α → (Fin (n+1) → ℂ → ℂ) → ℂ → Prop}
    (hp : let R := L.forward (B+1) M
      ∀ᶠ p in R.sector (R.strip i C) i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ z ∈ L.angularStrip a b i B C,
      |(L.path a b i z).im| ≤ Real.pi/2 → P a b z := by
  filter_upwards [L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hp))]
    with a ha b hb z hz ht
  have hu : -(B+1) ≤ z.re := by linarith [hz.1]
  have ht' : |(L.path a b i (point z.re z.im)).im| ≤ Real.pi/2 := by simpa using ht
  have hh := ha b hb z.re hu z.im hz.2 ht'
  change P a b (point z.re z.im) at hh
  rwa [point_re_im] at hh

variable {L B}

theorem Geometry.below_contour {a : α} {b : Fin (n+1) → ℂ → ℂ} {K : ℝ}
    (h : L.Geometry a b i B C A K ε) {z : ℂ} (hz : z ∈ L.angularStrip a b i B C)
    (ht : |(L.path a b i z).im| ≤ Real.pi/2)
    (hp : ε < L.rate a b i z.re * Real.cos (L.path a b i z).im) :
    z ∈ region B (L.goodLevel a b i ε) := by
  have hh := h.at_height hz.1
  have hgood := goodAngle_mem hh.epsilon hh.large
  have hc := (hh.turn.compare hgood ⟨abs_nonneg _,hz.2⟩).2
  rw [h.phase_even hz.1 hz.2,phase,point_re_im] at hc
  refine ⟨hz.1,hc.mp (lt_of_not_ge fun he => ?_)⟩
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hgood.1.le (ht.trans (half_le_self Real.pi_pos.le)) he
  rw [Real.cos_abs] at hcos
  exact hp.not_ge ((mul_le_mul_of_nonneg_left hcos hh.turn.rate.le).trans_eq
    (goodAngle_bounds hh.epsilon hh.large).2.2)

variable (L B) [l.NeBot]

theorem domain_buffer (hc : Real.pi/2 < C) (ha : 0 ≤ A) (i : Fin (n+1)) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∀ s ∈ closure (L.domain a b i B C A K), 0 < L.realMargin a b i U s.re ∧
        A*(∑ j ∈ Finset.Iio i, L.scaleRe a b j s) + L.realMargin a b i U s.re ≤ L.scaleRe a b i s ∧
        ∀ j < i, Real.exp (L.realPath a b j s.re) / (L.realPath a b j s.re)^2 ≤ L.scaleRe a b j s := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  have hl : ∀ᶠ p in R.sector w i, ∀ j < i, R.Z j p.1 / (R.F j p.1)^2 ≤ R.realZ j p := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j < i
    · exact (h.later_buffer hj hw hb).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => (hj hh).elim
  let P := fun a b s => ∀ K ∈ Icc 2 U, 0 ≤ (L.sideFn a b i A K s).re →
    0 < L.realMargin a b i U s.re ∧
    A*(∑ j ∈ Finset.Iio i, L.scaleRe a b j s) + L.realMargin a b i U s.re ≤ L.scaleRe a b i s ∧
    ∀ j < i, Real.exp (L.realPath a b j s.re) / (L.realPath a b j s.re)^2 ≤ L.scaleRe a b j s
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [h.side_buffer hw hb A U,h.correction_buffer hw hb U,hl] with p hs hc hl
    simp only [P,point_re]
    exact fun K hk he => ⟨(hc K hk).1,hs K hk he,hl⟩
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.packets_sector B M hp]
    with a hg hp b hb K hk s hs
  have h := hg b hb K hk
  obtain ⟨h1,h2,h3⟩ := h.closed_sector (h.closure_subset hs)
  exact hp b hb s h1 h2.le K hk h3

theorem domain_order (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) (hj : j < i) (hk : k < j) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∀ s ∈ closure (L.domain a b i B C A K), L.scaleRe a b k s ≤ ε * L.scaleRe a b j s := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  let P := fun a b s => L.scaleRe a b k s ≤ ε * L.scaleRe a b j s
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [(h.later_order hj hk hw hb).bound he,h.later_nonneg hw hb] with p hp hh
    rw [Real.norm_of_nonneg (hh _ hj)] at hp
    exact le_of_abs_le hp
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.packets_sector B M hp]
    with a hg hp b hb K hk s hs
  have h := hg b hb K hk
  obtain ⟨h1,h2,_⟩ := h.closed_sector (h.closure_subset hs)
  exact hp b hb s h1 h2.le

theorem domain_nesting (hc : Real.pi/2 < C) (ha : 0 ≤ A) (he : 0 < ε) (hj : j < i) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      closure (L.domain a b i B C A K) ⊆ region B (L.goodLevel a b j ε) := by
  let R := L.forward (B+1) M
  let w := R.strip i C
  have h := L.forward_smooth (B+1) M
  have hw := h.width C i
  have hb := L.forward_controlled hw
  let P := fun a b s => |(L.path a b j s).im| ≤ Real.pi/2 ∧
    ε < L.rate a b j s.re * Real.cos (L.path a b j s).im ∧ L.rate a b j s.re ≤ L.rate a b i s.re
  have hp : ∀ᶠ p in R.sector w i, P p.1.1 p.1.2.1.val (point p.1.2.2.val p.2) := by
    filter_upwards [R.in_sector.filter_mono (h.sector_le hj hw hb),
      (h.nesting hj hw hb).eventually_gt_atTop ε,R.sector_fst.eventually (h.rate_order hj.le)]
      with p hi he hd
    simp only [P,point_re]
    exact ⟨hi,he,hd⟩
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.holomorphic_geometry j B M U hc ha he,
    L.packets_sector B M hp] with a hi hj hp b hb K hk s hs
  have hi := hi b hb K hk
  have hj := hj b hb K hk
  obtain ⟨h1,h2,_⟩ := hi.closed_sector (hi.closure_subset hs)
  obtain ⟨ht,he,hd⟩ := hp b hb s h1 h2.le
  have hstrip : s ∈ L.angularStrip a b j B C :=
    ⟨h1.1,h1.2.trans (div_le_div_of_nonneg_left ((half_pos Real.pi_pos).trans hc).le
      (hj.at_height h1.1).turn.rate hd)⟩
  exact hj.below_contour hstrip ht he

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.DomainBounds

section -- module Hilbert16.Flags.SideInterval



/-!
# An interval for perturbing a buffered side

The radius is eight divided by the scale velocity. This interval
has a fixed absolute sign margin at each end, yet stays strictly
between the good contour and the right angle.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace Hilbert16.Flags

namespace SideInterval

variable {θ F : ℝ → ℝ} {D W x y : ℝ} (h : SideInterval θ F D W)
include h

end SideInterval

namespace Layout.Ray

variable {α β : Type*} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {g : Filter β} {R : L.Ray g} {i : Fin (n+1)}

theorem side_margin_grows (R : L.Ray g) (i : Fin (n+1)) (U : ℝ) :
    Tendsto (R.margin i U) g atTop := by
  have he := (tendsto_exp_div_rpow_atTop (U+1)).comp (R.grows i).1
  have hh := he.atTop_div_const (by positivity : 0 < (4:ℝ)*2^(U+1))
  refine hh.congr' ?_
  filter_upwards [(R.grows i).1.eventually_ge_atTop 0] with a ha
  simp only [margin,comp_apply,Z,Real.mul_rpow two_pos.le ha,div_div]
  ring

theorem Smooth.side_interval (h : R.Smooth) (hb : R.Controlled (R.strip i 2) i)
    {A : ℝ} (ha : 0 ≤ A) (U : ℝ) :
    ∀ᶠ a in g, ∀ K ∈ Icc 2 U, SideInterval (R.phaseFn i a) (R.profile i A K a) (R.D i a) (R.W i a) := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hw := h.width 2 i
  have hseg := h.side_segment hc hb one_pos ha U
  have hs := slab_iff.mp (h.side_slope_bounds hw hb A U)
  have hr := slab_iff.mp (eventually_inf_principal.mp (h.side_right hw hb ha U))
  have hi := slab_iff.mp (eventually_inf_principal.mp (eventually_inf_principal.mp
    ((h.side_inside one_pos hw hb A).and (h.inside_lower hw hb))))
  filter_upwards [hseg,hs,hr,hi,(h.rates i).W_grows.eventually_ge_atTop 8,
    (R.side_margin_grows i U).eventually_ge_atTop 32,(h.V_grows i).eventually_ge_atTop 128]
    with a hseg hs hr hi hW hm hV K hk
  have ht := hseg K hk
  have he := goodAngle_mem ht.epsilon ht.large
  have hg := goodAngle_bounds ht.epsilon ht.large
  have hw : ∀ t ∈ Icc 0 (2/R.D i a), |t| ≤ 2/R.D i a :=
    fun _ ht => (abs_of_nonneg ht.1).trans_le ht.2
  have hd : ∀ t ∈ Icc 0 (2/R.D i a), deriv (R.profile i A K a) t = (slope (R.side i A K) (a,t)).re :=
    fun t ht => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hs _ (hw t ht) K hk).1.hasDerivAt).deriv
  refine ⟨ht,hW,?_,?_,?_,?_⟩
  · intro t hh
    have hh' : t ∈ Icc 0 (2/R.D i a) := ⟨hh.1,hh.2.trans (ht.turn.hit_mem he).2⟩
    have hlo := ht.turn.angle_nonneg hh'
    have hhi := (ht.turn.compare he hh').1.mpr hh.2
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hlo
      (he.2.trans (half_le_self Real.pi_pos.le)) hhi
    have hi := hi _ (hw _ hh') ((abs_of_nonneg hlo).trans_le (hhi.trans he.2))
      (hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hcos ht.turn.rate.le))
    have hh : 1/2*R.V i a ≤ R.realZ i (a,t) := hi.2
    exact le_trans (by linarith : 32 ≤ R.realZ i (a,t)/2) (hi.1 K hk.1).2
  · have hh := ht.turn.hit_mem rightAngle_mem
    have he : |R.phaseFn i a (rightHeight (R.phaseFn i a))| = Real.pi/2 := by
      rw [rightHeight,(ht.turn.hit rightAngle_mem).2,abs_of_pos (half_pos Real.pi_pos)]
    exact (hr _ (hw _ hh) he.le he K hk).1.trans (neg_le_neg hm)
  · intro t hh
    have hh' : t ∈ Icc 0 (2/R.D i a) := ⟨ht.interval.1.le.trans hh.1,hh.2⟩
    have hlo := ht.turn.mono.monotoneOn (ht.turn.hit_mem he) hh' hh.1
    rw [(ht.turn.hit he).2] at hlo
    have hhi := ht.turn.mono.monotoneOn hh' ⟨hh'.1.trans hh'.2,le_rfl⟩ hh.2
    have hmax := ht.turn.end_upper
    rw [min_self] at hmax
    rw [hd _ hh']
    exact (hs _ (hw _ hh') K hk).2.2 (hg.1.trans hlo) (hhi.trans hmax)
  · intro t hh
    rw [hd _ hh]
    exact (Complex.abs_re_le_norm _).trans (hs _ (hw _ hh) K hk).2.1

end Layout.Ray
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.SideInterval

section -- module Hilbert16.Flags.Band



/-!
# Bridge to the holomorphic adjustments

On the outer strip the functions need only be smooth and
real-symmetric. The inner open set of holomorphy of the two
adjustments must contain the indicated small enlargement of
the buffered domain.
-/

open Filter Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags

namespace BandGeometry

variable {b : ℝ} {d W : ℝ → ℝ} {f L : ℂ → ℂ} {n : ℕ} {O D : Set ℂ} {δ : ℝ}
  (h : BandGeometry b d W f L n)
include h

end BandGeometry
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Band

section -- module Hilbert16.Flags.PathBand



/-!
# Bands for the paths of Construction 4.15

For holomorphic backgrounds no adjustment is needed. The geometric
data are also separated from the choice of adjustment, so that the
same path bounds can be used with any pair of sufficiently small
adjustments on a buffered open subdomain.
-/

open Filter Asymptotics Function Set Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B M A K U : ℝ)

variable {L a b i B A K}

theorem Geometry.env_strip (h : L.Geometry a b i B 2 A K 1) {s : ℂ}
    (hs : s ∈ envelope (-B) (L.rate a b i)) :
    AnalyticAt ℂ (L.path a b i) s ∧ AnalyticAt ℂ (L.sideFn a b i A K) s ∧
      L.path a b i (conj s) = conj (L.path a b i s) ∧
      L.sideFn a b i A K (conj s) = conj (L.sideFn a b i A K s) := by
  have hu : -(B+1) ≤ s.re := by linarith [hs.1]
  have hp := h.strip _ hu _ hs.2.le
  have hb := h.symmetric _ hu _ hs.2.le
  rw [point_re_im] at hp hb
  exact ⟨hp.2 i le_rfl,L.sideFn_analytic hp.2 hp.1 A K,L.path_conj a hb i,
    L.sideFn_conj a hb hp.1 A K⟩

theorem Geometry.band_geometry (h : L.Geometry a b i B 2 A K 1)
    (hg : Tendsto (L.realPath a b i) atTop atTop)
    (hseg : ∀ u, -B ≤ u → SideInterval (L.phase a b i u) (L.sideRe a b i A K u)
      (L.rate a b i u) (L.velocity a b i u))
    (hsize : ∀ s ∈ envelope (-B) (L.rate a b i), 4 ≤ (L.path a b i s).re ∧
      L.realPath a b i s.re - 1 ≤ (L.path a b i s).re)
    (hupper : ∀ s ∈ envelope (-B) (L.rate a b i), |(L.path a b i s).im| ≤ Real.pi/2 →
      (L.sideFn a b i A K s).re ≤ Real.exp (L.path a b i s).re) (m : ℕ) :
    L.pathBandGeometry a b i B A K m := by
  have hrate (u : ℝ) (hu : -B-1 < u) : 4 ≤ L.rate a b i u := by
    simpa only [mul_one] using (h.segment u (by linarith)).large
  refine ⟨?_,hrate,hseg,?_,?_,?_,?_,hupper,?_⟩
  · intro u hu
    have hu' : -(B+1) ≤ u := by linarith
    have hwidth : |(0:ℝ)| ≤ 2/L.rate a b i u := by
      rw [abs_zero]; exact (div_pos two_pos (h.segment u hu').turn.rate).le
    have ha := (h.strip u hu' 0 hwidth).2 i le_rfl
    rw [point_zero] at ha
    exact (analytic_re_real ha).deriv.continuousAt
  · exact fun s hs => ((h.env_strip hs).1.restrictScalars (𝕜 := ℝ)).contDiffAt
  · exact fun s hs => ((h.env_strip hs).2.1.restrictScalars (𝕜 := ℝ)).contDiffAt
  · exact fun s hs => (h.env_strip hs).2.2
  · intro s hs
    linarith [(hsize s hs).1,Real.add_one_le_exp (L.path a b i s).re]
  intro t
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hg.eventually_ge_atTop (t+1))
  exact ⟨T,fun s hs hR => by linarith [(hsize s hs).2,hT _ hR]⟩

variable (L i B)

/-- The flag paths satisfy all geometric hypotheses of the two
maximum principles, independently of the holomorphic adjustments. -/
theorem forward_band_geometry [l.NeBot] (ha : 0 ≤ A) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U, ∀ m : ℕ, L.pathBandGeometry a b i B A K m := by
  let R := L.forward (B+1) M
  let w := R.strip i 2
  have h := L.forward_smooth (B+1) M
  have hw := h.width 2 i
  have hb := L.forward_controlled hw
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hseg := L.packets_iff.mp (h.side_interval hb ha U)
  have he := (h.angular i hw hb).value
  have hsize := L.packets_iff.mp (slab_iff.mp ((he.norm_bounds (R.grows i).1 hw 4).and
    ((he.real_error hw).eventually (lt_mem_nhds neg_one_lt_zero))))
  have hu : ∀ᶠ p in R.sector w i, ∀ K ∈ Icc 2 U,
      (sample (R.side i A K) p).re ≤ Real.exp (sample (R.P i) p).re := by
    filter_upwards [h.later_sum_nonneg hw hb,h.correction_buffer hw hb U] with p hl hc K hk
    have hm := (hc K hk).1.le.trans (hc K hk).2
    have he : R.realZ i p ≤ Real.exp (sample (R.P i) p).re := by
      rw [R.realZ_eq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)).trans_eq (Complex.norm_exp _)
    rw [R.side_re,R.later_re]
    exact ((sub_le_self _ hm).trans (sub_le_self _ (mul_nonneg ha hl))).trans he
  have hupper := L.packets_iff.mp (slab_iff.mp (eventually_inf_principal.mp hu))
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.fixed_growth (B+1) M,
    hseg,hsize,hupper] with a hg hgrow hseg hsize hupper b hb K hk m
  refine (hg b hb K hk).band_geometry (hgrow b hb i).1
    (fun u hu => hseg b hb u (by linarith) K hk) ?_ ?_ m
  · intro s hs
    have hu : -(B+1) ≤ s.re := by linarith [hs.1]
    have he := hsize b hb s.re hu s.im hs.2.le
    have h1 : 4 ≤ (L.path a b i (point s.re s.im)).re := he.1.1
    have h2 : -1 < (L.path a b i (point s.re s.im)).re - L.realPath a b i s.re := he.2
    rw [point_re_im] at h1 h2
    exact ⟨h1,by linarith⟩
  intro s hs hp
  have hu : -(B+1) ≤ s.re := by linarith [hs.1]
  have hp' : |(L.path a b i (point s.re s.im)).im| ≤ Real.pi/2 := by simpa using hp
  have hh := hupper b hb s.re hu s.im hs.2.le hp' K hk
  change (L.sideFn a b i A K (point s.re s.im)).re ≤ Real.exp (L.path a b i (point s.re s.im)).re at hh
  rwa [point_re_im] at hh

theorem holomorphic_band [l.NeBot] (ha : 0 ≤ A) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) M b → ∀ K ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A K ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.order = m ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b i A K ∧ P.m = steepness (L.velocity a b i) ∧
        ∀ z ∈ P.W, -B ≤ z.re ∧ |z.im| ≤ 2/L.rate a b i z.re ∧ |(P.f z).im| ≤ Real.pi/2 := by
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  filter_upwards [L.holomorphic_geometry i B M U hc ha one_pos,L.forward_band_geometry i B M U ha]
    with a hg hb b htest K hk
  have hg := hg b htest K hk
  have hb := hb b htest K hk m
  let P := hb.holomorphic hm (fun z hz => (hg.env_strip hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hg.env_strip hz).2.1.differentiableAt.differentiableWithinAt)
  refine ⟨P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => ?_⟩
  obtain ⟨he,hp,_⟩ := hb.thick_sector (hb.widen (δ := 0) (by norm_num) hz)
  exact ⟨hz.1,he.2.le,hp⟩

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.PathBand

section -- module Hilbert16.Passage.Charge



/-! A fixed left end suffices along one path. The relevant part of every
support eventually lies beyond any prescribed real height. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band.Bounds

open Set Filter Topology Maximum Expansion

variable {P : Band} {L : Level} (A : P.Bounds L.G) {z : ℂ} {d y : ℝ}

theorem direct_of_rate (hz : z ∈ P.O) (hb : P.b < z.re)
    (hr : ∀ᶠ u : ℝ in atTop, (P.L u).re ≤ L.scale u)
    (hx : 8 ≤ (P.L z).re) (hZ : (Complex.exp (P.f z)).re ≤ 2 * (P.L z).re)
    (hy : 100*(A.C+1) ≤ y) (hd : 16*d ≤ y * (P.L z).re)
    (hl : ∀ w ∈ P.W, w.re = P.b → (P.L w).re ≤ (P.L z).re/8)
    (he : ∀ i w, w ∈ P.W → w ∈ A.E.support i → (P.L z).re/8 ≤ (P.L w).re →
      y * (P.L w).re ≤ A.E.cost i w) :
    Nonempty (L.Direct z d A.budget) := by
  have hp : 0 < (P.L z).re := by linarith
  have hC := A.C_nonneg
  have hy' : 0 ≤ y := by linarith
  have hh : 16 * max d 0 ≤ y * (P.L z).re := by
    rcases le_total 0 d with h | h
    · rwa [max_eq_left h]
    rw [max_eq_right h,mul_zero]; positivity
  have h₁ : 2 * A.charge z d ≤ y * (P.L z).re := by
    unfold charge
    nlinarith [mul_le_mul_of_nonneg_left hZ hC,mul_le_mul_of_nonneg_right hy hp.le]
  refine A.direct hz hb rfl (hr.mono fun u hu => ⟨rfl,hu⟩)
    (by linarith [P.δ_small]) hl ?_ ?_
  · intro i w hw hi hs
    have h₂ : 0 ≤ (P.L w).re := by linarith
    linarith only [mul_le_mul_of_nonneg_right h₁ h₂,
      mul_le_mul_of_nonneg_left (he i w hw hi hs) hp.le]
  change A.budget ≤ Real.exp A.budget
  linarith [Real.add_one_le_exp A.budget]

end Hilbert16.CauchyGreen.Band.Bounds

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

namespace Along

variable (D : L.Along a b M A B C U ε N i T) {u : ℝ}
include D

lemma speed_fast (hu : -B ≤ u) : 1 ≤ L.speedAt a b i u := by
  have h := D.track.g.fast hu
  rwa [D.track.speed hu] at h

lemma side_size (hu : -B ≤ u) :
    L.junctionWeight a b (prev i) u / 128 ≤ L.collarSize a b i u ∧
      L.collarSize a b i u ≤ (1/64:ℝ)*Real.exp (L.realPath a b (prev i) u) := by
  have hμ : 1 ≤ L.rate a b (prev i) u := (D.track.log _).fast hu
  have hp := D.speed_fast hu
  have hm : 0 < L.rate a b (prev i) u := zero_lt_one.trans_le hμ
  have hi : 0 < L.rate a b i u := (D.track.log _).speed_pos hu
  have he := Real.exp_pos (L.realPath a b (prev i) u)
  have h : L.rate a b i u ≤ 2 * L.rate a b (prev i) u * L.speedAt a b i u := by
    have hh : L.speedAt a b i u + L.rate a b (prev i) u = L.rate a b i u := sub_add_cancel _ _
    linarith [le_mul_of_one_le_right hm.le hp, le_mul_of_one_le_left (zero_le_one.trans hp) hμ]
  constructor
  · unfold junctionWeight collarSize
    field_simp
    linarith
  unfold collarSize
  rw [div_le_iff₀ hi]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hm.le) (by positivity)

lemma collar_grows : Tendsto (L.collarSize a b i) atTop atTop :=
  tendsto_atTop_mono' _ ((eventually_ge_atTop (-B)).mono fun _ h => (D.side_size h).1)
    ((D.junction_grows (prev i)).atTop_div_const (by norm_num))

lemma collar_weight (hu : -B ≤ u) :
    L.targetWeight a b i u * L.collarSize a b i u = L.junctionWeight a b i u / 64 := by
  have hp : 0 < L.speedAt a b i u := zero_lt_one.trans_le (D.speed_fast hu)
  unfold targetWeight collarSize junctionWeight gapAt
  rw [Real.exp_sub]
  field_simp

lemma side_bounded {p d : ℝ} (hp : p ∈ Icc 2 U) (hz : L.FirstSector a b B C (prev i) z)
    (hd : z.re ≤ d) : (L.sideFn a b (prev i) A p z).re ≤ 2*Real.exp (L.realPath a b (prev i) d) := by
  have hs := D.strip _ z hz
  have hm := (D.track.log (prev i)).mono D.track.convex hz.1 (hz.1.trans hd) hd
  exact (((hs.upper p hp).trans hs.amplitude.2).trans
    (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) two_pos.le)

end Along
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Charge

section -- module Hilbert16.Passage.Direct



/-! §6.15 on a fixed forward path. The two direct rates have a common
prefactor, independent of the target and the width of its collar. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)} {G : Expansion.Level}

namespace Passage

variable (H : L.Passage a b i G) {z : ℂ} {R : ℝ}

lemma fixed_pos (M : ℝ) : 0 < fixedExponent M := half_pos (lt_min one_pos (exponent_pos _ _ _))
lemma fixed_one (M : ℝ) : fixedExponent M ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
lemma fixed_le (M : ℝ) : 2 * fixedExponent M ≤ exponent M (1/64) (1/8) := by
  unfold fixedExponent
  linarith [min_le_right 1 (exponent M (1/64) (1/8))]

lemma multiple_pos (R : ℝ) : 0 < H.multiple R := div_pos H.pos (collarFactor_pos _ _ _ _)

theorem active (hR : 0 ≤ R) : ∀ᶠ v in atTop, H.Active R v := by
  obtain ⟨B',_,_,_,_,hd⟩ := H.defects.estimates H.along H.request (by norm_num : (0:ℝ)<1/64)
    (by norm_num : (0:ℝ)<1/8) hR H.pos (le_refl 0)
  obtain ⟨d,hd⟩ := Gluing.eventually_far.mp hd
  let Z := 2*Real.exp (L.realPath a b (prev i) (max d H.P.b))
  have hz (w) (hw : w ∈ H.P.W) (hv : w.re ≤ max d H.P.b) : (H.P.L w).re ≤ Z := by
    rw [H.side_eq]
    exact H.along.side_bounded H.hp (H.sector w hw) hv
  let F := 100*(H.bounds.C+1)
  have h₁ := H.along.target_grows.const_mul_atTop (H.multiple_pos R)
  have h₂ := Real.tendsto_exp_atTop.comp
    (H.along.gap_grows.const_mul_atTop (exponent_pos H.M (1/64) (1/8)))
  have h₃ := Real.tendsto_exp_atTop.comp ((H.along.grows i).const_mul_atTop (fixed_pos H.M))
  filter_upwards [eventually_gt_atTop H.P.b,eventually_ge_atTop (-H.B),eventually_ge_atTop (-B'),
    H.along.collar_grows.eventually_ge_atTop 8,H.along.collar_grows.eventually_gt_atTop (8*Z),
    h₁.eventually_ge_atTop F,h₂.eventually_ge_atTop F,h₃.eventually_ge_atTop 1024,
    (H.along.grows (prev i)).eventually_ge_atTop (32*H.ε)]
    with v hv hv' hb hx hz' h₁ h₂ h₃ hm
  refine ⟨hv,hv',hm,hx,h₁,h₂,h₃,fun w hw he => ?_,fun k w hw hk hs => ?_⟩
  · linarith only [hz w hw (he.trans_le (le_max_right _ _)),hz']
  have hr : d ≤ w.re := le_of_not_gt fun hr => by
    linarith only [hz w hw (hr.le.trans (le_max_left _ _)),hz',hs]
  obtain ⟨t,ht,he,hc⟩ := H.represents.listed k
  obtain ⟨_,X,hX⟩ := hd w hw hr t ht (he ▸ hk)
  exact ⟨X,t.cost w,B',hb,congrFun hc w,hX⟩

lemma upper (z : ℂ) (hz : z ∈ H.P.W) : (H.P.L z).re ≤ L.reScale a b (prev i) z := by
  rw [H.side_eq]
  exact (H.along.strip _ _ (H.sector z hz)).upper _ H.hp

lemma Active.direct {H : L.Passage a b i G} (h : H.Active R z.re)
    (hz : z ∈ H.P.O) (hs : L.collarSize a b i z.re ≤ (H.P.L z).re)
    (hZ : L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re) {y d : ℝ}
    (hy : 100*(H.bounds.C+1) ≤ y) (hd : 16*d ≤ y*(H.P.L z).re)
    (hrate : ∀ w X W B', -B' ≤ z.re → L.CostBounds a b H.M H.K B' (1/64) (1/8) R H.rate 0 i w X W →
      (1/8) * (H.P.L z).re ≤ L.reScale a b (prev i) w → y * L.reScale a b (prev i) w ≤ H.rate*W) :
    Nonempty (G.Direct z d H.bounds.budget) := by
  have hs' := div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 8)
  refine H.bounds.direct_of_rate hz h.height H.ray (h.size.trans hs) ?_ hy hd
    (fun w hw he => (h.left w hw he).trans hs') ?_
  · rw [H.log_eq]
    unfold reScale at hZ
    linarith only [hZ]
  intro k w hw hk he
  obtain ⟨X,W,B',hv,hk,hc⟩ := h.costs k w hw hk (hs'.trans he)
  have hupper := H.upper w hw
  rw [hk]
  exact (mul_le_mul_of_nonneg_left hupper (by linarith [H.bounds.C_nonneg])).trans
    (hrate w X W B' hv hc (by linarith only [he,hupper]))

end Passage
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Direct

section -- module Hilbert16.Passage.Targets



/-! Direct alternatives at all receding targets. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {z : ℂ} {R : ℝ}

namespace Active

variable (h : H.Active R z.re)

include h

lemma center_size (hc : H.Central z) :
    (1/64:ℝ)*Real.exp (L.realPath a b (prev i) z.re) ≤ (H.P.L z).re ∧
      L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re := by
  have hs := H.along.strip (prev i) z hc.1
  have hp : 0 < L.rate a b (prev i) z.re := (H.along.track.log _).speed_pos h.forward
  have ht : H.ε ≤ L.rate a b (prev i) z.re * L.cosine a b (prev i) z := by
    linarith [h.margin,(H.along.track.value (prev i) _ h.forward).lower,
      mul_le_mul_of_nonneg_left hc.2 hp.le]
  rw [H.side_eq]
  have hh := hs.lower H.p H.hp ht
  refine ⟨?_,hh⟩
  have ha : Real.exp (L.realPath a b (prev i) z.re) / 2 * L.cosine a b (prev i) z ≤
    L.reScale a b (prev i) z := hs.amplitude.1
  exact (show _ ≤ L.reScale a b (prev i) z / 2 by
    linarith [mul_le_mul_of_nonneg_left hc.2 (Real.exp_pos (L.realPath a b (prev i) z.re)).le]).trans hh

lemma size_bound (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z) :
    L.collarSize a b i z.re ≤ (H.P.L z).re ∧ L.reScale a b (prev i) z / 2 ≤ (H.P.L z).re := by
  rcases hc with hc | hc
  · have ht := h.center_size hc
    exact ⟨(H.along.side_size h.forward).2.trans ht.1,ht.2⟩
  rw [H.side_eq]
  exact ⟨H.along.collar_size H.hp hc,(H.along.smaller (prev_lt H.along.track.nz) hc H.hp).2⟩

lemma mem_band (hz : z ∈ H.P.O) (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z) :
    z ∈ H.P.W := by
  apply H.P.subset_W
  exact ⟨hz,h.height,by linarith [h.size,(h.size_bound hc).1,H.P.δ_small,
    (abs_le.mp (H.P.side.re_error z)).1]⟩

/-- Bounded slope (§6.15). -/
theorem bounded (hz : z ∈ H.P.O) (hc : H.Central z ∨ L.FirstSector a b H.B H.C i z)
    (hr : L.speedAt a b i z.re ≤ R * L.rate a b (prev i) z.re) :
    Nonempty (G.Direct z (H.multiple R / 1024 * L.junctionWeight a b i z.re) H.bounds.budget) := by
  obtain ⟨hs,hZ⟩ := h.size_bound hc
  refine h.direct hz hs hZ h.slope ?_ ?_
  · have hm := H.along.collar_weight h.forward
    have hp : 0 ≤ H.multiple R * L.targetWeight a b i z.re := by linarith [h.slope,H.bounds.C_nonneg]
    linarith only [mul_le_mul_of_nonneg_left hs hp,congrArg (H.multiple R * ·) hm]
  intro w X W B' hv he hrel
  have ht := he.collar z.re hv hr _ hs hrel
  have hp := collarFactor_pos H.K R (1/64) (1/8)
  unfold multiple
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left ht H.pos.le]

/-- Central decay rate, fixed before the finite request (§6.16, Step 1). -/
theorem central (hz : z ∈ H.P.O) (hc : H.Central z) :
    Nonempty (G.Direct z (Real.exp (fixedExponent H.M * L.realPath a b i z.re)) H.bounds.budget) := by
  obtain ⟨hs,hZ⟩ := h.size_bound (.inl hc)
  have ha := (h.center_size hc).1
  refine h.direct hz hs hZ h.center ?_ ?_
  · have hp : 0 ≤ L.gapAt a b i z.re := (H.along.track.g.pos h.forward).le
    have hq : 0 ≤ L.realPath a b (prev i) z.re := ((H.along.track.log _).pos h.forward).le
    let E := exponent H.M (1/64) (1/8)
    let x := fixedExponent H.M * L.realPath a b i z.re
    have h₁ : Real.exp x * Real.exp x ≤
        Real.exp (E * L.gapAt a b i z.re) * Real.exp (L.realPath a b (prev i) z.re) := by
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      have hj := mul_le_mul_of_nonneg_right (fixed_le H.M) hp
      have hk := mul_le_mul_of_nonneg_right (fixed_one H.M) hq
      unfold gapAt at hj ⊢
      unfold x E
      linarith
    have hv : 1024 ≤ Real.exp x := h.gain
    change 16 * Real.exp x ≤ Real.exp (E * L.gapAt a b i z.re) * (H.P.L z).re
    linarith only [h₁,mul_le_mul_of_nonneg_right hv (Real.exp_pos x).le,
      mul_le_mul_of_nonneg_left ha (Real.exp_pos (E * L.gapAt a b i z.re)).le]
  intro w X W B' hv he hrel
  rw [mul_comm]
  exact he.central z.re hv _ ha hrel

end Active
end Hilbert16.Flags.Layout.Passage

end
end -- module Hilbert16.Passage.Targets

section -- module Hilbert16.Passage.Window



/-! The open region where the slope is large. Using all its components
avoids choosing the first crossing of a slope on either side. -/

noncomputable section

namespace Hilbert16.Defects.Rate

open Set Topology

variable {S : Set ℝ} (F : Rate S) {u v : ℝ}

lemma speed_drift (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v)
    (ht : 64 ≤ F.val u) :
    |Real.log (F.speed v) - Real.log (F.speed u)| ≤ (1/2:ℝ) * (F.val v - F.val u) := by
  have hsub := hs.ordConnected.out hu hv
  apply abs_difference_scaled (f := fun x => Real.log (F.speed x))
    (f' := fun x => F.acc x / F.speed x) huv
    (fun x hx => (F.second x (hsub hx)).log (F.speed_pos (hsub hx)).ne')
    (fun x hx => F.first x (hsub hx))
  intro x hx
  have hm := hsub hx
  have ht' := ht.trans (F.mono hs hu hm hx.1)
  have hh : eighth (F.val x) ≤ Real.sqrt (F.val x) :=
    eighth_le_sqrt (F.pos hm).le (F.pos hm).le (le_self_pow₀ (by linarith) (by norm_num))
  have he := Real.sq_sqrt (F.pos hm).le
  have h : 8 ≤ Real.sqrt (F.val x) := by nlinarith [Real.sqrt_nonneg (F.val x)]
  nlinarith [F.acc_speed hm,F.lower x hm]

/-- Uniform bound in the forward direction and on the short segment
to the left, where the real coordinate can lose three units. -/
lemma log_drift (hs : Convex ℝ S) (hu : u ∈ S) (hv : v ∈ S)
    (htu : 64 ≤ F.val u) (htv : 64 ≤ F.val v) {k : ℝ} (hp : 0 ≤ k) (hk : k ≤ 1/2)
    (hf : F.val u - 3 ≤ F.val v) :
    Real.log (F.speed v) - Real.log (F.speed u) ≤ (1-k) * (F.val v - F.val u) + 5 := by
  rcases le_total u v with h | h
  · have he := le_of_abs_le (F.speed_drift hs hu hv h htu)
    have hm := F.mono hs hu hv h
    nlinarith
  have he := neg_le_of_abs_le (F.speed_drift hs hv hu h htv)
  have hm := F.mono hs hv hu h
  nlinarith

end Hilbert16.Defects.Rate

namespace Hilbert16.Flags.Layout.Passage

open Set Topology Filter

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ}

lemma κ_pos : 0 < H.κ := half_pos (fixed_pos _)
lemma κ_small : H.κ ≤ 1/4 := by unfold κ; linarith [fixed_one H.M]
lemma span_eq : H.κ * H.span = 4 := by unfold span; field_simp [H.κ_pos.ne']
lemma span_large : 16 ≤ H.span := by unfold span; rw [le_div_iff₀ H.κ_pos]; linarith [H.κ_small]
lemma steep_pos : 0 < H.steep := by unfold steep; linarith [H.span_large]

lemma controls (hd : -H.B ≤ d) {z : ℂ} (hz : d ≤ z.re) :
    ContinuousAt H.height z ∧ ContinuousAt H.cross z := by
  have hu (j) : ContinuousAt (fun w : ℂ => L.rate a b j w.re) z :=
    ((H.along.track.value j z.re (hd.trans hz)).second.continuousAt.comp Complex.continuous_re.continuousAt)
  exact ⟨Complex.continuous_im.continuousAt.abs.mul (hu i),
    ((hu i).sub (hu (prev i))).sub (continuousAt_const.mul (hu _))⟩

lemma window_open (hd : -H.B ≤ d) : IsOpen (H.window d) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨ha,hb⟩ := H.controls hd hz.1.le
  exact (continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hz.1).and
    ((ha.eventually_lt continuousAt_const hz.2.1).and (continuousAt_const.eventually_lt hb hz.2.2))

lemma window_closure (hd : -H.B ≤ d) : closure (H.window d) ⊆ H.closedWindow d := by
  let S := {z : ℂ | d ≤ z.re}
  have hs : IsClosed S := isClosed_le continuous_const Complex.continuous_re
  have ha : ContinuousOn (fun z => (H.height z,H.cross z)) S :=
    fun z hz => ((H.controls hd hz).1.prodMk (H.controls hd hz).2).continuousWithinAt
  have hb : IsClosed (H.closedWindow d) :=
    ha.preimage_isClosed_of_isClosed hs (isClosed_Iic.prod isClosed_Ici)
  exact closure_minimal (fun z hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hb

lemma window_frontier (hd : -H.B ≤ d) (hz : z ∈ frontier (H.window d)) :
    z.re = d ∨ H.height z = H.span ∨ H.cross z = 0 := by
  obtain ⟨hu,hv,hc⟩ := H.window_closure hd (frontier_subset_closure hz)
  rw [(H.window_open hd).frontier_eq] at hz
  rcases hu.eq_or_lt with he | hu
  · exact .inl he.symm
  rcases hv.eq_or_lt with he | hv
  · exact .inr (.inl he)
  exact .inr (.inr (le_antisymm (le_of_not_gt fun he => hz.2 ⟨hu,hv,he⟩) hc))

lemma window_slope (hd : -H.B ≤ d) (hz : z ∈ H.closedWindow d) :
    4 * |z.im| * L.rate a b (prev i) z.re ≤ 1 := by
  have hm : 0 < L.rate a b (prev i) z.re := (H.along.track.log _).speed_pos (hd.trans hz.1)
  have hh := hz.2.1
  have he := hz.2.2
  unfold height at hh
  unfold cross steep speedAt at he
  have hv := abs_nonneg z.im
  apply le_of_mul_le_mul_left _ (show 0 < H.span by linarith [H.span_large])
  linarith only [hh,mul_nonneg he hv,mul_nonneg hv hm.le,H.span_large]

end Hilbert16.Flags.Layout.Passage

end
end -- module Hilbert16.Passage.Window

section -- module Hilbert16.Passage.Operating



/-! Preparation of the large-slope window. All choices in this file
precede the point at which the collar estimate is requested. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Defects

variable {G : ℂ → ℂ} {Ω W : Set ℂ}

end Hilbert16.CauchyGreen.Defects

namespace Hilbert16.Flags.Layout.Passage

open Set Topology Filter Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {z : ℂ} {d : ℝ} {ψ : ℂ → ℂ}

lemma small_pos : 0 < H.smallRate := by
  unfold smallRate
  have := H.pos
  have := H.multiple_pos H.steep
  have := factor_nonneg H.K
  positivity

lemma small_bounds : H.smallRate ≤ 1 ∧ H.smallRate * Real.exp 6 ≤ H.multiple H.steep / 1024 ∧
    H.smallRate * Real.exp 6 * (factor H.K + 1) ≤ H.rate := by
  have ht : H.smallRate * Real.exp 6 =
      min 1 (min (H.multiple H.steep / 1024) (H.rate / (factor H.K + 1))) :=
    div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have hu := (le_min_iff.mp ht.le)
  exact ⟨(le_mul_of_one_le_right H.small_pos.le (Real.one_le_exp (by norm_num))).trans hu.1,
    (le_min_iff.mp hu.2).1,(le_div_iff₀ (by linarith [factor_nonneg H.K])).mp (le_min_iff.mp hu.2).2⟩

lemma decay_pos : 0 < H.decayRate := by
  have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_gt_three]⟩
  exact lt_min (mul_pos H.small_pos (mul_pos (Real.sinh_pos_iff.mpr H.κ_pos) hc))
    (div_pos (H.multiple_pos _) (by norm_num))

lemma operating (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K) :
    ∃ d', H.Operating ψ d' := by
  obtain ⟨_,_,_,_,_,hc⟩ := H.defects.estimates H.along H.request one_pos one_pos (le_refl 0)
    one_pos (le_refl 0)
  obtain ⟨D,hc⟩ := Gluing.eventually_far.mp hc
  obtain ⟨e,he⟩ := eventually_atTop.mp ((eventually_ge_atTop (max (-H.B) (max d D))).and
    ((H.active H.steep_pos.le).and ((H.along.grows i).eventually_ge_atTop 64)))
  have hp := (max_le_iff.mp (he e le_rfl).1)
  have hs : H.closedWindow e ⊆ H.closedWindow d :=
    fun _ hz => ⟨((le_max_left _ _).trans hp.2).trans hz.1,hz.2⟩
  refine ⟨e,⟨fun z hz => hw.outer z (hs hz),fun z hz => hw.hol z (hs hz),
    fun z hz => hw.real_error z (hs hz),fun z hz => hw.imag_error z (hs hz)⟩,hp.1,
    fun u hu => (he u hu).2.1,fun u hu => (he u hu).2.2,?_⟩
  intro z hz k hk
  obtain ⟨ho,ht⟩ := hw.outer z (hs hz)
  have hm := (he _ hz.1).2.1.mem_band ho (.inl ht)
  obtain ⟨t,ht',hk',hcost⟩ := H.represents.listed k
  obtain ⟨_,X,hX⟩ := hc z hm (((le_max_right _ _).trans hp.2).trans hz.1) t ht' (hk' ▸ hk)
  have ht'' := hX.tube (by have hh := hz.2.1; unfold height at hh; linarith) (H.window_slope hp.1 hz)
  have hg := (Real.exp_pos _).trans_le hX.envelope
  rw [hcost]
  exact (mul_le_mul_of_nonneg_left ht'' (mul_nonneg H.small_pos.le (Real.exp_pos _).le)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right H.small_bounds.2.2 hg.le)

namespace Operating
variable {H} (D : H.Operating ψ d)
include D

lemma mem (hz : z ∈ H.closedWindow d) : z ∈ H.P.W :=
  (D.active _ hz.1).mem_band (D.outer _ hz).1 (.inl (D.outer _ hz).2)

lemma direct (hz : z ∈ H.closedWindow d) :
    Nonempty (G.Direct z (Real.exp (fixedExponent H.M * L.realPath a b i z.re)) H.bounds.budget) :=
  (D.active _ hz.1).central (D.outer _ hz).1 (D.outer _ hz).2

lemma in_ray (hz : z ∈ H.closedWindow d) : -H.B ≤ z.re := D.forward.trans hz.1

lemma junction_pos (hz : z ∈ H.closedWindow d) :
    0 < L.junctionWeight a b i z.re := (H.along.track.log i).weight_pos (D.in_ray hz)

end Operating
end Hilbert16.Flags.Layout.Passage

end
end -- module Hilbert16.Passage.Operating

section -- module Hilbert16.Passage.Sinh



/-! The harmonic weight and its bound in terms of the local scale. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Set Filter Topology Maximum Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  (H : L.Passage a b i G) {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}

public def coordinate (ψ : ℂ → ℂ) (z w : ℂ) := (H.κ:ℂ) * (ψ w - (L.realPath a b i z.re : ℂ) + 2)
public def amplitude (z : ℂ) := H.smallRate * L.junctionWeight a b i z.re

lemma re_coord : (H.coordinate ψ z w).re = H.κ * ((ψ w).re - L.realPath a b i z.re + 2) := by
  simp [coordinate,Complex.mul_re]

lemma angle_coord : |(H.coordinate ψ z w).im| = H.κ * |(ψ w).im| := by
  simp [coordinate,Complex.mul_im,abs_mul,abs_of_pos H.κ_pos]

namespace Operating

variable {H} (D : H.Operating ψ d)
include D

lemma hol_coord (z : ℂ) : DiffContOnCl ℂ (H.coordinate ψ z) (H.window d) := by
  have hd (w) (hw : w ∈ closure (H.window d)) : DifferentiableAt ℂ (H.coordinate ψ z) w := by
    have h := D.hol _ (H.window_closure D.forward hw)
    exact ((h.sub_const _).add_const _).const_mul _
  exact ⟨fun w hw => (hd w (subset_closure hw)).differentiableWithinAt,
    fun w hw => (hd w hw).continuousAt.continuousWithinAt⟩

lemma coord_bounds (hw : w ∈ H.closedWindow d) :
    H.κ * (L.realPath a b i w.re - L.realPath a b i z.re + 1) ≤ (H.coordinate ψ z w).re ∧
      (H.coordinate ψ z w).re ≤ H.κ * (L.realPath a b i w.re - L.realPath a b i z.re + 3) := by
  have h := abs_le.mp (D.real_error w hw)
  rw [H.re_coord]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le,
    mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le⟩

lemma escape_coord (z : ℂ) : Escapes (H.window d) (H.coordinate ψ z) := by
  intro t
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((H.along.grows i).eventually_ge_atTop
    (t / H.κ + L.realPath a b i z.re))
  refine ⟨R,fun w hw hr => le_trans ?_ (D.coord_bounds (H.window_closure D.forward (subset_closure hw))).1⟩
  rw [mul_comm,← div_le_iff₀ H.κ_pos]
  linarith [hR _ hr]

lemma angle_bounds (hw : w ∈ H.closedWindow d) :
    H.κ * (H.height w - 1) ≤ |(H.coordinate ψ z w).im| ∧
      |(H.coordinate ψ z w).im| ≤ H.κ * (H.height w + 1) := by
  have hp : 0 < L.rate a b i w.re := (H.along.track.log i).speed_pos (D.in_ray hw)
  have h₁ := abs_sub_abs_le_abs_sub (ψ w).im (w.im * L.rate a b i w.re)
  have h₂ := abs_sub_abs_le_abs_sub (w.im * L.rate a b i w.re) (ψ w).im
  rw [abs_sub_comm] at h₂
  rw [abs_mul,abs_of_pos hp] at h₁ h₂
  have he := D.imag_error w hw
  unfold height
  rw [H.angle_coord]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le,
    mul_le_mul_of_nonneg_left (by linarith) H.κ_pos.le⟩

lemma weight_bound (hz : z ∈ H.closedWindow d) (hw : w ∈ H.closedWindow d)
    (hp : 0 ≤ (H.coordinate ψ z w).re) :
    (sinhWeight (H.amplitude z) (H.coordinate ψ z) w).re ≤
      H.smallRate * Real.exp 6 * L.junctionWeight a b i w.re := by
  have hc := (D.coord_bounds (z := z) hw).2
  have hf := nonneg_of_mul_nonneg_right (hp.trans hc) H.κ_pos
  let F := H.along.track.log i
  have hd := F.log_drift H.along.track.convex (D.in_ray hz) (D.in_ray hw) (D.large _ hz.1)
    (D.large _ hw.1) H.κ_pos.le (by linarith [H.κ_small]) (show F.val z.re-3 ≤ F.val w.re by
      change L.realPath a b i z.re-3 ≤ L.realPath a b i w.re
      linarith)
  have ht : (H.coordinate ψ z w).re ≤ H.κ * (F.val w.re - F.val z.re) + 1 := by
    change _ ≤ H.κ * (L.realPath a b i w.re - L.realPath a b i z.re) + 1
    linarith [H.κ_small]
  rw [sinhWeight_re]
  change H.smallRate * F.weight z.re * _ ≤ H.smallRate * Real.exp 6 * F.weight w.re
  rw [F.weight_eq (D.in_ray hz),F.weight_eq (D.in_ray hw), show (6:ℝ)=5+1 by norm_num]
  exact sinh_cost H.small_pos.le hd hp ht

lemma far_bound (hz : z ∈ H.closedWindow d) (hw : w ∈ H.closedWindow d)
    (ht : (H.coordinate ψ z w).re = 2 * L.realPath a b i z.re) :
    H.amplitude z * Real.exp (2 * L.realPath a b i z.re) ≤
      Real.exp (fixedExponent H.M * L.realPath a b i w.re) := by
  have ha : H.amplitude z ≤ Real.exp (L.realPath a b i z.re) :=
    (mul_le_of_le_one_left (D.junction_pos hz).le H.small_bounds.1).trans
      (div_le_self (Real.exp_pos _).le ((H.along.track.log i).fast (D.in_ray hz)))
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hb := (D.coord_bounds (z := z) hw).2
  have hc := D.large _ hz.1
  have he : fixedExponent H.M = 2 * H.κ := by unfold κ; ring
  rw [he]
  nlinarith only [ht,hb,hc,H.κ_pos]

end Operating
end Hilbert16.Flags.Layout.Passage

end
end -- module Hilbert16.Passage.Sinh

section -- module Hilbert16.Passage.Tube



/-! §6.16, including the cutoff boundary where the slope ceases to
be large. The parameter of the harmonic weight varies with the target.
The constant of the resulting estimate does not. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Passage

open Set Filter Topology Maximum CauchyGreen

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {H : L.Passage a b i G} {d : ℝ} {z w : ℂ} {ψ : ℂ → ℂ}

namespace Operating
variable (D : H.Operating ψ d)
include D

lemma cut (hz : z ∈ H.closedWindow d) (hf : L.realPath a b i d + 3 ≤ L.realPath a b i z.re)
    (hw : w ∈ frontier (H.window d)) (hp : 0 < (H.coordinate ψ z w).re)
    (hc : |(H.coordinate ψ z w).im| < Real.pi / 2) :
    Nonempty (G.Direct w (sinhWeight (H.amplitude z) (H.coordinate ψ z) w).re H.bounds.budget) := by
  have hh := H.window_closure D.forward (frontier_subset_closure hw)
  rcases H.window_frontier D.forward hw with he | he | he
  · have hu := (D.coord_bounds (z := z) hh).2
    rw [he] at hu
    nlinarith [H.κ_pos]
  · have hu := (D.angle_bounds (z := z) hh).1
    rw [he] at hu
    linarith only [hu,hc,H.span_eq,H.κ_small,Real.pi_lt_four]
  have hs := sub_nonpos.mp he.le
  have ht := (D.active _ hh.1).bounded (D.outer _ hh).1 (.inl (D.outer _ hh).2) hs
  exact direct_mono ht ((D.weight_bound hz hh hp.le).trans
    (mul_le_mul_of_nonneg_right H.small_bounds.2.1 (D.junction_pos hh).le)) le_rfl

/-- Realization of a tube estimate, with the same prefactor for every
receding target in the short slab. -/
theorem tube (hz : z ∈ H.window d) (hf : L.realPath a b i d + 3 ≤ L.realPath a b i z.re)
    (hshort : H.height z ≤ 3) :
    Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  let X := L.realPath a b i z.re
  have hcl := H.window_closure D.forward
  have hw : H.window d ⊆ H.closedWindow d := subset_closure.trans hcl
  have hband : H.closedWindow d ⊆ H.P.W := fun _ hh => D.mem hh
  have hsub := hw.trans hband
  have hinner := hcl.trans hband
  have hz' := hw hz
  let E := H.bounds.E.restrict hsub
  have ha : 0 ≤ H.amplitude z := (mul_pos H.small_pos (D.junction_pos hz')).le
  have he := D.coord_bounds (z := z) hz'
  have hr := (D.angle_bounds (z := z) hz').2
  have hh := D.large _ hz'.1
  refine tube_of_region (T := 2*X) (x := H.κ) (y := 1) (b := H.P.b) (C := H.bounds.budget)
    (H.window_open D.forward) H.P.width ?_ (D.hol_coord z) (D.escape_coord z)
    (H.bounds.smooth.mono (subset_closure.trans hinner)) (H.bounds.smooth.continuousOn.mono hinner)
    E ha ?_ ?_ ?_ ?_ hz H.κ_pos ?_ ?_ ?_ (by linarith [Real.pi_gt_three]) ?_ ?_
  · intro w hw'
    exact ⟨(D.active _ (hw hw').1).height,H.P.strip _ (D.outer _ (hw hw')).1⟩
  · intro w hw' k hk
    exact (D.weight_bound hz' (hw hw'.1) hw'.2.1.le).trans (D.cost w (hw hw'.1) k hk)
  · intro w hw'
    exact direct_mono (D.direct (hcl hw'.1)) (Real.exp_pos _).le le_rfl
  · intro w hw' ht
    exact direct_mono (D.direct (hcl hw'.1)) (D.far_bound hz' (hcl hw'.1) ht) le_rfl
  · intro w hw' hu _ hv
    exact D.cut hz' hf hw' hu hv
  · linarith only [he.1]
  · unfold X
    linarith only [hh,he.2,H.κ_small]
  · nlinarith only [hr,hshort,H.κ_pos,H.κ_small]
  · have ht : H.decayRate ≤ H.tubeRate := min_le_left _ _
    refine (mul_le_mul_of_nonneg_right ht (D.junction_pos hz').le).trans_eq ?_
    unfold tubeRate amplitude
    ring
  · change H.tubeBudget ≤ Real.exp H.prefactor
    exact (show H.tubeBudget ≤ H.prefactor from le_max_right _ _).trans
      (by linarith [Real.add_one_le_exp H.prefactor])

end Operating

variable (H)

/-- Both branches, simultaneously on the entire faster sector in
which the vertical distance times the rate is at most three. -/
theorem atPoint (D : H.Operating ψ d) {z : ℂ} (h₁ : d < z.re)
    (h₂ : L.realPath a b i d+3 ≤ L.realPath a b i z.re)
    (ho : z ∈ H.P.O) (hs : L.FirstSector a b H.B H.C i z) (hc : H.height z ≤ 3) :
    Nonempty (G.Direct z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) ∨
      Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  by_cases hh : L.speedAt a b i z.re ≤ H.steep * L.rate a b (prev i) z.re
  · left
    have ht := (D.active _ h₁.le).bounded ho (.inr hs) hh
    exact direct_mono ht (mul_le_mul_of_nonneg_right (min_le_right _ _)
      ((H.along.track.log i).weight_pos (D.forward.trans h₁.le)).le) (le_max_left _ _)
  right
  exact D.tube ⟨h₁,by linarith [H.span_large],sub_pos.mpr (lt_of_not_ge hh)⟩ h₂ hc

theorem dichotomy (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K) :
    ∃ e : ℝ, ∀ z, e ≤ z.re → z ∈ H.P.O → L.FirstSector a b H.B H.C i z → H.height z ≤ 3 →
      Nonempty (G.Direct z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) ∨
        Nonempty (G.Tube z (H.decayRate * L.junctionWeight a b i z.re) H.prefactor) := by
  obtain ⟨d,D⟩ := H.operating hw hK
  obtain ⟨e,he⟩ := eventually_atTop.mp ((eventually_gt_atTop d).and
    ((H.along.grows i).eventually_ge_atTop (L.realPath a b i d + 3)))
  exact ⟨e,fun z hz => H.atPoint D (he _ hz).1 (he _ hz).2⟩

/-- Step 2 of §6.6 on a fixed path. The collars may be arbitrary
subsets of the short sector satisfying the listed point conditions. -/
theorem targets {F : Expansion.Collars ℂ} (hw : H.Wide ψ d) (hK : 2*H.span ≤ H.K)
    (hc : ∀ᶠ ε in 𝓝[>] 0, Tendsto Complex.re (F.points ε) atTop ∧
      ∀ᶠ z in F.points ε, z ∈ H.P.O ∧ L.FirstSector a b H.B H.C i z ∧ H.height z ≤ 3 ∧
        F.V z = L.junctionWeight a b i z.re) : G.Targets F := by
  obtain ⟨e,he⟩ := H.dichotomy hw hK
  refine ⟨H.decayRate,H.decay_pos,?_⟩
  filter_upwards [hc] with ε hh
  refine ⟨H.prefactor,?_⟩
  filter_upwards [hh.1.eventually_ge_atTop e,hh.2] with z hz h
  rw [h.2.2.2]
  exact he z hz h.1 h.2.1 h.2.2.1

end Hilbert16.Flags.Layout.Passage

end
end -- module Hilbert16.Passage.Tube

section -- module Hilbert16.Passage.Preparation



/-! Passage from eventual ordinary growth and smooth gluing to the
weighted setting on a fixed tail of the ray. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Filter Set Topology Maximum

namespace Band

variable (P : Band) (c : ℝ) (hc : P.b ≤ c)

end Band
end Hilbert16.CauchyGreen

namespace Hilbert16.Flags.Layout

open Filter Set Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p : ℝ} {N : ℕ} {O Ω : Set ℂ} {S : Terms ℂ} {P : CauchyGreen.Band}

lemma DefectList.mono (h : L.DefectList a b A B C U ε J i O S) (hs : Ω ⊆ O) :
    L.DefectList a b A B C U ε J i Ω S :=
  fun t ht => (h t ht).filter_mono (inf_le_inf_right _ (inf_le_inf_left _ (principal_mono.mpr hs)))

/-- Build a passage from the flag and gluing estimates. All conditions
on defects and growth may hold only eventually. -/
theorem Along.passage (D : L.Along a b M A B C U ε N i T) (Q : Request M C U ε J K N)
    (hp : p ∈ Icc 2 U) (hP : P.f = L.path a b (prev i))
    (hL : P.L = L.sideFn a b (prev i) A p)
    (hs : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z)
    (hd : L.DefectList a b A B C U ε J i P.W S) (hg : GlueBounds P G S) :
    ∃ H : L.Passage a b i G, H.M = M ∧ H.K = K ∧ H.B = B ∧ H.C = C ∧ H.P.O = P.O := by
  obtain ⟨r,hr,e,he⟩ := hd.defects D Q hg.control
  obtain ⟨c,hc,X,hX⟩ := hg.growth
  obtain ⟨d,hd'⟩ := eventually_far.mp hX
  obtain ⟨d',hd''⟩ := eventually_far.mp hg.smooth
  let u := max P.b (max e (max d (d'+1)))
  have hu : P.b ≤ u := le_max_left _ _
  have hu' : max e (max d (d'+1)) ≤ u := le_max_right _ _
  obtain ⟨hu₁,hu₂,hu₃⟩ := (max_le_iff.mp hu').imp_right max_le_iff.mp
  let P' := P.cut u hu
  have hh : P'.W ⊆ P.W := P.narrowed u hu
  obtain ⟨E,hE,_,_,hdom⟩ := he P'.W hh (fun _ hz => hu₁.trans hz.1)
  have hB (z : ℂ) (hz : z ∈ P'.W) := hd' z (hh hz) (hu₂.trans hz.1)
  let H : P'.Bounds G.G := {
    smooth := by
      intro z hz
      have ht : u ≤ z.re := hz.1
      exact (hd'' z (hh hz) (by linarith)).contDiffWithinAt
    C := c
    C_nonneg := hc
    Bg := X
    Bfront := X
    growth := by
      intro z hz
      apply (hB z hz).trans
      have ht := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp (P.f z)))
      rw [Complex.norm_exp] at ht
      exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_left ht hc) _)
    boundary := fun z hz _ => hB z hz
    E := E
    dominates := by change E.Dominates P.L; rw [hL]; exact hdom p hp }
  refine ⟨⟨M,K,A,B,C,U,ε,J,N,T,D,Q,p,hp,P',hP,hL,H,fun z hz => hs z (hh hz),hg.ray,
    S,hd.mono hh,r,hr,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact hE

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Preparation

section -- module Hilbert16.Passage.Collars



/-! Good collars and the receding points of §6.2. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j : Fin (n+1)} {G : Expansion.Level}
  {M K A B C U ε J T p d : ℝ} {N : ℕ} {z : ℂ}

variable {L a b}

lemma collar_estimate (hr : 0 < L.rate a b j z.re) (hz : z ∈ L.goodCollar a b j ε)
    (h₁ : Real.exp (L.realPath a b j z.re)/2 * L.cosine a b j z ≤ L.reScale a b j z)
    (h₂ : L.reScale a b j z ≤ 2 * Real.exp (L.realPath a b j z.re) * L.cosine a b j z) :
    0 ≤ L.junctionWeight a b j z.re ∧ ε/3 * L.junctionWeight a b j z.re ≤ L.reScale a b j z ∧
      L.reScale a b j z ≤ 3*ε * L.junctionWeight a b j z.re := by
  have he := (Real.exp_pos (L.realPath a b j z.re)).le
  unfold junctionWeight
  refine ⟨div_nonneg he hr.le,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,mul_le_mul_of_nonneg_left hz.2.2.1 he]
  rw [← mul_div_assoc,le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,mul_le_mul_of_nonneg_left hz.2.2.2 he]

lemma Along.collarData (D : L.Along a b M A B C U ε N i T) (hC : 2 ≤ C) (j : Fin (n+1)) :
    L.CollarData a b j := by
  intro ε _
  refine Gluing.eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
  have hh := (D.strip j z ⟨hu,hz.1.trans hC,hz.2.1⟩).amplitude
  exact collar_estimate ((D.track.log _).speed_pos hu) hz hh.1 hh.2

namespace Passage

variable (H : L.Passage a b i G) {ψ : ℂ → ℂ}

lemma wide (hC : 2 ≤ H.C) (D : L.SlabData a b i H.P.O ψ d H.span) :
    H.Wide ψ (max d (-H.B)) := by
  have hh {z} (hz : z ∈ H.closedWindow (max d (-H.B))) :=
    D.proxy z ((le_max_left _ _).trans hz.1) hz.2.1
  refine ⟨?_,fun _ hz => (hh hz).1,fun _ hz => (hh hz).2.1,fun _ hz => (hh hz).2.2⟩
  intro z hz
  obtain ⟨hu,hb⟩ := max_le_iff.mp hz.1
  have hw := H.window_slope (le_max_right _ _) hz
  have ht := D.angle z hu hw
  have hs : |(L.path a b (prev i) z).im| ≤ Real.pi/2 := ht.trans (by linarith [Real.pi_gt_three])
  refine ⟨D.contains z hu (by linarith),⟨hb,by linarith,hs⟩,?_⟩
  have ha := (cos_right_angle (abs_nonneg _) hs).1
  rw [Real.cos_abs] at ha
  unfold cosine
  linarith [Real.pi_gt_three]

lemma short_outer {z : ℂ} (D : L.SlabData a b i H.P.O ψ d H.span) (hd : d ≤ z.re)
    (hb : -H.B ≤ z.re) (hz : H.height z ≤ 2) : z ∈ H.P.O := by
  apply D.contains z hd
  by_cases h : z.im = 0
  · simp [h]
  have hp := H.along.speed_fast hb
  unfold speedAt at hp
  exact (mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr h)).trans_le hz

/-- The collar conclusion with the actual scale and good contours.
It applies equally to a holomorphic logarithm and to an adjusted one. -/
theorem collar_targets (hC : 2 ≤ H.C) (D : L.SlabData a b i H.P.O ψ d H.span) (hK : 2*H.span ≤ H.K)
    (F : L.CollarData a b i) : G.Targets F.collars := by
  refine H.targets (H.wide hC D) hK (Eventually.of_forall fun ε => ⟨?_,?_⟩)
  · exact tendsto_comap.mono_left inf_le_left
  refine Gluing.eventually_far.mpr ⟨max d (-H.B),fun z hz hu => ?_⟩
  obtain ⟨hd,hb⟩ := max_le_iff.mp hu
  exact ⟨H.short_outer D hd hb hz.1,⟨hb,hz.1.trans hC,hz.2.1⟩,hz.1.trans (by norm_num),rfl⟩

end Passage
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Collars

section -- module Hilbert16.Passage.Paths



/-! Application of the fixed-path estimate to holomorphic tests. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) {i : Fin (n+1)} {M K A B C U ε J T p W : ℝ} {N : ℕ}

lemma extent_pos (M : ℝ) : 0 < extent M := div_pos (by norm_num) (half_pos (Passage.fixed_pos M))

lemma Request.larger (h : Request M C U ε J K N) (he : 0 < ε) {K' : ℝ} (hk : K ≤ K') :
    Request M C U ε J K' N :=
  ⟨h.fixed.trans hk,h.height.trans hk,h.upper,h.polynomial,h.order,h.large.trans hk,h.collar.trans hk,
    h.margin.trans (mul_le_mul_of_nonneg_right hk he.le)⟩

lemma forward_slab [l.NeBot] (B Y : ℝ) (i : Fin (n+1)) (hW : 0 < W) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b →
      L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) (L.path a b i) (-B) W := by
  obtain ⟨_,_,hs⟩ := L.forward_estimate (B+1) Y 2 1 (show prev i ≤ prev i from le_rfl)
  obtain ⟨_,_,ht⟩ := L.forward_estimate (B+1) Y W 1 (show i ≤ i from le_rfl)
  have hw : 0 < (1:ℝ)/(W+1) := by positivity
  filter_upwards [hs 1 one_pos,ht (1/(W+1)) hw,L.forward_rates (B+1) Y] with a hs ht hd b hb
  have hp (j : Fin (n+1)) (z : ℂ) (hz : -B ≤ z.re) : 0 < L.rate a b j z.re := by
    have hh := (hd b hb _ (by linarith : -(B+1) ≤ z.re) j).1
    unfold rate
    linarith [hh.lower,hh.large]
  refine ⟨fun z hz hm => ⟨by linarith,(lt_div_iff₀ (hp _ z hz)).mpr hm⟩,?_,?_⟩
  · intro z hz hm
    have hh := (hs b hb z ⟨by linarith,(le_div_iff₀ (hp _ z hz)).mpr (by linarith)⟩).phase_error
    have h := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im * L.rate a b (prev i) z.re)
    rw [abs_mul,abs_of_pos (hp _ _ hz)] at h
    linarith
  intro z hz hm
  have hh := ht b hb z ⟨by linarith,(le_div_iff₀ (hp _ z hz)).mpr hm⟩
  have he : (1:ℝ)/(W+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨hh.analytic.differentiableAt,hh.real_error.trans he,hh.phase_error.trans ?_⟩
  rw [one_div_mul_eq_div,div_le_one (by positivity)]
  linarith

variable {L} {a : α} {b : Fin (n+1) → ℂ → ℂ} {G : Expansion.Level} {S : Gluing.Terms ℂ}
  {P : CauchyGreen.Band} {ψ : ℂ → ℂ} {d : ℝ}

/-- A fixed-path criterion allowing a nonholomorphic original coordinate. -/
theorem Along.targets (D : L.Along a b M A B C U ε N i T) (Q : Request M C U ε J K N)
    (he : 0 < ε) (hC : 2 ≤ C) (hp : p ∈ Icc 2 U) (hP : P.f = L.path a b (prev i))
    (hL : P.L = L.sideFn a b (prev i) A p)
    (hs : ∀ z ∈ P.W, L.FirstSector a b B C (prev i) z)
    (hw : L.SlabData a b i P.O ψ d (extent M))
    (hd : L.DefectList a b A B C U ε J i P.W S) (hg : GlueBounds P G S) (F : L.CollarData a b i) :
    G.Targets F.collars := by
  let K' := max K (2*extent M)
  obtain ⟨H,hM,hK,_,hC',hO⟩ := D.passage (Q.larger he (show K ≤ K' from le_max_left _ _)) hp hP hL hs hd hg
  have hspan : H.span = extent M := by unfold Passage.span Passage.κ; rw [hM]; rfl
  exact H.collar_targets (hC' ▸ hC) (by rwa [hO,hspan])
    (by rw [hK,hspan]; exact le_max_right _ _) F

/-- The holomorphic flag geometry and cost comparisons hold for all
the tests at a sufficiently late anchor. Only the analytic estimates
on the glued function and the list of its defects remain as inputs. -/
theorem Fixed.forward_targets [l.NeBot] (H : L.Fixed M) (hi : i ≠ 0) (hA : M ≤ A)
    (he : 0 < ε) (hU : 2 ≤ U) (hC : 2 ≤ C) (B Y J : ℝ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U,
      ∃ P : CauchyGreen.Band, P.f = L.path a b (prev i) ∧ P.L = L.sideFn a b (prev i) A p ∧
        P.O = envelope (-B) (L.rate a b (prev i)) ∧ P.D = P.O ∧ P.b = -B ∧ P.δ = 0 ∧
        P.v = L.sideLevel a b (prev i) A p ∧ ∃ F : L.CollarData a b i,
        ∀ (G : Expansion.Level) (S : Gluing.Terms ℂ),
          L.DefectList a b A (B+1) C U ε J i P.W S → GlueBounds P G S → G.Targets F.collars := by
  obtain ⟨K,N,Q⟩ := exists_request M C U ε J hU he
  filter_upwards [H.along (B := B+1) (Y := Y) (C := C) (T := 0) hi hA Q.polynomial he,
    L.holomorphic_band (prev i) B Y U (H.pos.le.trans hA) 1 le_rfl,
    L.forward_slab B Y i (extent_pos M)] with a hD hP hw b hb p hp
  let D := hD b hb
  obtain ⟨P,h₁,h₂,h₃,h₄,_,h₅,h₆,h₇,_,hs⟩ := hP b hb p hp
  have hm (z) (hz : z ∈ P.W) : L.FirstSector a b (B+1) C (prev i) z := by
    obtain ⟨hu,hv,ha⟩ := hs z hz
    have ht : -(B+1) ≤ z.re := by linarith
    rw [h₁] at ha
    exact ⟨ht,((le_div_iff₀ ((D.track.log _).speed_pos ht)).mp hv).trans hC,ha⟩
  have ha := hw b hb
  rw [← h₃] at ha
  exact ⟨P,h₁,h₂,h₃,h₄,h₅,h₆,h₇,D.collarData hC i,fun G S hd hg =>
    D.targets Q he hC hp h₁ h₂ hm ha hd hg (D.collarData hC i)⟩

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Paths

section -- module Hilbert16.Passage.Heights



/-! Inner domains at arbitrary sufficiently small junction parameters.
The regularity threshold for the path does not depend on that parameter. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {A B C K ε δ : ℝ} {z : ℂ}

namespace Geometry
variable (h : L.Geometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle

lemma small_analytic {u : ℝ} (hu : -B ≤ u) : AnalyticAt ℝ (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos he hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large])
  refine h.phase_analytic hu ((h.near_height hu).mono fun _ ht => goodAngle_mem he (by linarith [ht.large])) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).analyticAt.comp (x := u)
    (analyticAt_const.div (h.rate_analytic hu) hd.ne')

lemma good_levels : L.GoodLevels a b i B ε (L.innerLevel a b i B ε) := by
  have hv {u : ℝ} (hu : -B ≤ u) : L.innerLevel a b i B ε u = L.goodLevel a b i ε u := by
    rw [innerLevel,max_eq_right hu]
  have h₁ (u) (hu : -B ≤ u) : 4*ε ≤ L.rate a b i u := by linarith [(h.at_height hu).large]
  have ht (u) (hu : -B ≤ u) := (h.at_height hu).turn.hit (goodAngle_mem he (h₁ _ hu))
  have h₂ (z : ℂ) (hz : z ∈ CauchyGreen.closedTube (-B) (L.innerLevel a b i B ε)) :
      |z.im| * L.rate a b i z.re < 2 ∧ |(L.path a b i z).im| ≤ Real.pi/2 ∧
      ε ≤ L.rate a b i z.re * L.cosine a b i z ∧
      (|z.im| = L.innerLevel a b i B ε z.re → L.rate a b i z.re * L.cosine a b i z = ε) := by
    obtain ⟨hu,hz⟩ := hz
    rw [hv hu] at hz
    have hm := (h.at_height hu).turn
    have hr := hm.rate
    have hs := hz.trans_lt (ht _ hu).1.2
    have hs' := hs.le.trans hm.end_le
    have ha := (hm.compare (goodAngle_mem he (h₁ _ hu)) ⟨abs_nonneg _,hs'⟩).1.mpr hz
    have hp : L.phase a b i z.re |z.im| = |(L.path a b i z).im| := by
      rw [h.phase_even hu hs',phase,point_re_im]
    rw [hp] at ha
    have hg := goodAngle_bounds he (h₁ _ hu)
    have hh := ha.trans hg.2.1.le
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hg.2.1.le.trans
      (half_le_self Real.pi_pos.le)) ha
    rw [Real.cos_abs] at hc
    refine ⟨((lt_div_iff₀ hr).mp hs).trans_le (min_le_right _ _),hh,
      hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hc hr.le),fun heq => ?_⟩
    have hl : |(L.path a b i z).im| = goodAngle (L.rate a b i z.re) ε := by
      rw [← hp,heq,hv hu]
      exact (ht _ hu).2
    unfold cosine
    rw [← Real.cos_abs,hl,hg.2.2]
  refine ⟨he,?_,fun u hu => (hv hu).symm ▸ (ht _ hu).1.1,fun _ hu => (h.at_height hu).turn.rate,
    fun z hz => (h₂ z hz).1,fun z hz => (h₂ z hz).2.1,fun z hz => (h₂ z hz).2.2.1,?_⟩
  · exact continuous_iff_continuousAt.mpr fun u =>
      (h.small_analytic he hle (le_max_left (-B) u)).continuousAt.comp
        (continuous_const.max continuous_id).continuousAt
  intro z hz heq
  obtain ⟨hs,hp,_,hh⟩ := h₂ z hz
  exact ⟨hs.le,hp,by linarith [hh heq],by linarith [hh heq]⟩

end Geometry
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.Heights

section -- module Hilbert16.Dynamic.Shape



/-! Vertical geometry and existence of good contours for a path that is only
once continuously differentiable off the real ray. -/

open Filter Set Function Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace Hilbert16.Flags.Layout
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ) (i : Fin (n+1)) (B C A K ε : ℝ)

variable {L a b i B C A K ε}

theorem Geometry.shape (h : L.Geometry a b i B C A K ε) : L.ShapeGeometry a b i B C A K ε :=
  ⟨h.segment, fun u hu v hv => ⟨(h.strip u hu v hv).1,
    fun j hj => (((h.strip u hu v hv).2 j hj).restrictScalars (𝕜 := ℝ)).contDiffAt⟩,
    h.symmetric, fun _ hu => (h.rate_analytic hu).contDiffAt⟩

namespace ShapeGeometry
variable (h : L.ShapeGeometry a b i B C A K ε) {u v : ℝ}
include h

theorem at_height (hu : -B ≤ u) :
    SideSegment (L.phase a b i u) (L.sideRe a b i A K u) C (L.rate a b i u) ε :=
  h.segment u (by linarith)

theorem near_height (hu : -B ≤ u) :
    ∀ᶠ x in 𝓝 u, SideSegment (L.phase a b i x) (L.sideRe a b i A K x) C (L.rate a b i x) ε :=
  (eventually_gt_nhds (by linarith : -(B+1) < u)).mono fun x hx => h.segment x hx.le

theorem location (hu : -B ≤ u) :
    0 < L.goodLevel a b i ε u ∧ L.goodLevel a b i ε u < L.sideLevel a b i A K u ∧
      L.sideLevel a b i A K u < L.rightLevel a b i u ∧ L.rightLevel a b i u < min C 2 / L.rate a b i u :=
  let ht := h.at_height hu
  ⟨ht.interval.1,ht.graph.1.1,ht.graph.1.2,ht.interval.2.2⟩

theorem side_pos (hu : -B ≤ u) : 0 < L.sideLevel a b i A K u :=
  (h.location hu).1.trans (h.location hu).2.1

theorem side_lt (hu : -B ≤ u) : L.sideLevel a b i A K u < min C 2 / L.rate a b i u :=
  (h.location hu).2.2.1.trans (h.location hu).2.2.2

theorem even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.sideRe a b i A K u |v| = L.sideRe a b i A K u v := by
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  have hu' : -(B+1) ≤ u := by linarith
  rw [abs_of_nonpos he, sideRe, point_neg,
    L.sideFn_conj a (h.symmetric _ hu' _ hv) (h.strip _ hu' _ hv).1, conj_re]

theorem phase_even (hu : -B ≤ u) (hv : |v| ≤ C/L.rate a b i u) :
    L.phase a b i u |v| = |L.phase a b i u v| := by
  have hh := (h.at_height hu).turn.angle_nonneg ⟨abs_nonneg _,hv⟩
  rw [← abs_of_nonneg hh]
  rcases le_total 0 v with he | he
  · rw [abs_of_nonneg he]
  rw [abs_of_nonpos he, phase, point_neg, L.path_conj a (h.symmetric _ (by linarith) _ hv), conj_im,
    abs_neg]

theorem sign (hu : -B ≤ u) (hv : |v| ≤ min C 2/L.rate a b i u) :
    (0 < L.sideRe a b i A K u v ↔ |v| < L.sideLevel a b i A K u) ∧
    (L.sideRe a b i A K u v < 0 ↔ L.sideLevel a b i A K u < |v|) := by
  rw [← h.even hu (hv.trans (h.at_height hu).turn.end_le)]
  exact (h.at_height hu).sign ⟨abs_nonneg _,hv⟩

theorem closed_sector {s : ℂ} (hs : s ∈ closedRegion B (L.sideLevel a b i A K)) :
    s ∈ L.angularStrip a b i B C ∧ |(L.path a b i s).im| < Real.pi/2 ∧
      0 ≤ (L.sideFn a b i A K s).re := by
  obtain ⟨hu,hv⟩ := hs
  have ht := h.at_height hu
  have he := hv.trans (h.side_lt hu).le
  have he' := he.trans ht.turn.end_le
  have hh := (ht.turn.compare rightAngle_mem ⟨abs_nonneg _,he'⟩).2.mpr
    (hv.trans_lt (h.location hu).2.2.1)
  rw [h.phase_even hu he',phase,point_re_im] at hh
  have hp := (h.sign hu he).2
  rw [sideRe,point_re_im] at hp
  exact ⟨⟨hu,he'⟩,hh,le_of_not_gt fun h => (hp.mp h).not_ge hv⟩

theorem phase_smooth {y : ℝ → ℝ} (hu : -B ≤ u) (hy : ∀ᶠ x in 𝓝 u, y x ∈ Ioc 0 (Real.pi/2))
    (ha : ContDiffAt ℝ 1 y u) : ContDiffAt ℝ 1 (fun t => crossing (L.phase a b i t) (y t)) u := by
  let v := crossing (L.phase a b i u) (y u)
  have ht := (h.at_height hu).turn
  have hm := ht.hit_mem hy.self_of_nhds
  have hp := (h.strip u (by linarith) v ((abs_of_nonneg hm.1).trans_le hm.2)).2 i le_rfl
  have hc : ContDiffAt ℝ 1 (uncurry (L.phase a b i)) (u,v) :=
    imCLM.contDiff.contDiffAt.comp (u,v) (hp.comp (u,v) (analytic_point _).contDiffAt)
  exact smooth_crossing one_ne_zero (h.rate _ hu).continuousAt
    ((h.near_height hu).mono fun _ ht => ht.turn) hy hc ha

end ShapeGeometry

namespace ShapeGeometry
variable {δ : ℝ}
variable (h : L.ShapeGeometry a b i B C A K δ) (he : 0 < ε) (hle : ε ≤ δ)
include h he hle

lemma small_smooth {u : ℝ} (hu : -B ≤ u) : ContDiffAt ℝ 1 (L.goodLevel a b i ε) u := by
  have hs := h.at_height hu
  have hd := hs.turn.rate
  have hl : -1 < ε / L.rate a b i u := (by norm_num : (-1:ℝ)<0).trans (div_pos he hd)
  have hr : ε / L.rate a b i u < 1 := (div_lt_one hd).mpr (by linarith [hs.large])
  refine h.phase_smooth hu ((h.near_height hu).mono fun _ ht => goodAngle_mem he (by linarith [ht.large])) ?_
  exact (Real.contDiffAt_arccos hl.ne' hr.ne).comp u
    (contDiffAt_const.div (h.rate _ hu) hd.ne')

lemma good_levels : L.GoodLevels a b i B ε (L.innerLevel a b i B ε) := by
  have hv {u : ℝ} (hu : -B ≤ u) : L.innerLevel a b i B ε u = L.goodLevel a b i ε u := by
    rw [innerLevel,max_eq_right hu]
  have h₁ (u) (hu : -B ≤ u) : 4*ε ≤ L.rate a b i u := by linarith [(h.at_height hu).large]
  have ht (u) (hu : -B ≤ u) := (h.at_height hu).turn.hit (goodAngle_mem he (h₁ _ hu))
  have h₂ (z : ℂ) (hz : z ∈ CauchyGreen.closedTube (-B) (L.innerLevel a b i B ε)) :
      |z.im| * L.rate a b i z.re < 2 ∧ |(L.path a b i z).im| ≤ Real.pi/2 ∧
      ε ≤ L.rate a b i z.re * L.cosine a b i z ∧
      (|z.im| = L.innerLevel a b i B ε z.re → L.rate a b i z.re * L.cosine a b i z = ε) := by
    obtain ⟨hu,hz⟩ := hz
    rw [hv hu] at hz
    have hm := (h.at_height hu).turn
    have hr := hm.rate
    have hs := hz.trans_lt (ht _ hu).1.2
    have hs' := hs.le.trans hm.end_le
    have ha := (hm.compare (goodAngle_mem he (h₁ _ hu)) ⟨abs_nonneg _,hs'⟩).1.mpr hz
    have hp : L.phase a b i z.re |z.im| = |(L.path a b i z).im| := by
      rw [h.phase_even hu hs',phase,point_re_im]
    rw [hp] at ha
    have hg := goodAngle_bounds he (h₁ _ hu)
    have hh := ha.trans hg.2.1.le
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (hg.2.1.le.trans
      (half_le_self Real.pi_pos.le)) ha
    rw [Real.cos_abs] at hc
    refine ⟨((lt_div_iff₀ hr).mp hs).trans_le (min_le_right _ _),hh,
      hg.2.2.symm.trans_le (mul_le_mul_of_nonneg_left hc hr.le),fun heq => ?_⟩
    have hl : |(L.path a b i z).im| = goodAngle (L.rate a b i z.re) ε := by
      rw [← hp,heq,hv hu]
      exact (ht _ hu).2
    unfold cosine
    rw [← Real.cos_abs,hl,hg.2.2]
  refine ⟨he,?_,fun u hu => (hv hu).symm ▸ (ht _ hu).1.1,fun _ hu => (h.at_height hu).turn.rate,
    fun z hz => (h₂ z hz).1,fun z hz => (h₂ z hz).2.1,fun z hz => (h₂ z hz).2.2.1,?_⟩
  · exact continuous_iff_continuousAt.mpr fun u =>
      (h.small_smooth he hle (le_max_left (-B) u)).continuousAt.comp
        (continuous_const.max continuous_id).continuousAt
  intro z hz heq
  obtain ⟨hs,hp,_,hh⟩ := h₂ z hz
  exact ⟨hs.le,hp,by linarith [hh heq],by linarith [hh heq]⟩

end ShapeGeometry
end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Dynamic.Shape

section -- module Hilbert16.Passage.InnerBand



/-! The angular margin for both barriers in Lemma 6.10. A large
real part of the uncorrected scale absorbs the phase error from
the additive correction. -/

noncomputable section

open Set Filter Topology

namespace Hilbert16.CauchyGreen.Band

variable (P : Band) {v : ℝ → ℝ} {d ε : ℝ}

variable {P} (D : P.InnerBand d v ε)
include D

lemma InnerBand.angle : ∀ᶠ z in Gluing.far (closedTube d v),
    2 * |(ε/8) * z.im| + |(P.f z).im| + 3/2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi/2 := by
  obtain ⟨R,hR⟩ := D.escape 1
  refine Gluing.eventually_far.mpr ⟨R,fun z hz hr => ?_⟩
  have hp := hR z hz hr
  rw [Function.comp_apply,Complex.exp_re] at hp
  have he : Real.exp (-(P.f z).re) ≤ Real.cos (P.f z).im := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hp
  have ha := (Flags.cos_right_angle (abs_nonneg _) (D.sector z hz)).2
  rw [Real.cos_abs] at ha
  rw [abs_mul,abs_of_pos (div_pos D.epsilon (by norm_num))]
  linarith [D.margin z hz,Real.exp_pos (-(P.f z).re),
    mul_le_mul_of_nonneg_right P.δ_small (Real.exp_pos (-(P.f z).re)).le]

end Hilbert16.CauchyGreen.Band

namespace Hilbert16.Flags.Layout

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {A B C K U ε δ M T : ℝ} {N : ℕ} {v : ℝ → ℝ} {P : CauchyGreen.Band}

namespace GoodLevels

variable (D : L.GoodLevels a b i B ε v)
include D

lemma margin_width {z : ℂ} (hz : z ∈ CauchyGreen.closedTube (-B) v) :
    ε * |z.im| ≤ 2 * L.cosine a b i z := by
  have hc : 0 ≤ L.cosine a b i z := Real.cos_nonneg_of_mem_Icc (abs_le.mp (D.sector _ hz))
  linarith only [mul_le_mul_of_nonneg_left (D.margin _ hz) (abs_nonneg z.im),
    mul_le_mul_of_nonneg_right (D.short _ hz).le hc]

lemma inner_band (hf : P.f = L.path a b i)
    (hs : ∀ᶠ z in Gluing.far (CauchyGreen.closedTube (-B) v), z ∈ P.D)
    (hv : Tendsto (L.junctionWeight a b i) atTop atTop)
    (ha : ∀ z ∈ CauchyGreen.closedTube (-B) v,
      Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z ≤ L.reScale a b i z) :
    P.InnerBand (-B) v ε := by
  refine ⟨D.continuous,D.pos,D.epsilon,hs,?_,by rw [hf]; exact D.sector,?_⟩
  · intro t
    obtain ⟨R,hR⟩ := eventually_atTop.mp ((hv.const_mul_atTop (half_pos D.epsilon)).eventually_ge_atTop t)
    refine ⟨R,fun z hz hr => ?_⟩
    rw [hf,Function.comp_apply]
    apply le_trans ((hR _ hr).trans ?_) (ha z hz)
    change ε/2 * L.junctionWeight a b i z.re ≤ _
    rw [junctionWeight,← mul_div_assoc,div_le_iff₀ (D.rate _ hz.1)]
    linarith only [mul_le_mul_of_nonneg_left (D.margin _ hz) (Real.exp_pos (L.realPath a b i z.re)).le]
  rw [hf]
  exact fun z hz => D.margin_width hz

lemma along (hf : P.f = L.path a b i)
    (hs : ∀ᶠ z in Gluing.far (CauchyGreen.closedTube (-B) v), z ∈ P.D)
    {B' : ℝ} (D' : L.Along a b M A B' C U δ N j T) (hB : B ≤ B') (hC : 2 ≤ C) :
    P.InnerBand (-B) v ε :=
  D.inner_band hf hs (D'.junction_grows i) fun z hz => (D'.strip i z
    ⟨(neg_le_neg hB).trans hz.1,(D.short _ hz).le.trans hC,D.sector _ hz⟩).amplitude.1

lemma inside (h : P.D = envelope (-B) (L.rate a b i)) :
    CauchyGreen.closedTube (-B) v ⊆ P.D := by
  intro z hz
  rw [h]
  exact ⟨by linarith [hz.1],(lt_div_iff₀ (D.rate _ hz.1)).mpr (D.short _ hz)⟩

end GoodLevels
end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.InnerBand

section -- module Hilbert16.Passage.Junction



/-! Construction of the inner maximum setting from estimates at a
junction. On a fixed path the loss on the chosen left segment is
finite, and its contribution vanishes on a tail. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band

open Set Filter Topology Maximum Gluing

variable {P : Band} {G W Z : ℂ → ℂ} {d b ε : ℝ} {v : ℝ → ℝ}

lemma left_bounded (h : closedTube b v ⊆ P.D) :
    ∃ X, ∀ z ∈ closedTube b v, z.re = b → (P.f z).re ≤ X := by
  let F := fun t : ℝ => (P.f (Flags.point b t)).re
  have hm (t : ℝ) (ht : t ∈ Icc (-v b) (v b)) : Flags.point b t ∈ P.O := by
    refine P.inner (h ?_)
    simpa only [closedTube,mem_ofPred_eq,Flags.point_re,Flags.point_im,le_refl,true_and] using abs_le.mpr ht
  have hc : ContinuousOn F (Icc (-v b) (v b)) := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((P.hf.continuousOn.continuousAt (P.outerOpen.mem_nhds (hm t ht))).comp
        (Flags.point_deriv b t).continuousAt)).continuousWithinAt
  obtain ⟨X,hX⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨X,fun z hz he => hX ⟨z.im,abs_le.mp (he ▸ hz.2),?_⟩⟩
  unfold F
  rw [← he,Flags.point_re_im]

namespace InnerBand

variable (D : P.InnerBand d v ε) (H : JunctionBounds P G W Z d v)
include D H

/-- Build the junction data, hence the normalized maximum setting,
with the full open tube as its domain. -/
theorem junction : ∃ b ≥ d, ∃ J : P.Junction G W Z, J.Ω = tube b v := by
  obtain ⟨S,c,k,hc,hk,hs,hg⟩ := H.defects
  obtain ⟨_,_,t,ht⟩ := hg.defects hs hc hk
  obtain ⟨δ,hδ,he⟩ := H.error
  obtain ⟨A,hA,B,hB,hgrowth⟩ := H.growth
  obtain ⟨C,hC,hedge⟩ := H.edge
  obtain ⟨u,hu⟩ := eventually_far.mp (D.inside.and (D.angle.and (H.smooth.and
    (H.divisor.and (he.and (hgrowth.and hedge))))))
  let b := max d (max t u)
  have hb : d ≤ b := le_max_left _ _
  have hb' : t ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb'' : u ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hp (x) (hx : b ≤ x) := D.pos _ (hb.trans hx)
  have hcl := closure_tube D.cont hp
  have hm : closedTube b v ⊆ closedTube d v := fun _ hz => ⟨hb.trans hz.1,hz.2⟩
  have ho : tube b v ⊆ closedTube b v := fun _ hz => ⟨hz.1.le,hz.2.le⟩
  have h₀ (z) (hz : z ∈ closedTube b v) := hu z (hm hz) (hb''.trans hz.1)
  have h₁ (z) (hz : z ∈ closure (tube b v)) := h₀ _ (hcl ▸ hz)
  obtain ⟨E,_,_,_⟩ := ht (tube b v) (ho.trans hm) (fun _ hz => hb'.trans hz.1.le)
  obtain ⟨X,hX⟩ := left_bounded (fun _ hz => (h₀ _ hz).1)
  let J : P.Junction G W Z := {
    Ω := tube b v
    ho := tube_isOpen D.cont
    b := b
    left := fun _ hz => hz.1
    inner := fun _ hz => (h₁ _ hz).1
    smooth := fun _ hz => (h₀ _ (ho hz)).2.2.1.contDiffWithinAt
    continuous := fun _ hz => (h₁ _ hz).2.2.1.continuousAt.continuousWithinAt
    divisor := ⟨fun _ hz => (h₀ _ (ho hz)).2.2.2.1.1.differentiableWithinAt,
      fun _ hz => (h₁ _ hz).2.2.2.1.1.continuousAt.continuousWithinAt⟩
    ε := δ
    hε := hδ
    error := fun _ hz => (h₁ _ hz).2.2.2.2.1
    lower := by
      intro z hz
      obtain ⟨_,_,_,⟨_,hpos⟩,he,_⟩ := h₀ _ (ho hz)
      linarith [(abs_le.mp he).1]
    E := E
    escape := by
      intro t
      obtain ⟨R,hR⟩ := D.escape t
      exact ⟨R,fun z hz => hR z (hm (ho hz))⟩
    a := ε/8
    ha := div_pos D.epsilon (by norm_num)
    angle := fun _ hz => (h₁ _ hz).2.1
    A := A
    B := B
    C := C
    X := X
    loss := A*Real.exp X+B
    hA := hA
    hB := hB
    hC := hC
    hloss := by positivity
    growth := fun _ hz => (h₀ _ (ho hz)).2.2.2.2.2.1
    boundary := by
      intro z hz
      rw [frontier_tube D.cont hp] at hz
      obtain ⟨hz,hz'⟩ := hz
      obtain ⟨_,_,_,⟨_,hpos⟩,_,hg,hedge⟩ := h₀ _ hz
      rcases hz' with hleft | he
      · have h := hX z hz hleft
        have hZ : (Complex.exp (P.f z)).re ≤ Real.exp X := by
          rw [Complex.exp_re]
          exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
            (Real.exp_le_exp.mpr h)
        exact .inr ⟨h,hg.trans (Real.exp_le_exp.mpr (by
          linarith only [mul_le_mul_of_nonneg_left hZ hA,hpos,hC]))⟩
      exact .inl (hedge he) }
  exact ⟨b,hb,J,rfl⟩

/-- Propagation on the whole closed inner band. On a terminal step
take W and Z both zero. -/
theorem propagate : ∃ C : ℝ, ∀ᶠ z in far (closedTube d v), ‖G z‖ ≤ Real.exp ((Z z).re + C) := by
  obtain ⟨b,hb,J,hJ⟩ := D.junction H
  obtain ⟨C,hC,hbound⟩ := H.edge
  let K := J.C + 2*J.ε + 2*J.normalized.loss + 1
  let T := J.normalized.X + 2*Real.log (1+J.normalized.L/Real.cos (Real.pi/4))
  obtain ⟨R,hR⟩ := J.normalized.escape (Real.exp T)
  refine ⟨max K C,?_⟩
  obtain ⟨R',hR'⟩ := eventually_far.mp hbound
  refine eventually_far.mpr ⟨max (b+1) (max R R'),fun z hz hr => ?_⟩
  obtain ⟨hu,hr,hr'⟩ := (max_le_iff.mp hr).imp_right max_le_iff.mp
  rcases hz.2.eq_or_lt with he | he
  · exact (hR' z hz hr' he).trans (Real.exp_le_exp.mpr (add_le_add_right (le_max_right _ _) _))
  have hm : z ∈ J.Ω := by rw [hJ]; exact ⟨by linarith,he⟩
  have hp := hR z hm hr
  rw [Complex.exp_re] at hp
  have hh := Real.exp_le_exp.mp
    (hp.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)))
  have ht := J.normalized.left_le_one hh
  exact (J.propagate hm).trans (Real.exp_le_exp.mpr (by
    have := le_max_left K C
    unfold K at this ⊢
    linarith only [this,ht]))

end InnerBand
end Hilbert16.CauchyGreen.Band

end
end -- module Hilbert16.Passage.Junction

section -- module Hilbert16.Passage.InnerPaths



/-! The inner domains and their two angular barriers for every scale,
including the last junction. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Set Filter Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i : Fin (n+1)}
  {M A B C U ε p : ℝ}

/-- On the fixed ray the junction weights diverge also for the
slowest scale, with no hypothesis that an adjacent scale exists. -/
lemma junction_tendsto (hv : ∀ u, -B ≤ u → PointRate (L.realPath a b i) u) :
    Tendsto (L.junctionWeight a b i) atTop atTop := by
  let F := rateOf (S := Ici (-B)) (L.realPath a b i) hv
  have ht := (Real.tendsto_exp_atTop.comp ((PointRate.grows hv).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with u hu
  exact (div_le_iff₀ (by norm_num)).mpr ((F.exp_weight hu).trans_eq (mul_comm _ _))

/-- The geometry can be prepared before choosing the junction
parameter from the isolation estimate. -/
theorem Fixed.forward_inner [l.NeBot] (H : L.Fixed M) (i : Fin (n+1)) (hA : M ≤ A) (B Y U : ℝ) :
    ∀ᶠ a in l, ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U,
      L.CollarData a b i ∧
      ∃ P : CauchyGreen.Band, P.f = L.path a b i ∧ P.L = L.sideFn a b i A p ∧
        P.O = envelope (-B) (L.rate a b i) ∧ P.D = P.O ∧ P.b = -B ∧ P.δ = 0 ∧
        ∀ ε ∈ Ioc (0:ℝ) 1, L.GoodLevels a b i B ε (L.innerLevel a b i B ε) ∧
          P.InnerBand (-B) (L.innerLevel a b i B ε) ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (U+1)
  have hC : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have hA' := H.pos.le.trans hA
  filter_upwards [L.holomorphic_band i B Y U hA' 1 le_rfl,
    L.holomorphic_geometry i B Y U hC hA' one_pos,L.forward_rates (B+1) Y,
    H.forward_strip (B := B+1) (Y := Y) (C := 2) hA hN one_pos i]
    with a hP hgeo hr hstrip b hb p hp
  have hd (u) (hu : -B ≤ u) := (hr b hb u (by linarith) i).1
  have hv := junction_tendsto hd
  have hpos (u) (hu : -B ≤ u) : 0 < L.rate a b i u := by
    unfold rate
    linarith [(hd u hu).large,(hd u hu).lower]
  have h₀ (z : ℂ) (hu : -B ≤ z.re) (hh : |z.im| * L.rate a b i z.re ≤ 2)
      (ht : |(L.path a b i z).im| ≤ Real.pi/2) :
      Real.exp (L.realPath a b i z.re) / 2 * L.cosine a b i z ≤ L.reScale a b i z ∧
        L.reScale a b i z ≤ 2 * Real.exp (L.realPath a b i z.re) * L.cosine a b i z := by
    have hh' := (le_div_iff₀ (hpos _ hu)).mpr hh
    have hs := hstrip b hb _ (by linarith : -(B+1) ≤ z.re) _ hh' (by simpa [phase] using ht)
    simpa only [point_re_im] using hs.amplitude
  have h₁ : L.CollarData a b i := by
    intro ε _
    refine Gluing.eventually_far.mpr ⟨-B,fun z hz hu => ?_⟩
    have hh := h₀ z hu hz.1 hz.2.1
    exact collar_estimate (hpos _ hu) hz hh.1 hh.2
  obtain ⟨P,hf,hL,ho,hD,_,hh,hδ,_⟩ := hP b hb p hp
  refine ⟨h₁,P,hf,hL,ho,hD,hh,hδ,fun ε he => ?_⟩
  have D := (hgeo b hb p hp).good_levels he.1 he.2
  have hu := D.inside (hD.trans ho)
  exact ⟨D,D.inner_band hf (Gluing.eventually_far.mpr ⟨-B,fun z hz _ => hu hz⟩) hv
    (fun z hz => (h₀ z hz.1 (D.short z hz).le (D.sector z hz)).1)⟩

end Hilbert16.Flags.Layout

end
end -- module Hilbert16.Passage.InnerPaths

section -- module Hilbert16.Passage



/-! Propagating junction growth and passing from real decay to collar
estimates on a fixed path (§§6.10, 6.15–6.16). -/

end -- module Hilbert16.Passage

section -- module Hilbert16.Dynamic.Slab



/-! Correction of the logarithm on the wide slab used by the
large-slope maximum argument. No estimate of its derivative defect is
needed beyond the sup bound on the slab. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Complex Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {B W K : ℝ}
  {i : Fin (n+1)}

/-- An extra unit at both ends of the scaled strip ensures that the
closed test window is strictly inside the domain of the correction. -/
theorem slab_of_defect (hW : 0 < W) (hK : 0 ≤ K)
    (hsmall : Maximum.correctionConstant * K * Real.exp (B+1) * (1+2*(W+1)) ≤ 1/2)
    (hprev : ∀ u, -B ≤ u → 0 < L.rate a b (prev i) u)
    (hangle : ∀ z : ℂ, -B ≤ z.re → 4*|z.im| * L.rate a b (prev i) z.re ≤ 1 →
      |(L.path a b (prev i) z).im| ≤ 1/2)
    (hr : ∀ u, -(B+1) ≤ u → 1 ≤ L.rate a b i u ∧ ContinuousAt (L.rate a b i) u)
    (h : ∀ z ∈ L.angularStrip a b i (B+1) (W+1), ContDiffAt ℝ 1 (L.path a b i) z ∧
      ‖CauchyGreen.dbar (L.path a b i) z‖ ≤ K*Real.exp (-z.re))
    (hlin : ∀ z ∈ L.angularStrip a b i B W, |(L.path a b i z).re - L.realPath a b i z.re| ≤ 1/2 ∧
      |(L.path a b i z).im - z.im*L.rate a b i z.re| ≤ 1/2) :
    ∃ ψ, L.SlabData a b i (envelope (-B) (L.rate a b (prev i))) ψ (-B) W := by
  let v := fun u => (W+1)/L.rate a b i (max (-(B+1)) u)
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    obtain ⟨hp,hc⟩ := hr _ (le_max_left (-(B+1)) u)
    exact continuousAt_const.div (hc.comp (continuous_const.max continuous_id).continuousAt)
      (ne_of_gt (zero_lt_one.trans_le hp))
  let Ω := CauchyGreen.tube (-(B+1)) v
  have ho : IsOpen Ω := CauchyGreen.tube_isOpen hv
  have ha : closure Ω ⊆ L.angularStrip a b i (B+1) (W+1) := by
    rw [show closure Ω = CauchyGreen.closedTube (-(B+1)) v from CauchyGreen.closure_tube hv
      (fun u _ => div_pos (by linarith) (zero_lt_one.trans_le (hr _ (le_max_left _ u)).1))]
    rintro z ⟨hu,hz⟩
    exact ⟨hu,by simpa only [v,max_eq_right hu] using hz⟩
  have hf (z : ℂ) (hz : z ∈ Ω) := h z (ha (subset_closure hz))
  have hs (z : ℂ) (hz : z ∈ Ω) : -(B+1) < z.re ∧ |z.im| < 2*(W+1)/2 := by
    refine ⟨hz.1,lt_of_lt_of_le hz.2 ?_⟩
    rw [show 2*(W+1)/2=W+1 by ring]
    exact div_le_self (by linarith) (hr _ (le_max_left _ _)).1
  obtain ⟨ψ,hψ,he⟩ := Maximum.correction.on_strip Maximum.correctionConstant_nonneg ho
    (by positivity) hs (fun _ hz => (hf _ hz).1.contDiffWithinAt)
    (fun _ hz => (h _ (ha hz)).1.continuousAt.continuousWithinAt) hK (fun _ hz => (hf _ hz).2)
  refine ⟨ψ,fun z hu hz => ⟨by linarith,(lt_div_iff₀ (hprev _ hu)).mpr hz⟩,hangle,?_⟩
  intro z hu hh
  have hl : -(B+1) < z.re := by linarith
  have hp := zero_lt_one.trans_le (hr _ hl.le).1
  have hz : z ∈ Ω := ⟨hl,by unfold v; rw [max_eq_right hl.le,lt_div_iff₀ hp]; linarith⟩
  have ht := hlin z ⟨hu,(le_div_iff₀ hp).mpr hh⟩
  have ht' := he z
  rw [neg_neg] at ht'
  have hd := ht'.trans hsmall
  have h₁ := abs_le.mp ((abs_re_le_norm _).trans hd)
  have h₂ := abs_le.mp ((abs_im_le_norm _).trans hd)
  rw [sub_re] at h₁
  rw [sub_im] at h₂
  exact ⟨(hψ.1 z hz).differentiableAt (ho.mem_nhds hz),
    abs_le.mpr ⟨by linarith [(abs_le.mp ht.1).1],by linarith [(abs_le.mp ht.1).2]⟩,
    abs_le.mpr ⟨by linarith [(abs_le.mp ht.2).1],by linarith [(abs_le.mp ht.2).2]⟩⟩

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Dynamic.Slab

section -- module Hilbert16.Elimination.ExpExpr



/-!
# Compilation of finite real exponential expressions

The degree of nesting is arbitrary. Each exponential introduces
a channel, retaining all earlier channels.
-/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16

variable {E X Y Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace ExpExpr
variable {h : E → X} {u v : E → ℝ}

theorem smul (hu : ExpExpr h u) (c : ℝ) : ExpExpr h (c • u) := (const c).mul hu

theorem neg (hu : ExpExpr h u) : ExpExpr h (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1)

theorem sub (hu : ExpExpr h u) (hv : ExpExpr h v) : ExpExpr h (u-v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem square (hu : ExpExpr h u) : ExpExpr h (u^2) := by rw [pow_two]; exact hu.mul hu

theorem sum {I : Type*} (s : Finset I) {f : I → E → ℝ} (hf : ∀ i ∈ s, ExpExpr h (f i)) :
    ExpExpr h (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem pullZero (he : ExpExpr (fun _ : E => (0:ℝ)) u) (p : Y →L[ℝ] E) (g : Y → Z) :
    ExpExpr g (u ∘ p) := by
  induction he with
  | const c => exact const c
  | input L => exact input (L.comp p)
  | leaf L => exact const (L 0)
  | add _ _ ih ih' => exact ih.add ih'
  | mul _ _ ih ih' => exact ih.mul ih'
  | exp _ ih => exact ih.exp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem Extends.refl (a : E → X) : Extends a a := ⟨.id ℝ X,rfl⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem Extends.trans {a : E → X} {b : E → Y} {c : E → Z} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  obtain ⟨p,rfl⟩ := hab
  obtain ⟨q,rfl⟩ := hbc
  exact ⟨p.comp q,rfl⟩

variable [FiniteDimensional ℝ E]

private def Available (a : E → X) (u : E → ℝ) : Prop :=
  ∀ {W : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (w : E → W),
    Extends a w → JetPoly w (ContinuousLinearMap.id ℝ E) u

private theorem available (a : E → X) (L : X →L[ℝ] ℝ) : Available a (L ∘ a) := by
  rintro W _ _ _ w ⟨p,rfl⟩
  exact JetPoly.linear (L.comp p) (JetPoly.leaf Jet.base)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ X] in
private theorem collect (hf : ExpExpr h u) (a : E → Y) (ha : Extends h a)
    (finish : ∀ {W : Type}
      [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (w : E → W),
      Extends a w → Available w u → Structural univ w v) : Structural univ a v := by
  induction hf generalizing Y with
  | input L => exact finish a (.refl a) fun _ _ => JetPoly.linear L JetPoly.var
  | leaf L => exact finish a (.refl a) fun w hw => available h L w (ha.trans hw)
  | const c => exact finish a (.refl a) fun _ _ => JetPoly.const c
  | add _ _ l r =>
    refine l a ha fun y hy hl => r y (ha.trans hy) fun z hz hr => finish z (hy.trans hz) ?_
    exact fun w hw => (hl w (hz.trans hw)).add (hr w hw)
  | mul _ _ l r =>
    refine l a ha fun y hy hl => r y (ha.trans hy) fun z hz hr => finish z (hy.trans hz) ?_
    exact fun w hw => (hl w (hz.trans hw)).mul (hr w hw)
  | @exp u hu ih =>
    refine ih a ha ?_
    intro W _ _ _ w hw he
    let g := fun t => (w t,Real.exp (u t))
    exact Structural.exp (he w (.refl w)).rational
      (finish g (hw.trans ⟨ContinuousLinearMap.fst ℝ W ℝ,rfl⟩)
        (available g (ContinuousLinearMap.snd ℝ W ℝ)))

theorem structural (hu : ExpExpr h u) : Structural univ h u :=
  collect hu h (.refl h) fun w _ hw => .stop (hw w (.refl w)).rational

end ExpExpr
end Hilbert16
end
end -- module Hilbert16.Elimination.ExpExpr

section -- module Hilbert16.Elimination.Limits



/-!
# A regular limiting equation (§§7.9, 8.89)

Joint convergence of the state Jacobian allows fixing a positive
radius *before* the far threshold. Compactness of the state ball
gives an open input set even for a filter supported on a sequence.
-/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {l : Filter P} {K : P × E → E} {x : E} {A : E →L[ℝ] E}

omit [FiniteDimensional ℝ P] in
/-- One analytic root determination over an open set large in l. -/
theorem exists_rootBox (J : E ≃L[ℝ] E)
    (ha : ∀ᶠ w in l ×ˢ 𝓝 x, AnalyticAt ℝ K w)
    (hd : Tendsto (ds K) (l ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)))
    (hz : Tendsto (fun p => K (p,x)) l (𝓝 0)) :
    ∃ U ∈ l, ∃ r > 0, ∃ B : RootBox U K (J.symm : E →L[ℝ] E) x r, Tendsto B.root l (𝓝 x) := by
  let A : E →L[ℝ] E := J.symm
  have hj : A.comp (J : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext J.symm_apply_apply
  have he : Tendsto (error A K) (l ×ˢ 𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun v : E →L[ℝ] E => ‖ContinuousLinearMap.id ℝ E - A.comp v‖) := by fun_prop
    have hh := (hc.tendsto (J : E →L[ℝ] E)).comp hd
    rw [hj,sub_self,norm_zero] at hh
    exact hh
  obtain ⟨S,hS,T,hT,he⟩ := mem_prod_iff.mp
    (ha.and (he.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))))
  obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  let U := {p : P | (∀ y ∈ closedBall x r, AnalyticAt ℝ K (p,y) ∧ error A K (p,y) < 1/2) ∧
    ‖A (K (p,x))‖ < r/2}
  have h₀ : Tendsto (fun p => ‖A (K (p,x))‖) l (𝓝 0) := by
    simpa only [comp_apply,map_zero,norm_zero] using ((A.continuous.tendsto 0).comp hz).norm
  have hu : U ∈ l := by
    filter_upwards [hS,h₀.eventually (eventually_lt_nhds (half_pos hr))] with p hp hh
    exact ⟨fun y hy => he ⟨hp,ht hy⟩,hh⟩
  have B : RootBox U K A x r := {
    openSet := ready_open A K x hr
    analytic := fun p hp y hy => (hp.1 _ hy).1
    localNewton := fun p hp => {
      positive := hr
      injective := J.symm.injective
      diff := fun y hy => (hp.1 _ hy).1.differentiableAt.comp y
        (hasFDerivAt_prodMk_right p y).differentiableAt
      error := fun y hy => by
        rw [← ds_eq (hp.1 _ hy).1.differentiableAt]
        exact (hp.1 _ hy).2.le }
    room := fun p hp => hp.2 }
  refine ⟨U,hu,r,hr,B,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hu,h₀.eventually (eventually_lt_nhds (half_pos hε))] with p hp he
  rw [dist_comm]
  exact (B.displacement hp (mem_closedBall_self hr.le)).trans_lt (by linarith)

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Limits

section -- module Hilbert16.Elimination.Coordinate



/-!
# A regular coordinate change over escaping parameters

The target is an independent input to an analytic equation.
The new chart contains the original anchors and recovers the
old coordinate exactly by uniqueness.
-/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : Filter P} {K : P × E → E} {x : E}

omit [FiniteDimensional ℝ P] in
theorem coordinate (J : E ≃L[ℝ] E) (ha : ∀ᶠ w in l ×ˢ 𝓝 x, AnalyticAt ℝ K w)
    (hd : Tendsto (ds K) (l ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)))
    (hz : Tendsto (fun p => K (p,x)) l (𝓝 0)) : Nonempty (Coordinate l K x) := by
  let t := l ×ˢ 𝓝 (0:E)
  let π := fun q : (P × E) × E => (q.1.1,q.2)
  have ht : Tendsto π (t ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have ht' : ∀ᶠ q in t ×ˢ 𝓝 x, AnalyticAt ℝ (target K) q := by
    filter_upwards [ht.eventually ha] with q hq
    have h₁ : AnalyticAt ℝ (fun q : (P × E) × E => q.1.1) q := analyticAt_fst.comp analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun q : (P × E) × E => q.1.2) q := analyticAt_snd.comp analyticAt_fst
    exact (hq.comp (h₁.prod analyticAt_snd)).sub h₂
  have hd' : Tendsto (ds (target K)) (t ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)) := by
    refine (hd.comp ht).congr' ?_
    filter_upwards [ht.eventually ha,ht'] with q hq ht'
    obtain ⟨⟨p,w⟩,y⟩ := q
    change ds K (p,y) = ds (target K) ((p,w),y)
    rw [ds_eq hq.differentiableAt,ds_eq ht'.differentiableAt]
    exact (fderiv_sub_const w).symm
  have hz' : Tendsto (fun q => target K (q,x)) t (𝓝 0) := by
    have h₁ : Tendsto (fun q : P × E => K (q.1,x)) t (𝓝 0) := hz.comp tendsto_fst
    have h₂ : Tendsto Prod.snd t (𝓝 (0:E)) := tendsto_snd
    simpa only [target,sub_self] using h₁.sub h₂
  obtain ⟨D,hD,r,hr,B,hB⟩ := exists_rootBox J ht' hd' hz'
  exact ⟨⟨D,hD,r,hr,_,B,hB⟩⟩

namespace Coordinate
variable (C : Coordinate l K x) {p : P} {w y : E}

theorem isolated_centre {Z : Type*} [Zero Z] {f : P × E → Z}
    (hp : (p,0) ∈ C.U) (hi : C.centre p ∈ isolatedZeros f) :
    p ∈ isolatedZeros (f ∘ C.centre) := by
  have hc : ContinuousAt C.centre p :=
    (C.analytic _ hp).continuousAt.comp (f := fun p => (p,0)) (continuousAt_id.prodMk continuousAt_const)
  exact Continuation.lift_isolated hc hi.1 (Eventually.of_forall fun u hu =>
    ⟨hu,fun h => congrArg Prod.fst h⟩) hi

end Coordinate
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Coordinate

section -- module Hilbert16.Elimination.Multiplicity



/-!
# The multiplicity drop in Lemma 8.8

After centering, the coefficient just below the leading one is zero.
After rescaling, some lower coefficient survives. These two facts
exclude a root of the original multiplicity at any new base point.
-/

noncomputable section
open Polynomial Set Filter Topology
namespace Hilbert16.Elimination

theorem multiplicity_drop (P : Polynomial ℝ) {m : ℕ} (hm : 0 < m)
    (hdeg : P.natDegree = m) (hcenter : P.coeff (m-1) = 0)
    (hlower : ∃ j < m, P.coeff j ≠ 0) (a : ℝ) : P.rootMultiplicity a < m := by
  have hp : P ≠ 0 := by rintro rfl; simp at hdeg; omega
  by_contra! h
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C a).pow m)
    ((le_rootMultiplicity_iff hp).mp h) (by simp [natDegree_pow,hdeg])
  have hn : P.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega),hdeg,hcenter]
  have hc := congrArg Polynomial.nextCoeff he
  rw [hn,nextCoeff_C_mul,(monic_X_sub_C a).nextCoeff_pow,nextCoeff_X_sub_C,nsmul_eq_mul] at hc
  have h₁ : (m:ℝ) * (-a) = 0 :=
    (mul_eq_zero.mp hc.symm).resolve_left (leadingCoeff_ne_zero.mpr hp)
  have ha : a = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  obtain ⟨j,hj,hnj⟩ := hlower
  have hj' := congrArg (fun q : Polynomial ℝ => q.coeff j) he
  simp only [ha,map_zero,sub_zero,coeff_C_mul,coeff_X_pow,if_neg hj.ne,mul_zero] at hj'
  exact hnj hj'

theorem eval_order {P : Polynomial ℝ} (hp : P ≠ 0) (a : ℝ) :
    analyticOrderAt (fun x => P.eval x) a = (P.rootMultiplicity a : ℕ∞) := by
  obtain ⟨Q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp a
  have ha (Q : Polynomial ℝ) : AnalyticAt ℝ (fun x => Q.eval x) a :=
    AnalyticOnNhd.eval_polynomial Q a (mem_univ _)
  refine (ha P).analyticOrderAt_eq_natCast.mpr
    ⟨fun x => Q.eval x,ha Q,fun h => hq (dvd_iff_isRoot.mpr h),Eventually.of_forall fun x => ?_⟩
  have hh := congrArg (Polynomial.eval x) he
  simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,smul_eq_mul] using hh

theorem centered_coeff (m n : ℕ) (g : ℝ) (c : ℕ → ℝ) :
    (centered m g c).coeff n = (if n = m then g else 0) + if n < m-1 then c n else 0 := by
  simp [centered,coeff_monomial,eq_comm]

theorem centered_degree {m : ℕ} {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0) :
    (centered m g c).natDegree = m := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    simp [centered_coeff,ne_of_gt hi,show ¬ i < m-1 by omega]
  · simpa [centered_coeff,show ¬ m < m-1 by omega] using hg

theorem centered_order {m : ℕ} {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0)
    (hc : ∃ i < m-1, c i ≠ 0) (a : ℝ) :
    analyticOrderAt (fun u => (centered m g c).eval u) a < (m : ℕ∞) := by
  obtain ⟨j,hj,hc⟩ := hc
  have hm : 0 < m := by omega
  have hd := centered_degree (m := m) (c := c) hg
  have hp : centered m g c ≠ 0 := by intro he; simp [he] at hd; omega
  rw [eval_order hp,ENat.natCast_lt_natCast]
  refine multiplicity_drop _ hm hd (by simp [centered_coeff, show m-1 ≠ m by omega]) ?_ _
  exact ⟨j,by omega,by simpa [centered_coeff,show j ≠ m by omega,hj] using hc⟩

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Multiplicity

section -- module Hilbert16.Elimination.Coefficients



/-!
# Weighted coefficient function (§8.5)

Take L = m!. Powers are positive even integers. Thus relative
bounds for H control every normalized coefficient, with no sign
condition on the width.
-/

noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination

variable {m j : ℕ} {c : ℕ → ℝ}

theorem member_le_mass (hj : j < m-1) :
    |c j| ^ power m j ≤ mass m c := by
  rw [(power_even m j).pow_abs]
  exact Finset.single_le_sum (fun i _ => (power_even m i).pow_nonneg (c i)) (Finset.mem_range.mpr hj)

theorem mass_rescale (m : ℕ) (c : ℕ → ℝ) (s : ℝ) :
    mass m (quotients m c s) = mass m c / s ^ (2*m.factorial) := by
  unfold mass quotients
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [div_pow,← pow_mul,power_weight (by have := Finset.mem_range.mp hi; omega),div_eq_mul_inv]

theorem mass_pos_iff : 0 < mass m c ↔ ∃ j < m-1, c j ≠ 0 := by
  constructor
  · intro h
    by_contra! hn
    have he : mass m c = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi := Finset.mem_range.mp hi
      rw [hn i hi,zero_pow (power_pos (by omega)).ne']
    exact h.ne' he
  · rintro ⟨j,hj,hn⟩
    exact (pow_pos (abs_pos.mpr hn) _).trans_le (member_le_mass hj)

theorem bounded_coeff {B : ℝ} (hj : j < m-1) (h : mass m c ≤ B) :
    |c j| ≤ max 1 B := by
  rcases le_total |c j| 1 with hh | hh
  · exact hh.trans (le_max_left _ _)
  have hp : |c j| ≤ |c j| ^ power m j :=
    le_self_pow₀ hh (power_pos (by omega)).ne'
  exact hp.trans ((member_le_mass hj).trans (h.trans (le_max_right _ _)))

/-- Any limit of the normalized quotients has a nonzero lower
coefficient when the normalized mass is bounded away from zero. -/
theorem survives {X : Type*} {l : Filter X} [l.NeBot] {b : X → ℕ → ℝ} {s : X → ℝ}
    (hb : ∀ j < m-1, Tendsto (fun x => quotients m (b x) (s x) j) l (𝓝 (c j)))
    {κ : ℝ} (hk : 0 < κ) (hu : ∀ᶠ x in l, κ ≤ mass m (b x) / s x ^ (2*m.factorial)) :
    ∃ j < m-1, c j ≠ 0 := by
  apply mass_pos_iff.mp
  apply hk.trans_le
  exact ge_of_tendsto (mass_tendsto hb) (hu.mono fun x hx => by rwa [mass_rescale])

/-- Sequential compactness supplies limiting values. Convergence
as analytic germs on a whole box requires additional estimates. -/
theorem quotients_subseq {b : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, mass m (b n) / s n ^ (2*m.factorial) ≤ B) :
    ∃ (φ : ℕ → ℕ) (c : ℕ → ℝ), StrictMono φ ∧
      ∀ j < m-1, Tendsto (fun n => quotients m (b (φ n)) (s (φ n)) j) atTop (𝓝 (c j)) := by
  let C := max 1 B
  let u := fun (n : ℕ) (j : Fin (m-1)) => quotients m (b n) (s n) j
  have hh : ∀ᶠ n in atTop, u n ∈ Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [h] with n hn
    rw [← mass_rescale] at hn
    have hu (j : Fin (m-1)) := abs_le.mp (bounded_coeff j.isLt hn)
    exact ⟨fun j => (hu j).1,fun j => (hu j).2⟩
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  let c := fun j => if h : j < m-1 then v ⟨j,h⟩ else 0
  refine ⟨φ,c,hφ,fun j hj => ?_⟩
  simpa [c,hj,u] using (tendsto_pi_nhds.mp hv ⟨j,hj⟩)

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Coefficients

section -- module Hilbert16.Elimination.Taylor



/-!
# Taylor expansion at a derivative centre (§8.5)

Using Lagrange remainders allows an exact formula with the two
top derivatives sampled at possibly different intermediate points.
-/

noncomputable section
open Polynomial Filter Set Topology
namespace Hilbert16.Elimination

public def value (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (u : ℝ) : ℝ :=
  g * u ^ m / m.factorial + ∑ i ∈ Finset.range (m-1), c i * u ^ i / i.factorial

variable {m : ℕ} {z y : ℝ} {f : ℝ → ℝ}

theorem analytic_derivative (h : AnalyticAt ℝ f z) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k f) z := by
  induction k with
  | zero => rwa [iteratedDeriv_zero]
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem taylor_center (hm : 2 ≤ m) (hf : AnalyticOnNhd ℝ f (uIcc z y))
    (hcenter : jet f z (m-1) = 0) :
    ∃ p ∈ uIcc z y, ∃ q ∈ uIcc z y,
      jet f y (m-1) = jet f p m * (y-z) ∧ f y = value m (jet f q m) (jet f z) (y-z) := by
  have h₁ : m-1+1 = m := by omega
  by_cases he : z = y
  · subst y
    refine ⟨z,left_mem_uIcc,z,left_mem_uIcc,by simpa using hcenter,?_⟩
    rw [value,sub_self,zero_pow (show m ≠ 0 by omega),mul_zero,zero_div,zero_add,
      Finset.sum_eq_single 0]
    · simp [jet]
    · intro i _ hi; simp [hi]
    · simp [show 0 < m-1 by omega]
  have hu := uniqueDiffOn_uIcc he
  let w := iteratedDeriv (m-1) f
  have hw : AnalyticOnNhd ℝ w (uIcc z y) := fun x hx => analytic_derivative (hf x hx) _
  obtain ⟨p,hp,he₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) he (hw.contDiffOn hu)
  obtain ⟨q,hq,he₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m-1) he (hf.contDiffOn hu)
  refine ⟨p,uIoo_subset_uIcc_self hp,q,uIoo_subset_uIcc_self hq,?_,?_⟩
  · rw [taylor_within_zero_eval,show w z = 0 from hcenter,sub_zero,
      zero_add,iteratedDeriv_one,pow_one,Nat.factorial_one,Nat.cast_one,div_one] at he₁
    have h : deriv w = iteratedDeriv m f := by unfold w; rw [← iteratedDeriv_succ,h₁]
    rw [h] at he₁
    exact he₁
  · have he (i : ℕ) : iteratedDerivWithin i f (uIcc z y) z = jet f z i :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hf _ left_mem_uIcc).contDiffAt left_mem_uIcc
    rw [taylor_within_apply,Finset.sum_range_succ,h₁] at he₂
    simp only [he,hcenter,smul_eq_mul,mul_zero,add_zero] at he₂
    unfold value
    rw [sub_eq_iff_eq_add] at he₂
    rw [he₂]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem value_rescale (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (s u : ℝ) :
    value m g c u / s^m = value m g (quotients m c s) (u/s) := by
  unfold value quotients
  rw [add_div,div_pow]
  congr 1
  · ring
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : s^m = s^(m-j) * s^j := by
    rw [← pow_add,Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
  rw [he,mul_inv_rev,div_pow]
  ring

theorem leading_eval (m : ℕ) (g : ℝ) (c : ℕ → ℝ) (u : ℝ) :
    (leading m g c).eval u = value m g c (u/g) := by
  simp only [leading,centered,value,eval_add,eval_finsetSum,eval_monomial,
    div_eq_mul_inv,mul_pow]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun j _ => by ring

theorem leading_order {g : ℝ} {c : ℕ → ℝ} (hg : g ≠ 0) (hc : ∃ i < m-1, c i ≠ 0) (u : ℝ) :
    analyticOrderAt (fun t => (leading m g c).eval t) u < (m : ℕ∞) := by
  have h (j : ℕ) (a : ℝ) (ha : a ≠ 0) : a * g⁻¹ ^ j / (j.factorial:ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ (inv_ne_zero hg))) (by positivity)
  obtain ⟨j,hj,hc⟩ := hc
  exact centered_order (h _ _ hg) ⟨j,hj,h _ _ hc⟩ u

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Taylor

section -- module Hilbert16.Elimination.Rescale



/-!
# Limits on rescaled centres (Lemma 8.8)

The index may include a moving point in the state box. The
hypothesis on order-m jets concerns every point between that
state and the derivative centre.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination

variable {X : Type*} {l : Filter X} {m : ℕ}

theorem value_tendsto {g u : X → ℝ} {b : X → ℕ → ℝ} {G U : ℝ} {c : ℕ → ℝ}
    (hg : Tendsto g l (𝓝 G)) (hu : Tendsto u l (𝓝 U))
    (hb : ∀ j < m-1, Tendsto (fun x => b x j) l (𝓝 (c j))) :
    Tendsto (fun x => value m (g x) (b x) (u x)) l (𝓝 (value m G c U)) :=
  ((hg.mul (hu.pow _)).div_const _).add (tendsto_finsetSum _ fun j hj =>
    (((hb j (Finset.mem_range.mp hj)).mul (hu.pow _)).div_const _))

namespace Centre
variable (D : Centre l m)

/-- Exact Taylor formula in w. The displacement is w/a where a
has the same nonzero limit as the leading Taylor derivative b. -/
theorem expand :
    ∃ a b : X → ℝ, Tendsto a l (𝓝 D.g) ∧ Tendsto b l (𝓝 D.g) ∧
      (∀ᶠ x in l, D.field x = value m (b x) (D.c x) (D.w x / a x)) := by
  classical
  let S := fun x => uIcc (D.z x) (D.y x)
  have he : ∀ x : X, ∃ p q : ℝ, AnalyticOnNhd ℝ (D.f x) (S x) →
      jet (D.f x) (D.z x) (m-1) = 0 →
      p ∈ S x ∧ q ∈ S x ∧ D.w x = jet (D.f x) p m * (D.y x - D.z x) ∧
      D.field x = value m (jet (D.f x) q m) (D.c x) (D.y x - D.z x) := by
    intro x
    by_cases h : AnalyticOnNhd ℝ (D.f x) (S x) ∧ jet (D.f x) (D.z x) (m-1) = 0
    · obtain ⟨p,hp,q,hq,he⟩ := taylor_center D.hm h.1 h.2
      exact ⟨p,q,fun _ _ => ⟨hp,hq,he⟩⟩
    exact ⟨0,0,fun u v => (h ⟨u,v⟩).elim⟩
  choose p q hpq using he
  have h := (D.analytic.and D.centre).mono fun x hx => hpq x hx.1 hx.2
  let a := fun x => jet (D.f x) (p x) m
  let b := fun x => jet (D.f x) (q x) m
  have ha := D.uniform p (h.mono fun _ he => he.1)
  refine ⟨a,b,ha,D.uniform q (h.mono fun _ he => he.2.1),?_⟩
  filter_upwards [ha.eventually_ne D.hg,h] with x hx he
  rw [he.2.2.1,mul_div_cancel_left₀ _ hx]
  exact he.2.2.2

/-- Convergence at any fixed or convergent sequence of normalized
states. The width can have either sign. -/
theorem rescale {s : X → ℝ} {c : ℕ → ℝ} {u : ℝ}
    (hc : ∀ j < m-1, Tendsto (fun x => quotients m (D.c x) (s x) j) l (𝓝 (c j)))
    (hu : Tendsto (fun x => D.w x / s x) l (𝓝 u)) :
    Tendsto (fun x => D.field x / s x ^ m) l (𝓝 ((leading m D.g c).eval u)) := by
  obtain ⟨a,b,ha,hb,he⟩ := D.expand
  rw [leading_eval]
  refine (value_tendsto hb (hu.div ha D.hg) hc).congr' ?_
  filter_upwards [he] with x hx
  rw [hx,value_rescale,div_right_comm]
  rfl

/-- A nonzero coefficient survives. The resulting analytic germ
has strictly smaller order at all new base points. -/
theorem drop [l.NeBot] {s : X → ℝ} {c : ℕ → ℝ} {κ : ℝ}
    (hc : ∀ j < m-1, Tendsto (fun x => quotients m (D.c x) (s x) j) l (𝓝 (c j)))
    (hk : 0 < κ) (hH : ∀ᶠ x in l, κ ≤ D.H x / s x ^ (2*m.factorial)) (u : ℝ) :
    analyticOrderAt (fun t => (leading m D.g c).eval t) u < (m : ℕ∞) :=
  leading_order D.hg (survives hc hk hH) u

end Centre

/-- Stability under the two errors at a re-expanded chart. -/
theorem reexpand {s t f g : X → ℝ} {c : ℝ}
    (hs : ∀ᶠ x in l, s x ≠ 0) (hr : Tendsto (fun x => t x / s x) l (𝓝 1))
    (he : Tendsto (fun x => (g x - f x) / s x^m) l (𝓝 0))
    (hf : Tendsto (fun x => f x / s x^m) l (𝓝 c)) :
    Tendsto (fun x => g x / t x^m) l (𝓝 c) := by
  have h := (he.add hf).div (hr.pow m) (pow_ne_zero _ one_ne_zero)
  simp only [zero_add,one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [hs,hr.eventually_ne one_ne_zero] with x hx htx
  have ht : t x ≠ 0 := fun he => htx (by simp [he])
  dsimp
  rw [div_pow]
  field_simp
  ring

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Rescale

section -- module Hilbert16.Elimination.Visible



/-!
# Visibility of the centre at exact zeros (Lemma 8.10)

A uniform lower bound for one of the scaled coefficients follows
directly from the exact Lagrange remainder. The index attaining
that bound may change from one point to the next.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination

variable {X : Type*} {l : Filter X} {m : ℕ}

theorem value_large {b : ℕ → ℝ} {g x δ : ℝ} (hz : value m g b x = 0)
    (he : δ * size m x < |g*x^m/m.factorial|) : ∃ j < m-1, δ ≤ |b j| := by
  by_contra! hn
  have h : g*x^m/m.factorial = -(∑ j ∈ Finset.range (m-1), b j*x^j/j.factorial) :=
    eq_neg_of_add_eq_zero_left hz
  apply he.not_ge
  rw [h,abs_neg,size,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [mul_div_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_right (hn j (Finset.mem_range.mp hj)).le (abs_nonneg _)

theorem large_mass {b : ℕ → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : ∃ j < m-1, δ ≤ |b j|) : δ^(2*m.factorial) ≤ mass m b := by
  obtain ⟨j,hj,hb⟩ := h
  have he : power m j ≤ 2*m.factorial := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  exact (pow_le_pow_of_le_one hd hd' he).trans ((pow_le_pow_left₀ hd hb _).trans (member_le_mass hj))

theorem Centre.visible (D : Centre l m) (he : ∀ᶠ x in l, D.field x = 0 ∧ D.w x ≠ 0) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ᶠ x in l,
      (∃ j < m-1, δ ≤ |quotients m (D.c x) (D.w x) j|) ∧ κ * |D.w x|^(2*m.factorial) ≤ D.H x := by
  obtain ⟨a,b,ha,hb,hE⟩ := D.expand
  let A := size m D.g⁻¹
  let B := |D.g * D.g⁻¹^m / m.factorial|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 < B := abs_pos.mpr (div_ne_zero
    (mul_ne_zero D.hg (pow_ne_zero _ (inv_ne_zero D.hg))) (by positivity))
  let δ := B/(A+B+1)
  have hδ : 0 < δ := div_pos hB (by linarith)
  have hδ' : δ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hδA : δ*A < B := by
    have he : δ*(A+B+1) = B := div_mul_cancel₀ B (by linarith)
    nlinarith
  have h₁ : Tendsto (fun x => size m (a x)⁻¹) l (𝓝 A) :=
    tendsto_finsetSum _ fun j _ => (((ha.inv₀ D.hg).pow j).div_const _).abs
  have h₂ : Tendsto (fun x => |b x * (a x)⁻¹^m / m.factorial|) l (𝓝 B) :=
    ((hb.mul ((ha.inv₀ D.hg).pow m)).div_const _).abs
  refine ⟨δ,δ^(2*m.factorial),hδ,pow_pos hδ _,?_⟩
  filter_upwards [he,hE,((h₁.const_mul δ).eventually_lt h₂ hδA)] with x hx he' hlt
  have hv : value m (b x) (quotients m (D.c x) (D.w x)) (a x)⁻¹ = 0 := by
    rw [← one_div,← div_self hx.2,div_right_comm,← value_rescale,← he',hx.1,zero_div]
  have h := value_large hv hlt
  refine ⟨h,?_⟩
  have hm := large_mass hδ.le hδ' h
  have heven : Even (2*m.factorial) := ⟨_,two_mul _⟩
  rw [mass_rescale,← heven.pow_abs (D.w x)] at hm
  exact (le_div_iff₀ (pow_pos (abs_pos.mpr hx.2) _)).mp hm

/-- The coefficient width controls the transverse coordinate. -/
theorem Centre.width (D : Centre l m) (he : ∀ᶠ x in l, D.field x = 0 ∧ D.w x ≠ 0)
    {s : X → ℝ} {C : ℝ} (hu : ∀ᶠ x in l, D.H x ≤ C * |s x|^(2*m.factorial)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in l, s x ≠ 0 ∧ |D.w x| ≤ B * |s x| := by
  obtain ⟨_,κ,_,hk,h⟩ := D.visible he
  let B := max 1 (C/κ)
  have hB : 1 ≤ B := le_max_left _ _
  have hm : 2*m.factorial ≠ 0 := by positivity
  refine ⟨B,lt_of_lt_of_le zero_lt_one hB,?_⟩
  filter_upwards [he,h,hu] with x hx hl hu
  have hv : κ * |D.w x|^(2*m.factorial) ≤ C * |s x|^(2*m.factorial) := hl.2.trans hu
  have heq : |D.w x|^(2*m.factorial) ≤ (B*|s x|)^(2*m.factorial) := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((le_max_right 1 (C/κ)).trans (le_self_pow₀ hB hm)) (by positivity))
    rw [div_mul_eq_mul_div,le_div_iff₀ hk,mul_comm]
    exact hv
  have hle := (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hm).mp heq
  refine ⟨fun hs => ?_,hle⟩
  rw [hs,abs_zero,mul_zero] at hle
  exact (abs_pos.mpr hx.2).not_ge hle

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Visible

section -- module Hilbert16.Elimination.Contact



/-!
# A direction and a derivative centre (§8.89, step 3)

Any finite directional order suffices for the descent. On a
rescaled chart the new transverse direction itself will have
strictly smaller order.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ} {m : ℕ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem vertical_zero (f : P × ℝ → ℝ) : vertical f 0 = f := by
  ext q; simp [vertical,jet,iteratedDeriv_zero]

theorem vertical_succ {q : P × ℝ} (hf : DifferentiableAt ℝ (vertical f m) q) :
    vertical f (m+1) q = fderiv ℝ (vertical f m) q (0,1) := by
  obtain ⟨p,t⟩ := q
  have h := congrArg (fun d : ℝ →L[ℝ] ℝ => d 1) (ds_eq hf)
  rw [fderiv_apply_one_eq_deriv] at h
  unfold vertical jet
  rw [iteratedDeriv_succ]
  exact h.symm

theorem analytic_vertical {q : P × ℝ} (hf : AnalyticAt ℝ f q) (k : ℕ) :
    AnalyticAt ℝ (vertical f k) q := by
  induction k with
  | zero => rwa [vertical_zero]
  | succ k ih =>
    let ev := ContinuousLinearMap.apply ℝ ℝ ((0,1) : P × ℝ)
    exact ((ev.analyticAt _).comp ih.fderiv).congr
      (ih.eventually_analyticAt.mono fun z hz => (vertical_succ hz.differentiableAt).symm)

theorem direction [FiniteDimensional ℝ P] (hf : AnalyticAt ℝ f 0)
    (hne : ¬ f =ᶠ[𝓝 0] 0) (hz : f 0 = 0) :
    ∃ (e : (P × ℝ) ≃L[ℝ] (P × ℝ)) (m : ℕ), 0 < m ∧
      (∀ k < m, vertical (f ∘ e) k 0 = 0) ∧ vertical (f ∘ e) m 0 ≠ 0 := by
  obtain ⟨e,he⟩ := WeierstrassCoordinates.vertical_germ hf hne
  let g := fun z : ℝ => f (e (0,z))
  have h₀ : e (0,0) = 0 := e.map_zero
  have hg : AnalyticAt ℝ g 0 := by
    rw [← h₀] at hf
    exact (hf.comp (e.analyticAt _)).comp (analyticAt_const.prod analyticAt_id)
  have hn : analyticOrderAt g 0 ≠ ⊤ := fun h => he (analyticOrderAt_eq_top.mp h)
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hn
  have hd := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg).mp hm.symm
  refine ⟨e,m,?_,hd⟩
  by_contra! h
  have hm : m = 0 := by omega
  simpa only [hm,iteratedDeriv_zero,g,h₀,hz,ne_eq,not_true_eq_false] using hd.2

/-- The order-m derivative has a nonzero limit and the preceding
derivative has limit zero. The latter becomes the new coordinate. -/
theorem contact (hm : 0 < m) {c : ℝ} (hc : c ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (hg : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 c))
    (hw : Tendsto (vertical f (m-1)) (l ×ˢ 𝓝 t) (𝓝 0)) :
    Nonempty (Coordinate l (vertical f (m-1)) t) := by
  let J : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have he : L c = (J : ℝ →L[ℝ] ℝ) := rfl
  have hA := ha.mono fun q hq => analytic_vertical hq (m-1)
  have hD : Tendsto (ds (vertical f (m-1))) (l ×ˢ 𝓝 t) (𝓝 (J : ℝ →L[ℝ] ℝ)) := by
    rw [← he]
    refine ((L.continuous.tendsto c).comp hg).congr' ?_
    filter_upwards [hA] with q hq
    refine ContinuousLinearMap.ext_ring ?_
    change vertical f m q * 1 = fderiv ℝ (vertical f (m-1)) q (0,1)
    rw [mul_one,← vertical_succ hq.differentiableAt,Nat.sub_add_cancel hm]
  exact coordinate J hA hD (hw.comp (tendsto_id.prodMk tendsto_const_nhds))

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Contact

section -- module Hilbert16.Elimination.Centred



/-!
# Centres of independent equations

The hypotheses concern an input filter and an independent state
neighbourhood. They imply the Taylor estimates on every segment
to the derivative centre, even with a moving input and state.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} {p : ι → P} {z y v : ι → ℝ}

theorem exists_contact (hm : 2 ≤ m) {g : ℝ} (hg : g ≠ 0)
    (ha : ∀ᶠ q in l ×ˢ 𝓝 t, AnalyticAt ℝ f q)
    (ht : Tendsto (vertical f m) (l ×ˢ 𝓝 t) (𝓝 g))
    (hl : ∀ j < m, Tendsto (vertical f j) (l ×ˢ 𝓝 t) (𝓝 0)) :
    Nonempty (Contact l f t m) := by
  obtain ⟨C⟩ := contact (by omega) hg ha ht (hl (m-1) (by omega))
  exact ⟨⟨C,hm,ha,g,hg,ht,hl⟩⟩

namespace Contact
variable (C : Contact l f t m)

end Contact
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Centred

section -- module Hilbert16.Elimination.Drop



/-!
# Multiplicity drop after a lifted rescaling (§8.89, step 5)

The rescaled point can have a different parameter and width
for every trial input. One needs the same limiting coefficient
ratios in the whole transverse germ. Values at only the hits
would not imply the drop.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Contact
variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} {l : Filter P} {s : Filter ι} {f : P × ℝ → ℝ}
  {t : ℝ} {m : ℕ} (C : Contact l f t m)

theorem divided_limit {p : ι → P} {r u : ι → ℝ} {v : ℝ} {c : ℕ → ℝ}
    (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 v))
    (hc : ∀ j < m-1, Tendsto (fun i => quotients m (C.coeff (p i)) (r i) j) s (𝓝 (c j))) :
    Tendsto (fun i => C.divided (p i) (r i) (u i)) s (𝓝 ((leading m C.g c).eval v)) := by
  have h₁ : Tendsto (fun i => r i * u i) s (𝓝 0) := by simpa only [zero_mul] using hr.mul hu
  have h₂ := hp.prodMk h₁
  let D := C.along hp (C.chart.limit.comp h₂)
  have he : Tendsto (fun i => D.w i / r i) s (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [hn,h₂.eventually C.chart.large] with i hi hj
    change u i = vertical f (m-1) (C.chart.restore (p i,r i*u i)) / r i
    rw [C.chart.apply_restore hj,mul_div_cancel_left₀ _ hi]
  exact D.rescale hc he

/-- Germ identification by a common limiting polynomial on the
transverse line. No differentiation of the error is needed. -/
theorem order_drop [s.NeBot] {p : ℝ → ι → P} {r : ℝ → ι → ℝ} {c : ℕ → ℝ}
    {G : ℝ → ℝ} {u κ : ℝ} (hk : 0 < κ)
    (hH : ∀ᶠ i in s, κ ≤ C.H (p u i) / (r u i)^(2*m.factorial))
    (h : ∀ᶠ v in 𝓝 u, Tendsto (p v) s l ∧ Tendsto (r v) s (𝓝 0) ∧
      (∀ᶠ i in s, r v i ≠ 0) ∧
      (∀ j < m-1, Tendsto (fun i => quotients m (C.coeff (p v i)) (r v i) j) s (𝓝 (c j))) ∧
      Tendsto (fun i => C.divided (p v i) (r v i) v) s (𝓝 (G v))) :
    analyticOrderAt G u < (m : ℕ∞) := by
  have hc := survives h.self_of_nhds.2.2.2.1 hk hH
  have he : G =ᶠ[𝓝 u] fun v => (leading m C.g c).eval v := by
    filter_upwards [h] with v hv
    exact tendsto_nhds_unique hv.2.2.2.2
      (C.divided_limit hv.1 hv.2.1 hv.2.2.1 tendsto_const_nhds hv.2.2.2.1)
  rw [analyticOrderAt_congr he]
  exact leading_order C.nonzero hc u

/-- A lower mass bound, upper mass bound and convergent vertical
limits suffice if the chart is a product over the centre. -/
theorem product_drop {p : ℕ → P} {r : ℕ → ℝ} {G : ℝ → ℝ} {u κ B : ℝ}
    (hp : Tendsto p atTop l) (hr : Tendsto r atTop (𝓝 0)) (hk : 0 < κ)
    (hH : ∀ᶠ i in atTop, κ ≤ C.H (p i) / (r i)^(2*m.factorial) ∧
      C.H (p i) / (r i)^(2*m.factorial) ≤ B)
    (h : ∀ᶠ v in 𝓝 u, Tendsto (fun i => C.divided (p i) (r i) v) atTop (𝓝 (G v))) :
    analyticOrderAt G u < (m : ℕ∞) := by
  obtain ⟨φ,c,hi,hc⟩ := quotients_subseq (hH.mono fun _ h => h.2)
  have hm := hi.tendsto_atTop
  have ha := hm.eventually (hH.mono fun _ h => h.1)
  have hn : ∀ᶠ i in atTop, r (φ i) ≠ 0 := by
    filter_upwards [ha] with i hh he
    rw [he,zero_pow (by positivity),div_zero] at hh
    exact hk.not_ge hh
  apply C.order_drop (p := fun _ => p ∘ φ) (r := fun _ => r ∘ φ) (c := c) hk ha
  exact h.mono fun _ hv => ⟨hp.comp hm,hr.comp hm,hn,hc,hv.comp hm⟩

end Hilbert16.Elimination.Contact
end
end -- module Hilbert16.Elimination.Drop

section -- module Hilbert16.Elimination.Box



/-!
# Independent coordinates of an elimination chart

The ambient state keeps a nontrivial block of free coordinates.
The ranks of only the bounded ordinary coordinates enter the
induction. Comparisons can be made relative to any filter that
contains the sequence of free inputs eventually.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination

namespace Box
variable (B : Box)

variable {B} {F G : B.Scalar}

theorem Isolated.sub (h : B.Isolated F) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    (B.sub σ hσ).Isolated F := hσ.tendsto_atTop.eventually h

theorem Isolated.transfer (h : B.Isolated F) (h' : B.SameZeros F G) : B.Isolated G := by
  filter_upwards [h,h'] with i hi he
  exact ⟨he.self_of_nhds.mp hi.1,(hi.2.and he).mono fun _ hj hg => hj.1 (hj.2.mpr hg)⟩

theorem Identical.not_isolated (h : B.Identical F) : ¬ B.Isolated F := by
  intro hi
  obtain ⟨i,hz,hh⟩ := (h.and hi).exists
  have h₀ : ∀ᶠ w in 𝓝[≠] (B.atHit i), w = B.atHit i :=
    ((hh.2.and hz).mono fun _ hw => hw.1 hw.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨_,he,hn⟩ := (h₀.and self_mem_nhdsWithin).exists
  exact hn he

end Box

@[simp] theorem axial_zero {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) (v b : E) :
    axial f 0 v b = f b := by simp [axial]

namespace Box
variable (B : Box)

variable {B} {F : B.Scalar} {g : B.Y → ℝ}

theorem Limits.values (h : B.Limits F g) : Tendsto F B.ranges (𝓝 (g B.b)) := by
  simpa only [axial_zero,Prod.mk.eta] using h.jets 0 0

theorem Limits.zero (h : B.Limits F g) (he : B.Isolated F) : g B.b = 0 :=
  tendsto_nhds_unique (h.values.comp B.hits)
    (tendsto_const_nhds.congr' (he.mono fun _ hi => hi.1.symm))

end Box
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Box

section -- module Hilbert16.Elimination.Detection



/-!
# Detection of order by real targets (§§8.50, 8.67)

If every ordinary target has limit zero, a leading factor
bounded away from zero would force its leading coefficient
germ to vanish. It is essential to vary the target.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

variable {B} {F : B.Scalar}

/-- Shrink the ordinary neighbourhood once for any single
event on the product filter. -/
theorem ordinary_near {p : B.X × B.Y → Prop} (h : ∀ᶠ q in B.ranges, p q) :
    ∀ᶠ y in 𝓝 B.b, ∀ᶠ q in B.free ×ˢ 𝓝 y, p q := by
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp h
  filter_upwards [eventually_eventually_nhds.mpr hV] with y hy
  exact mem_of_superset (prod_mem_prod hU hy) he

theorem Leading.alternative (L : B.Leading F) : B.Small F ∨ B.Away F := by
  have hf := ordinary_near L.factors
  rcases L.order with h | h
  · left
    filter_upwards [h,hf,L.limit] with y hy hf hl
    have ht := (hy.mul hl).congr' (hf.mono fun _ h => h.symm)
    simpa only [zero_mul] using ht
  right
  have he : ∃ᶠ y in 𝓝 B.b, L.coeff y ≠ 0 := not_eventually.mp L.nonzero
  refine (he.and_eventually (h.and (hf.and L.limit))).mono ?_
  rintro y ⟨hy,⟨r,hr,hm⟩,hf,hl⟩
  have hc := abs_pos.mpr hy
  refine ⟨r * (|L.coeff y| / 2),mul_pos hr (half_pos hc),?_⟩
  filter_upwards [hm,hf,hl.abs.eventually (eventually_ge_nhds (half_lt_self hc))] with q hm he hc'
  rw [he,abs_mul]
  exact mul_le_mul hm hc' (half_pos hc).le (abs_nonneg _)

theorem Small.targets (h : B.Small F) : B.VanishesAtTargets F :=
  h.mono fun _ hy => hy.comp (B.hx.prodMk tendsto_const_nhds)

theorem VanishesAtTargets.not_away (h : B.VanishesAtTargets F) : ¬ B.Away F := by
  intro ha
  obtain ⟨y,⟨c,hc,he⟩,hy⟩ := (ha.and_eventually h).exists
  have hv := (B.hx.prodMk tendsto_const_nhds).eventually he
  have hn := ge_of_tendsto hy.abs hv
  rw [abs_zero] at hn
  exact hc.not_ge hn

theorem Resolved.alternative (h : B.Resolved F) : B.Small F ∨ B.Away F := by
  rcases h with h | ⟨⟨L⟩⟩
  · exact Or.inl h
  exact L.alternative

theorem Resolved.small (h : B.Resolved F) (ht : B.VanishesAtTargets F) : B.Small F :=
  h.alternative.resolve_right ht.not_away

end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Detection

section -- module Hilbert16.Elimination.SmallDerivative



/-!
# Testing one more ordinary derivative

A uniform lower bound for the magnitude of a derivative on a
fixed short line segment contradicts convergence to zero at
both endpoints. This avoids assuming a uniform complex radius.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F G : B.Scalar}

theorem shift_deriv {x : B.X} {v y : B.Y} {s : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (x,y + s • v + t • v)) (G (x,y + s • v)) 0) :
    HasDerivAt (fun t : ℝ => F (x,y + t • v)) (G (x,y + s • v)) s := by
  rw [← sub_self s] at h
  have hd := h.comp (h := fun t => t - s) s ((hasDerivAt_id s).sub_const s)
  have he (t : ℝ) : y + s • v + (t-s) • v = y + t • v := by
    rw [add_assoc,← add_smul,add_sub_cancel]
  simpa only [comp_def,id_eq,mul_one,he] using hd

theorem Along.not_away {v : B.Y} (h : Along F G v) (hf : B.VanishesAtTargets F) :
    ¬ B.Away G := by
  intro hG
  have hh := (ordinary_near h).and (eventually_eventually_nhds.mpr hf)
  obtain ⟨y,⟨c,hc,he⟩,ha,hf⟩ := (hG.and_eventually hh).exists
  obtain ⟨U,hU,V,hV,he⟩ := mem_prod_iff.mp (ha.and he)
  let p := fun t : ℝ => y + t • v
  have hp : Tendsto p (𝓝 0) (𝓝 y) := by
    have hp : Continuous p := by unfold p; fun_prop
    simpa [p] using hp.tendsto 0
  have hnear := hp.eventually ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hf)
  obtain ⟨a,b,hb,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let d := b/2
  have hd : 0 < d := half_pos hb.2
  have hq (t : ℝ) (ht : t ∈ Icc 0 d) :
      p t ∈ V ∧ Tendsto (fun i => F (B.x i,p t)) atTop (𝓝 0) :=
    hi ⟨hb.1.trans_le ht.1,ht.2.trans_lt (half_lt_self hb.2)⟩
  let u := fun i t => F (B.x i,p t)
  have hm : ∀ᶠ i in atTop, c ≤ |(u i d - u i 0)/(d-0)| := by
    filter_upwards [B.hx.eventually hU] with i hi
    have hh (t : ℝ) (ht : t ∈ Icc 0 d) :
        HasDerivAt (u i) (G (B.x i,p t)) t ∧ c ≤ |G (B.x i,p t)| := by
      have hh := he (show (B.x i,p t) ∈ U ×ˢ V from ⟨hi,(hq t ht).1⟩)
      exact ⟨shift_deriv hh.1,hh.2⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (u i) (fun t => G (B.x i,p t)) hd
      (fun t ht => (hh _ ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hh _ (Ioo_subset_Icc_self ht)).1)
    rw [← he]
    exact (hh _ (Ioo_subset_Icc_self ht)).2
  have h₁ := (hq d ⟨hd.le,le_rfl⟩).2
  have h₂ := (hq 0 ⟨le_rfl,hd.le⟩).2
  have hn := ge_of_tendsto (((h₁.sub h₂).div_const (d-0)).abs) hm
  simp only [sub_self,zero_div,abs_zero] at hn
  exact hc.not_ge hn

theorem Along.small {v : B.Y} (h : Along F G v) (hf : B.Small F) (hg : B.Resolved G) : B.Small G :=
  hg.alternative.resolve_right (h.not_away hf.targets)

end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.SmallDerivative

section -- module Hilbert16.Elimination.Ordinary



/-!
# Identifying the ordinary derivative limits (§8.67)

A leading-term dichotomy for each unnormalized derivative of
the residual suffices. The real mean value theorem identifies
the derivatives of the limiting ordinary equation.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {b : E}

theorem axial_analytic (hf : AnalyticAt ℝ f b) (k : ℕ) (v : E) :
    AnalyticAt ℝ (axial f k v) b := by
  let K := fun q : E × ℝ => f (q.1 + q.2 • v)
  have h : AnalyticAt ℝ K (b,0) :=
    hf.comp_of_eq (analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)) (by simp)
  exact (analytic_vertical h k).comp (f := fun x => (x,(0:ℝ))) (analyticAt_id.prod analyticAt_const)

theorem axial_shift (f : E → ℝ) (k : ℕ) (v b : E) :
    (fun t : ℝ => axial f k v (b + t • v)) = iteratedDeriv k (fun z => f (b + z • v)) := by
  funext t
  unfold axial
  simp_rw [add_assoc,← add_smul]
  rw [iteratedDeriv_comp_const_add (f := fun z : ℝ => f (b + z • v))]
  simp

theorem axial_deriv (hf : AnalyticAt ℝ f b) (k : ℕ) (v : E) :
    HasDerivAt (fun t : ℝ => axial f k v (b + t • v)) (axial f (k+1) v b) 0 := by
  have h : AnalyticAt ℝ (fun z : ℝ => f (b + z • v)) 0 :=
    hf.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)
  rw [axial_shift,axial,iteratedDeriv_succ]
  exact (analytic_derivative h k).differentiableAt.hasDerivAt

namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}

@[simp] theorem residual_zero (F : B.Scalar) (g : B.Y → ℝ) (v : B.Y) :
    residual F g 0 v = fun q => F q - g q.2 := by ext q; simp [residual]

theorem residual_along (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (k : ℕ) (v : B.Y) : Along (residual F g k v) (residual F g (k+1) v) v := by
  have h : ∀ᶠ w in B.ranges, AnalyticAt ℝ g w.2 := tendsto_snd.eventually hg.eventually_analyticAt
  filter_upwards [hF,h] with w hw hg
  have hf : AnalyticAt ℝ (fun y => F (w.1,y)) w.2 := hw.comp (analyticAt_const.prod analyticAt_id)
  exact (axial_deriv hf k v).sub (axial_deriv hg k v)

theorem small_jets_of_targets (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)))
    (h : ∀ k v, B.Resolved (residual F g k v)) (v : B.Y) (k : ℕ) : B.Small (residual F g k v) := by
  induction k with
  | zero =>
    apply (h 0 v).small
    rw [residual_zero]
    filter_upwards [ht] with y hy
    simpa only [sub_self] using hy.sub_const (g y)
  | succ k ih => exact (residual_along hF hg k v).small ih (h (k+1) v)

theorem limits_of_targets (hF : ∀ᶠ w in B.ranges, AnalyticAt ℝ F w) (hg : AnalyticAt ℝ g B.b)
    (ht : ∀ᶠ y in 𝓝 B.b, Tendsto (fun i => F (B.x i,y)) atTop (𝓝 (g y)))
    (h : ∀ k v, B.Resolved (residual F g k v)) : B.Limits F g := by
  refine ⟨hF,hg,fun k v => ?_⟩
  have ha := (small_jets_of_targets hF hg ht h v k).self_of_nhds
  have hb : Tendsto (fun q => axial g k v q.2) B.ranges (𝓝 (axial g k v B.b)) :=
    (axial_analytic hg k v).continuousAt.tendsto.comp tendsto_snd
  simpa only [ranges,residual,sub_add_cancel,zero_add] using ha.add hb

end Box
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Ordinary

section -- module Hilbert16.Elimination.Axis



/-!
# Splitting off one ordinary direction

A product of the free filter with the neighbourhood filter in
the remaining ordinary directions serves as the input filter
of the regular inverse.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box

namespace Axis
variable {B : Box} (A : B.Axis) {F : B.Scalar} {g : B.Y → ℝ}

theorem dim : A.rest.dim + 1 = B.dim := by
  have h := A.e.toLinearEquiv.finrank_eq
  rwa [Module.finrank_prod,Module.finrank_self] at h

theorem put_limit : Tendsto A.put (A.rest.ranges ×ˢ 𝓝 A.t) B.ranges := by
  have h : Tendsto (fun w : (B.X × A.E) × ℝ => (w.1.2,w.2))
      (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 (A.b,A.t)) :=
    (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
  have he : A.read (A.b,A.t) = B.b := A.read_coords _
  have hc : Continuous A.read := continuous_const.add A.e.continuous
  have h₂ := (hc.tendsto _).comp h
  rw [he] at h₂
  exact (tendsto_fst.comp tendsto_fst).prodMk h₂

theorem isolated (h : B.Isolated F) :
    ∀ᶠ i in atTop, (A.rest.atHit i,A.z i) ∈ isolatedZeros (A.field F) := by
  filter_upwards [h] with i hi
  have he : A.put (A.rest.atHit i,A.z i) = B.atHit i := Prod.ext rfl (A.read_coords _)
  rw [← he] at hi
  exact Continuation.lift_isolated (A.analytic _).continuousAt hi.1
    (Eventually.of_forall fun _ hv => ⟨hv,fun h => A.injective h⟩) hi

theorem axial_vertical (f : B.Y → ℝ) (p : A.E) (t : ℝ) (k : ℕ) :
    axial f k (A.e (0,1)) (A.read (p,t)) = jet (fun z => f (A.read (p,z))) t k := by
  have he (z : ℝ) : A.read (p,t) + z • A.e (0,1) = A.read (p,t+z) := by
    unfold read
    rw [← map_smul,add_assoc,← map_add]
    simp
  unfold axial jet
  simp_rw [he]
  rw [iteratedDeriv_comp_const_add (f := fun z => f (A.read (p,z)))]
  simp

theorem vertical_limit (h : B.Limits F g) (k : ℕ) :
    Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 (jet (A.profile g) A.t k)) := by
  have he : axial g k (A.e (0,1)) B.b = jet (A.profile g) A.t k := by
    rw [← A.read_coords B.b]
    exact A.axial_vertical _ _ _ _
  rw [← he]
  refine ((h.jets k (A.e (0,1))).comp A.put_limit).congr' ?_
  exact Eventually.of_forall fun w => A.axial_vertical (fun y => F (w.1.1,y)) w.1.2 w.2 k

theorem analytic_profile (h : AnalyticAt ℝ g B.b) : AnalyticAt ℝ (A.profile g) A.t := by
  have he : A.read (A.b,A.t) = B.b := A.read_coords _
  have ha : AnalyticAt ℝ (fun t => A.read (A.b,t)) A.t :=
    analyticAt_const.add ((A.e.analyticAt _).comp (analyticAt_const.prod analyticAt_id))
  exact h.comp_of_eq ha he

end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Axis

section -- module Hilbert16.Elimination.Directional



/-!
# Contact order of the ordinary limiting germ

The case of no ordinary coordinates and that of a regular
ordinary equation are impossible for sequences of isolated zeros.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ} {A : B.Axis} {m : ℕ}

theorem Limits.direction_of_zero (h : B.Limits F g) (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (hz : g B.b = 0) : ∃ A : B.Axis, ∃ m : ℕ, A.Order g m := by
  cases hd : B.dim with
  | zero =>
    have : Subsingleton B.Y := Module.finrank_zero_iff.mp hd
    exact (hn (Eventually.of_forall fun v => (congrArg g (Subsingleton.elim v B.b)).trans hz)).elim
  | succ n =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] B.Y := ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℝ B.Y = n+1 at hd
      rw [Module.finrank_prod,hd]; simp)
    let u := fun v => B.b + e v
    have he : u 0 = B.b := by simp [u]
    have ha : AnalyticAt ℝ (g ∘ u) 0 :=
      h.ordinary.comp_of_eq (analyticAt_const.add (e.analyticAt _)) he
    have ht : Tendsto (fun y => e.symm (y-B.b)) (𝓝 B.b) (𝓝 0) := by
      have hc : Continuous (fun y => e.symm (y-B.b)) := by fun_prop
      simpa only [sub_self,map_zero] using hc.tendsto B.b
    have hh : ¬ g ∘ u =ᶠ[𝓝 0] 0 := by
      intro hh
      apply hn
      filter_upwards [ht.eventually hh] with y hy
      simpa [u] using hy
    obtain ⟨v,m,_,hl,hr⟩ := Elimination.direction ha hh (by simp [he,hz])
    let A : B.Axis := ⟨_,v.trans e,B.b⟩
    have h₀ : A.coords B.b = 0 := by simp [Axis.coords,A]
    have ht : A.t = 0 := congrArg Prod.snd h₀
    have hb : A.b = 0 := congrArg Prod.fst h₀
    refine ⟨A,m,(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (A.analytic_profile h.ordinary)).mpr ?_⟩
    unfold Axis.profile
    rw [ht,hb]
    exact ⟨hl,hr⟩

theorem Limits.direction (h : B.Limits F g) (hn : ¬ g =ᶠ[𝓝 B.b] 0)
    (hi : B.Isolated F) : ∃ A : B.Axis, ∃ m : ℕ, A.Order g m :=
  h.direction_of_zero hn (h.zero hi)

namespace Axis

theorem analytic_field (A : B.Axis) (h : B.Limits F g) :
    ∀ᶠ z in A.rest.ranges ×ˢ 𝓝 A.t, AnalyticAt ℝ (A.field F) z :=
  (A.put_limit.eventually h.analytic).mono fun z hz => hz.comp (A.analytic z)

theorem Order.data (ho : A.Order g m) (h : B.Limits F g) :
    jet (A.profile g) A.t m ≠ 0 ∧
      ∀ k < m, Tendsto (vertical (A.field F) k) (A.rest.ranges ×ˢ 𝓝 A.t) (𝓝 0) := by
  obtain ⟨hl,ht⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (A.analytic_profile h.ordinary)).mp ho
  refine ⟨ht,fun j hj => ?_⟩
  have hv := A.vertical_limit h j
  rwa [jet,hl _ hj] at hv

theorem Order.contacts (ho : A.Order g m) (h : B.Limits F g) (hm : 2 ≤ m) :
    Nonempty (A.Contacts F m) :=
  exists_contact hm (ho.data h).1 (A.analytic_field h) (A.vertical_limit h m) (ho.data h).2

theorem Order.two_le (ho : A.Order g m) (h : B.Limits F g) (hi : B.Isolated F) : 2 ≤ m := by
  obtain ⟨ht,hl⟩ := ho.data h
  by_contra! hn
  interval_cases m
  · apply ht
    rw [jet,iteratedDeriv_zero,profile,show (A.b,A.t) = A.coords B.b from rfl,read_coords]
    exact h.zero hi
  · have hc := Elimination.contact one_pos ht (A.analytic_field h) (A.vertical_limit h 1)
      (hl 0 one_pos)
    rw [Nat.sub_self,vertical_zero] at hc
    obtain ⟨C⟩ := hc
    let H := A.field F ∘ C.centre
    have hv := A.isolated hi
    have hz : Tendsto (fun i => A.field F (A.rest.atHit i,A.z i)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hv.mono fun _ hi => hi.1.symm)
    have he := C.anchor A.rest.hits A.z_limit hz
    have hh : A.rest.Isolated H := by
      filter_upwards [hv,he] with i hi he
      rw [hi.1] at he
      exact C.isolated_centre he.1 (show C.restore (A.rest.atHit i,0) ∈ _ by rwa [he.2])
    apply Identical.not_isolated _ hh
    filter_upwards [he,hv] with i he hi
    rw [hi.1] at he
    have hc : ContinuousAt (fun u : B.X × A.E => (u,(0:ℝ))) (A.rest.atHit i) :=
      continuousAt_id.prodMk continuousAt_const
    exact (hc.eventually (C.box.openSet.eventually_mem he.1)).mono fun _ hu => C.apply_restore hu

end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Directional

section -- module Hilbert16.Elimination.Alternatives



/-! Exact centre restriction or quantitative visibility (§8.89, step 4). -/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ}

theorem centre_sub (C : A.Contacts F m) (hi : B.Isolated F) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hw : ∀ i, A.w F m (σ i) = 0) : (A.rest.sub σ hσ).Isolated (restrict C) := by
  have he := C.chart.anchor A.rest.hits A.z_limit (w_limit C)
  filter_upwards [hσ.tendsto_atTop.eventually he,hσ.tendsto_atTop.eventually (A.isolated hi)] with i he hi
  have hv : vertical (A.field F) (m-1) (A.rest.atHit (σ i),A.z (σ i)) = 0 := hw _
  rw [hv] at he
  exact C.chart.isolated_centre he.1
    (show C.chart.restore (A.rest.atHit (σ i),0) ∈ _ by rwa [he.2])

theorem alternatives (C : A.Contacts F m) (hi : B.Isolated F) :
    (∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), (∀ i, A.w F m (σ i) = 0) ∧
      (A.rest.sub σ hσ).Isolated (restrict C)) ∨ Transverse C := by
  by_cases hn : ∀ᶠ i in atTop, A.w F m i ≠ 0
  · right
    let D := C.along A.rest.hits A.z_limit
    have hz : ∀ᶠ i in atTop, D.field i = 0 ∧ D.w i ≠ 0 :=
      ((A.isolated hi).mono fun _ hi => hi.1).and hn
    obtain ⟨δ,κ,_,hk,he⟩ := D.visible hz
    exact ⟨κ,hk,hn.and (he.mono fun _ h => h.2)⟩
  left
  obtain ⟨σ,hσ,hs⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have hw : ∀ i, A.w F m (σ i) = 0 := fun i => not_ne_iff.mp (hs i)
  exact ⟨σ,hσ,hw,centre_sub C hi hσ hw⟩

theorem Transverse.positive {C : A.Contacts F m} (h : Transverse C) :
    ∀ᶠ i in atTop, 0 < C.H (A.rest.atHit i) := by
  obtain ⟨κ,hk,h⟩ := h
  exact h.mono fun _ hi => (mul_pos hk (pow_pos (abs_pos.mpr hi.1) _)).trans_le hi.2

end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Elimination.Alternatives

section -- module Hilbert16.Elimination.Floor



/-!
# Floors of Definition 8.1

Positive integer powers are cofinal among all real powers at
zero. Using one extra power absorbs any fixed constant.
-/

noncomputable section
open Filter Set Topology Function
namespace Hilbert16.Elimination

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E]

namespace Floor
variable (D : Floor l) {f : ι → E}

theorem valid : ∀ᶠ i in l, 0 < D.r i ∧ D.r i ≤ 1 :=
  D.pos.and (D.zero.eventually (eventually_le_nhds zero_lt_one))

variable {D}

theorem Negligible.littleO (h : D.Negligible f) (N : ℝ) :
    Asymptotics.IsLittleO l f (fun i => D.r i ^ N) := by
  obtain ⟨n,hn⟩ := exists_nat_gt N
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  filter_upwards [D.valid,h (n+1),D.zero.eventually (eventually_le_nhds hc)] with i hi h₁ h₂
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hi.1 _)]
  rw [pow_succ'] at h₁
  refine h₁.trans (mul_le_mul h₂ ?_ (pow_nonneg hi.1.le _) hc.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le

theorem negligible_iff : D.Negligible f ↔
    ∀ N : ℝ, 0 < N → Asymptotics.IsLittleO l f (fun i => D.r i ^ N) := by
  refine ⟨fun h n _ => h.littleO n,fun h n => ?_⟩
  have h₁ := (h ((n+1:ℕ):ℝ) (by positivity)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h₁,D.valid] with i h₁ hi
  rw [one_mul,Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hi.1.le _)] at h₁
  exact h₁.trans (pow_le_pow_of_le_one hi.1.le hi.2 (by omega))

theorem visible_iff : D.Visible f ↔ ∃ c N : ℝ, 0 < c ∧ 0 < N ∧ ∀ᶠ i in l, c * D.r i ^ N ≤ ‖f i‖ := by
  constructor
  · rintro ⟨n,c,hc,h⟩
    refine ⟨c,(n+1:ℕ),hc,by positivity,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.1.le hi.2 (by omega)) hc.le).trans hv
  · rintro ⟨c,N,hc,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt N
    refine ⟨n,c,hc,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [← Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le) hc.le).trans hv

theorem moderate_iff : D.Moderate f ↔ ∃ c N : ℝ, 0 < c ∧ 0 < N ∧ ∀ᶠ i in l, ‖f i‖ ≤ c * D.r i ^ (-N) := by
  constructor
  · rintro ⟨n,c,hc,h⟩
    refine ⟨c,(n+1:ℕ),hc,by positivity,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_neg hi.1.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (pow_pos hi.1 _)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi.1.le hi.2 (by omega)) (norm_nonneg _)).trans hv
  · rintro ⟨c,N,hc,_,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt N
    refine ⟨n,c,hc,?_⟩
    filter_upwards [D.valid,h] with i hi hv
    rw [Real.rpow_neg hi.1.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hi.1 _)] at hv
    rw [← Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le)
      (norm_nonneg _)).trans hv

theorem Visible.not_negligible [l.NeBot] (h : D.Visible f) : ¬D.Negligible f := by
  rintro hn
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (D.pos.and (h.and ((hn (n+1)).and
    (D.zero.eventually (eventually_lt_nhds hc))))).exists
  rw [pow_succ'] at h₃
  exact (mul_lt_mul_of_pos_right h₄ (pow_pos h₁ n)).not_ge (h₂.trans h₃)

end Floor
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Floor

section -- module Hilbert16.Elimination.Lift



/-!
# Exact hits and independent comparison points (§8.89, step 5)

The inversion used to hit the anchors can move the input points.
The comparison at a fixed transverse coordinate uses reference
inputs and does not move the ordinary centre with that coordinate.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box

variable {X Y : Type} [TopologicalSpace X] [Zero Y]

theorem Lift.isolated {D : Box} {G : D.Scalar} {F : X → Y} {x : ℕ → X}
    (L : D.Lift G F x) (h : ∀ᶠ i in atTop, x i ∈ isolatedZeros F) : D.Isolated G := by
  filter_upwards [L.inc.tendsto_atTop.eventually h,L.hit,L.cont,L.germ] with i hi hx hc he
  rw [← hx] at hi
  exact Continuation.lift_isolated hc (he.self_of_nhds.1.mpr hi.1)
    (he.mono fun _ he hz => ⟨he.1.mp hz,he.2 hz⟩) hi

namespace Axis
variable {B D : Box} {F : B.Scalar} {G : D.Scalar} {g : D.Y → ℝ}
  {A : B.Axis} {E : D.Axis} {m : ℕ} {C : A.Contacts F m}

theorem Transverse.visible (h : Transverse C) : h.floor.Visible (C.H ∘ A.rest.atHit) := by
  obtain ⟨κ,hκ,he⟩ := show Transverse C from h
  exact ⟨_,κ,hκ,he.mono fun _ hi => hi.2.trans (le_abs_self _)⟩

theorem Comparison.drop (L : Comparison C E G g) : ∃ k < m, E.Order g k := by
  have h : analyticOrderAt (E.profile g) E.t < (m : ℕ∞) := by
    refine C.product_drop L.large L.small L.positive L.mass ?_
    filter_upwards [L.limit,L.error] with v hv he
    simpa only [sub_sub_cancel,sub_zero] using hv.sub he
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
  rw [← hk,ENat.natCast_lt_natCast] at h
  exact ⟨k,h,hk.symm⟩

end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Lift

section -- module Hilbert16.Elimination.Descent



/-!
# Exact elimination for isolated zeros (§§8.89, 8.93)

There are two classes of scalar fields. The first admits leading
normalization and the second admits regular coordinate changes.
The width and comparison for a visible centre are inputs. The
directional multiplicity drop and termination are conclusions.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Box

namespace Calculus
variable (K : Calculus)

/-- The outer induction decreases the ordinary dimension. The inner
induction may revisit the same dimension, but only with a smaller
directional order. -/
theorem exact (B : Box) (F : B.Scalar) (h : K.eligible B F) : ¬ B.Isolated F := by
  suffices H : ∀ n (B : Box), B.dim ≤ n → ∀ F, K.eligible B F → ¬ B.Isolated F from
    H B.dim B le_rfl F h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H : ∀ (m : ℕ) (D : Box), D.dim ≤ n → ∀ (G : D.Scalar) (g : D.Y → ℝ) (A : D.Axis),
        K.normalized D G → D.Limits G g → A.Order g m → ¬ D.Isolated G := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih' =>
        intro D hd G g A hn hl ho hi
        have hm := ho.two_le hl hi
        obtain ⟨C,hc,hv⟩ := K.operations D G hn g A m hl ho hm (ho.contacts hl hm)
        rcases Axis.alternatives C hi with ⟨σ,hs,hw,hbad⟩ | ht
        · have hdim : A.rest.dim < n := by have := A.dim; omega
          exact ih _ hdim (A.rest.sub σ hs) le_rfl _ (hc σ hs hw) hbad
        obtain ⟨D',E,G',g',hd',hn',⟨L⟩,hl',⟨cmp⟩⟩ := hv ht
        obtain ⟨k,hk,ho'⟩ := cmp.drop
        exact ih' k hk D' (hd'.trans hd) G' g' E hn' hl' ho' (L.isolated hi)
    intro D hd G he hi
    obtain ⟨σ,hs,h⟩ := K.first D G he
    have hz := hi.sub hs
    rcases h with he | ⟨G',g',hn,hsame,hl,hg⟩
    · exact he.not_isolated hz
    have hi' := hz.transfer hsame
    obtain ⟨A,m,ho⟩ := hl.direction hg hi'
    exact H m (D.sub σ hs) hd G' g' A hn hl ho hi'

end Calculus
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Descent

section -- module Hilbert16.Flags.Promotion



/-!
# Promotion without losing old free coordinates

The promoted ordinary coordinate remains an auxiliary coordinate
subject to one graph equation. Only the residual of its negative
logarithm can start a new chain. Saturation leaves all old free
scales untouched.
-/

open Filter Asymptotics Set Function
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags

variable {α : Type*} {l k : Filter α} {x d t : α → ℝ}

theorem Requires.sameHeight (hr : Requires l d x) (hd : Tendsto d l atTop)
    (hx : Tendsto x l atTop) : SameHeight l d x := by
  have hh := hr.2.trans_isLittleO (log_littleO hx)
  refine ⟨⟨1,?_⟩,hr.1⟩
  filter_upwards [eventually_lt hh hx,hd.eventually_gt_atTop 0] with a ha hp
  exact (Real.log_le_iff_le_exp hp).mp ha.le

theorem negative_log_grows (ht : Tendsto t l (𝓝 0)) (hn : ∀ᶠ a in l, t a ≠ 0) :
    Tendsto (-log t) l atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hn⟩))

namespace Frame

variable {f g : Frame α}

theorem Valid.mono (hf : f.Valid l) (hk : k ≤ l) : f.Valid k := by
  refine ⟨⟨fun z hz => (hf.scales.grows z hz).mono_left hk,
    fun x hx y hy hne => (hf.scales.order x hx y hy hne).imp (·.mono hk) (·.mono hk)⟩,
    hf.dep,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨c,hc⟩ := hf.ordinary z hz
    exact ⟨c,hc.mono_left hk⟩
  refine Submodule.span_mono ?_ (hf.triangular z hz)
  rintro y ((⟨hy,hs⟩ | hy) | hy)
  · exact .inl (.inl ⟨hy,hs.mono hk⟩)
  · exact .inl (.inr hy)
  exact .inr hy

theorem Saturated.heightMono [k.NeBot] (hs : f.Saturated l) (hd : f.HeightOrder l) (hf : f.Valid l)
    (hk : k ≤ l) : f.Saturated k := by
  have he : ∀ x ∈ f.scales, ∀ y ∈ f.scales, Below k x y → Below l x y := by
    rintro x hx y hy ⟨n,hn⟩
    rcases hd x hx y hy n with h | h
    · exact h
    obtain ⟨a,ha,ha'⟩ := (hn.and (h.filter_mono hk)).exists
    exact (ha.not_gt ha').elim
  intro d hd x hx hh
  have hd' := hf.dep hd
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact (hs d hd x hx ⟨he _ hd' _ hx' hh.1,he _ hx' _ hd' hh.2⟩).mono hk

theorem Saturated.mono [k.NeBot] (hs : f.Saturated l) (hd : f.Decided l) (hf : f.Valid l)
    (hk : k ≤ l) : f.Saturated k :=
  hs.heightMono hd.heightOrder hf hk

theorem Saturated.protected [l.NeBot] (hs : f.Saturated l) (hf : f.Valid l)
    (hd : d ∈ f.dependent) (hx : x ∈ f.free) : ¬ Requires l d x := by
  intro hr
  have h := hf.scales.grows d (hf.dep hd)
  have he := hs d hd x hx (hr.sameHeight h (hf.grows_free hx))
  exact not_littleO_self (grows_log h) (hr.2.trans_isLittleO he)

theorem Extends.coords (h : f.Extends g x) : f.coords ⊆ g.coords :=
  Finset.union_subset_union h.free h.ordinary

theorem Valid.add_coordinate {u : Ultrafilter α} (hf : f.Valid u) (x : α → ℝ) :
    ∃ g, g.Valid u ∧ g.dependent = f.dependent ∧ f.Extends g x := by
  obtain ⟨r,c,hc,hr,_,hr'⟩ := insert_coordinate u hf.scales x
  have he : ∃ g : Frame α, g.dependent = f.dependent ∧ f.scales ⊆ g.scales ∧
      f.ordinary ⊆ g.ordinary ∧ g.nodes = insert r f.nodes ∧
      g.coords ⊆ insert r f.coords ∧ Separated u g.scales ∧
      ∀ z ∈ g.ordinary, ∃ a, Tendsto z u (𝓝 a) := by
    rcases hr' with ⟨_,hs⟩ | ho
    · refine ⟨⟨insert r f.scales,f.dependent,f.ordinary⟩,rfl,Finset.subset_insert ..,
        Finset.Subset.refl _,by simp [nodes],?_,hs,hf.ordinary⟩
      simp only [coords,free,Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert]
      grind
    refine ⟨⟨f.scales,f.dependent,insert r f.ordinary⟩,rfl,Finset.Subset.refl _,
      Finset.subset_insert ..,by simp [nodes],by simp [coords,free],hf.scales,?_⟩
    simpa only [Finset.forall_mem_insert] using And.intro ho hf.ordinary
  obtain ⟨g,hd,hs,ho,hn,hcn,hsep,hord⟩ := he
  have hv : g.Valid u := by
    refine ⟨hsep,hd ▸ hf.dep.trans hs,hord,fun y hy => ?_⟩
    refine Submodule.span_mono ?_ (hf.triangular y (hd ▸ hy))
    rintro z ((⟨hz,he⟩ | hz) | hz)
    · exact .inl (.inl ⟨hs hz,he⟩)
    · exact .inl (.inr (ho hz))
    exact .inr hz
  have hx : x-c • r ∈ Submodule.span ℝ (↑f.nodes : Set (α → ℝ)) :=
    Submodule.span_mono (fun _ hz => Finset.mem_union_left _ hz.1) hr
  have hfree : f.free ⊆ g.free := by
    simp only [free,hd]
    exact Finset.sdiff_subset_sdiff_left _ hs
  refine ⟨g,hv,hd,hfree,ho,hd.symm.subset,hs,
    (Finset.card_le_card hcn).trans (Finset.card_insert_le ..),?_,?_⟩
  · rw [hn]
    let P := Submodule.span ℝ (↑(insert r f.nodes) : Set (α → ℝ))
    have h : x-c • r ∈ P := Submodule.span_mono (Finset.subset_insert ..) hx
    exact sub_add_cancel x (c • r) ▸ P.add_mem h (P.smul_mem c (Submodule.subset_span
      (Finset.mem_insert_self ..)))
  intro P hnodes hpx _
  have hp := P.sub_mem hpx (Submodule.span_le.mpr hnodes hx)
  have hr : r ∈ P := by rcases hc with rfl | rfl <;> simpa using hp
  rw [hn,Finset.forall_mem_insert]
  exact ⟨hr,hnodes⟩

theorem Saturated.extend {u : Ultrafilter α} (hs : f.Saturated u) (hf : f.Valid u) (x : α → ℝ) :
    ∃ g, g.Valid u ∧ g.Saturated u ∧ f.Extends g x := by
  obtain ⟨b,hb,hd,he⟩ := hf.add_coordinate x
  obtain ⟨g,hg,hs',hdep⟩ := hb.saturate
  have hfree : f.free ⊆ g.free := by
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨hg.scales (he.scales (Finset.mem_sdiff.mp hy).1),fun h => ?_⟩
    obtain ⟨d,hd',hh⟩ := hdep y h
    exact hs.protected hf (hd ▸ hd') hy hh
  have hc : g.coords.card ≤ b.coords.card := by
    rw [hg.valid.coords_card,hb.coords_card]
    exact hg.card_le
  exact ⟨g,hg.valid,hs',hfree,he.ordinary.trans hg.ordinary,he.dependent.trans hg.dependent,
    he.scales.trans hg.scales,hc.trans he.count,
    Submodule.span_mono (Finset.union_subset_union hg.scales hg.ordinary) he.equation,
    fun P hp hx he' => hg.forward_substitute P (he.forward P hp hx
      (fun y hy => he' y (hg.dependent hy))) he'⟩

/-- The extension exists on one subsequence with all countable
height comparisons decided. -/
theorem extend_heights (a : ℕ → α) (x : α → ℝ) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.HeightOrder (map a atTop)) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g x ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l := by
  let u := Ultrafilter.of (map a atTop)
  have hu : (u:Filter α) ≤ map a atTop := Ultrafilter.of_le _
  obtain ⟨g,hg,hs,he⟩ := (hs.heightMono hd hf hu).extend (hf.mono hu) x
  obtain ⟨σ,hm,hv,hs⟩ := (hg.records.and (hs.records hg)).extract hu
  exact ⟨σ,g,hm,he,hv,hs inferInstance⟩

theorem extend_sequence (a : ℕ → α) (x : α → ℝ) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.Decided (map a atTop)) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g x ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l :=
  extend_heights a x hf hs hd.heightOrder

theorem Valid.escape [l.NeBot] (hg : g.Valid l) (hx : Tendsto x l atTop)
    (he : x ∈ Submodule.span ℝ (↑g.nodes : Set (α → ℝ))) :
    Nonempty (g.EscapeEquation l x) := by
  rw [nodes,Finset.coe_union,Submodule.span_union,Submodule.mem_sup] at he
  obtain ⟨s,hs,b,hb,he⟩ := he
  obtain ⟨c,_,hc⟩ := Submodule.mem_span_finset.mp hs
  rw [← hc] at he
  obtain ⟨e,hconv⟩ := tendsto_of_span hg.ordinary hb
  have hne : ∃ z ∈ g.scales, c z ≠ 0 := by
    by_contra! hn
    have hz : (∑ y ∈ g.scales, c y • y) = 0 :=
      Finset.sum_eq_zero (fun y hy => by rw [hn y hy,zero_smul])
    rw [hz,zero_add] at he
    exact not_tendsto_nhds_of_tendsto_atTop hx e (he ▸ hconv)
  obtain ⟨z,hz,hn,hl,hr⟩ := hg.scales.leading c b (isBigO_const_of_tendsto hconv one_ne_zero) hne
  rw [he] at hr
  exact ⟨⟨c,b,⟨z,hz⟩,positive_coefficient hx (hg.scales.grows z hz) hn hr,hl,hb,⟨e,hconv⟩,he.symm,hr⟩⟩

theorem EscapeEquation.graph (e : g.EscapeEquation l (-log t)) (a : α) (ha : t a ≠ 0) :
    |t a| = Real.exp (-(∑ y ∈ g.scales, e.coeff y * y a) - e.background a) := by
  have he := congrFun e.identity a
  simp only [Pi.neg_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  change -Real.log (t a) = _ at he
  rw [← Real.exp_log_eq_abs ha]
  congr 1
  linarith

/-- The scale and coordinate conclusions of Lemma 4.6.
The sign of the equation is recovered on either sign domain. -/
theorem promote_sequence (a : ℕ → α) (hf : f.Valid (map a atTop))
    (hs : f.Saturated (map a atTop)) (hd : f.Decided (map a atTop))
    (ht : Tendsto t (map a atTop) (𝓝 0)) (hn : ∀ᶠ x in map a atTop, t x ≠ 0) :
    ∃ (σ : ℕ → ℕ) (g : Frame α), StrictMono σ ∧ f.Extends g (-log t) ∧
      let l := map (a ∘ σ) atTop
      g.Valid l ∧ g.Saturated l ∧ g.Decided l ∧ Nonempty (g.EscapeEquation l (-log t)) := by
  obtain ⟨σ,g,hm,he,hv,hs,hd⟩ := extend_sequence a (-log t) hf hs hd
  have hk : map (a ∘ σ) atTop ≤ map a atTop := by rw [← map_map]; exact map_mono hm.tendsto_atTop
  exact ⟨σ,g,hm,he,hv,hs,hd,hv.escape ((negative_log_grows ht hn).mono_left hk) he.equation⟩

end Frame
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Promotion

section -- module Hilbert16.Elimination.Flag



/-!
# An initial elimination chart from a saturated flag (§14.24)

All ordinary directions of the ambient sequence are retained.
The product splitting is an isomorphism because the divergent
and convergent entries of a valid flag are disjoint.
-/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} {f g : Frame (ι → ℝ)}
  {l : Filter (ι → ℝ)} {n : ℕ}

theorem flagged_of_unbounded {i : ι} (h : ¬ BddAbove (range (fun j => |a j i|))) :
    Nonempty (Flagged a) := by
  obtain ⟨σ,f,g,hm,_,hi,_,hne,_,hr,hd,hs,hc,_⟩ := exists_saturated_chart a i h
  obtain ⟨n,⟨L⟩⟩ := hr.valid.layout hs hc (hne.mono hr.scales)
  exact ⟨⟨σ,hm,f,g,hi,hr,n,L,hd⟩⟩

namespace Flagged
variable (C : Flagged a)

theorem grows (j : ↥C.frame.free) : Tendsto (fun i => C.box.x i j) atTop atTop :=
  (C.layout.valid.grows_free j.2).comp tendsto_map

end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Flag

section -- module Hilbert16.Elimination.Initial



/-!
# Pullback to all independent flag coordinates

The inverse exists and is analytic on the entire coordinate
space. Its local injectivity is used only near the image of
the charts where the logarithms are defined.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ}

theorem flagged_of_escape {Y : Type*} [NormedAddCommGroup Y] {q : (ι → ℝ) → Y}
    (hc : Continuous q) (he : Tendsto (fun i => ‖q (a i)‖) atTop atTop) :
    Nonempty (Flagged a) := by
  by_cases h : ∃ i, ¬ BddAbove (range (fun j => |a j i|))
  · exact flagged_of_unbounded h.choose_spec
  push Not at h
  choose r hr using h
  have hm (i : ℕ) : a i ∈ Icc (-r) r := by
    have hu (j : ι) := abs_le.mp (hr j ⟨i,rfl⟩)
    exact ⟨fun j => (hu j).1,fun j => (hu j).2⟩
  obtain ⟨x,_,σ,hs,hx⟩ := isCompact_Icc.tendsto_subseq hm
  exact (not_tendsto_nhds_of_tendsto_atTop (he.comp hs.tendsto_atTop) _
    ((hc.norm.tendsto _).comp hx)).elim

namespace Flagged
variable (C : Flagged a)

end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Initial

section -- module Hilbert16.Elimination.Global



/-!
# Global range of a logged coordinate chart

The domain of the chart here imposes only positivity of the
logged nodes. The domains of a subsequent recipe can of course
be smaller. Analytic continuation from the open chart image,
in the order in which the nodes were logged, shows that the
inverse satisfies every positivity condition.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)

end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Elimination.Global

section -- module Hilbert16.Flags.Stability



/-! # Stability under bounded changes of the backgrounds -/

open Filter Asymptotics Function
open scoped Topology

noncomputable section

namespace Hilbert16.Flags.Layout

variable {α β : Type*} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  {g : Filter β} {a : β → α} {i : Fin (n+1)}

theorem perturb_dep (ha : Tendsto a g l) (b : Fin (n+1) → β → ℝ)
    (hb : ∀ i, L.dep i → b i =O[g] (fun _ => (1:ℝ))) (hi : L.dep i) :
    let R := L.perturb ha b hb
    R.F i = (∑ j, L.coeff i j • R.Z j) + b i :=
  (L.perturb ha b hb).eq_dep hi

variable {L} [l.NeBot] (R : L.Ray g)

/-- Lemma 4.7. This holds on the entire forward ray, in
particular for `perturb` with the free scales held fixed. -/
theorem Ray.affine_dominance (c : Fin (n+1) → ℝ) (b : β → ℝ)
    (hb : b =O[g] (fun _ => (1:ℝ))) (hi : c i ≠ 0) (hc : ∀ j > i, c j = 0) :
    let z := (∑ j, c j • R.Z j) + b
    Tendsto (fun a => z a / R.Z i a) g (𝓝 (c i)) ∧ ∀ᶠ a in g, 0 < c i * z a := by
  let z := (∑ j, c j • R.Z j) + b
  have hr : (z - c i • R.Z i) =o[g] R.Z i := by
    refine dominant_sum (littleO_of_bounded hb (R.Z_grows _)) fun j hj hn => ?_
    exact R.Z_separated ((lt_or_gt_of_ne hj).resolve_right (fun h => hn (hc j h)))
  have ht := ratio_of_remainder (R.Z_grows _) hr
  refine ⟨ht,?_⟩
  have hh := (ht.const_mul (c i)).eventually (lt_mem_nhds (mul_self_pos.mpr hi))
  filter_upwards [hh] with a ha
  rw [← mul_div_assoc] at ha
  exact (div_pos_iff_of_pos_right (Real.exp_pos _)).mp ha

end Hilbert16.Flags.Layout
end
end -- module Hilbert16.Flags.Stability

section -- module Hilbert16.Elimination.Targets



/-!
# Varying ordinary inputs with all free scales fixed

Back substitution on the full product chart gives exactly the
values from the triangular perturbation in Lemma 4.7.
-/

noncomputable section
open Function Set Filter Asymptotics Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {j : Fin (C.n+1)} {f : (ι → ℝ) → ℝ}

end Hilbert16.Elimination.Flagged
end
end -- module Hilbert16.Elimination.Targets

section -- module Hilbert16.Flags.Exponent



/-!
# Trees of exponents (Definitions 4.29 and 4.36)

The first entry is the exponent of the fastest scale. A support
restriction is imposed separately at each prefix. There is no
uniform lower bound on the children of different parents.
-/

noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags

namespace LeftFinite
variable {s t : Set ℝ}

end LeftFinite

namespace Exponent
variable {n : ℕ}

theorem inj {x y : Exponent (n + 1)} (h : head x = head y) (k : tail x = tail y) :
    x = y := by rw [← cons_head_tail x, ← cons_head_tail y, h, k]

theorem cons_add (a b : ℝ) (x y : Exponent n) :
    cons (a + b) (x + y) = cons a x + cons b y := inj (by simp) (by simp)

end Exponent

open Exponent

namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}

end TreeSupport
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Exponent

section -- module Hilbert16.Elimination.Weights



/-! Monomial order at moving ordinary targets. -/

noncomputable section
open Function Filter Set Asymptotics Topology
namespace Hilbert16.Elimination
open Flags

theorem Scales.equal {B : Box} {n : ℕ} {D E : Scales B n} (h : D.Z = E.Z)
    (hs : D.seeds = E.seeds) : D = E := by
  cases D
  cases E
  cases h
  cases hs
  rfl

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n) {a : Exponent n}

theorem same (a) (F : B.Scalar) : B.SameZeros F (D.normalize a F) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun q => ?_
  simp [normalize,(D.pos a q).ne']

end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Weights

section -- module Hilbert16.Elimination.ExpLayout



/-!
# Nested exponential expressions for actual flag scales

Ordinary affine forms occur as bounded backgrounds. The
growth order of the divergent scales is needed only when
taking limits.
-/

noncomputable section
open Set Function Filter Topology
open scoped Classical
namespace Hilbert16.Elimination
open Flags

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

theorem Exponential.mono {D : Scales B n} (h : D.Exponential) (a : Exponent n) :
    ExpExpr (fun _ => (0:ℝ)) (D.monomial a) :=
  (ExpExpr.sum Finset.univ (fun i _ => (h i).smul (ofLex a i))).neg.exp

end Scales

namespace Flagged
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)

theorem scale_exp (j : Fin (C.n+1)) : ExpExpr (fun _ => (0:ℝ)) (C.scales j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : C.layout.dep j
    · have hb : C.layout.background j ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set _)) := by
        rw [Layout.background,dif_pos hd]
        exact (C.layout.eqn _ hd).affine
      obtain ⟨L,c,hL⟩ := C.affine hb
      let H : C.box.Scalar := (∑ i, C.layout.coeff j i • C.scales i) + (fun q => L q.2 + c)
      have he : C.scales j = Real.exp ∘ H := by
        ext q
        simpa [H,Finset.sum_apply,hL] using C.scales_dep hd q
      have hu (i) : ExpExpr (fun _ => (0:ℝ)) (C.layout.coeff j i • C.scales i) := by
        by_cases hi : C.layout.coeff j i = 0
        · rw [hi,zero_smul]
          exact .const 0
        exact (ih i ((C.layout.coeff_le_child hi).trans_lt (C.layout.child_lt hd))).smul _
      rw [he]
      exact ((ExpExpr.sum _ fun i _ => hu i).add
        ((ExpExpr.input (L.comp (ContinuousLinearMap.snd ℝ _ _))).add (ExpExpr.const c))).exp
    let i : ↥C.frame.free := ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,hd⟩⟩
    let L : C.box.X × C.box.Y →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    rw [show C.scales j = L from funext (C.scales_free hd)]
    exact .input L

theorem exponential : C.weights.Exponential := fun i => C.scale_exp i.rev

end Flagged
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.ExpLayout

section -- module Hilbert16.Elimination.Leading



/-!
# Signed leading terms on a saturated flag (§8.67)

Local pointwise boundedness with the free inputs of the hits
excludes negative leading order. The limiting germ is recovered
before making any uniform estimates of the derivatives.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
open Flags Box

namespace Box
variable {B : Box} {F : B.Scalar} {g : B.Y → ℝ}

end Box

namespace Scales
variable {B : Box} {n : ℕ} {D : Scales B n} {F : B.Scalar}

theorem First.resolved (H : D.First F) : B.Resolved F :=
  Or.inr ⟨D.leading H.order F H.coeff H.analytic H.nonzero H.limit⟩

theorem First.small (H : D.First F) (h : 0 < H.order) : B.Small F := by
  filter_upwards [H.limit] with y hy
  have he := (D.small h y).mul hy
  rw [zero_mul] at he
  exact he.congr' (Eventually.of_forall fun q => mul_div_cancel₀ _ (D.pos _ _).ne')

theorem Asymptotic.resolved (h : D.Asymptotic F) : B.Resolved F := by
  rcases h with h | ⟨⟨H⟩⟩
  · exact Or.inl h
  exact H.resolved

theorem Asymptotic.bounded (h : D.Asymptotic F) (hb : B.BoundedValues F) :
    ∃ g, AnalyticAt ℝ g B.b ∧ B.Converges F g := by
  rcases h with h | ⟨⟨H⟩⟩
  · exact ⟨fun _ => 0,analyticAt_const,h⟩
  rcases (H.nonneg hb).eq_or_lt with he | hp
  · exact ⟨H.coeff,H.analytic,by simpa only [← he,normalize_zero] using H.limit⟩
  exact ⟨fun _ => 0,analyticAt_const,H.small hp⟩

end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Leading

section -- module Hilbert16.Flags.Increments



/-!
# Convolution and positive increments

Additive closure of a lexicographically nonnegative support
preserves left-finiteness at every prefix. Infinitely many positive
increments can have first coordinate zero. They must be treated
recursively before bounding the number of strictly positive first
coordinates.
-/

noncomputable section
open Set
open scoped Pointwise
namespace Hilbert16.Flags
open Exponent
namespace TreeSupport
variable {n : ℕ} {s t : Set (Exponent n)}

theorem finite_pairs (hs : TreeSupport s) (ht : TreeSupport t) (x : Exponent n) :
    {p : Exponent n × Exponent n | p.1 ∈ s ∧ p.2 ∈ t ∧ p.1 + p.2 = x}.Finite :=
  (Finset.antidiagonal hs.isPWO ht.isPWO x).finite_toSet.subset
    (fun _ hp => Finset.mem_antidiagonal.mpr hp)

end TreeSupport
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Increments

section -- module Hilbert16.Flags.Series



/-!
# The ring of flag coefficient arrays

Coefficients may themselves be germs. The operations are formal
and require no convergence of an array on the real ray.
-/

noncomputable section
open Set
namespace Hilbert16.Flags
open Exponent

namespace Series
variable {n : ℕ} {R : Type*} [CommRing R]

theorem coeff_sum {ι : Type*} (I : Finset ι) (x : ι → Series n R) (a : Exponent n) :
    (∑ i ∈ I, x i).coeff a = ∑ i ∈ I, (x i).coeff a := by
  classical
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih => simp [hi, ih]

theorem mem_pairs {x y : Series n R} {a : Exponent n} {p : Exponent n × Exponent n} :
    p ∈ pairs x y a ↔ x.coeff p.1 ≠ 0 ∧ y.coeff p.2 ≠ 0 ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal

theorem coeff_mul (x y : Series n R) (a : Exponent n) :
    (x*y).coeff a = ∑ p ∈ pairs x y a, x.coeff p.1 * y.coeff p.2 :=
  HahnSeries.coeff_mul

@[simp] theorem coeff_shift (ν : Exponent n) (x : Series n R) (a : Exponent n) :
    (shift ν x).coeff a = x.coeff (ν+a) := by
  simp [shift,coeff_single_mul,add_comm]

@[simp] theorem shift_zero (x : Series n R) : shift 0 x = x := ext fun _ => by simp

theorem shift_shift (ν μ : Exponent n) (x : Series n R) :
    shift ν (shift μ x) = shift (μ+ν) x := ext fun _ => by simp [add_assoc]

theorem shift_nonnegative {x : Series n R} {ν : Exponent n}
    (h : ∀ b, b < ν → x.coeff b = 0) : (shift ν x).Nonnegative := by
  intro b hb
  rw [coeff_shift]
  exact h _ (add_lt_of_neg_right _ hb)

theorem child_shift (ν : Exponent (n+1)) (x : Series (n+1) R) (a : ℝ) :
    (shift ν x).child a = shift (tail ν) (x.child (head ν + a)) := by
  apply ext
  intro b
  simp [cons_add]

theorem Nonnegative.negative_child {x : Series (n+1) R} (h : x.Nonnegative)
    {a : ℝ} (ha : a < 0) : x.child a = 0 := by
  apply ext
  intro b
  exact h _ (Exponent.lt_iff.mpr (.inl ha))

theorem Nonnegative.zero_child {x : Series (n+1) R} (h : x.Nonnegative) :
    (x.child 0).Nonnegative := by
  intro a ha
  exact h _ (by simpa using (cons_lt_cons.mpr (.inr ⟨rfl,ha⟩) : cons 0 a < cons 0 0))

end Series
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Series

section -- module Hilbert16.Flags.Convolution



/-!
# Coefficient operations at one parent

Calculating the children before taking the product gives exactly
the same array as extracting them after multiplication. At each
parent the sum is finite. This identity includes cancellations.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Series
open Exponent
variable {n : ℕ} {R : Type*} [CommRing R]

@[simp] theorem child_zero (a : ℝ) : (0 : Series (n+1) R).child a = 0 :=
  ext fun _ => rfl

@[simp] theorem child_add (x y : Series (n+1) R) (a : ℝ) :
    (x+y).child a = x.child a + y.child a :=
  ext fun _ => rfl

@[simp] theorem child_sub (x y : Series (n+1) R) (a : ℝ) :
    (x-y).child a = x.child a - y.child a :=
  ext fun _ => by simp

theorem child_sum {ι : Type*} (I : Finset ι) (x : ι → Series (n+1) R) (a : ℝ) :
    (∑ i ∈ I, x i).child a = ∑ i ∈ I, (x i).child a :=
  ext fun _ => by simp [coeff_sum]

theorem mem_childPairs {x y : Series (n+1) R} {a : ℝ} {p : ℝ × ℝ} :
    p ∈ childPairs x y a ↔ p.1 ∈ x.children ∧ p.2 ∈ y.children ∧ p.1 + p.2 = a :=
  Finset.mem_antidiagonal

theorem child_mul (x y : Series (n+1) R) (a : ℝ) :
    (x*y).child a = ∑ p ∈ childPairs x y a, x.child p.1 * y.child p.2 := by
  apply ext
  intro b
  simp only [coeff_child,coeff_mul,coeff_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ => ⟨(head p.1,head p.2),(tail p.1,tail p.2)⟩)
    (fun p _ => (cons p.1.1 p.2.1,cons p.1.2 p.2.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨v,w⟩ h
    obtain ⟨hv,hw,he⟩ := mem_pairs.mp h
    refine Finset.mem_sigma.mpr ⟨mem_childPairs.mpr ?_, mem_pairs.mpr ?_⟩
    · exact ⟨mem_image_of_mem _ hv,mem_image_of_mem _ hw,congrArg head he⟩
    · exact ⟨by simpa using hv,by simpa using hw,by simpa using congrArg tail he⟩
  · rintro ⟨⟨v,w⟩,⟨u,z⟩⟩ h
    obtain ⟨hp,hq⟩ := Finset.mem_sigma.mp h
    have he : v+w = a := (mem_childPairs.mp hp).2.2
    obtain ⟨hu,hz,hz'⟩ := mem_pairs.mp hq
    change u+z = b at hz'
    exact mem_pairs.mpr ⟨hu,hz,by simp [← cons_add,he,hz']⟩
  · rintro ⟨v,w⟩ _
    simp
  · rintro ⟨⟨v,w⟩,⟨u,z⟩⟩ _
    simp
  · intro p hp
    simp

@[simp] theorem child_assemble (f : ℝ → Series n R) (hf) (a : ℝ) :
    (assemble f hf).child a = f a := by
  apply ext
  intro b
  change (f (head (cons a b))).coeff (tail (cons a b)) = _
  simp

theorem child_ext {x y : Series (n+1) R} (h : ∀ a, x.child a = y.child a) : x = y := by
  apply ext
  intro e
  simpa using congrArg (fun v : Series n R => v.coeff (tail e)) (h (head e))

@[simp] theorem assemble_child (x : Series (n+1) R) : assemble x.child x.leftFinite_child = x :=
  child_ext fun _ => child_assemble _ _ _

/-- The normalization chosen separately at each child can change
the whole lower subtree. A nonzero child is never created from
a zero child. -/
public def shiftChildren (x : Series (n+1) R) (ν : ℝ → Exponent n) : Series (n+1) R :=
  assemble (fun a => shift (ν a) (x.child a))
    (x.leftFinite_child.mono fun a h he => h (by simp [he,shift]))

@[simp] theorem child_shiftChildren (x : Series (n+1) R) (ν : ℝ → Exponent n) (a : ℝ) :
    (x.shiftChildren ν).child a = shift (ν a) (x.child a) :=
  child_assemble _ _ _

end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.Convolution

section -- module Hilbert16.Flags.FormalTaylor



/-!
# Formal Taylor operations at a positive increment

The powers that contribute to a given coefficient form a finite
set independent of the outer power series. The resulting support
is still left-finite at every prefix.
-/

noncomputable section
open Set
namespace Hilbert16.Flags.Series
open HahnSeries.SummableFamily
variable {n : ℕ} {R : Type*} [CommRing R] {x : Series n R}

theorem Positive.orderTop (h : x.Positive) : 0 < x.val.orderTop := by
  by_cases hz : x.val = 0
  · rw [hz,HahnSeries.orderTop_zero]
    exact WithTop.top_pos
  · apply (HahnSeries.zero_lt_orderTop_iff hz).mpr
    by_contra! he
    exact hz (HahnSeries.coeff_order_eq_zero.mp (h _ he))

theorem Positive.generated (h : x.Positive) :
    TreeSupport (AddSubmonoid.closure x.support : Set (Exponent n)) :=
  x.tree.closure fun _ ha => (h.pos ha).le

theorem Positive.generated_nonnegative (h : x.Positive) {a : Exponent n}
    (ha : a ∈ AddSubmonoid.closure x.support) : 0 ≤ a := by
  induction ha using AddSubmonoid.closure_induction_left with
  | zero => exact le_rfl
  | add_left b hb c _ hc => exact add_nonneg (h.pos hb).le hc

theorem Positive.finite_powers (h : x.Positive) (a : Exponent n) :
    {k : ℕ | (x^k).coeff a ≠ 0}.Finite :=
  pow_finite_co_support h.orderTop a

public def degrees (h : x.Positive) (a : Exponent n) : Finset ℕ := (h.finite_powers a).toFinset

theorem mem_degrees (h : x.Positive) (a : Exponent n) (k : ℕ) :
    k ∈ degrees h a ↔ (x^k).coeff a ≠ 0 := Set.Finite.mem_toFinset _

theorem Positive.taylor_support (h : x.Positive) (f : PowerSeries R) :
    (PowerSeries.heval x.val f).support ⊆ AddSubmonoid.closure x.support := by
  rw [PowerSeries.heval_apply]
  apply support_hsum_subset.trans
  apply iUnion_subset
  intro k
  rw [powerSeriesFamily_of_orderTop_pos h.orderTop]
  exact (HahnSeries.support_smul_subset _ _).trans (support_pow_subset_closure _ k)

public def taylor (h : x.Positive) : PowerSeries R →+* Series n R :=
  (PowerSeries.heval x.val).toRingHom.codRestrict (seriesRing n R)
    (fun f => h.generated.mono (h.taylor_support f))

theorem taylor_nonnegative (h : x.Positive) (f : PowerSeries R) : (taylor h f).Nonnegative :=
  fun _ ha => Classical.byContradiction fun hh => ha.not_ge
    (h.generated_nonnegative (h.taylor_support f hh))

theorem coeff_taylor (h : x.Positive) (f : PowerSeries R) (a : Exponent n) :
    (taylor h f).coeff a = ∑ k ∈ degrees h a, PowerSeries.coeff k f * (x^k).coeff a := by
  change (PowerSeries.heval x.val f).coeff a = _
  rw [PowerSeries.heval_apply, coeff_hsum_eq_sum_of_subset (t := degrees h a)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [powerSeriesFamily_of_orderTop_pos h.orderTop, HahnSeries.coeff_smul]
    rfl
  · intro k hk
    change ((powerSeriesFamily x.val f) k).coeff a ≠ 0 at hk
    rw [powerSeriesFamily_of_orderTop_pos h.orderTop, HahnSeries.coeff_smul] at hk
    exact (mem_degrees h a k).mpr (fun he => hk (by
      change (x.val ^ k).coeff a = 0 at he
      simp [he]))

@[simp] theorem coeff_taylor_zero (h : x.Positive) (f : PowerSeries R) :
    (taylor h f).coeff 0 = PowerSeries.constantCoeff f :=
  PowerSeries.coeff_heval_zero x.val f

theorem Positive.geometric_support (h : x.Positive) :
    (powers x.val).hsum.support ⊆ AddSubmonoid.closure x.support := by
  apply support_hsum_subset.trans
  apply iUnion_subset
  intro k
  rw [powers_of_orderTop_pos h.orderTop]
  exact support_pow_subset_closure _ k

public def geometric (h : x.Positive) : Series n R :=
  ⟨(powers x.val).hsum, h.generated.mono h.geometric_support⟩

theorem geometric_nonnegative (h : x.Positive) : (geometric h).Nonnegative :=
  fun _ ha => Classical.byContradiction fun hh => ha.not_ge
    (h.generated_nonnegative (h.geometric_support hh))

theorem mul_geometric (h : x.Positive) : (1-x) * geometric h = 1 :=
  Subtype.ext (one_sub_self_mul_hsum_powers h.orderTop)

theorem coeff_geometric (h : x.Positive) (a : Exponent n) :
    (geometric h).coeff a = ∑ k ∈ degrees h a, (x^k).coeff a := by
  change (powers x.val).hsum.coeff a = _
  rw [coeff_hsum_eq_sum_of_subset (t := degrees h a)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [powers_of_orderTop_pos h.orderTop]
    rfl
  · intro k hk
    change ((powers x.val) k).coeff a ≠ 0 at hk
    rw [powers_of_orderTop_pos h.orderTop] at hk
    exact (mem_degrees h a k).mpr hk

end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.FormalTaylor

section -- module Hilbert16.Flags.Inverse



/-!
# Inversion and signed normalization, equation (8.8)

A coefficient germ is required to be a unit at the leading
exponent. A nonzero coefficient germ alone is insufficient.
-/

noncomputable section
namespace Hilbert16.Flags.Series
variable {n : ℕ} {R : Type*} [CommRing R]

public def monomialUnit (a : Exponent n) (u : Rˣ) : (Series n R)ˣ where
  val := single a (u : R)
  inv := single (-a) (↑u⁻¹ : R)
  val_inv := by simp [single_mul_single]
  inv_val := by simp [single_mul_single]

theorem positive_defect {x : Series n R} {ν : Exponent n} (u : Rˣ)
    (hc : x.coeff ν = u) (h : ∀ b, b < ν → x.coeff b = 0) :
    (1 - single (-ν) (↑u⁻¹ : R) * x).Positive := by
  intro a ha
  rw [coeff_sub,coeff_single_mul,sub_neg_eq_add,← single_zero_one,coeff_single]
  rcases ha.eq_or_lt with rfl | hlt
  · simp [hc]
  · rw [if_neg hlt.ne,h _ (add_lt_of_neg_left _ hlt), mul_zero, sub_zero]

public def inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : Series n R :=
  single (-ν) (↑u⁻¹ : R) * geometric (positive_defect u hc h)

theorem mul_inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : x * inverse x ν u hc h = 1 := by
  have H := mul_geometric (positive_defect u hc h)
  rw [sub_sub_cancel] at H
  rw [inverse, ← mul_assoc, mul_comm x]
  exact H

public def unit (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) : (Series n R)ˣ :=
  Units.mkOfMulEqOne x (inverse x ν u hc h) (mul_inverse x ν u hc h)

theorem isUnit_of_leading {x : Series n R} {ν : Exponent n}
    (hu : IsUnit (x.coeff ν)) (h : ∀ b, b < ν → x.coeff b = 0) : IsUnit x :=
  ⟨unit x ν hu.unit hu.unit_spec.symm h,rfl⟩

theorem coeff_inverse (x : Series n R) (ν : Exponent n) (u : Rˣ) (hc : x.coeff ν = u)
    (h : ∀ b, b < ν → x.coeff b = 0) (a : Exponent n) :
    (inverse x ν u hc h).coeff a =
      (↑u⁻¹ : R) * ∑ k ∈ degrees (positive_defect u hc h) (a+ν),
        ((1 - single (-ν) (↑u⁻¹ : R) * x)^k).coeff (a+ν) := by
  rw [inverse,coeff_single_mul,sub_neg_eq_add,coeff_geometric]

theorem nonnegative_inverse {x : Series n R} (u : Rˣ) (hc : x.coeff 0 = u)
    (h : x.Nonnegative) : (inverse x 0 u hc h).Nonnegative := by
  intro a ha
  change (single (-(0 : Exponent n)) (↑u⁻¹ : R) * geometric (positive_defect u hc h)).coeff a = 0
  rw [coeff_single_mul,sub_neg_eq_add,add_zero,geometric_nonnegative _ _ ha,mul_zero]

theorem normalize_exact (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R) :
    single ν 1 * (U : Series n R) * normalize ν U F = F := by
  rw [normalize,shift, ← mul_assoc, mul_assoc (single ν 1), Units.mul_inv, mul_one,
    ← mul_assoc,single_mul_single,add_neg_cancel,mul_one,single_zero_one,one_mul]

theorem coeff_normalize (ν : Exponent n) (U : (Series n R)ˣ) (F : Series n R)
    (β : Exponent n) :
    (normalize ν U F).coeff β = ∑ p ∈ pairs ↑U⁻¹ (shift ν F) β,
      (↑U⁻¹ : Series n R).coeff p.1 * F.coeff (ν+p.2) := by
  simp only [normalize,coeff_mul,coeff_shift]

theorem coeff_normalize_ordinary (ν : Exponent n) (u : Rˣ) (F : Series n R)
    (β : Exponent n) :
    (normalize ν (monomialUnit 0 u) F).coeff β = (↑u⁻¹ : R) * F.coeff (ν+β) := by
  change (single (-(0 : Exponent n)) (↑u⁻¹ : R) * shift ν F).coeff β = _
  rw [neg_zero,coeff_single_mul,sub_zero,coeff_shift]

theorem child_normalize (ν : Exponent (n+1)) (U : (Series (n+1) R)ˣ)
    (F : Series (n+1) R) (a : ℝ) :
    (normalize ν U F).child a =
      ∑ p ∈ childPairs ↑U⁻¹ (shift ν F) a,
        (↑U⁻¹ : Series (n+1) R).child p.1 * shift ν.tail (F.child (ν.head + p.2)) := by
  simp only [normalize,child_mul,child_shift]

end Hilbert16.Flags.Series
end
end -- module Hilbert16.Flags.Inverse

section -- module Hilbert16.Flags.Spectrum



/-!
# Finitely many formal Taylor terms at a fixed exponent

A word specifies an ordered product of variables. A split removes
one strictly positive exponent, leaving a nonnegative residual.
Each residual has only finitely many predecessors of this kind.
-/

noncomputable section
open Set
namespace Hilbert16.Flags

namespace Spectrum
variable {n : ℕ} {I R : Type*} [CommRing R]

variable (S : Spectrum n)

theorem coeff_mul {x y : Series n R} (hx : S.On x) (hy : S.On y) (a : Exponent n) :
    (x*y).coeff a = ∑ p ∈ S.splits a, x.coeff p.1 * y.coeff p.2 := by
  rw [Series.coeff_mul]
  refine Finset.sum_subset (fun p hp => ?_) ?_
  · obtain ⟨h₁,h₂,he⟩ := Series.mem_pairs.mp hp
    exact S.mem_splits.mpr ⟨hx h₁,hy h₂,he⟩
  · intro p hp hn
    by_cases h : x.coeff p.1 = 0
    · simp [h]
    · have h' : y.coeff p.2 = 0 := by
        by_contra he
        exact hn (Series.mem_pairs.mpr ⟨h,he,(S.mem_splits.mp hp).2.2⟩)
      simp [h']

theorem coeff_mul_zero {x y : Series n R} (hx : S.On x) (hy : S.On y) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [S.coeff_mul hx hy]
  apply Finset.sum_eq_single (0,0)
  · rintro ⟨p,q⟩ hp hn
    obtain ⟨h₁,h₂,h₃⟩ := S.mem_splits.mp hp
    change p+q = 0 at h₃
    obtain ⟨rfl,rfl⟩ := (add_eq_zero_iff_of_nonneg (S.nonneg h₁) (S.nonneg h₂)).mp h₃
    exact (hn rfl).elim
  · exact fun h => (h (S.mem_splits.mpr ⟨S.M.zero_mem,S.M.zero_mem,zero_add _⟩)).elim

theorem on_mul {x y : Series n R} (hx : S.On x) (hy : S.On y) : S.On (x*y) := by
  intro a ha
  obtain ⟨p,hp,q,hq,rfl⟩ := HahnSeries.support_mul_subset (x := x.val) (y := y.val) ha
  exact S.M.add_mem (hx hp) (hy hq)

theorem on_single (r : R) : S.On (Series.single 0 r) := by
  intro a ha
  have h : a = 0 := HahnSeries.eq_of_mem_support_single ha
  rw [h]
  exact S.M.zero_mem

theorem on_nonnegative {x : Series n R} (hx : S.On x) : x.Nonnegative := by
  intro a ha
  by_contra h
  exact ha.not_ge (S.nonneg (hx h))

theorem increment_of_zero {x : Series n R} (hx : S.On x) (h : x.coeff 0 = 0) :
    S.Increment x :=
  ⟨hx,fun a ha => ha.eq_or_lt.elim (fun he => he.symm ▸ h) (S.on_nonnegative hx a)⟩

theorem mul_increment {x y : Series n R} (hx : S.Increment x) (hy : S.On y) :
    S.Increment (x*y) :=
  S.increment_of_zero (S.on_mul hx.1 hy) (by rw [S.coeff_mul_zero hx.1 hy,hx.2 0 le_rfl,zero_mul])

theorem mem_words [Finite I] {w : List I} {a : Exponent n} :
    w ∈ S.words I a ↔ S.permits w a := Set.Finite.mem_toFinset _

end Spectrum
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Spectrum

section -- module Hilbert16.Flags.Generated



/-!
# Convergent expressions in finitely many small monomials

At a prescribed exponent there are finitely many words. To
estimate the entire tail beyond an exponent, use Higman's lemma
to find finitely many subwords witnessing the strict inequality.
This uniform estimate does not require the positive exponents
to be bounded below in their *first* coordinate.
-/

noncomputable section
open Set Filter Function Topology
open scoped Pointwise
namespace Hilbert16.Flags.Generated
variable {I P : Type*} [Finite I] [Finite P] {n : ℕ}

theorem finite_subwords (A : Set (List I)) :
    ∃ W : Finset (List I), ∀ w ∈ A, ∃ v ∈ W, v ∈ A ∧ v.Sublist w := by
  classical
  by_contra! h
  choose f hf hn using h
  let W : ℕ → Finset (List I) := Nat.rec ∅ (fun _ s => insert (f s) s)
  have hm : Monotone W := monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _
  have hp := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (Eq (α := I)) (Set.finite_univ.partiallyWellOrderedOn (r := Eq))
  obtain ⟨i,j,hij,he⟩ := hp.exists_lt (f := fun i => f (W i)) (by simp)
  obtain ⟨v,hv,hp⟩ := List.sublistForall₂_iff.mp he
  rw [List.forall₂_eq_eq_eq] at hv
  subst v
  exact hn (W j) _ (hm (Nat.succ_le_of_lt hij) (Finset.mem_insert_self _ _)) (hf _) hp

namespace Generators
variable (A : Generators n P I)

variable {K α : Type*} [RCLike K] {l : Filter α} (χ : Multiplicative (Exponent n) →* (α → K))

omit [Finite I] [Finite P] in
theorem character_advance (w : List I) (z : α) :
    χ (.ofAdd (A.advance w)) z = (w.map (fun i => χ (.ofAdd (A.step i)) z)).prod := by
  induction w with
  | nil => simp [advance]
  | cons i w ih =>
    change χ (.ofAdd (A.step i) * .ofAdd (A.advance w)) z = _
    simp only [map_mul,Pi.mul_apply,ih,List.map_cons,List.prod_cons]

omit [Finite I] [Finite P] in
theorem advance_le {z : α} {r : ℝ} (hr : ∀ i, ‖χ (.ofAdd (A.step i)) z‖ ≤ r) (w : List I) :
    ‖χ (.ofAdd (A.advance w)) z‖ ≤ r^w.length := by
  induction w with
  | nil => simp [advance]
  | cons i w ih =>
    change ‖χ (.ofAdd (A.step i) * .ofAdd (A.advance w)) z‖ ≤ _
    rw [map_mul,Pi.mul_apply,norm_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hr i) ih (norm_nonneg _) ((norm_nonneg _).trans (hr i))

/-- All strictly later words, including words of arbitrarily
large degree, admit the same geometric majorant. -/
theorem uniform_tail (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0))
    (a : Exponent n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in l, ∀ u, a < A.index u → ‖χ (.ofAdd (A.index u - a)) z‖ ≤ r^u.2.length := by
  have hstep : ∀ᶠ z in l, ∀ i, ‖χ (.ofAdd (A.step i)) z‖ ≤ r :=
    eventually_all.mpr fun i => (tendsto_zero_iff_norm_tendsto_zero.mp (hχ _ (A.pos i))).eventually
      (eventually_le_nhds hr)
  suffices H : ∀ᶠ z in l, ∀ j w, a < A.index (j,w) →
      ‖χ (.ofAdd (A.index (j,w)-a)) z‖ ≤ r^w.length from
    H.mono fun z hz u => hz u.1 u.2
  apply eventually_all.mpr
  intro j
  obtain ⟨W,hW⟩ := finite_subwords {w | a < A.index (j,w)}
  have ht : ∀ᶠ z in l, ∀ w ∈ W, a < A.index (j,w) →
      ‖χ (.ofAdd (A.index (j,w)-a)) z‖ ≤ r^w.length := by
    apply (eventually_all_finset W).mpr
    intro w hw
    by_cases h : a < A.index (j,w)
    · exact ((tendsto_zero_iff_norm_tendsto_zero.mp (hχ _ (sub_pos.mpr h))).eventually
        (eventually_le_nhds (pow_pos hr _))).mono (fun _ he _ => he)
    · exact Eventually.of_forall fun _ hf => (h hf).elim
  filter_upwards [hstep,ht] with z hz ht w hw
  obtain ⟨v,hv,ha,hsub⟩ := hW w hw
  obtain ⟨t,hperm⟩ := hsub.exists_perm_append
  have he : A.advance w = A.advance v + A.advance t := by
    simpa [advance] using (hperm.map A.step).sum_eq
  have hi : A.index (j,w)-a = A.index (j,v)-a + A.advance t := by
    dsimp [index]; rw [he]; abel
  rw [hi,hperm.length_eq,List.length_append,pow_add]
  change ‖χ (.ofAdd (A.index (j,v)-a) * .ofAdd (A.advance t)) z‖ ≤ _
  rw [map_mul,Pi.mul_apply,norm_mul]
  exact mul_le_mul (ht v hv ha) (A.advance_le χ hz t) (norm_nonneg _) (pow_nonneg hr.le _)

end Generators
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Generated

section -- module Hilbert16.Flags.Germ



/-!
# Ordinary analytic coefficient germs

Equality in the coefficient ring means equality throughout some
neighborhood of the center. Evaluation at the center determines
whether a germ is a unit. It does not determine equality.
-/

noncomputable section
open Filter Topology
namespace Hilbert16.Flags

variable (𝕜 K : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
  [NormedField K] [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace AnalyticGerm
variable {𝕜 K} {a : E} {f g : E → K}

public def value (a : E) : AnalyticGerm 𝕜 K a →+* K :=
  Germ.valueRingHom.comp (analyticRing 𝕜 K a).subtype

@[simp] theorem value_of (hf : AnalyticAt 𝕜 f a) : value a (of f hf) = f a := rfl

theorem rep_center (x : AnalyticGerm 𝕜 K a) : x.rep a = value a x :=
  congrArg (value a) (of_rep x)

theorem isUnit_iff (x : AnalyticGerm 𝕜 K a) : IsUnit x ↔ value a x ≠ 0 := by
  constructor
  · exact fun h => (h.map (value a)).ne_zero
  · intro h
    have he : x.rep a ≠ 0 := by rw [rep_center]; exact h
    refine isUnit_iff_exists_inv.mpr ⟨of x.rep⁻¹ (x.analytic.inv he),?_⟩
    have H : x.rep * x.rep⁻¹ =ᶠ[𝓝 a] 1 :=
      (x.analytic.continuousAt.eventually_ne he).mono fun _ hy => mul_inv_cancel₀ hy
    have ht := (of_eq (x.analytic.mul (x.analytic.inv he)) analyticAt_const).mpr H
    rw [of_mul x.analytic (x.analytic.inv he),of_rep] at ht
    exact ht

variable [CompleteSpace K]

theorem diff_mul (v : E) (x y : AnalyticGerm 𝕜 K a) :
    diff v (x*y) = x * diff v y + y * diff v x := by
  rw [← of_rep x,← of_rep y,← of_mul,diff_of,diff_of,diff_of,← of_mul,← of_mul,← of_add,of_eq]
  filter_upwards [x.analytic.eventually_analyticAt,y.analytic.eventually_analyticAt] with z h₁ h₂
  simp [fderiv_mul h₁.differentiableAt h₂.differentiableAt,smul_eq_mul]

end AnalyticGerm
end Hilbert16.Flags
end
end -- module Hilbert16.Flags.Germ

section -- module Hilbert16.Flags.Majorant



/-!
# A uniform summable majorant for the monomial Taylor coefficients

The ordinary center varies throughout a single smaller ball, the
same ball for all degrees. A loss depending on the finite number
of arguments pays for the ordered coordinate words.
-/

noncomputable section
open Set Function
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]

theorem origin_majorant (p : FormalMultilinearSeries K E K)
    {r s : ℝ≥0} (h : (r:ℝ≥0∞) + s < p.radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E), ‖x‖₊ ≤ r → ∀ k, ‖p.changeOrigin x k‖ * (s:ℝ)^k ≤ C := by
  let A (k : ℕ) (t : ℝ≥0) :=
    ∑' j : Σ l : ℕ, {v : Finset (Fin (k+l)) // v.card = l}, ‖p (k+j.1)‖₊ * t^j.1
  have hs : Summable (fun k => A k r * s^k) := by
    simpa only [A,← NNReal.tsum_mul_right] using
      (NNReal.summable_sigma.mp (p.changeOriginSeries_summable_aux₁ h)).2
  let C := ∑' k, A k r * s^k
  refine ⟨C,C.coe_nonneg,fun x hx k => ?_⟩
  have hr : (r : ℝ≥0∞) < p.radius := (le_add_right le_rfl).trans_lt h
  have hx' := (ENNReal.coe_le_coe.mpr hx).trans_lt hr
  have hle : A k ‖x‖₊ ≤ A k r := by
    exact Summable.tsum_le_tsum (fun j => by gcongr)
      (p.changeOriginSeries_summable_aux₂ hx' k) (p.changeOriginSeries_summable_aux₂ hr k)
  have hb : ‖p.changeOrigin x k‖₊ * s^k ≤ C :=
    (mul_le_mul_of_nonneg_right ((p.nnnorm_changeOrigin_le k hx').trans hle)
      zero_le).trans (hs.le_tsum k (fun _ _ => zero_le))
  exact_mod_cast hb

variable {I : Type*} [Fintype I]

theorem factor_pos : 0 < factor I := by unfold factor; positivity

theorem tuple_majorant (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun u : Tuple I => C / factor I ^ u.1) := by
  classical
  have hp := factor_pos (I := I)
  apply (summable_sigma_of_nonneg (fun _ => div_nonneg hC (pow_nonneg hp.le _))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have hlt : (Fintype.card I : ℝ) / factor I < 1 :=
    (div_lt_one hp).mpr (lt_add_one _)
  have H := (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
  refine H.congr fun k => ?_
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,div_pow]
  ring

theorem word_majorant (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun w : List I => C / factor I ^ w.length) :=
  (List.equivSigmaTuple.summable_iff).mpr (tuple_majorant C hC)

end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Majorant

section -- module Hilbert16.Flags.WordSeries



/-!
# Analytic expansion in the small arguments alone

Change the origin only in the ordinary variables. Expanding
each homogeneous term on the coordinate vectors yields an
absolutely summable series indexed by words.
-/

noncomputable section
open Set Function Metric
open scoped NNReal ENNReal
namespace Hilbert16.Flags.Generated
variable {K E I : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype I] [DecidableEq I]

theorem sum_basis (u : I → K) : (∑ i, u i • basisTerm i : Space E I K) = (0,u) := by
  have h (i : I) : u i • basisTerm i = ((0 : E),(Pi.single i (u i) : I → K)) := by
    simp [basisTerm,← Pi.single_smul,smul_eq_mul]
  simp_rw [h]
  change ∑ i, (ContinuousLinearMap.inr K E (I → K)) (Pi.single i (u i)) = _
  rw [← map_sum,Finset.univ_sum_single]
  rfl

variable (p : FormalMultilinearSeries K (Space E I K) K) (a : E)

public def tupleCoeff (u : Tuple I) (y : E) :=
  p.changeOrigin (loc a y) u.1 (fun j => basisTerm (u.2 j))

theorem analytic_tupleCoeff (u : Tuple I) (y : E) (hy : (‖y-a‖₊:ℝ≥0∞) < p.radius) :
    AnalyticAt K (tupleCoeff p a u) y := by
  have hs := p.hasFPowerSeriesOnBall_changeOrigin u.1 ((zero_le).trans_lt hy)
  have ht : loc (I := I) (K := K) a y ∈ eball 0 p.radius := by
    simpa [mem_eball,edist_eq_enorm_sub,enorm_eq_nnnorm,loc] using hy
  have hg : AnalyticAt K (loc (I := I) (K := K) a) y :=
    (analyticAt_id.sub analyticAt_const).prod analyticAt_const
  exact (((ContinuousMultilinearMap.apply K (fun _ => Space E I K) K
    (fun j => basisTerm (u.2 j))).comp_hasFPowerSeriesOnBall hs).analyticAt_of_mem ht).comp hg

theorem tupleCoeff_le (u : Tuple I) (y : E) :
    ‖tupleCoeff p a u y‖ ≤ ‖p.changeOrigin (loc a y) u.1‖ := by
  simpa [tupleCoeff,norm_basis] using
    (p.changeOrigin (loc a y) u.1).le_opNorm (fun j => basisTerm (u.2 j))

public def tupleTerm (u : Tuple I) (y : E) (z : I → K) :=
  tupleCoeff p a u y * ∏ j, z (u.2 j)

theorem tuple_sum (m : ℕ) (y : E) (z : I → K) :
    ∑ v : Fin m → I, tupleTerm p a ⟨m,v⟩ y z =
      p.changeOrigin (loc a y) m (fun _ => (0,z)) := by
  rw [← sum_basis z,ContinuousMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [ContinuousMultilinearMap.map_smul_univ,smul_eq_mul,mul_comm]
  rfl

theorem tupleTerm_le {y : E} {z : I → K} {r : ℝ} (h : ‖z‖ ≤ r) (u : Tuple I) :
    ‖tupleTerm p a u y z‖ ≤ ‖tupleCoeff p a u y‖ * r^u.1 := by
  rw [tupleTerm,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _ : Fin u.1, r := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => (norm_le_pi_norm z (u.2 j)).trans h)
    _ = _ := by simp

theorem exists_wordExpansion {f : Space E I K → K} (hf : AnalyticAt K f (a,0)) :
    Nonempty (WordExpansion a f) := by
  obtain ⟨p,t,hp⟩ := hf
  obtain ⟨r,hr,h₁⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hp.r_pos
  rw [zero_add] at h₁
  obtain ⟨s,hs,h₂⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp h₁
  obtain ⟨C,hC,hM⟩ := origin_majorant p (h₂.trans_le hp.r_le)
  have hfac := factor_pos (I := I)
  let q : ℝ := s / factor I
  have hq : 0 < q := div_pos hs hfac
  have hqs : q ≤ s := div_le_self s.coe_nonneg (by unfold factor; simp)
  let e : List I ≃ Tuple I := List.equivSigmaTuple
  have hy' (y) (hy : y ∈ ball a (r:ℝ)) : ‖y-a‖₊ < r := by
    apply NNReal.coe_lt_coe.mp
    simpa [mem_ball,dist_eq_norm] using hy
  have hb (y) (hy : y ∈ ball a (r:ℝ)) (u : Tuple I) :
      ‖tupleCoeff p a u y‖ * q^u.1 ≤ C / factor I ^ u.1 := by
    have ht : ‖loc (I := I) (K := K) a y‖₊ ≤ r := by simpa [loc] using (hy' y hy).le
    rw [show q = (s:ℝ) / factor I from rfl,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (tupleCoeff_le p a u y)
      (pow_nonneg s.coe_nonneg _)).trans (hM _ ht _)) (pow_nonneg hfac.le _)
  refine ⟨⟨r,hr,q,hq,fun w => tupleCoeff p a (e w),fun w => C / factor I ^ w.length,
    ?_,word_majorant C hC,fun y hy w => hb y hy (e w),?_⟩⟩
  · intro w y hy
    exact analytic_tupleCoeff p a _ _ ((ENNReal.coe_lt_coe.mpr (hy' y hy)).trans_le
      (h₁.le.trans hp.r_le))
  · intro y hy z hz
    have hloc : (‖loc (I := I) (K := K) a y‖₊ : ℝ≥0∞) ≤ r := by
      simpa [loc] using ENNReal.coe_le_coe.mpr (hy' y hy).le
    have hterm : ((0:E),z) ∈ eball 0 (t - ‖loc (I := I) (K := K) a y‖₊) := by
      have he : (‖z‖₊ : ℝ≥0∞) ≤ s := ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (hz.trans hqs))
      rw [mem_eball,edist_eq_enorm_sub,sub_zero,enorm_eq_nnnorm,lt_tsub_iff_right,add_comm]
      simpa using (add_le_add hloc he).trans_lt h₂
    have hh := (hp.changeOrigin (hloc.trans_lt h₁)).hasSum hterm
    have ht : (a,0) + loc a y + (0,z) = (y,z) := by simp [loc]
    rw [ht] at hh
    have hsum : HasSum (fun u => tupleTerm p a u y z) (f (y,z)) := by
      refine hh.sigma_of_hasSum ?_ ((tuple_majorant C hC).of_norm_bounded
        (fun u => (tupleTerm_le p a hz u).trans (hb y hy u)))
      intro m
      rw [← tuple_sum]
      exact hasSum_fintype _
    apply e.symm.hasSum_iff.mp
    have he (u : Tuple I) : ((e.symm u).map z).prod = ∏ j, z (u.2 j) := by
      change ((List.ofFn u.2).map z).prod = _
      rw [List.map_ofFn,List.prod_ofFn]; rfl
    simpa only [Function.comp_def,Equiv.apply_symm_apply,he,tupleTerm] using hsum

end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.WordSeries

section -- module Hilbert16.Flags.Grouped



/-!
# Grouping convergent flag coefficients

All words for a given exponent are kept until their coefficient
functions are added. The identity theorem on a common ball
allows any number of zero germs to be dropped simultaneously.
-/

noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] [DecidableEq I] {n : ℕ}

variable {b : E} {F : P → Space E I K → K}

theorem exists_expansion (hf : ∀ p, AnalyticAt K (F p) (b,0)) : Nonempty (Expansion b F) := by
  let T := fun p => (exists_wordExpansion b (hf p)).some
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ p : P, δ ≤ (T p).radius ∧ δ ≤ (T p).span :=
    eventually_all.mpr fun p =>
      ((eventually_le_nhds (T p).radius_pos).and (eventually_le_nhds (T p).span_pos)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hb⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨⟨T,δ,hδ,fun p => (hb p).1,fun p => (hb p).2⟩⟩

namespace Generators
variable (A : Generators n P I) (χ : Multiplicative (Exponent n) →* (α → K))

omit [Fintype P] [Fintype I] [DecidableEq I] in
theorem inputs_small {l : Filter α} (hχ : ∀ a, 0 < a → Tendsto (χ (.ofAdd a)) l (𝓝 0)) :
    Tendsto (A.inputs χ) l (𝓝 0) := tendsto_pi_nhds.mpr fun i => hχ _ (A.pos i)

omit [Fintype P] [Fintype I] [DecidableEq I] in
theorem monomial_eq (p : P) (w : List I) (t : α) :
    χ (.ofAdd (A.index (p,w))) t = χ (.ofAdd (A.shift p)) t * (w.map (A.inputs χ t)).prod := by
  change χ (.ofAdd (A.shift p) * .ofAdd (A.advance w)) t = _
  rw [map_mul,Pi.mul_apply,character_advance]
  rfl

omit [DecidableEq I] in
theorem group {f : P × List I → K} {c : K} (h : HasSum f c) :
    HasSum (fun a => ∑ u ∈ A.terms a, f u) c := by
  refine (h.tsum_fiberwise A.index).congr_fun (fun a => ?_)
  have he : A.index ⁻¹' {a} = ↑(A.terms a) := by ext; simp
  rw [he]
  exact (Finset.tsum_subtype (A.terms a) f).symm

end Generators

namespace Expansion
variable (T : Expansion b F) (A : Generators n P I)

omit [DecidableEq I] in
theorem zero_on [NormedSpace ℝ E] {a : Exponent n} (h : (T.array A).coeff a = 0) :
    EqOn (T.coeff A a) 0 (ball b T.radius) :=
  (T.analytic A a).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self T.pos)
      ((AnalyticGerm.of_eq_zero (T.center A a)).mp h)

omit [Fintype P] [DecidableEq I] in
theorem majorant {y : E} (hy : y ∈ ball b T.radius) (u : P × List I) :
    ‖T.raw u y‖ * T.radius^u.2.length ≤ T.bound u :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.pos.le (T.input u.1) _) (norm_nonneg _)).trans
    ((T.series u.1).majorant _ (ball_subset_ball (T.ordinary u.1) hy) u.2)

omit [Fintype P] [DecidableEq I] in
theorem nonneg (u : P × List I) : 0 ≤ T.bound u :=
  (mul_nonneg (norm_nonneg _) (pow_nonneg T.pos.le _)).trans (T.majorant (mem_ball_self T.pos) u)

omit [DecidableEq I] in
theorem summable : Summable T.bound :=
  (summable_prod_of_nonneg T.nonneg).mpr ⟨fun p => (T.series p).summable,Summable.of_finite⟩

variable (χ : Multiplicative (Exponent n) →* (α → K))

omit [DecidableEq I] in
theorem sums {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    HasSum (fun u => χ (.ofAdd (A.index u)) t * T.raw u y) (A.read χ F y t) := by
  let f := fun u => χ (.ofAdd (A.index u)) t * T.raw u y
  have hs : Summable f := by
    let B := fun u : P × List I => ‖χ (.ofAdd (A.shift u.1)) t‖ * T.bound u
    have hB : 0 ≤ B := fun u => mul_nonneg (norm_nonneg _) (T.nonneg u)
    have hx : Summable B := (summable_prod_of_nonneg hB).mpr
      ⟨fun p => (T.series p).summable.mul_left ‖χ (.ofAdd (A.shift p)) t‖,Summable.of_finite⟩
    apply hx.of_norm_bounded
    intro u
    change ‖χ (.ofAdd (A.shift u.1) * .ofAdd (A.advance u.2)) t * T.raw u y‖ ≤
      ‖χ (.ofAdd (A.shift u.1)) t‖ * T.bound u
    rw [map_mul,Pi.mul_apply,norm_mul,norm_mul,mul_assoc,mul_comm _ ‖T.raw u y‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hv := A.advance_le χ (fun i => (norm_le_pi_norm (A.inputs χ t) i).trans ht) u.2
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (T.majorant hy u)
  have hf (p : P) : HasSum (fun w => f (p,w))
      (χ (.ofAdd (A.shift p)) t * F p (y,A.inputs χ t)) := by
    have hh := (T.series p).sums y (ball_subset_ball (T.ordinary p) hy) _ (ht.trans (T.input p))
    refine (hh.mul_left _).congr_fun fun w => ?_
    simp only [f,A.monomial_eq,raw]
    ring
  have he := (hs.hasSum.prod_fiberwise hf).unique (hasSum_fintype _)
  change (∑' u, f u) = A.read χ F y t at he
  rw [← he]
  exact hs.hasSum

omit [DecidableEq I] in
theorem grouped {t : α} {y : E} (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    HasSum (fun a => χ (.ofAdd a) t * T.coeff A a y) (A.read χ F y t) := by
  apply (A.group (T.sums A χ hy ht)).congr_fun
  intro a
  rw [coeff,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u hu => by rw [A.mem_terms.mp hu])

end Expansion
end Hilbert16.Flags.Generated
end
end -- module Hilbert16.Flags.Grouped

section -- module Hilbert16.Flags.Convergent



/-!
# A leading coefficient or exact vanishing for convergent flag combinations

Limits hold at every ordinary point in one ball and along any
filter on which all positive monomials tend to zero. In the
complex case the phases can be unbounded. The zero case gives
an exact identity on the common argument domain.
-/

noncomputable section
open Set Filter Function Metric Topology
namespace Hilbert16.Flags.Generated.Expansion
variable {K E P I α : Type*} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
  [Fintype P] [Fintype I] {n : ℕ} {b : E} {F : P → Space E I K → K}
  (T : Expansion b F) (A : Generators n P I)
  (χ : Multiplicative (Exponent n) →* (α → K))

public def remainder (a e : Exponent n) (y : E) (t : α) : K :=
  if e = a then 0 else χ (.ofAdd (e-a)) t * T.coeff A e y

theorem remainder_eq (a : Exponent n) {y : E} {t : α} (hy : y ∈ ball b T.radius)
    (ht : ‖A.inputs χ t‖ ≤ T.radius) :
    ∑' e, T.remainder A χ a e y t = χ (.ofAdd (-a)) t * A.read χ F y t - T.coeff A a y := by
  have hh := ((T.grouped A χ hy ht).mul_left (χ (.ofAdd (-a)) t)).sub
    (hasSum_ite_eq a (T.coeff A a y))
  refine (hh.congr_fun fun e => ?_).tsum_eq
  have he : χ (.ofAdd (-a)) t * χ (.ofAdd e) t = χ (.ofAdd (e-a)) t := by
    rw [sub_eq_add_neg,add_comm]
    exact (congrFun (map_mul χ (.ofAdd (-a)) (.ofAdd e)) t).symm
  simp only [remainder,← mul_assoc,he]
  by_cases h : e = a <;> simp [h]

variable [NormedSpace ℝ E]

theorem vanishes (h : T.array A = 0) {y : E} {t : α}
    (hy : y ∈ ball b T.radius) (ht : ‖A.inputs χ t‖ ≤ T.radius) : A.read χ F y t = 0 := by
  have hz (e) : T.coeff A e y = 0 := T.zero_on A (by rw [h]; rfl) hy
  have hh := T.grouped A χ hy ht
  simp only [hz,mul_zero] at hh
  exact hh.unique hasSum_zero

variable {l : Filter α} {a : Exponent n} {ord : α → E} {y : E}

theorem remainder_small (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y))
    (hz : ∀ e, e < a → (T.array A).coeff e = 0) :
    Tendsto (fun t => ∑' e, T.remainder A χ a e (ord t) t) l (𝓝 0) := by
  let B := fun e => ∑ u ∈ A.terms e, T.bound u
  have hB : Summable B := (A.group T.summable.hasSum).summable
  have hnon (e) : 0 ≤ B e := Finset.sum_nonneg fun _ _ => T.nonneg _
  have hout := ho.eventually (isOpen_ball.mem_nhds hy)
  have he (e) : Tendsto (fun t => T.remainder A χ a e (ord t) t) l (𝓝 0) := by
    rcases lt_trichotomy e a with hlt | rfl | hgt
    · apply tendsto_const_nhds.congr'
      filter_upwards [hout] with t ht
      simp [remainder,T.zero_on A (hz e hlt) ht]
    · simpa [remainder] using (tendsto_const_nhds (x := (0:K)) (f := l))
    · have hh := (hχ _ (sub_pos.mpr hgt)).mul ((T.analytic A e _ hy).continuousAt.tendsto.comp ho)
      simpa [remainder,hgt.ne',Function.comp_def] using hh
  have hb : ∀ᶠ t in l, ∀ e, ‖T.remainder A χ a e (ord t) t‖ ≤ B e := by
    filter_upwards [hout,A.uniform_tail χ hχ a T.pos] with t ht hu e
    rcases lt_trichotomy e a with hlt | rfl | hgt
    · simpa [remainder,T.zero_on A (hz e hlt) ht] using hnon e
    · simpa [remainder] using hnon e
    · rw [remainder,if_neg hgt.ne',coeff,Finset.sum_apply,Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u him => ?_)
      have hi := A.mem_terms.mp him
      rw [norm_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hi ▸ hu u (hi.symm ▸ hgt)) (norm_nonneg _)).trans
        (T.majorant ht u)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hB he hb

/-- The order can be any lower bound of the formal support.
At the least exponent the limiting germ is nonzero. -/
theorem scaled_limit (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y))
    (hz : ∀ e, e < a → (T.array A).coeff e = 0) :
    Tendsto (fun t => χ (.ofAdd (-a)) t * A.read χ F (ord t) t) l (𝓝 (T.coeff A a y)) := by
  have hm := (T.remainder_small A χ hχ hy ho hz).add
    ((T.analytic A a _ hy).continuousAt.tendsto.comp ho)
  rw [zero_add] at hm
  apply hm.congr'
  filter_upwards [ho.eventually (isOpen_ball.mem_nhds hy),
    (tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
      (eventually_le_nhds T.pos)] with t ht hv
  simp only [Function.comp_apply,T.remainder_eq A χ a ht hv,sub_add_cancel]

theorem zero_eventually (hχ : ∀ e, 0 < e → Tendsto (χ (.ofAdd e)) l (𝓝 0))
    (hy : y ∈ ball b T.radius) (ho : Tendsto ord l (𝓝 y)) (hz : T.array A = 0) :
    ∀ᶠ t in l, A.read χ F (ord t) t = 0 := by
  filter_upwards [ho.eventually (isOpen_ball.mem_nhds hy),
    (tendsto_zero_iff_norm_tendsto_zero.mp (A.inputs_small χ hχ)).eventually
      (eventually_le_nhds T.pos)] with t ht hv
  exact T.vanishes A χ hz ht hv

end Hilbert16.Flags.Generated.Expansion
end
end -- module Hilbert16.Flags.Convergent

section -- module Hilbert16.Flags.GeneratedLimit



/-! Signed asymptotics of analytic monomial combinations in a real flag box. -/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Scales
open Flags Flags.Generated
variable {B : Box} {n : ℕ} (D : Scales B n)

variable {P I : Type*} [Fintype P] [Fintype I] (A : Generators n P I)
  (F : P → Space B.Y I ℝ → ℝ)

omit [Fintype I] in
theorem normalize_generated (a : Exponent n) :
    D.normalize a (D.generated A F) =
    fun q => D.character (.ofAdd (-a)) q * A.read D.character F q.2 q := by
  ext q
  change A.read _ _ _ _ / Real.exp (-D.charge a q) = Real.exp (-D.charge (-a) q) * _
  rw [charge_neg, Pi.neg_apply, Real.exp_neg, neg_neg, div_eq_inv_mul, inv_inv]

variable {F} (T : Flags.Generated.Expansion B.b F)

theorem generated_first (h : T.array A ≠ 0) : Nonempty (D.First (D.generated A F)) := by
  obtain ⟨a,hn,hz⟩ := Series.exists_leading h
  refine ⟨⟨a,T.coeff A a,T.center A a,
    fun he => hn ((AnalyticGerm.of_eq_zero (T.center A a)).mpr he),?_⟩⟩
  rw [normalize_generated]
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  exact T.scaled_limit A D.character (fun _ he => D.small he y) hy tendsto_snd hz

theorem generated_zero (h : T.array A = 0) :
    ∀ᶠ y in 𝓝 B.b, D.generated A F =ᶠ[B.free ×ˢ 𝓝 y] 0 := by
  filter_upwards [ball_mem_nhds B.b T.pos] with y hy
  exact T.zero_eventually A D.character (fun _ he => D.small he y) hy tendsto_snd h

theorem generated_asymptotic (hf : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) :
    D.Asymptotic (D.generated A F) := by
  classical
  obtain ⟨T⟩ := exists_expansion hf
  by_cases h : T.array A = 0
  · exact Or.inl ((D.generated_zero A T h).mono (fun _ he => tendsto_const_nhds.congr' he.symm))
  exact Or.inr (D.generated_first A T h)

end Hilbert16.Elimination.Scales
end
end -- module Hilbert16.Flags.GeneratedLimit

section -- module Hilbert16.Flags.Regular



/-!
# The algebra of convergent functions on a real flag

Local equality is required on open neighborhoods of the
eventual chart points. Thus derivative recipes and identities
of zero sets refer to the same representatives.
-/

noncomputable section
open Function Set Filter Metric Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated

theorem Box.ranges_le_nearby (B : Box) : B.ranges ≤ B.nearby :=
  fun _ h => (eventually_bind.mp h).mono fun _ he => he.self_of_nhds

namespace Scales
variable {B : Box} {n : ℕ} (D : Scales B n)

variable {P I : Type} [Fintype P] [Fintype I]

theorem regular_generated (A : Generators n P I) {F : P → Space B.Y I ℝ → ℝ}
    (h : ∀ p, AnalyticAt ℝ (F p) (B.b,0)) : D.Regular (D.generated A F) :=
  ⟨P,I,inferInstance,inferInstance,A,F,h,.rfl⟩

theorem Regular.congr {D : Scales B n} {f g : B.Scalar}
    (h : D.Regular f) (he : f =ᶠ[B.nearby] g) : D.Regular g := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := h
  exact ⟨P,I,hP,hI,A,F,hF,hf.trans he⟩

theorem regular_term (d : Exponent n) {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {f : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ f (B.b,0)) :
    D.Regular (D.monomial d * (f ∘ D.args s)) := by
  let A : Generators n Unit I := ⟨fun _ => d,s,hs⟩
  refine (D.regular_generated A (fun _ => hf)).congr (.of_forall fun q => ?_)
  change (∑ _ : Unit, D.monomial d q * f (D.args s q)) = _
  simp

theorem regular_comp {s : I → Exponent n} (hs : ∀ i, 0 < s i)
    {f : Space B.Y I ℝ → ℝ} (hf : AnalyticAt ℝ f (B.b,0)) :
    D.Regular (f ∘ D.args s) := by
  simpa using D.regular_term 0 hs hf

theorem regular_ordinary {f : B.Y → ℝ} (hf : AnalyticAt ℝ f B.b) :
    D.Regular (fun q => f q.2) :=
  D.regular_comp (s := Empty.elim) (fun i => i.elim) (f := f ∘ Prod.fst)
    (hf.comp analyticAt_fst)

theorem regular_const (c : ℝ) : D.Regular (fun _ => c) :=
  D.regular_ordinary (f := fun _ => c) analyticAt_const

theorem regular_monomial (d : Exponent n) : D.Regular (D.monomial d) := by
  have h := D.regular_term d (s := Empty.elim) (fun i => i.elim) (f := fun _ => 1) analyticAt_const
  exact h.congr (.of_forall fun _ => mul_one _)

theorem analytic_restrict {J : Type} [Fintype J] (e : I → J) :
    AnalyticAt ℝ (restrict (B := B) e) (B.b,0) :=
  analyticAt_fst.prod (AnalyticAt.pi fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) (e i)).analyticAt _).comp analyticAt_snd)

theorem restricted {J : Type} [Fintype J] (e : I → J) {F : Space B.Y I ℝ → ℝ}
    (h : AnalyticAt ℝ F (B.b,0)) : AnalyticAt ℝ (F ∘ restrict e) (B.b,0) :=
  h.comp_of_eq (analytic_restrict e) rfl

variable {D} {f g : B.Scalar}

theorem Regular.add (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f+g) := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨Q,J,hQ,hJ,U,G,hG,hg⟩ := hg
  let T : Generators n (P ⊕ Q) (I ⊕ J) := ⟨Sum.elim A.shift U.shift,
    Sum.elim A.step U.step,by rintro (i|j); exacts [A.pos i,U.pos j]⟩
  let H : P ⊕ Q → Space B.Y (I ⊕ J) ℝ → ℝ :=
    Sum.elim (fun p => F p ∘ restrict Sum.inl) (fun q => G q ∘ restrict Sum.inr)
  have ha : ∀ p, AnalyticAt ℝ (H p) (B.b,0) := by
    rintro (p | q)
    · exact restricted Sum.inl (hF p)
    exact restricted Sum.inr (hG q)
  have he : D.generated T H = D.generated A F + D.generated U G := by
    ext x
    unfold generated Generators.read
    rw [Fintype.sum_sum_type]
    rfl
  exact (D.regular_generated T ha).congr (he.symm ▸ hf.add hg)

theorem Regular.mul (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f*g) := by
  obtain ⟨P,I,hP,hI,A,F,hF,hf⟩ := hf
  obtain ⟨Q,J,hQ,hJ,U,G,hG,hg⟩ := hg
  let T : Generators n (P × Q) (I ⊕ J) := ⟨fun r => A.shift r.1 + U.shift r.2,
    Sum.elim A.step U.step,by rintro (i|j); exacts [A.pos i,U.pos j]⟩
  let H : P × Q → Space B.Y (I ⊕ J) ℝ → ℝ :=
    fun r => (F r.1 ∘ restrict Sum.inl) * (G r.2 ∘ restrict Sum.inr)
  have ha (r) : AnalyticAt ℝ (H r) (B.b,0) :=
    (restricted Sum.inl (hF r.1)).mul (restricted Sum.inr (hG r.2))
  have he : D.generated T H = D.generated A F * D.generated U G := by
    ext x
    simp only [generated,Pi.mul_apply,Generators.read,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change D.monomial (A.shift p + U.shift q) x * (F p (D.args A.step x) * G q (D.args U.step x)) =
      (D.monomial (A.shift p) x * F p (D.args A.step x)) * (D.monomial (U.shift q) x * G q (D.args U.step x))
    rw [D.add,Pi.mul_apply]
    ring
  exact (D.regular_generated T ha).congr (he.symm ▸ hf.mul hg)

theorem Regular.smul (hf : D.Regular f) (c : ℝ) : D.Regular (c • f) :=
  (D.regular_const c).mul hf

theorem Regular.neg (hf : D.Regular f) : D.Regular (-f) := by
  simpa using hf.smul (-1)

theorem Regular.sub (hf : D.Regular f) (hg : D.Regular g) : D.Regular (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Regular.sum {J : Type*} {F : J → B.Scalar} (s : Finset J)
    (h : ∀ i ∈ s, D.Regular (F i)) : D.Regular (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => exact D.regular_const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Regular.normalize (hf : D.Regular f) (a : Exponent n) : D.Regular (D.normalize a f) := by
  refine ((D.regular_monomial (-a)).mul hf).congr (.of_forall fun q => ?_)
  simp [Scales.normalize,monomial,charge_neg,Real.exp_neg,div_eq_inv_mul]

end Scales
end Hilbert16.Elimination
end
end -- module Hilbert16.Flags.Regular

section -- module Hilbert16.Elimination.Convergent



/-!
# Exact elimination for convergent monomial expressions

All lexicographically positive monomials can be independent
arguments of an ordinary analytic function. Introduce their
graphs and use Proposition 3.23. This gives the exact conclusion
directly for this class on every saturated initial chart.
-/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Elimination
open Flags Flags.Generated
namespace Scales

variable {B : Box} {n : ℕ} (D : Scales B n)
  {P I : Type} [Fintype P] [Fintype I] (A : Generators n P I) (F : P → Space B.Y I ℝ → ℝ)

namespace Presentation

public def data (z : Space B.Y I ℝ) := fun p => F p z
public def graph (q : B.X × B.Y) : E B I := (q,A.inputs D.character q)

public def system (q : E B I) := (main D A F q)^2 + ∑ i, (side D A i q)^2

theorem expr (hd : D.Exponential) : ExpExpr (data F ∘ args) (system D A F) := by
  let H := data F ∘ args
  let L := ContinuousLinearMap.fst ℝ (B.X × B.Y) (I → ℝ)
  have ht (p : P) : ExpExpr H (fun q : E B I => D.monomial (A.shift p) q.1 * F p (args q)) :=
    ((hd.mono (A.shift p)).pullZero L H).mul (ExpExpr.leaf (h := H) (ContinuousLinearMap.proj p))
  have hu (i : I) : ExpExpr H (side D A i) :=
    (ExpExpr.input ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))).sub
      ((hd.mono (A.step i)).pullZero L H)
  have hm : ExpExpr H (main D A F) := by
    rw [show main D A F = ∑ p, fun q => D.monomial (A.shift p) q.1 * F p (args q) by
      ext q; rw [Finset.sum_apply]; rfl]
    exact ExpExpr.sum _ fun p _ => ht p
  rw [show system D A F = main D A F ^ 2 + ∑ i, side D A i ^ 2 by
    ext q; simp only [Pi.add_apply,Pi.pow_apply,Finset.sum_apply,system]]
  exact hm.square.add (ExpExpr.sum _ fun i _ => (hu i).square)

theorem zeros (q : E B I) : system D A F q = 0 ↔ D.generated A F q.1 = 0 ∧ q = graph D A q.1 := by
  have h (i : I) (_ : i ∈ Finset.univ) := sq_nonneg (side D A i q)
  rw [system,add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg h),
    Finset.sum_eq_zero_iff_of_nonneg h]
  simp only [sq_eq_zero_iff,Finset.mem_univ,true_implies,side,sub_eq_zero]
  have he : (∀ i, q.2 i = D.monomial (A.step i) q.1) ↔ q = graph D A q.1 :=
    ⟨fun hi => Prod.ext rfl (funext hi),fun hh i => congrFun (congrArg Prod.snd hh) i⟩
  rw [he]
  refine and_congr_left fun hh => ?_
  rw [hh]
  rfl

theorem isolated {q : B.X × B.Y} (h : q ∈ isolatedZeros (D.generated A F)) :
    graph D A q ∈ isolatedZeros (system D A F) := by
  refine Continuation.lift_isolated continuousAt_fst ((zeros D A F _).mpr ⟨h.1,rfl⟩) ?_ h
  refine Eventually.of_forall fun z hz => ?_
  obtain ⟨hz,he⟩ := (zeros D A F z).mp hz
  exact ⟨hz,fun hh => he.trans (congrArg (graph D A) hh)⟩

omit [Fintype P] [Fintype I] in
theorem limit : Tendsto (args ∘ graph D A ∘ B.atHit) atTop (𝓝 (B.b,0)) :=
  B.hy.prodMk_nhds ((A.inputs_small D.character (fun _ h => D.small h B.b)).comp B.hits)

end Presentation
open Presentation

/-- There are only finitely many possible late isolated hits
even with arbitrarily large signed monomial prefactors. -/
theorem finite_generated (hd : D.Exponential) (hF : ∀ p, AnalyticAt ℝ (F p) (B.b,0))
    (hi : B.Isolated (D.generated A F)) :
    ∃ K : Set (B.X × B.Y), K.Finite ∧ ∀ᶠ i in atTop, B.atHit i ∈ K := by
  have ha : AnalyticAt ℝ (data F) (B.b,0) := AnalyticAt.pi hF
  obtain ⟨V,hV,hk⟩ := (expr D A F hd).structural.finite_near (π := Presentation.args)
    isOpen_univ (JetPoly.leaf Jet.base).rational ha
  refine ⟨_,hk.image Prod.fst,?_⟩
  filter_upwards [hi,(limit D A).eventually hV] with i hi hV
  exact ⟨graph D A (B.atHit i),⟨⟨mem_univ _,hV⟩,isolated D A F hi⟩,rfl⟩

theorem exact_regular {D : Scales B n} {f : B.Scalar} (hd : D.Exponential) (hn : 0 < n)
    (hf : D.Regular f) : ¬ B.Isolated f := by
  intro hi
  obtain ⟨P,I,_,_,A,F,hF,h⟩ := hf
  have he : B.SameZeros f (D.generated A F) := by
    filter_upwards [B.hits.eventually (eventually_bind.mp h)] with i hi
    exact hi.mono fun _ he => by rw [he]
  obtain ⟨K,hK,ht⟩ := finite_generated D A F hd hF (hi.transfer he)
  let u := D.Z ⟨0,hn⟩
  obtain ⟨M,hM⟩ := (hK.image u).bddAbove
  obtain ⟨i,hi,hu⟩ := (ht.and (((D.grows B.b ⟨0,hn⟩).comp B.hits).eventually_gt_atTop M)).exists
  exact hu.not_ge (hM (mem_image_of_mem _ hi))

end Scales

theorem Flagged.exact_regular {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
    {f : C.box.Scalar} (hf : C.weights.Regular f) : ¬ C.box.Isolated f :=
  Scales.exact_regular C.exponential (Nat.zero_lt_succ _) hf

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Convergent

section -- module Hilbert16.Elimination.Calibrated



/-!
# Exact lift through a calibrated coordinate block

The map returns the remaining inputs and the derivative
coordinate. The implicit sheet restores the transverse state.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

namespace Calibrated
variable (R : Calibrated C D)

variable {R}
end Calibrated
end Hilbert16.Elimination.Box.Axis
end
end -- module Hilbert16.Elimination.Calibrated

section -- module Hilbert16.Elimination.Inverse



/-!
# Inversion with radii that are powers of a small parameter (§8.3)

The perturbed map only needs a bound on the difference of its first
derivative from that of the original map. The centre of the image
ball moves with the perturbed map.
-/

noncomputable section
open Metric Filter Function Set Topology
namespace Hilbert16.Elimination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → E} {x : E} {A : E →L[ℝ] E} {σ M B ε : ℝ}

/-- Stability of the Newton ball under a perturbation of the derivative. -/
theorem newton_of_perturbation (hp : 0 < σ) (hi : Injective A)
    (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E) (hA : ‖A‖ ≤ M)
    (hB : 0 ≤ B)
    (hf : ∀ y ∈ closedBall x σ, ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ B)
    (hg : ∀ y ∈ closedBall x σ, DifferentiableAt ℝ g y ∧ ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ ε)
    (hsmall : M * (B * σ + ε) ≤ 1/2) : Newton g A x σ := by
  have hd (y) (hy : y ∈ closedBall x σ) : DifferentiableAt ℝ (fderiv ℝ f) y :=
    ((hf y hy).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb (y) (hy : y ∈ closedBall x σ) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (hf y hy).2
  refine ⟨hp,hi,fun y hy => (hg y hy).1,fun y hy => ?_⟩
  have h₁ := (convex_closedBall x σ).norm_image_sub_le_of_norm_fderiv_le hd hb hy
    (mem_closedBall_self hp.le)
  have h₂ : ‖x-y‖ ≤ σ := by rw [← dist_eq_norm,dist_comm]; exact hy
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hB)
  have h₄ : ‖fderiv ℝ f x - fderiv ℝ g y‖ ≤ B*σ + ε := by
    have hh := dist_triangle (fderiv ℝ f x) (fderiv ℝ f y) (fderiv ℝ g y)
    rw [dist_comm (fderiv ℝ f y)] at hh
    simp only [dist_eq_norm] at hh
    exact hh.trans (add_le_add h₃ (hg y hy).2)
  rw [← hinv,← ContinuousLinearMap.comp_sub]
  exact (A.opNorm_comp_le _).trans ((mul_le_mul hA h₄ (norm_nonneg _) ((norm_nonneg _).trans hA)).trans hsmall)

/-- One concrete choice of the relative domain radius, made before
the parameter or the approximation accuracy is chosen. -/
public def radiusFactor (C c₀ : ℝ) := min (c₀/2) (1/(4*C^2))

theorem radiusFactor_pos {C c₀ : ℝ} (hC : 0 < C) (h₀ : 0 < c₀) : 0 < radiusFactor C c₀ :=
  lt_min (half_pos h₀) (by positivity)

variable {C c₀ a b c r N : ℝ}

theorem newton_power (hr : 0 < r) (hr' : r ≤ 1) (hC : 0 < C) (h₀ : 0 < c₀)
    (ha : a ≤ N) (hb : b+c ≤ N)
    (hi : Injective A) (hinv : A.comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E)
    (hA : ‖A‖ ≤ C*r^(-c))
    (hf : ∀ y ∈ ball x (c₀*r^a), ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ C*r^(-b))
    (hg : ∀ y ∈ ball x (c₀*r^a), DifferentiableAt ℝ g y ∧
      ‖fderiv ℝ g y - fderiv ℝ f y‖ ≤ r^c / (4*C)) :
    Newton g A x (radiusFactor C c₀ * r^N) := by
  let η := radiusFactor C c₀
  have hη : 0 < η := radiusFactor_pos hC h₀
  have hs : closedBall x (η*r^N) ⊆ ball x (c₀*r^a) := by
    apply closedBall_subset_ball
    have hu : η < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self h₀)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr' ha) hη.le).trans_lt
      (mul_lt_mul_of_pos_right hu (Real.rpow_pos_of_pos hr _))
  have hp : 0 < η*r^N := mul_pos hη (Real.rpow_pos_of_pos hr _)
  refine newton_of_perturbation hp hi hinv hA (by positivity) (fun _ h => hf _ (hs h))
    (fun _ h => hg _ (hs h)) ?_
  have hd : r^N ≤ r^b*r^c := by
    rw [← Real.rpow_add hr]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr' hb
  have he : η * (4*C^2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  calc
    _ ≤ C*r^(-c)*(C*r^(-b)*(η*(r^b*r^c)) + r^c/(4*C)) := by gcongr
    _ = C^2*η + 1/4 := by rw [Real.rpow_neg hr.le,Real.rpow_neg hr.le]; field_simp
    _ ≤ _ := by linarith

/-- Image radius and linear estimate for the inverse, for either the
original or the perturbed map. -/
theorem Newton.power_solution [CompleteSpace E] {η : ℝ} {p : E}
    (h : Newton g A x (η*r^N)) (hr : 0 < r) (hC : 0 < C) (hA : ‖A‖ ≤ C*r^(-c))
    (hp : p ∈ ball (g x) (η/(2*C)*r^(N+c))) :
    ∃ y ∈ ball x (η*r^N), g y = p ∧ dist y x ≤ 2*C*r^(-c)*dist p (g x) := by
  have hh : ‖A (p-g x)‖ ≤ C*r^(-c)*dist p (g x) := by
    rw [dist_eq_norm]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h₁ : C*r^(-c)*dist p (g x) < η*r^N/2 := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (mem_ball.mp hp) (by positivity : 0 < C*r^(-c)))
    rw [Real.rpow_add hr,Real.rpow_neg hr.le]
    field_simp
  obtain ⟨y,hy,hg,hd⟩ := h.solve (hh.trans_lt h₁)
  exact ⟨y,hy,hg,by linarith⟩

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Inverse

section -- module Hilbert16.Elimination.Correction



/-!
# Calibration moves the inputs (§§8.3, 8.89)

A fixed forward map may initially hit only approximately.
Newton correction in shrinking balls changes the anchor
sequence and preserves the limit of the ordinary coordinates.
-/

noncomputable section
open Function Filter Set Metric Topology
namespace Hilbert16.Elimination.Box

variable {D : Box}

namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

namespace Approximate
variable (R : Approximate C D)

theorem correct : ∃ H, R.Calibrates H := by
  classical
  let S := fun i q => q ∈ Metric.ball (D.atHit i) (R.radius i) ∧
    R.forward q = R.goal i ∧ dist q (D.atHit i) ≤ 2 * R.cost i
  have h : ∀ᶠ i in atTop, ∃ q, S i q := by
    filter_upwards [R.ball,R.defect] with i hi hd
    obtain ⟨u,hu,he,ht⟩ := hi.solve (p := R.J (R.goal i)) hd
    exact ⟨u,hu,R.J.injective he,ht⟩
  let q := fun i => Classical.epsilon (S i)
  have hq : ∀ᶠ i in atTop, S i (q i) := h.mono fun _ hi => Classical.epsilon_spec hi
  have ht : Tendsto (fun i => dist (D.atHit i) (q i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ R.small
    filter_upwards [hq] with i hi
    rw [dist_comm]
    exact hi.1.le
  exact ⟨⟨q,ht⟩,hq⟩

end Approximate
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Correction

section -- module Hilbert16.Elimination.DividedBound



/-!
# Uniform value bounds for a divided equation (§8.89)

Only an upper bound on the coefficient mass is needed here.
The derivative centre and the evaluation point may both move.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {s : Filter ι} {m : ℕ}

theorem value_bound {b : ℕ → ℝ} {g u M : ℝ}
    (h : mass m b ≤ M) : |value m g b u| ≤ |g*u^m/m.factorial| + max 1 M * size m u := by
  apply (abs_add_le _ _).trans
  refine add_le_add le_rfl ?_
  rw [size,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [mul_div_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_right (bounded_coeff (Finset.mem_range.mp hj) h) (abs_nonneg _)

theorem Centre.bounded (D : Centre s m) {r : ι → ℝ} {u M : ℝ}
    (hu : Tendsto (fun i => D.w i / r i) s (𝓝 u))
    (hM : ∀ᶠ i in s, D.H i / r i^(2*m.factorial) ≤ M) :
    ∃ B, ∀ᶠ i in s, |D.field i / r i^m| ≤ B := by
  obtain ⟨a,b,ha,hb,he⟩ := D.expand
  let y i := D.w i / r i / a i
  have hy : Tendsto y s (𝓝 (u/D.g)) := hu.div ha D.hg
  have hz : Tendsto (fun i => size m (y i)) s (𝓝 (size m (u/D.g))) :=
    tendsto_finsetSum _ fun j _ => ((hy.pow j).div_const _).abs
  have hh := (((hb.mul (hy.pow m)).div_const (m.factorial:ℝ)).abs).add (hz.const_mul (max 1 M))
  let B := |D.g * (u/D.g)^m / m.factorial| + max 1 M * size m (u/D.g) + 1
  refine ⟨B,?_⟩
  filter_upwards [he,hM,hh.eventually (eventually_le_nhds (lt_add_one _))] with i hi hM hB
  rw [hi,value_rescale,div_right_comm]
  have hc : mass m (quotients m (D.c i) (r i)) ≤ M := by rw [mass_rescale]; exact hM
  exact (value_bound hc).trans hB

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {l : Filter P} {f : P × ℝ → ℝ} {t : ℝ}

theorem Contact.divided_bound (C : Contact l f t m) {p : ι → P} {r u : ι → ℝ} {v M : ℝ}
    (hp : Tendsto p s l) (hr : Tendsto r s (𝓝 0)) (hn : ∀ᶠ i in s, r i ≠ 0)
    (hu : Tendsto u s (𝓝 v)) (hM : ∀ᶠ i in s, C.H (p i) / r i^(2*m.factorial) ≤ M) :
    ∃ B, ∀ᶠ i in s, |C.divided (p i) (r i) (u i)| ≤ B := by
  have h₁ : Tendsto (fun i => r i * u i) s (𝓝 0) := by simpa only [zero_mul] using hr.mul hu
  have h₂ := hp.prodMk h₁
  let D := C.along hp (C.chart.limit.comp h₂)
  have he : Tendsto (fun i => D.w i / r i) s (𝓝 v) := by
    refine hu.congr' ?_
    filter_upwards [hn,h₂.eventually C.chart.large] with i hi hj
    change u i = vertical f (m-1) (C.chart.restore (p i,r i*u i)) / r i
    rw [C.chart.apply_restore hj,mul_div_cancel_left₀ _ hi]
  exact D.bounded he hM

/-- A relative perturbation of the denominator and an additive
perturbation of the numerator preserve the uniform bound. -/
theorem perturbed_bound {r w f g : ι → ℝ} {B : ℝ}
    (hw : Tendsto (fun i => w i / r i) s (𝓝 1))
    (he : Tendsto (fun i => (g i - f i) / r i^m) s (𝓝 0))
    (hf : ∀ᶠ i in s, |f i / r i^m| ≤ B) :
    ∃ M, ∀ᶠ i in s, |g i / w i^m| ≤ M := by
  have ht : Tendsto (fun i => |(w i / r i)⁻¹ ^ m|) s (𝓝 1) := by
    simpa only [inv_one,one_pow,abs_one] using ((hw.inv₀ one_ne_zero).pow m).abs
  refine ⟨(1+max B 0)*2,?_⟩
  filter_upwards [hf,hw.eventually_ne one_ne_zero,
    he.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),
    ht.eventually (eventually_le_nhds (by norm_num : (1:ℝ) < 2))] with i hi hn he ht
  obtain ⟨h₁,h₂⟩ := div_ne_zero_iff.mp hn
  have h : g i / w i^m = ((g i - f i) / r i^m + f i / r i^m) * (w i / r i)⁻¹ ^ m := by
    rw [← add_div,sub_add_cancel,inv_div,div_pow]
    field_simp
  rw [h,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add he (hi.trans (le_max_left _ _)))) ht
    (abs_nonneg _) (by positivity)

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.DividedBound

section -- module Hilbert16.Elimination.Slice



/-!
# Re-expansion on slices with free inputs fixed at the hits (§8.89)

The reference parameters and widths may depend on the hit
number and on every ordinary variable except the rescaling
coordinate. The calibrated map need not be a product.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box
variable {D : Box}

namespace Axis
variable {B : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  {R : Calibrated C D} (E : D.Axis)

theorem continuous_coords : Continuous E.coords :=
  E.e.symm.continuous.comp (continuous_id.sub continuous_const)

theorem horizontal_limit : Tendsto E.horizontal (atTop ×ˢ 𝓝 D.b) (atTop ×ˢ 𝓝 E.b) :=
  tendsto_fst.prodMk ((E.continuous_coords.fst.tendsto _).comp tendsto_snd)

theorem height_limit : Tendsto E.height (atTop ×ˢ 𝓝 D.b) (𝓝 E.t) :=
  (E.continuous_coords.snd.tendsto _).comp tendsto_snd

namespace SectionWidth
variable {E} (T : SectionWidth C E)

theorem unit : ∀ᶠ q in atTop ×ˢ 𝓝 E.b, T.width q ≠ 0 := by
  filter_upwards [T.mass] with q hq he
  rw [he,zero_pow (by positivity),div_zero] at hq
  exact T.positive.not_ge hq.1

theorem bounded : ∃ M, ∀ᶠ q in atTop ×ˢ 𝓝 D.b, |T.numerator q / T.size q^m| ≤ M :=
  C.divided_bound (T.large.comp E.horizontal_limit) (T.small.comp E.horizontal_limit)
    (E.horizontal_limit.eventually T.unit) E.height_limit
    (E.horizontal_limit.eventually (T.mass.mono fun _ h => h.2))

variable {T}

theorem Accurate.bounded (h : T.Accurate R) : D.BoundedValues R.field := by
  obtain ⟨M,he⟩ := T.bounded
  obtain ⟨N,hn⟩ := perturbed_bound h.relative.self_of_nhds h.error.self_of_nhds he
  exact bounded_slice hn

end SectionWidth
end Axis
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Slice

section -- module Hilbert16.Elimination.RegularField



/-!
# From signed expansions to the exact descent

The independent ordinary derivatives are requested after the
map and the scalar field have been fixed. Each request may
subtract an ordinary analytic germ before taking a leading term.
-/

noncomputable section
open Filter Set Topology
namespace Hilbert16.Elimination
open Box

namespace Scales
variable {B : Box} {n : ℕ} {W : Scales B n} {F : B.Scalar}

theorem Differentiated.asymptotic (h : W.Differentiated F) : W.Asymptotic F := by
  simpa only [residual_zero,sub_zero] using h.derivative (fun _ => 0) analyticAt_const 0 0

theorem Differentiated.limits (h : W.Differentiated F) {g : B.Y → ℝ} (hg : AnalyticAt ℝ g B.b)
    (ht : B.Converges F g) : B.Limits F g :=
  limits_of_targets h.analytic hg ht.targets fun k v => (h.derivative g hg k v).resolved

theorem Differentiated.bounded (h : W.Differentiated F) (hb : B.BoundedValues F) :
    ∃ g, B.Converges F g ∧ B.Limits F g := by
  obtain ⟨g,hg,ht⟩ := h.asymptotic.bounded hb
  exact ⟨g,ht,h.limits hg ht⟩

end Scales

variable {N : (D : Box) → D.Scalar → Prop} {B D : Box} {F : B.Scalar} {n : ℕ}

theorem normalizes_of_first {σ : ℕ → ℕ} {hs : StrictMono σ} {W : Scales (B.sub σ hs) n}
    (H : W.First F) (hn : N (B.sub σ hs) (W.normalize H.order F))
    (hd : W.Differentiated (W.normalize H.order F)) : Normalizes N B F :=
  ⟨σ,hs,Or.inr ⟨_,_,hn,W.same _ _,hd.limits H.analytic H.limit,H.nonzero⟩⟩

theorem normalizes_of_identity {σ : ℕ → ℕ} {hs : StrictMono σ}
    (h : (B.sub σ hs).Identical F) : Normalizes N B F :=
  ⟨σ,hs,Or.inl h⟩

variable {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

theorem rescales_of_slice (hd : D.dim ≤ B.dim) {E : D.Axis} {R : Axis.Calibrated C D}
    {T : Axis.SectionWidth C E} (ha : T.Accurate R) {W : Scales D n}
    (h : W.Differentiated R.field) (hn : N D R.field) : Rescales N C := by
  obtain ⟨g,ht,hl⟩ := h.bounded ha.bounded
  exact ⟨D,E,R.field,g,hd,hn,⟨R.lift⟩,hl,⟨ha.reference.comparison ht⟩⟩

/-- Criteria on a forward map that initially misses the anchors.
The comparison and expansion conditions may be verified uniformly
over all corrections within the Newton estimate. -/
theorem rescales_of_approximate (R : Axis.Approximate C D) (hd : D.dim ≤ B.dim)
    (h : ∀ (H : Correction D) (hc : R.Calibrates H),
      ∃ (E : H.box.Axis) (T : Axis.SectionWidth C E) (n : ℕ) (W : Scales H.box n),
        T.Accurate (R.lift hc) ∧ W.Differentiated (R.lift hc).field ∧ N H.box (R.lift hc).field) :
    Rescales N C := by
  obtain ⟨H,hc⟩ := R.correct
  obtain ⟨E,T,n,W,ha,hw,hn⟩ := h H hc
  exact rescales_of_slice (D := H.box) hd ha hw hn

end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.RegularField

section -- module Hilbert16.Elimination.CentreImage



/-!
# Width of a monomialized coefficient function (§8.89, step 5a)

The leading coefficient must be a unit at the limiting hit.
Positivity of that unit and strict order of the monomial
follow from the real values of the coefficient function.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination
open Box Flags

namespace Scales
variable {D : Box} {n : ℕ} (W : Scales D n)

end Scales

namespace Box.Axis
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}

namespace CentreImage
variable (R : CentreImage C D)

theorem quotient_bound {j : ℕ} (hj : j < m-1) : D.BoundedValues (R.quotient j) := by
  apply bounded_slice (M := max 1 (R.limit+1))
  filter_upwards [(D.slice_limit D.b).eventually R.mass] with q hq
  apply bounded_coeff (c := quotients m (C.coeff (R.forward (D.slice q))) (R.width (D.slice q))) hj
  rw [mass_rescale]
  exact hq.2

end CentreImage
end Box.Axis
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.CentreImage

section -- module Hilbert16.Elimination.Moderate



/-!
# Power bounds for fixed differential expressions

The indices may include every point in a box. This permits uniform
estimates. Inverse Jacobian entries need only satisfy a power bound.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Floor

variable {ι : Type*} {l : Filter ι} {D : Floor l}
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : ι → E}

theorem moderate_of_bounded {B : ℝ} (h : ∀ᶠ i in l, ‖f i‖ ≤ B) : D.Moderate f :=
  ⟨0,max 1 B,lt_of_lt_of_le one_pos (le_max_left _ _),h.mono fun i hi => by
    simpa using hi.trans (le_max_right 1 B)⟩

theorem moderate_const (c : E) : D.Moderate (fun _ => c) :=
  moderate_of_bounded (B := ‖c‖) (Eventually.of_forall fun _ => le_rfl)

theorem Moderate.of_le {g : ι → F} (h : D.Moderate f) (he : ∀ᶠ i in l, ‖g i‖ ≤ ‖f i‖) :
    D.Moderate g := by
  obtain ⟨n,C,hC,h⟩ := h
  refine ⟨n,C,hC,?_⟩
  filter_upwards [h,he,D.pos] with i hi he hp
  exact (mul_le_mul_of_nonneg_right he (pow_nonneg hp.le _)).trans hi

theorem Moderate.congr (h : D.Moderate f) (he : f =ᶠ[l] g) : D.Moderate g :=
  h.of_le (he.mono fun i hi => by rw [hi])

theorem Moderate.norm (h : D.Moderate f) : D.Moderate (fun i => ‖f i‖) :=
  h.of_le (Eventually.of_forall fun _ => by simp)

theorem Moderate.add (h : D.Moderate f) (k : D.Moderate g) : D.Moderate (fun i => f i + g i) := by
  obtain ⟨n,C,hC,h⟩ := h
  obtain ⟨m,B,hB,k⟩ := k
  refine ⟨max n m,C+B,add_pos hC hB,?_⟩
  filter_upwards [D.valid,h,k] with i hi hf hg
  have hl := pow_le_pow_of_le_one hi.1.le hi.2 (le_max_left n m)
  have hr := pow_le_pow_of_le_one hi.1.le hi.2 (le_max_right n m)
  calc
    _ ≤ (‖f i‖ + ‖g i‖) * D.r i ^ max n m :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hi.1.le _)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hf)
        ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hg)

theorem Moderate.prodMk {g : ι → F} (h : D.Moderate f) (k : D.Moderate g) :
    D.Moderate (fun i => (f i,g i)) := by
  apply (h.norm.add k.norm).of_le
  refine Eventually.of_forall fun i => ?_
  simp only [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem Moderate.product {H : Type*} [NormedAddCommGroup H] {g : ι → F} {z : ι → H}
    (h : D.Moderate f) (k : D.Moderate g) (he : ∀ᶠ i in l, ‖z i‖ ≤ ‖f i‖ * ‖g i‖) :
    D.Moderate z := by
  obtain ⟨n,C,hC,h⟩ := h
  obtain ⟨m,B,hB,k⟩ := k
  refine ⟨n+m,C*B,mul_pos hC hB,?_⟩
  filter_upwards [D.pos,h,k,he] with i hi hf hg he
  rw [pow_add]
  apply (mul_le_mul_of_nonneg_right he (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul hf hg (by positivity) hC.le

theorem Moderate.apply [NormedSpace ℝ E] [NormedSpace ℝ F] {A : ι → E →L[ℝ] F}
    (h : D.Moderate A) (k : D.Moderate f) : D.Moderate (fun i => A i (f i)) :=
  h.product k (Eventually.of_forall fun i => (A i).le_opNorm _)

theorem Visible.inverse {f : ι → ℝ} (h : D.Visible f) : D.Moderate (fun i => (f i)⁻¹) := by
  obtain ⟨n,c,hc,h⟩ := h
  refine ⟨n,c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [D.pos,h] with i hi hu
  have hp := lt_of_lt_of_le (mul_pos hc (pow_pos hi _)) hu
  rw [norm_inv,inv_mul_le_iff₀ hp,← div_eq_mul_inv,le_div_iff₀ hc,mul_comm]
  exact hu

/-- A fixed power loss cannot destroy negligibility. -/
theorem Negligible.product {H : Type*} [NormedAddCommGroup H] {g : ι → F} {z : ι → H}
    (h : D.Negligible f) (k : D.Moderate g) (he : ∀ᶠ i in l, ‖z i‖ ≤ ‖f i‖ * ‖g i‖) :
    D.Negligible z := by
  obtain ⟨m,B,hB,k⟩ := k
  intro n
  have h₁ : Tendsto (fun i => D.r i * B) l (𝓝 0) := by simpa using D.zero.mul_const B
  filter_upwards [D.pos,h (n+1+m),k,he,h₁.eventually (eventually_le_nhds zero_lt_one)]
    with i hi hf hg he h₁
  calc
    _ ≤ D.r i ^ (n+1+m) * ‖g i‖ := he.trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    _ = D.r i ^ n * (D.r i * (‖g i‖ * D.r i ^ m)) := by rw [pow_add,pow_succ]; ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hi.le _) ((mul_le_mul_of_nonneg_left hg hi.le).trans h₁)

section Expressions

variable {X Y Z A : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Bounds on each requested jet individually. There is no common power
as the derivative order tends to infinity. -/
public def JetBounds (D : Floor l) (h : X → Y) (p : ι → X) : Prop :=
  ∀ {B : Type}
      [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {j : X → B}, Jet h j → D.Moderate (j ∘ p)

theorem JetBounds.polynomial {h : X → Y} {π : Z →L[ℝ] X} {p : ι → Z}
    (hJ : D.JetBounds h (π ∘ p)) (hp : D.Moderate p) {f : Z → A} (hf : JetPoly h π f) :
    D.Moderate (f ∘ p) := by
  induction hf with
  | leaf hj => exact hJ hj
  | var => exact hp
  | const c => exact moderate_const c
  | add _ _ ih ih' => exact ih.add ih'
  | linear u _ ih => exact (moderate_const u).apply ih
  | bilin u _ _ ih ih' => exact ((moderate_const u).apply ih).apply ih'

/-- Polynomial power bounds after any fixed regular implicit solve.
Only the undifferentiated inverse Jacobian is needed. -/
theorem sheet_jets {s : X → Y} {F : X × Y → Y} {U : Set X} {W : Set (X × Y)}
    (L : Sheet U W F s) (p : ι → X) (hm : ∀ᶠ i in l, p i ∈ U)
    (hp : D.Moderate p) (hs : D.Moderate (s ∘ p))
    (hi : D.Moderate (fun i => Ring.inverse (ds F (p i,s (p i)))))
    (hJ : D.JetBounds F (fun i => (p i,s (p i)))) : D.JetBounds s p := by
  let q := (ContinuousLinearMap.fst ℝ (X × Y) (Y →L[ℝ] Y))
  have hg : JetPoly F q (fun z => z.1.2) :=
    JetPoly.linear ((ContinuousLinearMap.snd ℝ X Y).comp q) JetPoly.var
  have hu : D.Moderate (Sheet.lift F s ∘ p) := (hp.prodMk hs).prodMk hi
  intro B _ _ _ j hj
  obtain ⟨G,hG,he⟩ := L.differential.jet hg (fun _ _ => rfl) hj
  have hb : D.JetBounds F (q ∘ (Sheet.lift F s ∘ p)) := hJ
  exact (hb.polynomial hu hG).congr (hm.mono fun i hi => he _ hi)

end Expressions
end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Elimination.Moderate

section -- module Hilbert16.Elimination.Dominance



/-!
# The dominant transverse term (§8.89, step 6)

If the mass is of strictly smaller size than the transverse
power, all the lower Taylor coefficients disappear. This
applies both to a visible centre with smaller width and to
a centre negligible at the transverse floor.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ}

theorem coeff_zero {b : ι → ℕ → ℝ} (h : Tendsto (fun i => mass m (b i)) l (𝓝 0))
    {j : ℕ} (hj : j < m-1) : Tendsto (fun i => b i j) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (eventually_lt_nhds (pow_pos hε (power m j)))] with i hi
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun hn => hi.not_ge
    ((pow_le_pow_left₀ hε.le hn _).trans (member_le_mass hj))

namespace Centre
variable (D : Centre l m) {r s : ι → ℝ} {u : ℝ}

theorem principal_nonzero (hv : u ≠ 0) : D.principal u ≠ 0 :=
  div_ne_zero (mul_ne_zero D.hg (pow_ne_zero _ (div_ne_zero hv D.hg))) (by positivity)

theorem dominant (hu : Tendsto (fun i => D.w i / r i) l (𝓝 u))
    (h : Tendsto (fun i => D.H i / r i^(2*m.factorial)) l (𝓝 0)) :
    Tendsto (fun i => D.field i / r i^m) l (𝓝 (D.principal u)) := by
  have h₁ : Tendsto (fun i => mass m (quotients m (D.c i) (r i))) l (𝓝 0) := by
    simp_rw [mass_rescale]
    exact h
  have h₂ := D.rescale (c := fun _ => 0) (fun _ hj => coeff_zero h₁ hj) hu
  simpa [leading_eval,value,principal] using h₂

/-- The normalized mass disappears when the centre width
is smaller and the corresponding unit is bounded. -/
theorem narrow {M : ℝ} (hs : ∀ᶠ i in l, s i ≠ 0)
    (hb : ∀ᶠ i in l, ‖D.H i / s i^(2*m.factorial)‖ ≤ M)
    (h : Tendsto (fun i => s i / r i) l (𝓝 0)) :
    Tendsto (fun i => D.H i / r i^(2*m.factorial)) l (𝓝 0) := by
  have h₁ := h.pow (2*m.factorial)
  rw [zero_pow (by positivity)] at h₁
  have ht := h₁.zero_mul_isBoundedUnder_le ⟨M,hb⟩
  refine ht.congr' ?_
  filter_upwards [hs] with i hi
  rw [div_pow,div_mul_div_comm,mul_comm (r i ^ _),mul_div_mul_left _ _ (pow_ne_zero _ hi)]

end Centre

namespace Floor
variable {D : Floor l} {f : ι → ℝ}

theorem Negligible.zero (h : D.Negligible f) : Tendsto f l (𝓝 0) := by
  apply squeeze_zero_norm' _ D.zero
  simpa only [pow_one] using h 1

theorem Visible.pow (h : D.Visible f) (k : ℕ) : D.Visible (fun i => f i ^ k) := by
  obtain ⟨n,c,hc,he⟩ := h
  refine ⟨n*k,c^k,pow_pos hc k,?_⟩
  filter_upwards [D.pos,he] with i hp hi
  rw [pow_mul,← mul_pow,norm_pow]
  exact pow_le_pow_left₀ (by positivity) hi _

theorem Negligible.div {g : ι → ℝ} (h : D.Negligible f) (k : D.Visible g) :
    D.Negligible (fun i => f i / g i) :=
  h.product k.inverse (Eventually.of_forall fun i => by rw [div_eq_mul_inv,norm_mul])

theorem visible_r (D : Floor l) : D.Visible D.r :=
  ⟨1,1,one_pos,Eventually.of_forall fun i => by simpa using le_abs_self (D.r i)⟩

end Floor

namespace Centre
variable (D : Centre l m) {L : Floor l}

theorem negligible (hw : L.Negligible D.w) (hc : L.Negligible D.H) : L.Negligible D.field := by
  intro n
  have hr := L.visible_r.pow n
  have ht := D.dominant (hw.div hr).zero (hc.div (hr.pow _)).zero
  have hh : D.principal 0 = 0 := by simp [principal,zero_pow (show m ≠ 0 by have := D.hm; omega)]
  rw [hh] at ht
  filter_upwards [ht.abs.eventually (eventually_le_nhds (by norm_num : |(0:ℝ)| < 1)),L.valid]
    with i hi hp
  rw [abs_div,abs_of_pos (pow_pos (pow_pos hp.1 n) m),div_le_one (pow_pos (pow_pos hp.1 n) m)] at hi
  refine hi.trans ?_
  have hh := pow_le_pow_of_le_one (pow_nonneg hp.1.le n) (pow_le_one₀ hp.1.le hp.2)
    (show 1 ≤ m by have := D.hm; omega)
  simpa only [pow_one] using hh

end Centre
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Dominance

section -- module Hilbert16.Elimination.Factors



/-!
# Changes of numerical floor (§8.89, steps 2, 5, 6)

The floor after a transverse promotion can differ from the
inherited floor. Bounds are transferred only in the direction
justified by visibility.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination.Floor
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {D L : Floor l}
  {E : Type*} [NormedAddCommGroup E] {f g : ι → E} {s : κ → ι}

theorem Visible.pull (h : D.Visible f) (hs : Tendsto s k l) : (D.pull hs).Visible (f ∘ s) := by
  obtain ⟨n,c,hc,h⟩ := h
  exact ⟨n,c,hc,hs.eventually h⟩

theorem Negligible.pull (h : D.Negligible f) (hs : Tendsto s k l) :
    (D.pull hs).Negligible (f ∘ s) := fun n => hs.eventually (h n)

theorem Visible.nonzero (h : D.Visible f) : ∀ᶠ i in l, f i ≠ 0 := by
  obtain ⟨n,c,hc,h⟩ := h
  filter_upwards [h,D.pos] with i hi hp
  exact norm_pos_iff.mp ((mul_pos hc (pow_pos hp _)).trans_le hi)

theorem Visible.of_le (h : D.Visible f) (he : ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖) : D.Visible g := by
  obtain ⟨n,c,hc,h⟩ := h
  refine ⟨n,c,hc,?_⟩
  filter_upwards [h,he] with i hi he
  exact hi.trans he

theorem Negligible.congr (h : D.Negligible f) (he : f =ᶠ[l] g) : D.Negligible g := by
  intro n
  filter_upwards [h n,he] with i hi he
  rwa [← he]

theorem Visible.congr (h : D.Visible f) (he : f =ᶠ[l] g) : D.Visible g :=
  h.of_le (he.mono fun i hi => by rw [hi])

theorem Visible.transfer (h : L.Visible f) (hL : D.Visible L.r) : D.Visible f := by
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨m,d,hd,hp⟩ := hL.pow n
  refine ⟨m,c*d,mul_pos hc hd,?_⟩
  filter_upwards [hp,L.pos,h] with i hp hl hi
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos hl _)] at hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hp hc.le).trans hi

theorem Moderate.transfer (h : L.Moderate f) (hL : D.Visible L.r) : D.Moderate f := by
  obtain ⟨n,c,hc,h⟩ := h
  obtain ⟨m,d,hd,hp⟩ := hL.pow n
  refine ⟨m,c/d,div_pos hc hd,?_⟩
  filter_upwards [hp,L.pos,h] with i hp hl hi
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos hl _)] at hp
  rw [le_div_iff₀ hd,mul_assoc,mul_comm (D.r i ^ m)]
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans hi

theorem visible_of_limit {v : E} (ht : Tendsto f l (𝓝 v)) (hv : v ≠ 0) : D.Visible f := by
  have hp := norm_pos_iff.mpr hv
  refine ⟨0,‖v‖/2,half_pos hp,?_⟩
  simpa using ht.norm.eventually (eventually_ge_nhds (half_lt_self hp))

theorem moderate_of_limit {v : E} (ht : Tendsto f l (𝓝 v)) : D.Moderate f :=
  moderate_of_bounded (ht.norm.eventually (eventually_le_nhds (lt_add_one _)))

variable {u v w : ι → ℝ}

theorem Visible.mul (hu : D.Visible u) (hv : D.Visible v) : D.Visible (fun i => u i * v i) := by
  obtain ⟨n,c,hc,h⟩ := hu
  obtain ⟨m,d,hd,k⟩ := hv
  refine ⟨n+m,c*d,mul_pos hc hd,?_⟩
  filter_upwards [h,k,D.pos] with i hi ki hp
  rw [pow_add,mul_mul_mul_comm,norm_mul]
  exact mul_le_mul hi ki (by positivity) (norm_nonneg _)

theorem Visible.factor (hu : D.Visible u) (hv : D.Moderate v)
    (he : ∀ᶠ i in l, u i = v i * w i) : D.Visible w := by
  obtain ⟨n,c,hc,h⟩ := hu
  obtain ⟨m,d,hd,k⟩ := hv
  refine ⟨n+m,c/d,div_pos hc hd,?_⟩
  filter_upwards [h,k,he,D.pos] with i hi ki he hp
  rw [div_mul_eq_mul_div,div_le_iff₀ hd,pow_add,← mul_assoc]
  rw [he,norm_mul] at hi
  have hh := mul_le_mul_of_nonneg_right hi (pow_nonneg hp.le m)
  rw [mul_comm ‖v i‖,mul_assoc ‖w i‖] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ki (norm_nonneg _))

theorem Negligible.factor (hu : D.Negligible u) (hv : D.Visible v)
    (he : ∀ᶠ i in l, u i = v i * w i) : D.Negligible w := by
  apply (hu.div hv).congr
  filter_upwards [he,hv.nonzero] with i hi hn
  rw [hi,mul_div_cancel_left₀ _ hn]

theorem Visible.of_pow {n : ℕ} (h : D.Visible (fun i => u i ^ n)) (hn : 0 < n)
    (ht : Tendsto u l (𝓝 0)) : D.Visible u := by
  apply h.of_le
  have hh := ht.norm
  rw [norm_zero] at hh
  filter_upwards [hh.eventually (eventually_le_nhds zero_lt_one)] with i hi
  simpa only [norm_pow,pow_one] using pow_le_pow_of_le_one (norm_nonneg (u i)) hi (show 1 ≤ n from hn)

theorem Visible.of_ratio (hv : D.Visible v) {c : ℝ}
    (ht : Tendsto (fun i => u i / v i) l (𝓝 c)) (hc : c ≠ 0) : D.Visible u := by
  refine (hv.mul (visible_of_limit ht hc)).congr ?_
  filter_upwards [hv.nonzero] with i hi
  exact mul_div_cancel₀ _ hi

end Hilbert16.Elimination.Floor
end
end -- module Hilbert16.Elimination.Factors

section -- module Hilbert16.Elimination.Tolerance



/-!
# Tolerances in the coarse branch (§§8.72, 8.77)

The data are indexed by an arbitrary filter, which can
include a varying point of a trial box. The required centre
tolerance is fixed before the transverse exponent is chosen.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Elimination
variable {ι : Type*} {l : Filter ι} {m : ℕ} {L : Floor l} {r : ι → ℝ}

namespace Floor
variable (L : Floor l) {f : ι → ℝ} {n k : ℕ}

variable {L}

theorem Within.weaken (h : L.Within n f) (hk : k ≤ n) : L.Within k f := by
  obtain ⟨C,h⟩ := h
  refine ⟨|C|,?_⟩
  filter_upwards [L.valid,h] with i hi hf
  exact hf.trans (mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one hi.1.le hi.2 hk)
    (pow_nonneg hi.1.le _) (abs_nonneg _))

theorem Within.ratio (h : L.Within n f) (hk : k < n) :
    Tendsto (fun i => f i / L.r i^k) l (𝓝 0) := by
  obtain ⟨C,h⟩ := h.weaken (show k+1 ≤ n from hk)
  have hc : Tendsto (fun i => C * L.r i) l (𝓝 0) := by simpa using L.zero.const_mul C
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [h,L.pos] with i hi hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
  simpa only [pow_succ',mul_assoc] using hi

theorem within_of_ratio {u : ℝ} (h : Tendsto (fun i => f i / L.r i^n) l (𝓝 u)) :
    L.Within n f := by
  refine ⟨|u|+1,?_⟩
  filter_upwards [h.abs.eventually (eventually_le_nhds (lt_add_one _)),L.pos] with i hi hp
  rwa [abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)] at hi

end Floor

namespace Centre
variable (D : Centre l m) {J M : ℕ}

/-- Dividing by the tolerance scale, rather than by the
possibly much smaller transverse scale, decouples the choices. -/
theorem coarse (hJ : M < J) (hw : L.Within J D.w)
    (hc : L.Within (M*(2*m.factorial)+1) D.H) :
    Tendsto (fun i => D.field i / L.r i^M) l (𝓝 0) := by
  have hu := hw.ratio hJ
  have hh := hc.ratio (lt_add_one _)
  simp_rw [pow_mul (L.r _) M] at hh
  have ht := D.dominant hu hh
  have hm : 0 < m := by have := D.hm; omega
  have he : D.principal 0 = 0 := by simp [principal,zero_pow hm.ne']
  rw [he] at ht
  have hk : Tendsto (fun i => D.field i / (L.r i^M)^m * (L.r i^M)^(m-1)) l (𝓝 0) := by
    simpa only [zero_mul] using ht.mul ((L.zero.pow M).pow (m-1))
  refine hk.congr' ?_
  filter_upwards [L.pos] with i hi
  have h₁ : (L.r i^M)^m = (L.r i^M)^(m-1) * L.r i^M := by rw [← pow_succ,Nat.sub_add_cancel hm]
  rw [h₁]
  field_simp

/-- This tolerance gives the transverse unit even when the
exact centre mass is zero. -/
theorem promoted {v : ℝ} (hw : Tendsto (fun i => D.w i / L.r i) l (𝓝 v))
    (hc : L.Within (2*m.factorial+1) D.H) :
    Tendsto (fun i => D.field i / L.r i^m) l (𝓝 (D.principal v)) :=
  D.dominant hw (hc.ratio (lt_add_one _))

/-- The dominant branches cannot occur in negligible mode. -/
theorem visible_of_dominant (hw : L.Visible D.w)
    (hc : Tendsto (fun i => D.H i / D.w i ^ (2*m.factorial)) l (𝓝 0)) : L.Visible D.field := by
  have he : Tendsto (fun i => D.w i / D.w i) l (𝓝 1) :=
    tendsto_const_nhds.congr' (hw.nonzero.mono fun _ hi => (div_self hi).symm)
  exact (hw.pow m).of_ratio (D.dominant he hc) (D.principal_nonzero one_ne_zero)

end Centre
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Tolerance

section -- module Hilbert16.Elimination.Change



/-!
# Composition of active coordinate changes (§8.89)

The old free coordinates are kept on the slices of the
new hits. This suffices to compose estimates on such slices.
The new free filter need not map into the old free filter.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Elimination.Box
variable (B : Box)

variable {B} {D E : Box} {F G : B.Scalar}

theorem Stable.mul (h : B.Stable F) (k : B.Stable G) : B.Stable (F*G) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨a*b,mul_ne_zero ha hb,h.mul k⟩

theorem Stable.pow (h : B.Stable F) (k : ℕ) : B.Stable (F^k) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a^k,pow_ne_zero _ ha,h.pow k⟩

theorem Stable.congr (h : B.Stable F) (he : F ∘ B.slice =ᶠ[B.slices] G ∘ B.slice) :
    B.Stable G := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.congr' he⟩

theorem Stable.visible (h : B.Stable F) (L : Floor (atTop : Filter ℕ)) :
    L.Visible (F ∘ B.atHit) := by
  obtain ⟨a,ha,h⟩ := h
  exact Floor.visible_of_limit (h.comp (tendsto_id.prodMk B.hy)) ha

theorem stable_of_limit {c : ℝ} (ht : Tendsto F B.ranges (𝓝 c)) (hc : c ≠ 0) :
    B.Stable F := ⟨c,hc,ht.comp (B.slice_limit B.b)⟩

namespace Change
variable (R : B.Change D)

theorem large : Tendsto (R.map ∘ D.slice) D.slices B.ranges :=
  ((B.slice_limit B.b).comp R.approach).congr' R.onSlice.symm

theorem pull (h : B.Stable F) : D.Stable (F ∘ R.map) := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc,(h.comp R.approach).congr' (R.onSlice.symm.mono fun _ he => congrArg F he)⟩

public def lift {G : D.Scalar} (h : D.SameZeros G (F ∘ R.map)) : D.Lift G F B.atHit where
  σ := R.σ
  inc := R.inc
  proj := R.map
  hit := R.hit
  cont := R.cont
  germ := by
    filter_upwards [h,R.unique] with i hi hu
    filter_upwards [hi,hu] with q hq hu
    exact ⟨hq,fun _ => hu⟩

end Change
end Hilbert16.Elimination.Box
end
end -- module Hilbert16.Elimination.Change

section -- module Hilbert16.Elimination.Monomial



/-!
# Monomial factors along a sequence of charts (§8.89)

At the numerical level a unit has a nonzero limit on the
slice through the free inputs of the hits. Its factorization
need not assert any uniform lower bound on a larger domain.
Signed leading estimates upgrade this to a first coefficient.
-/

noncomputable section
open Set Filter Function Topology
namespace Hilbert16.Elimination
open Flags

namespace Chart
variable (B : Chart)

theorem basic (a : Exponent B.n) : B.Unit (B.W.monomial a) a := by
  refine ⟨1,one_ne_zero,tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)⟩
  exact (div_self (B.W.pos _ _).ne').symm

variable {B} {D E : Chart} {F G : B.Scalar} {a b : Exponent B.n}

theorem monomial_of_stable (h : B.box.Stable F) : B.Monomial F := by
  refine ⟨0,?_⟩
  rwa [Unit,Scales.normalize_zero]

theorem Unit.mul (h : B.Unit F a) (k : B.Unit G b) : B.Unit (F*G) (a+b) := by
  apply (Box.Stable.mul h k).congr
  refine Eventually.of_forall fun q => ?_
  simp only [comp_apply,Scales.normalize,Scales.add,Pi.mul_apply,Pi.div_apply,div_mul_div_comm]

theorem Monomial.mul (h : B.Monomial F) (k : B.Monomial G) : B.Monomial (F*G) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨_,ha.mul hb⟩

theorem Monomial.pow (h : B.Monomial F) (k : ℕ) : B.Monomial (F^k) := by
  induction k with
  | zero => rw [pow_zero,← B.W.one]; exact ⟨0,B.basic 0⟩
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem Monomial.congr (h : B.Monomial F) (he : F ∘ B.box.slice =ᶠ[B.box.slices] G ∘ B.box.slice) :
    B.Monomial G := by
  obtain ⟨a,ha⟩ := h
  have ht : B.box.Stable (B.W.normalize a F) := ha
  exact ⟨a,ht.congr (he.mono fun q hq => congrArg (· / B.W.monomial a (B.box.slice q)) hq)⟩

theorem Compatible.pull {R : B.box.Change D.box} (hc : B.Compatible D R) (h : B.Monomial F) :
    D.Monomial (F ∘ R.map) := by
  obtain ⟨a,ha⟩ := h
  refine ((hc a).mul (monomial_of_stable (B := D) (R.pull ha))).congr ?_
  exact Eventually.of_forall fun _ => mul_div_cancel₀ _ (B.W.pos _ _).ne'

theorem Compatible.compose {R : B.box.Change D.box} {S : D.box.Change E.box}
    (hr : B.Compatible D R) (hs : D.Compatible E S) : B.Compatible E (R.compose S) :=
  fun a => hs.pull (hr a)

theorem compatible_sub (B : Chart) (σ : ℕ → ℕ) (hs : StrictMono σ) :
    B.Compatible (B.sub σ hs) (Box.Change.subseq B.box σ hs) :=
  fun a => ⟨a,(B.sub σ hs).basic a⟩

theorem Unit.first (h : B.Unit F a) (he : B.W.Asymptotic (B.W.normalize a F)) :
    ∃ H : B.W.First F, H.order = a ∧ H.coeff B.box.b ≠ 0 := by
  obtain ⟨c,hc,ht⟩ := h
  have hb := Box.bounded_slice (G := B.W.normalize a F)
    (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨g,hg,hu⟩ := he.bounded hb
  have h₁ := ht.comp (tendsto_id.prodMk B.box.hy)
  have h₂ := hu.self_of_nhds.comp B.box.hits
  have hn : g B.box.b ≠ 0 := (tendsto_nhds_unique h₁ h₂) ▸ hc
  exact ⟨⟨a,g,hg,fun hz => hn hz.self_of_nhds,hu⟩,rfl,hn⟩

/-- A visible answer for a coefficient function produces the
exact real centre map used for the bounded lift. -/
theorem image {S : Box} {F : S.Scalar} {A : S.Axis} {m : ℕ} {C : A.Contacts F m}
    (R : A.rest.Change D.box) (h : D.Monomial (C.H ∘ R.map))
    (he : ∀ a, D.Unit (C.H ∘ R.map) a → D.W.Asymptotic (D.W.normalize a (C.H ∘ R.map))) :
    ∃ I : Box.Axis.CentreImage C D.box, I.σ = R.σ ∧ I.forward = R.map ∧
      (∃ a, I.width = D.W.monomial a) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨H,_,hh⟩ := ha.first (he a ha)
  let I : Box.Axis.CentreImage C D.box := ⟨_,R.inc,_,R.hit,R.large,_,D.W,H,hh⟩
  exact ⟨I,rfl,rfl,⟨I.order,rfl⟩⟩

end Chart
end Hilbert16.Elimination
end
end -- module Hilbert16.Elimination.Monomial

section -- module Hilbert16.Elimination.LiftWidth



/-!
# The bounded lift over a visible centre (§8.89, step 5b)

The lifted ordinary space adds one real coordinate. Its
anchors use the exact width, before any input correction.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)

theorem ratio_bound (ht : Transverse C) : ∃ M : ℝ, ∀ᶠ i in atTop, |R.ratio i| ≤ M := by
  obtain ⟨κ,hκ,h⟩ := ht
  refine ⟨max 1 ((R.limit+1)/κ),?_⟩
  filter_upwards [R.inc.tendsto_atTop.eventually h,D.hits.eventually R.mass,R.hit] with i hl hu he
  have hr := R.width_pos (D.atHit i)
  rw [he] at hu
  have hp : |R.ratio i|^(2*m.factorial) ≤ (R.limit+1)/κ := by
    rw [ratio,abs_div,abs_of_pos hr,div_pow,div_le_div_iff₀ (pow_pos hr _) hκ,mul_comm]
    exact hl.2.trans ((div_le_iff₀ (pow_pos hr _)).mp hu.2)
  rcases le_total |R.ratio i| 1 with hw | hw
  · exact hw.trans (le_max_left _ _)
  exact (le_self_pow₀ hw (by positivity)).trans (hp.trans (le_max_right _ _))

theorem boundedLift (ht : Transverse C) : Nonempty R.BoundedLift := by
  obtain ⟨M,hM⟩ := R.ratio_bound ht
  have hh : ∀ᶠ i in atTop, R.ratio i ∈ Icc (-M) M := hM.mono fun _ hi => abs_le.mp hi
  obtain ⟨v,_,φ,hφ,hv⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  exact ⟨⟨φ,hφ,v,hv⟩⟩

namespace BoundedLift
variable {R} (V : R.BoundedLift)

theorem dim (h : D.dim ≤ A.rest.dim) : V.box.dim ≤ B.dim := by
  rw [← A.dim,← V.axis.dim]
  exact Nat.add_le_add_right h 1

end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
end
end -- module Hilbert16.Elimination.LiftWidth

section -- module Hilbert16.Elimination.ProductLift



/-!
# Product lifts and corrections of a bounded lift

A product lift is sufficient when the lower-dimensional map
and its width can be used literally. A perturbed lift can
use the same reference section, independently of the map
used to solve for the corrected hits.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Box.Axis.CentreImage
variable {B D : Box} {F : B.Scalar} {A : B.Axis} {m : ℕ} {C : A.Contacts F m}
  (R : CentreImage C D)

namespace BoundedLift
variable {R} (V : R.BoundedLift)

theorem accurate (h : R.LocalChart) : V.reference.Accurate (V.product h) := by
  have he (q : ℕ × V.box.Y) : V.reference.size q = V.width (V.box.slice q) := by
    simp only [SectionWidth.size,horizontal,coords,reference,comp_apply]
    rfl
  have hf (q : ℕ × V.box.Y) : V.reference.numerator q = F ((V.product h).project (V.box.slice q)) := by
    rw [SectionWidth.numerator,he]
    simp only [height,horizontal,coords,reference,comp_apply]
    rfl
  constructor
  · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [he]
    exact (div_self (R.width_pos _).ne').symm
  refine Eventually.of_forall fun y => tendsto_const_nhds.congr' (Eventually.of_forall fun q => ?_)
  dsimp only
  rw [hf,sub_self,zero_div]

variable {N : (D : Box) → D.Scalar → Prop}

theorem rescale_product (hd : D.dim ≤ A.rest.dim) (h : R.LocalChart) {n : ℕ} {W : Scales V.box n}
    (hw : W.Differentiated (V.product h).field) (hn : N V.box (V.product h).field) : Rescales N C :=
  rescales_of_slice (V.dim hd) (V.accurate h) hw hn

theorem rescale (hd : D.dim ≤ A.rest.dim) (M : Approximate C V.box)
    (h : ∀ (H : Correction V.box) (hc : M.Calibrates H),
      ∃ (n : ℕ) (W : Scales H.box n), (V.before H).Accurate (M.lift hc) ∧
        W.Differentiated (M.lift hc).field ∧ N H.box (M.lift hc).field) :
    Rescales N C :=
  rescales_of_approximate M (V.dim hd) fun H hc => ⟨_,_,h H hc⟩

end BoundedLift
end Hilbert16.Elimination.Box.Axis.CentreImage
end
end -- module Hilbert16.Elimination.ProductLift


theorem OMA.solution : OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1_H2_R1.H1 :=
  {
    t0 := Hilbert16.CauchyGreen.Band.InnerBand.escape
    t1 := Hilbert16.CauchyGreen.Band.InnerBand.junction
    t2 := Hilbert16.CauchyGreen.Band.InnerBand.margin
    t3 := Hilbert16.CauchyGreen.Band.InnerBand.propagate
    t4 := Hilbert16.CauchyGreen.Band.InnerBand.sector
    t5 := Hilbert16.Continuation.Enlargement.escape
    t6 := Hilbert16.Continuation.Enlargement.isolated
    t7 := Hilbert16.Continuation.Enlargement.solves
    t8 := Hilbert16.Continuation.zero_on_interval
    t9 := Hilbert16.Defects.Rate.exp_weight
    t10 := Hilbert16.Defects.Rate.first
    t11 := Hilbert16.Defects.Rate.mono
    t12 := Hilbert16.Defects.Track.le
    t13 := Hilbert16.Defects.abs_difference_le
    t14 := Hilbert16.Defects.collarFactor_pos
    t15 := Hilbert16.Defects.difference_le
    t16 := Hilbert16.Defects.exponent_pos
    t17 := Hilbert16.Defects.poly_exp
    t18 := Hilbert16.Defects.rpow_major
    t19 := Hilbert16.Elimination.Box.Along.not_away
    t20 := Hilbert16.Elimination.Box.Axis.CentreImage.BoundedLift.dim
    t21 := Hilbert16.Elimination.Box.Axis.CentreImage.boundedLift
    t22 := Hilbert16.Elimination.Box.Axis.CentreImage.quotient_bound
    t23 := Hilbert16.Elimination.Box.Axis.Comparison.drop
    t24 := Hilbert16.Elimination.Box.Axis.Order.contacts
    t25 := Hilbert16.Elimination.Box.Axis.Order.data
    t26 := Hilbert16.Elimination.Box.Axis.SectionWidth.Accurate.bounded
    t27 := Hilbert16.Elimination.Box.Axis.SectionWidth.bounded
    t28 := Hilbert16.Elimination.Box.Axis.Transverse.visible
    t29 := Hilbert16.Elimination.Box.Axis.analytic_field
    t30 := Hilbert16.Elimination.Box.Axis.analytic_profile
    t31 := Hilbert16.Elimination.Box.Axis.axial_vertical
    t32 := Hilbert16.Elimination.Box.Axis.dim
    t33 := Hilbert16.Elimination.Box.Axis.put_limit
    t34 := Hilbert16.Elimination.Box.Axis.vertical_limit
    t35 := Hilbert16.Elimination.Box.Change.large
    t36 := Hilbert16.Elimination.Box.Identical.not_isolated
    t37 := Hilbert16.Elimination.Box.Isolated.sub
    t38 := Hilbert16.Elimination.Box.Isolated.transfer
    t39 := Hilbert16.Elimination.Box.Lift.cont
    t40 := Hilbert16.Elimination.Box.Lift.germ
    t41 := Hilbert16.Elimination.Box.Lift.hit
    t42 := Hilbert16.Elimination.Box.Lift.isolated
    t43 := Hilbert16.Elimination.Box.Limits.analytic
    t44 := Hilbert16.Elimination.Box.Limits.direction_of_zero
    t45 := Hilbert16.Elimination.Box.Limits.jets
    t46 := Hilbert16.Elimination.Box.Limits.ordinary
    t47 := Hilbert16.Elimination.Box.Limits.values
    t48 := Hilbert16.Elimination.Box.Stable.visible
    t49 := Hilbert16.Elimination.Box.ordinary_near
    t50 := Hilbert16.Elimination.Box.ranges_le_nearby
    t51 := Hilbert16.Elimination.Box.residual_along
    t52 := Hilbert16.Elimination.Box.residual_zero
    t53 := Hilbert16.Elimination.Box.stable_of_limit
    t54 := Hilbert16.Elimination.Calculus.exact
    t55 := Hilbert16.Elimination.Centre.coarse
    t56 := Hilbert16.Elimination.Centre.dominant
    t57 := Hilbert16.Elimination.Centre.narrow
    t58 := Hilbert16.Elimination.Centre.negligible
    t59 := Hilbert16.Elimination.Centre.principal_nonzero
    t60 := Hilbert16.Elimination.Centre.visible_of_dominant
    t61 := Hilbert16.Elimination.Chart.Compatible.compose
    t62 := Hilbert16.Elimination.Chart.Compatible.pull
    t63 := Hilbert16.Elimination.Chart.Monomial.congr
    t64 := Hilbert16.Elimination.Chart.Monomial.mul
    t65 := Hilbert16.Elimination.Chart.Monomial.pow
    t66 := Hilbert16.Elimination.Chart.Unit.first
    t67 := Hilbert16.Elimination.Chart.basic
    t68 := Hilbert16.Elimination.Chart.compatible_sub
    t69 := Hilbert16.Elimination.Chart.image
    t70 := Hilbert16.Elimination.Chart.monomial_of_stable
    t71 := Hilbert16.Elimination.Contact.divided_bound
    t72 := Hilbert16.Elimination.Contact.divided_limit
    t73 := Hilbert16.Elimination.Contact.product_drop
    t74 := Hilbert16.Elimination.Flagged.exponential
    t75 := Hilbert16.Elimination.Flagged.logged
    t76 := Hilbert16.Elimination.Floor.Moderate.add
    t77 := Hilbert16.Elimination.Floor.Moderate.apply
    t78 := Hilbert16.Elimination.Floor.Moderate.congr
    t79 := Hilbert16.Elimination.Floor.Moderate.norm
    t80 := Hilbert16.Elimination.Floor.Moderate.of_le
    t81 := Hilbert16.Elimination.Floor.Moderate.prodMk
    t82 := Hilbert16.Elimination.Floor.Moderate.product
    t83 := Hilbert16.Elimination.Floor.Moderate.transfer
    t84 := Hilbert16.Elimination.Floor.Negligible.congr
    t85 := Hilbert16.Elimination.Floor.Negligible.div
    t86 := Hilbert16.Elimination.Floor.Negligible.factor
    t87 := Hilbert16.Elimination.Floor.Negligible.littleO
    t88 := Hilbert16.Elimination.Floor.Negligible.product
    t89 := Hilbert16.Elimination.Floor.Negligible.pull
    t90 := Hilbert16.Elimination.Floor.Negligible.zero
    t91 := Hilbert16.Elimination.Floor.Visible.congr
    t92 := Hilbert16.Elimination.Floor.Visible.factor
    t93 := Hilbert16.Elimination.Floor.Visible.inverse
    t94 := Hilbert16.Elimination.Floor.Visible.mul
    t95 := Hilbert16.Elimination.Floor.Visible.nonzero
    t96 := Hilbert16.Elimination.Floor.Visible.not_negligible
    t97 := Hilbert16.Elimination.Floor.Visible.of_le
    t98 := Hilbert16.Elimination.Floor.Visible.of_pow
    t99 := Hilbert16.Elimination.Floor.Visible.of_ratio
    t100 := Hilbert16.Elimination.Floor.Visible.pow
    t101 := Hilbert16.Elimination.Floor.Visible.pull
    t102 := Hilbert16.Elimination.Floor.Visible.transfer
    t103 := Hilbert16.Elimination.Floor.moderate_const
    t104 := Hilbert16.Elimination.Floor.moderate_of_bounded
    t105 := Hilbert16.Elimination.Floor.moderate_of_limit
    t106 := Hilbert16.Elimination.Floor.negligible_iff
    t107 := Hilbert16.Elimination.Floor.valid
    t108 := Hilbert16.Elimination.Floor.visible_of_limit
    t109 := Hilbert16.Elimination.Floor.visible_r
    t110 := Hilbert16.Elimination.Floor.within_of_ratio
    t111 := Hilbert16.Elimination.RootBox.sheet
    t112 := Hilbert16.Elimination.Scales.Asymptotic.bounded
    t113 := Hilbert16.Elimination.Scales.Differentiated.analytic
    t114 := Hilbert16.Elimination.Scales.Differentiated.asymptotic
    t115 := Hilbert16.Elimination.Scales.Differentiated.bounded
    t116 := Hilbert16.Elimination.Scales.Differentiated.limits
    t117 := Hilbert16.Elimination.Scales.First.analytic
    t118 := Hilbert16.Elimination.Scales.First.small
    t119 := Hilbert16.Elimination.Scales.Regular.add
    t120 := Hilbert16.Elimination.Scales.Regular.congr
    t121 := Hilbert16.Elimination.Scales.Regular.mul
    t122 := Hilbert16.Elimination.Scales.Regular.neg
    t123 := Hilbert16.Elimination.Scales.Regular.normalize
    t124 := Hilbert16.Elimination.Scales.Regular.smul
    t125 := Hilbert16.Elimination.Scales.Regular.sub
    t126 := Hilbert16.Elimination.Scales.Regular.sum
    t127 := Hilbert16.Elimination.Scales.analytic_restrict
    t128 := Hilbert16.Elimination.Scales.equal
    t129 := Hilbert16.Elimination.Scales.exact_regular
    t130 := Hilbert16.Elimination.Scales.generated_first
    t131 := Hilbert16.Elimination.Scales.normalize_generated
    t132 := Hilbert16.Elimination.Scales.regular_comp
    t133 := Hilbert16.Elimination.Scales.regular_const
    t134 := Hilbert16.Elimination.Scales.regular_monomial
    t135 := Hilbert16.Elimination.Scales.regular_ordinary
    t136 := Hilbert16.Elimination.Scales.same
    t137 := Hilbert16.Elimination.analytic_derivative
    t138 := Hilbert16.Elimination.analytic_vertical
    t139 := Hilbert16.Elimination.axial_analytic
    t140 := Hilbert16.Elimination.axial_deriv
    t141 := Hilbert16.Elimination.axial_zero
    t142 := Hilbert16.Elimination.bounded_coeff
    t143 := Hilbert16.Elimination.contact
    t144 := Hilbert16.Elimination.exists_contact
    t145 := Hilbert16.Elimination.flagged_of_escape
    t146 := Hilbert16.Elimination.mass_rescale
    t147 := Hilbert16.Elimination.member_le_mass
    t148 := Hilbert16.Elimination.newton_of_perturbation
    t149 := Hilbert16.Elimination.vertical_succ
    t150 := Hilbert16.Elimination.vertical_zero
    t151 := Hilbert16.Expansion.Approaches.bounded
    t152 := Hilbert16.Expansion.Bounded.subexp
    t153 := Hilbert16.Expansion.Chart.root_zero
    t154 := Hilbert16.Expansion.Decays.correct_exponent
    t155 := Hilbert16.Expansion.Decays.exp_sub_one
    t156 := Hilbert16.Expansion.Decays.tendsto
    t157 := Hilbert16.Flags.Estimate.analytic
    t158 := Hilbert16.Flags.Estimate.derivative
    t159 := Hilbert16.Flags.Estimate.jet_bound
    t160 := Hilbert16.Flags.Estimate.large
    t161 := Hilbert16.Flags.Estimate.phase_error
    t162 := Hilbert16.Flags.Estimate.real_error
    t163 := Hilbert16.Flags.Estimate.speed
    t164 := Hilbert16.Flags.Exponent.cons_add
    t165 := Hilbert16.Flags.Frame.Decided.heightOrder
    t166 := Hilbert16.Flags.Frame.Extends.count
    t167 := Hilbert16.Flags.Frame.Extends.dependent
    t168 := Hilbert16.Flags.Frame.Extends.equation
    t169 := Hilbert16.Flags.Frame.Extends.forward
    t170 := Hilbert16.Flags.Frame.Extends.free
    t171 := Hilbert16.Flags.Frame.Extends.ordinary
    t172 := Hilbert16.Flags.Frame.Extends.scales
    t173 := Hilbert16.Flags.Frame.Saturated.records
    t174 := Hilbert16.Flags.Frame.Valid.layout
    t175 := Hilbert16.Flags.Frame.extend_heights
    t176 := Hilbert16.Flags.Generated.Expansion.majorant
    t177 := Hilbert16.Flags.Generated.Expansion.nonneg
    t178 := Hilbert16.Flags.Generated.Expansion.scaled_limit
    t179 := Hilbert16.Flags.Generated.Expansion.summable
    t180 := Hilbert16.Flags.Generated.Expansion.sums
    t181 := Hilbert16.Flags.Generated.Expansion.vanishes
    t182 := Hilbert16.Flags.Generated.Generators.inputs_small
    t183 := Hilbert16.Flags.Generated.Generators.uniform_tail
    t184 := Hilbert16.Flags.Generated.WordExpansion.majorant
    t185 := Hilbert16.Flags.Generated.WordExpansion.radius_pos
    t186 := Hilbert16.Flags.Generated.WordExpansion.span_pos
    t187 := Hilbert16.Flags.Generated.WordExpansion.summable
    t188 := Hilbert16.Flags.Generated.WordExpansion.sums
    t189 := Hilbert16.Flags.Generated.exists_expansion
    t190 := Hilbert16.Flags.Generated.exists_wordExpansion
    t191 := Hilbert16.Flags.Generated.factor_pos
    t192 := Hilbert16.Flags.Generated.origin_majorant
    t193 := Hilbert16.Flags.Generated.sum_basis
    t194 := Hilbert16.Flags.Generated.tuple_majorant
    t195 := Hilbert16.Flags.Generated.word_majorant
    t196 := Hilbert16.Flags.Layout.Along.collar_size
    t197 := Hilbert16.Flags.Layout.Along.collar_weight
    t198 := Hilbert16.Flags.Layout.Along.dep
    t199 := Hilbert16.Flags.Layout.Along.floor
    t200 := Hilbert16.Flags.Layout.Along.large
    t201 := Hilbert16.Flags.Layout.Along.side_bounded
    t202 := Hilbert16.Flags.Layout.Along.side_size
    t203 := Hilbert16.Flags.Layout.Along.speed_fast
    t204 := Hilbert16.Flags.Layout.Along.targets
    t205 := Hilbert16.Flags.Layout.Approach.anchors
    t206 := Hilbert16.Flags.Layout.Approach.comp
    t207 := Hilbert16.Flags.Layout.Approach.forward
    t208 := Hilbert16.Flags.Layout.CostBounds.central
    t209 := Hilbert16.Flags.Layout.CostBounds.collar
    t210 := Hilbert16.Flags.Layout.CostBounds.envelope
    t211 := Hilbert16.Flags.Layout.CostBounds.exponential
    t212 := Hilbert16.Flags.Layout.CostBounds.growth
    t213 := Hilbert16.Flags.Layout.CostBounds.tube
    t214 := Hilbert16.Flags.Layout.DefectList.cofactor
    t215 := Hilbert16.Flags.Layout.DefectList.dominates
    t216 := Hilbert16.Flags.Layout.DefectList.exponential
    t217 := Hilbert16.Flags.Layout.DefectList.mono
    t218 := Hilbert16.Flags.Layout.Fixed.along
    t219 := Hilbert16.Flags.Layout.Fixed.forward_strip
    t220 := Hilbert16.Flags.Layout.Fixed.large
    t221 := Hilbert16.Flags.Layout.Fixed.lower
    t222 := Hilbert16.Flags.Layout.Fixed.pos
    t223 := Hilbert16.Flags.Layout.Fixed.real_bounds
    t224 := Hilbert16.Flags.Layout.Fixed.signed
    t225 := Hilbert16.Flags.Layout.Fixed.upper
    t226 := Hilbert16.Flags.Layout.Geometry.at_height
    t227 := Hilbert16.Flags.Layout.Geometry.band_geometry
    t228 := Hilbert16.Flags.Layout.Geometry.closed_sector
    t229 := Hilbert16.Flags.Layout.Geometry.domain_eq
    t230 := Hilbert16.Flags.Layout.Geometry.env_strip
    t231 := Hilbert16.Flags.Layout.Geometry.even
    t232 := Hilbert16.Flags.Layout.Geometry.shape
    t233 := Hilbert16.Flags.Layout.Geometry.sign
    t234 := Hilbert16.Flags.Layout.Geometry.strip
    t235 := Hilbert16.Flags.Layout.Geometry.symmetric
    t236 := Hilbert16.Flags.Layout.GoodLevels.continuous
    t237 := Hilbert16.Flags.Layout.GoodLevels.edge
    t238 := Hilbert16.Flags.Layout.GoodLevels.inner_band
    t239 := Hilbert16.Flags.Layout.GoodLevels.inside
    t240 := Hilbert16.Flags.Layout.GoodLevels.margin
    t241 := Hilbert16.Flags.Layout.GoodLevels.pos
    t242 := Hilbert16.Flags.Layout.GoodLevels.sector
    t243 := Hilbert16.Flags.Layout.GoodLevels.short
    t244 := Hilbert16.Flags.Layout.Holo.analytic
    t245 := Hilbert16.Flags.Layout.Holo.rate
    t246 := Hilbert16.Flags.Layout.Passage.Active.mem_band
    t247 := Hilbert16.Flags.Layout.Passage.Wide.hol
    t248 := Hilbert16.Flags.Layout.Passage.Wide.imag_error
    t249 := Hilbert16.Flags.Layout.Passage.Wide.outer
    t250 := Hilbert16.Flags.Layout.Passage.Wide.real_error
    t251 := Hilbert16.Flags.Layout.Passage.along
    t252 := Hilbert16.Flags.Layout.Passage.atPoint
    t253 := Hilbert16.Flags.Layout.Passage.decay_pos
    t254 := Hilbert16.Flags.Layout.Passage.fixed_pos
    t255 := Hilbert16.Flags.Layout.Passage.hp
    t256 := Hilbert16.Flags.Layout.Passage.sector
    t257 := Hilbert16.Flags.Layout.Passage.short_outer
    t258 := Hilbert16.Flags.Layout.Passage.side_eq
    t259 := Hilbert16.Flags.Layout.Passage.small_bounds
    t260 := Hilbert16.Flags.Layout.Passage.small_pos
    t261 := Hilbert16.Flags.Layout.Passage.wide
    t262 := Hilbert16.Flags.Layout.Passage.window_slope
    t263 := Hilbert16.Flags.Layout.Ray.Angular.value
    t264 := Hilbert16.Flags.Layout.Ray.Controlled.mono
    t265 := Hilbert16.Flags.Layout.Ray.Rates.W_grows
    t266 := Hilbert16.Flags.Layout.Ray.Rates.W_small
    t267 := Hilbert16.Flags.Layout.Ray.Rates.gaps
    t268 := Hilbert16.Flags.Layout.Ray.Rates.logRate
    t269 := Hilbert16.Flags.Layout.Ray.Slice.Bounds.real_gap
    t270 := Hilbert16.Flags.Layout.Ray.Slice.Bounds.real_value
    t271 := Hilbert16.Flags.Layout.Ray.Slice.Bounds.value
    t272 := Hilbert16.Flags.Layout.Ray.Slice.bounds
    t273 := Hilbert16.Flags.Layout.Ray.Slice.exp_bound
    t274 := Hilbert16.Flags.Layout.Ray.Slice.far
    t275 := Hilbert16.Flags.Layout.Ray.Slice.holo_at
    t276 := Hilbert16.Flags.Layout.Ray.Slice.line_analytic
    t277 := Hilbert16.Flags.Layout.Ray.Slice.line_deriv
    t278 := Hilbert16.Flags.Layout.Ray.Slice.line_time
    t279 := Hilbert16.Flags.Layout.Ray.Slice.tends
    t280 := Hilbert16.Flags.Layout.Ray.Smooth.D_bigO
    t281 := Hilbert16.Flags.Layout.Ray.Smooth.D_grows
    t282 := Hilbert16.Flags.Layout.Ray.Smooth.adjacent_eight
    t283 := Hilbert16.Flags.Layout.Ray.Smooth.amplitude
    t284 := Hilbert16.Flags.Layout.Ray.Smooth.analytic_slab
    t285 := Hilbert16.Flags.Layout.Ray.Smooth.angular
    t286 := Hilbert16.Flags.Layout.Ray.Smooth.child_taylor
    t287 := Hilbert16.Flags.Layout.Ray.Smooth.correction_buffer
    t288 := Hilbert16.Flags.Layout.Ray.Smooth.dep_D_ratio
    t289 := Hilbert16.Flags.Layout.Ray.Smooth.dep_dominant
    t290 := Hilbert16.Flags.Layout.Ray.Smooth.dep_remainder
    t291 := Hilbert16.Flags.Layout.Ray.Smooth.later_sum_nonneg
    t292 := Hilbert16.Flags.Layout.Ray.Smooth.nesting
    t293 := Hilbert16.Flags.Layout.Ray.Smooth.no_poles
    t294 := Hilbert16.Flags.Layout.Ray.Smooth.rate_order
    t295 := Hilbert16.Flags.Layout.Ray.Smooth.rates
    t296 := Hilbert16.Flags.Layout.Ray.Smooth.realZ_bounds
    t297 := Hilbert16.Flags.Layout.Ray.Smooth.relative_phase
    t298 := Hilbert16.Flags.Layout.Ray.Smooth.side_buffer
    t299 := Hilbert16.Flags.Layout.Ray.Smooth.side_inside
    t300 := Hilbert16.Flags.Layout.Ray.Smooth.side_interval
    t301 := Hilbert16.Flags.Layout.Ray.Smooth.side_margin
    t302 := Hilbert16.Flags.Layout.Ray.Smooth.side_poly
    t303 := Hilbert16.Flags.Layout.Ray.Smooth.side_segment
    t304 := Hilbert16.Flags.Layout.Ray.Smooth.width
    t305 := Hilbert16.Flags.Layout.Ray.Z_pos
    t306 := Hilbert16.Flags.Layout.Ray.in_sector
    t307 := Hilbert16.Flags.Layout.Ray.later_re
    t308 := Hilbert16.Flags.Layout.Ray.realZ_eq
    t309 := Hilbert16.Flags.Layout.Ray.sector_fst
    t310 := Hilbert16.Flags.Layout.Ray.side_margin_grows
    t311 := Hilbert16.Flags.Layout.Ray.side_re
    t312 := Hilbert16.Flags.Layout.Ray.vertical_path
    t313 := Hilbert16.Flags.Layout.Request.collar
    t314 := Hilbert16.Flags.Layout.Request.comparisons
    t315 := Hilbert16.Flags.Layout.Request.large
    t316 := Hilbert16.Flags.Layout.Request.larger
    t317 := Hilbert16.Flags.Layout.Request.margin
    t318 := Hilbert16.Flags.Layout.Request.polynomial
    t319 := Hilbert16.Flags.Layout.ShapeGeometry.at_height
    t320 := Hilbert16.Flags.Layout.ShapeGeometry.closed_sector
    t321 := Hilbert16.Flags.Layout.ShapeGeometry.good_levels
    t322 := Hilbert16.Flags.Layout.ShapeGeometry.phase_even
    t323 := Hilbert16.Flags.Layout.ShapeGeometry.rate
    t324 := Hilbert16.Flags.Layout.ShapeGeometry.segment
    t325 := Hilbert16.Flags.Layout.ShapeGeometry.sign
    t326 := Hilbert16.Flags.Layout.ShapeGeometry.strip
    t327 := Hilbert16.Flags.Layout.ShapeGeometry.symmetric
    t328 := Hilbert16.Flags.Layout.Strip.leading
    t329 := Hilbert16.Flags.Layout.Strip.phase
    t330 := Hilbert16.Flags.Layout.Strip.real_error
    t331 := Hilbert16.Flags.Layout.Strip.sector
    t332 := Hilbert16.Flags.Layout.Strip.taylor
    t333 := Hilbert16.Flags.Layout.Strip.upper
    t334 := Hilbert16.Flags.Layout.analyticAt_iterate_cexp
    t335 := Hilbert16.Flags.Layout.collar_estimate
    t336 := Hilbert16.Flags.Layout.exists_fixed
    t337 := Hilbert16.Flags.Layout.exists_request
    t338 := Hilbert16.Flags.Layout.extent_pos
    t339 := Hilbert16.Flags.Layout.fixed_anchors
    t340 := Hilbert16.Flags.Layout.forward_band_geometry
    t341 := Hilbert16.Flags.Layout.forward_controlled
    t342 := Hilbert16.Flags.Layout.forward_estimate
    t343 := Hilbert16.Flags.Layout.forward_rates
    t344 := Hilbert16.Flags.Layout.forward_slab
    t345 := Hilbert16.Flags.Layout.forward_smooth
    t346 := Hilbert16.Flags.Layout.holomorphic_band
    t347 := Hilbert16.Flags.Layout.holomorphic_geometry
    t348 := Hilbert16.Flags.Layout.holomorphic_strip
    t349 := Hilbert16.Flags.Layout.junction_tendsto
    t350 := Hilbert16.Flags.Layout.packets_iff
    t351 := Hilbert16.Flags.Layout.packets_sector
    t352 := Hilbert16.Flags.Layout.path_analytic
    t353 := Hilbert16.Flags.Layout.path_analytic_real
    t354 := Hilbert16.Flags.Layout.path_conj
    t355 := Hilbert16.Flags.Layout.rule_conj
    t356 := Hilbert16.Flags.Layout.sideFn_conj
    t357 := Hilbert16.Flags.Layout.slab_of_defect
    t358 := Hilbert16.Flags.LogJet.small
    t359 := Hilbert16.Flags.PhaseComparison.lower
    t360 := Hilbert16.Flags.PhaseComparison.ratio
    t361 := Hilbert16.Flags.PointRate.exp_growth
    t362 := Hilbert16.Flags.PointRate.grows
    t363 := Hilbert16.Flags.PointRate.rate_grows
    t364 := Hilbert16.Flags.RateBounds.grows
    t365 := Hilbert16.Flags.RateBounds.lower
    t366 := Hilbert16.Flags.RateBounds.upper
    t367 := Hilbert16.Flags.Records.all
    t368 := Hilbert16.Flags.Records.eventually
    t369 := Hilbert16.Flags.Records.extract
    t370 := Hilbert16.Flags.Records.finite
    t371 := Hilbert16.Flags.Records.mono
    t372 := Hilbert16.Flags.Series.Nonnegative.negative_child
    t373 := Hilbert16.Flags.Series.Nonnegative.zero_child
    t374 := Hilbert16.Flags.Series.child_add
    t375 := Hilbert16.Flags.Series.child_assemble
    t376 := Hilbert16.Flags.Series.child_ext
    t377 := Hilbert16.Flags.Series.child_mul
    t378 := Hilbert16.Flags.Series.coeff_mul
    t379 := Hilbert16.Flags.Series.coeff_shift
    t380 := Hilbert16.Flags.Series.coeff_sum
    t381 := Hilbert16.Flags.Series.mem_childPairs
    t382 := Hilbert16.Flags.Series.mem_pairs
    t383 := Hilbert16.Flags.SideSegment.sign
    t384 := Hilbert16.Flags.Spectrum.coeff_mul
    t385 := Hilbert16.Flags.Spectrum.increment_of_zero
    t386 := Hilbert16.Flags.Spectrum.mem_words
    t387 := Hilbert16.Flags.Spectrum.mul_increment
    t388 := Hilbert16.Flags.Spectrum.nonneg
    t389 := Hilbert16.Flags.Spectrum.on_mul
    t390 := Hilbert16.Flags.Spectrum.on_nonnegative
    t391 := Hilbert16.Flags.Spectrum.on_single
    t392 := Hilbert16.Flags.Vertical.angle_error
    t393 := Hilbert16.Flags.Vertical.exp_order
    t394 := Hilbert16.Flags.Vertical.norm_bounds
    t395 := Hilbert16.Flags.Vertical.normalized
    t396 := Hilbert16.Flags.Vertical.phase_size
    t397 := Hilbert16.Flags.Vertical.pos
    t398 := Hilbert16.Flags.Vertical.real_error
    t399 := Hilbert16.Flags.Width.mono
    t400 := Hilbert16.Flags.Width.zero
    t401 := Hilbert16.Flags.analytic_re_real
    t402 := Hilbert16.Flags.controls_of_remainder
    t403 := Hilbert16.Flags.correction_analytic
    t404 := Hilbert16.Flags.correction_compare
    t405 := Hilbert16.Flags.correction_lower
    t406 := Hilbert16.Flags.disc_in_window
    t407 := Hilbert16.Flags.estimate
    t408 := Hilbert16.Flags.hasDerivAt_point
    t409 := Hilbert16.Flags.iteratedDeriv_line
    t410 := Hilbert16.Flags.negative_log_grows
    t411 := Hilbert16.Flags.norm_correction
    t412 := Hilbert16.Flags.point_deriv
    t413 := Hilbert16.Flags.point_zero
    t414 := Hilbert16.Flags.sameHeight_of_log
    t415 := Hilbert16.Flags.signed_eq_abs
    t416 := Hilbert16.Flags.slab_width
    t417 := Hilbert16.Flags.sq_exp_littleO
    t418 := Hilbert16.Flags.tendsto_of_span
    t419 := Hilbert16.Flags.zero_width
    t420 := Hilbert16.Gluing.Control.add
    t421 := Hilbert16.Gluing.Control.congr
    t422 := Hilbert16.Gluing.Control.mono
    t423 := Hilbert16.Gluing.Control.mul
    t424 := Hilbert16.Gluing.Control.single
    t425 := Hilbert16.Gluing.Control.zero
    t426 := Hilbert16.Gluing.Exponential.grows
    t427 := Hilbert16.Gluing.Grows.weaken
    t428 := Hilbert16.Gluing.JunctionAt.formula
    t429 := Hilbert16.Gluing.Term.bound_nonneg
    t430 := Hilbert16.Gluing.dbar_add
    t431 := Hilbert16.Gluing.dbar_congr
    t432 := Hilbert16.Gluing.dbar_exp
    t433 := Hilbert16.Gluing.envelope_nonneg
    t434 := Hilbert16.Gluing.eventually_far
    t435 := Hilbert16.Gluing.glue_outer
    t436 := Hilbert16.JetPoly.quad
    t437 := Hilbert16.Sheet.regular
  }
