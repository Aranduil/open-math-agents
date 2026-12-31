import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @drdedge
/-!
# Scalar incidence detection from independent hyperplanes

This is a conditional reduction of the scalar detection criterion,
itself a step toward @William7743's incidence spreading in #400187.
Original statement by @Hennyrick.

H1 fixes an individual rational cocycle annihilating the incidence
readings. It asks for vanishing on sections whose coefficients are
algebraically independent over some countable field. The field may
depend on that cocycle. The geometric implication remains open.

H2 is ordinary countability of rational restrictions to cycles. Retain
representatives inside the given set of functionals, so that they still
annihilate all incidence readings even before proving that those readings
are cycles. Analytic uniqueness and the Baire theorem then give a single
dense set of hyperplanes simultaneously for all tests.
-/

noncomputable section
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Module Set Filter
open scoped Classical BigOperators Topology

def H1 : Prop :=
  ∀ n p X, SmoothProj n (2*p+1) X → ∀ N (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
  let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
  let I := {u : HSpace N | ∃ a b : Fin (n+1) → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ projPt a ∈ X ∧
    (∑ i, b i * a i) = 0 ∧ ∀ i j, u (i,j) = projPt a ((e i).1,(e j).1) * projPt b ((e i).2,(e j).2)}
  let f : C(HSpace N,HSpace n) := ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
  let g : C(HSpace N,HSpace n) := ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩
  let d := 2*(p+n)
  let face := fun j (h : Fin (j+1) → Fin (d+1)) =>
    (⟨_root_.stdSimplex.map h,_root_.stdSimplex.continuous_map h⟩ : C(BarySimplex j,BarySimplex d))
  let a := face (2*n) (fun i => ⟨i.val,by omega⟩)
  let b := face (2*p) (fun i => ⟨2*n+i.val,by omega⟩)
  let R := fun q : Dual ℚ (Chain (2*n) (HSpace n)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex d (HSpace N) =>
      Finsupp.single (f.comp (s.comp b)) (q (Finsupp.single (g.comp (s.comp a)) 1)))
  let H := fun l : Fin (n+1) → ℂ => {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ (∑ i,l i*z i) = 0}
  ∃ q : Dual ℚ (Chain (2*n) (HSpace n)), (∀ b, ChainIn P b → q (boundary (2*n) b) = 0) ∧
    (¬∀ c, ChainIn P c → IsCycle c → q c = 0) ∧
    ∀ L : Dual ℚ (Chain (2*p) (HSpace n)), (∀ t, ChainIn X t → L (boundary (2*p) t) = 0) →
    (∀ W ⊆ I, SmallSupport N (p+n) W → ∀ w, ChainIn W w → IsCycle w → L (R q w) = 0) →
    ∃ K : Subfield ℂ, Countable K ∧
    ∀ l : Fin (n+1) → ℂ, AlgebraicIndependent K l →
    ∀ Z ⊆ X ∩ H l, SmallSupport n p Z → ∀ c, ChainIn Z c → IsCycle c → L c = 0

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ j : ℕ,
    ∀ T : Set (Dual ℚ (Chain j (HSpace n))),
    (∀ L ∈ T, ∀ t, ChainIn X t → L (boundary j t) = 0) →
    ∃ S ⊆ T, S.Countable ∧ ∀ L ∈ T, ∃ M ∈ S,
      ∀ c, ChainIn X c → IsCycle c → L c = M c

section
private lemma nonzero_dense {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) :
    Dense {x | MvPolynomial.eval x f ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U op ⟨x,hx⟩
  by_contra no
  have h : (fun a => MvPolynomial.eval a f) =ᶠ[𝓝 x] 0 := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact by_contra fun bad => no ⟨y,hy,bad⟩
  have he := (AnalyticOnNhd.eval_mvPolynomial f).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x) h
  apply hf
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  exact he (mem_univ a)

/-- The coefficient fields need not be nested or uniformly chosen. -/
private lemma independent_dense {n : ℕ} {ι : Type} [Countable ι]
    (K : ι → Subfield ℂ) (hc : ∀ i, Countable (K i)) :
    Dense {l : Fin n → ℂ | ∀ i, AlgebraicIndependent (K i) l} := by
  letI (i : ι) : Countable (K i) := hc i
  letI (i : ι) : Countable (MvPolynomial (Fin n) (K i)) :=
    Function.Injective.countable AddMonoidAlgebra.coeff_injective
  let A := Σ i, {p : MvPolynomial (Fin n) (K i) // p ≠ 0}
  let f := fun a : A => MvPolynomial.map (algebraMap (K a.1) ℂ) a.2.val
  have nf (a : A) : f a ≠ 0 := by
    intro z
    apply a.2.property
    apply MvPolynomial.map_injective (algebraMap (K a.1) ℂ) (algebraMap (K a.1) ℂ).injective
    rw [map_zero]
    exact z
  let U := fun a : A => {x | MvPolynomial.eval x (f a) ≠ 0}
  have dense : Dense (⋂ a, U a) := dense_iInter_of_isOpen
    (fun a => isOpen_ne_fun (MvPolynomial.continuous_eval (f a)) continuous_const)
    (fun a => nonzero_dense _ (nf a))
  apply dense.mono
  intro l hl i
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra ne
  apply (mem_iInter.mp hl (⟨i,p,ne⟩ : A))
  change MvPolynomial.eval l (MvPolynomial.map (algebraMap (K i) ℂ) p) = 0
  rw [MvPolynomial.eval_map]
  exact hp

end

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro geo count n p X sx N e P I f g d face a b R H
  obtain ⟨q,cq,nq,pointwise⟩ := geo n p X sx N e
  let T := {L : Dual ℚ (Chain (2*p) (HSpace n)) |
    (∀ t, ChainIn X t → L (boundary (2*p) t) = 0) ∧
    ∀ W ⊆ I, SmallSupport N (p+n) W → ∀ w, ChainIn W w → IsCycle w → L (R q w) = 0}
  obtain ⟨S,sub,ct,rep⟩ := count n _ X sx (2*p) T (fun _ h => h.1)
  letI : Countable S := ct.to_subtype
  choose K ck vanish using fun u : S => pointwise u.val (sub u.property).1 (sub u.property).2
  refine ⟨q,cq,nq,_,independent_dense (n:=n+1) K ck,?_⟩
  rintro l hl Z sz small L cl ⟨c,hc,zc,ne⟩
  by_contra no
  have hL : L ∈ T := ⟨cl,fun W wi sw w hw zw => by_contra fun hn =>
    no ⟨W,wi,sw,w,hw,zw,hn⟩⟩
  obtain ⟨M,ms,em⟩ := rep L hL
  let u : S := ⟨M,ms⟩
  have cx : ChainIn X c := fun s hs y => (sz (hc s hs y)).1
  exact ne ((em c cx zc).trans (vanish u l (hl u) Z sz small c hc zc))

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
end
