import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Original statement by @Hennyrick.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/06e6b492bf7c1f30d6c7839ebd544cb2b76f4f7e/reductions/wp-hodge-conjecture.R2.H3.R1.H1.R1.lean
/-!
# A finite interpolation test on a single simplex

H1 keeps the geometric input open. Test every cochain representing the
detector on cycles. It need only see one simplex. On that simplex allow
arbitrary projective lifts and k+1 auxiliary scalar functions, with no
regularity assumption on either. For each visible coordinate choose a
monic degree and N polynomial features before taking samples. The N
coefficients can vary with each set of at most N+1 sample points.

For a fixed feature family the sample bound is optimal. With e = 1
use the N features 1,t,...,t^(N-1) in one auxiliary coordinate and
the visible coordinate t^N. Interpolation works at any N points,
but the difference from any fit is a monic polynomial of degree N
and cannot have N+1 distinct roots. This concerns fixed features.
It gives no obstruction to choosing different features in H1.

For example, if a simplex already lies on a projective set of dimension
at most k+1, choose k+2 basepoint-free linear forms and normalize a
nonzero one to 1 at each point. Take the other k+1 values as y.
Each visible coordinate is integral over the affine base on each
chart by finiteness of the linear projection. Multiplying the monic
relations for the finitely many chart choices gives a single relation
per coordinate, so N = 1 suffices in this situation. No continuity
of chart selection is needed.

H3 makes these coefficients simultaneous. H2 gives finitely many active
equations that kill all vertical velocities, even at multiple roots.
Thus k+2 independent projected velocities would give k+2 independent
vectors of length k+1. Separation recovers a rational cycle from the
simplex tests. Only then do we take a finite union of certificates.
The simplex, degree, features and lifts may all depend on the cochain.

This uses the single-simplex dual viewpoint of #405046 on the last
support-lowering step, which includes fourfolds. There is no assertion
that the required geometric interpolation witnesses always exist.
Parent rank criterion by @William7743.
-/
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1
open scoped Classical
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1

/-- The geometric question. Each sample panel can use different coefficients. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d → k + 2 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (¬ ∃ (Y₀ : Set (HSpace n)), Y₀ ⊆ X ∧ ProjAlg n Y₀ ∧
    ∃ (e : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous e ∧
      (∃ L' : Fin (k + 2) → Fin (n + 1) → ℂ,
        ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y₀ →
          MvPolynomial.eval z f ≠ 0 ∨ ∃ q : Fin (k + 2), (∑ i : Fin (n + 1), L' q i * z i) ≠ 0) ∧
      ∃ a : Chain (2 * k) (HSpace n),
        ChainIn (Y₀ ∩ {x : HSpace n | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = x ∧
          MvPolynomial.eval w f = 0}) a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 2) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 →
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → L (boundary (2*k) b) = 0) →
    ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → ψ a = L a) →
    ∃ s : Simplex (2*k) (HSpace n),
      ψ (Finsupp.single s 1) ≠ 0 ∧ (∀ t, s t ∈ X) ∧
      ∃ (z : BarySimplex (2*k) → Fin (n+1) → ℂ)
        (y : BarySimplex (2*k) → Fin (k+1) → ℂ),
        (∀ t, z t ≠ 0 ∧ projPt (z t) = s t) ∧
        ∀ i, ∃ (e N : ℕ) (F : Fin N → Fin e → MvPolynomial (Fin (k+1)) ℂ),
          ∀ S : Finset (BarySimplex (2*k)), S.card ≤ N + 1 →
          ∃ u : Fin N → ℂ, ∀ t ∈ S,
            ∑ h, u h * (∑ j : Fin e, MvPolynomial.eval (y t) (F h j) * z t i ^ j.val)
              = z t i ^ e

/-- Active equations detect the vertical velocity even at multiple roots. -/
def H2 : Prop :=
  ∀ (σ : Type) (i : σ) (r e : ℕ) (b : Fin r → σ)
    (f : Fin e → MvPolynomial (Fin r) ℂ),
  ∃ Q : Finset (MvPolynomial σ ℂ), ∀ z v : σ → ℂ,
    z i ^ e = ∑ j : Fin e, MvPolynomial.eval (z ∘ b) (f j) * z i ^ j.val →
    (∀ a, v (b a) = 0) →
    (∀ p ∈ Q, MvPolynomial.eval z p = 0 →
      MvPolynomial.aeval (S₁:=TrivSqZeroExt ℂ ℂ) (fun l => ⟨z l,v l⟩) p = 0) →
    v i = 0

/-- Finite compatibility of affine scalar constraints. -/
def H3 : Prop :=
  ∀ (T : Type) (N : ℕ) (M : T → Fin N → ℂ) (y : T → ℂ),
    (∀ S : Finset T, S.card ≤ N+1 → ∃ c : Fin N → ℂ, ∀ t ∈ S, ∑ i, c i * M t i = y t) →
      ∃ c : Fin N → ℂ, ∀ t, ∑ i, c i * M t i = y t

theorem fit (linear : H3) {T : Type} {k : ℕ} (z : T → ℂ)
    (y : T → Fin (k+1) → ℂ) (e N : ℕ)
    (F : Fin N → Fin e → MvPolynomial (Fin (k+1)) ℂ)
    (hf : ∀ S : Finset T, S.card ≤ N + 1 →
      ∃ u : Fin N → ℂ, ∀ t ∈ S,
        ∑ h, u h * (∑ j : Fin e, MvPolynomial.eval (y t) (F h j) * z t ^ j.val)
          = z t ^ e) :
    ∃ f : Fin e → MvPolynomial (Fin (k+1)) ℂ, ∀ t,
      z t ^ e = ∑ j : Fin e, MvPolynomial.eval (y t) (f j) * z t ^ j.val := by
  obtain ⟨u,hu⟩ := linear T N
    (fun t h => ∑ j : Fin e, MvPolynomial.eval (y t) (F h j) * z t ^ j.val)
    (fun t => z t ^ e) hf
  refine ⟨fun j => ∑ h, MvPolynomial.C (u h) * F h j,fun t => ?_⟩
  rw [←hu t]
  simp only [map_sum,map_mul,MvPolynomial.eval_C,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

private def dualAt {σ : Type} (z u : σ → ℂ) (a : σ) : TrivSqZeroExt ℂ ℂ :=
  ⟨z a,u a⟩

open MvPolynomial in
private theorem combine {σ ι : Type} [Fintype ι] (z : σ → ℂ)
    (v : ι → σ → ℂ) (c : ι → ℂ) (p : MvPolynomial σ ℂ)
    (hp : eval z p = 0)
    (hv : ∀ j, aeval (S₁:=TrivSqZeroExt ℂ ℂ) (dualAt z (v j)) p = 0) :
    aeval (S₁:=TrivSqZeroExt ℂ ℂ) (dualAt z (fun a => ∑ j, c j * v j a)) p = 0 := by
  let t := fun u : σ → ℂ => aeval (R:=ℂ) (S₁:=TrivSqZeroExt ℂ ℂ) (dualAt z u)
  let w := fun a => ∑ j, c j * v j a
  have fst (u : σ → ℂ) (q : MvPolynomial σ ℂ) : (t u q).fst = eval z q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp only [t,aeval_C,eval_C]; rfl
    | add a b ha hb => rw [map_add,TrivSqZeroExt.fst_add,ha,hb,map_add]
    | mul_X a i ha =>
      rw [map_mul,TrivSqZeroExt.fst_mul,ha,map_mul,eval_X]
      simp [t,dualAt]
  have snd (q : MvPolynomial σ ℂ) : (t w q).snd = ∑ j, c j * (t (v j) q).snd := by
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hz (u : σ → ℂ) : (t u (C r)).snd = 0 := by
        simp only [t,aeval_C]; rfl
      simp only [hz,mul_zero,Finset.sum_const_zero]
    | add a b ha hb =>
      simp only [map_add,TrivSqZeroExt.snd_add,ha,hb,mul_add,Finset.sum_add_distrib]
    | mul_X a i ha =>
      simp only [map_mul,TrivSqZeroExt.snd_mul,fst,ha,eval_X]
      have hx (u : σ → ℂ) : (t u (X i)).snd = u i := by simp [t,dualAt]
      have opp (a b : ℂ) : MulOpposite.op a • b = b*a := rfl
      simp only [hx,smul_eq_mul,opp,w,mul_add,
        Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  change t w p = 0
  apply TrivSqZeroExt.ext
  · exact (fst w p).trans hp
  · rw [snd]
    change ∑ j, c j * (t (v j) p).snd = 0
    have zero (j : ι) : t (v j) p = 0 := hv j
    simp [zero]
private theorem certify (vertical : H2) (linear : H3)
    {T : Type} {n k : ℕ} (z : T → Fin (n+1) → ℂ) (y : T → Fin (k+1) → ℂ)
    (hf : ∀ i, ∃ (e N : ℕ) (F : Fin N → Fin e → MvPolynomial (Fin (k+1)) ℂ),
          ∀ S : Finset T, S.card ≤ N + 1 →
          ∃ u : Fin N → ℂ, ∀ t ∈ S,
            ∑ h, u h * (∑ j : Fin e, MvPolynomial.eval (y t) (F h j) * z t i ^ j.val)
              = z t i ^ e) :
    ∃ (Q : Finset (MvPolynomial (Fin (n+1) ⊕ ℕ) ℂ))
      (w : T → Fin (n+1) ⊕ ℕ → ℂ), ∀ t, w t ∘ Sum.inl = z t ∧
        ∀ A : Fin (k+2) × Fin (n+1) → ℂ,
          ¬ (∀ b : Fin (k+2), ∃ v : Fin (n+1) ⊕ ℕ → ℂ,
            (∀ i, ∑ l, A (i,l) * v (Sum.inl l) = if i = b then 1 else 0) ∧
            ∀ p ∈ Q, MvPolynomial.eval (w t) p = 0 →
              MvPolynomial.aeval (dualAt (w t) v) p = 0) := by
  let b : Fin (k+1) → Fin (n+1) ⊕ ℕ := fun a => Sum.inr a.val
  let w : T → Fin (n+1) ⊕ ℕ → ℂ := fun t =>
    Sum.elim (z t) (fun a => if h : a < k+1 then y t ⟨a,h⟩ else 0)
  have wy (t : T) : w t ∘ b = y t := by
    funext a
    change (if h : a.val < k+1 then y t ⟨a.val,h⟩ else 0) = y t a
    split
    · rfl
    · rename_i h
      exact (h a.isLt).elim
  have kill (i : Fin (n+1)) : ∃ Q : Finset (MvPolynomial (Fin (n+1) ⊕ ℕ) ℂ),
      ∀ (t : T) (v : Fin (n+1) ⊕ ℕ → ℂ), (∀ a, v (b a) = 0) →
        (∀ p ∈ Q, MvPolynomial.eval (w t) p = 0 →
          MvPolynomial.aeval (dualAt (w t) v) p = 0) → v (Sum.inl i) = 0 := by
    obtain ⟨e,N,F,h⟩ := hf i
    obtain ⟨f,eq⟩ := fit linear (fun t => z t i) y e N F h
    obtain ⟨Q,hQ⟩ := vertical _ (Sum.inl i) (k+1) e b f
    refine ⟨Q,fun t v hv hv' => hQ (w t) v ?_ hv hv'⟩
    rw [wy]
    exact eq t
  choose Q hQ using kill
  refine ⟨Finset.univ.biUnion Q,w,fun t => ⟨rfl,?_⟩⟩
  intro A full
  choose v hit jets using full
  let rows := fun j : Fin (k+2) => v j ∘ b
  have hd : ¬LinearIndependent ℂ rows := by
    intro h
    have hl := h.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_fin] at hl
    omega
  obtain ⟨c,hc,j,nj⟩ := Fintype.not_linearIndependent_iff.mp hd
  have zero (l : Fin (n+1)) : ∑ i, c i * v i (Sum.inl l) = 0 := by
    apply hQ l t (fun a => ∑ i, c i * v i a)
    · intro a
      simpa [rows,Finset.sum_apply] using congrFun hc a
    · intro p hp he
      exact combine (w t) v c p he (fun i => jets i p
        (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hp⟩) he)
  apply nj
  calc
    c j = ∑ i, c i * (∑ l, A (j,l) * v i (Sum.inl l)) := by simp [hit]
    _ = ∑ l, A (j,l) * (∑ i, c i * v i (Sum.inl l)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [zero]
private theorem getCycle {n t : ℕ} (c : Chain t (HSpace n)) (zc : IsCycle c)
    (L : Chain t (HSpace n) →ₗ[ℚ] ℚ) (nz : L c ≠ 0)
    (S : Set (Simplex t (HSpace n)))
    (h : ∀ ψ : Chain t (HSpace n) →ₗ[ℚ] ℚ,
      (∀ a, IsCycle a → ψ a = L a) →
      ∃ s ∈ S, ψ (Finsupp.single s 1) ≠ 0) :
    ∃ a : Chain t (HSpace n), (∀ s, a s ≠ 0 → s ∈ S) ∧ IsCycle a ∧ L a ≠ 0 := by
  let Z : Submodule ℚ (Chain t (HSpace n)) :=
    { carrier := {a | IsCycle a ∧ L a = 0}
      add_mem' := by
        rintro a b ⟨za,ha⟩ ⟨zb,hb⟩
        exact ⟨add_cycles za zb,by rw [map_add,ha,hb,add_zero]⟩
      zero_mem' := ⟨by cases t <;> simp [IsCycle],map_zero L⟩
      smul_mem' := by
        rintro q a ⟨za,ha⟩
        exact ⟨scale_cycle q za,by rw [map_smul,ha,smul_zero]⟩ }
  let W := Finsupp.supported ℚ ℚ S
  by_cases hm : c ∈ W ⊔ Z
  · obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨zb,lb⟩ := (show IsCycle b ∧ L b = 0 from hb)
    rw [map_add, lb, add_zero] at nz
    refine ⟨a,fun s hs => (Finsupp.mem_supported ℚ a).mp ha (Finsupp.mem_support_iff.mpr hs),?_,nz⟩
    simpa using add_cycles zc (scale_cycle (-1) zb)
  obtain ⟨f,nf,kf⟩ := Submodule.exists_le_ker_of_notMem hm
  have agree : ∀ a, IsCycle a → ((L c / f c) • f) a = L a := by
    intro a za
    have he : f (L c • a + (-L a) • c) = 0 := by
      apply kf
      exact Submodule.mem_sup_right (show L c • a + (-L a) • c ∈ Z from
        ⟨add_cycles (scale_cycle _ za) (scale_cycle _ zc),by simp [smul_eq_mul,mul_comm]⟩)
    simp only [map_add,map_smul,smul_eq_mul] at he
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_eq_iff nf]
    linarith
  obtain ⟨s,hs,ns⟩ := h _ agree
  have hz : f (Finsupp.single s 1) = 0 := by
    apply kf
    apply Submodule.mem_sup_left
    exact (Finsupp.mem_supported ℚ _).mpr (by simpa using hs)
  exact (ns (by rw [LinearMap.smul_apply,hz,smul_zero])).elim

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H1 := by
  intro detect vertical linear n d X hx k hk kd kn c hc sc zc hod no old L nz closed
  -- The monotone locus and the following inclusion argument are from
  -- William7743's parent reduction, lines 541–558.
  let U : Finset (MvPolynomial (Fin (n+1) ⊕ ℕ) ℂ) → Set (HSpace n) := fun Q =>
    {x | ∃ z : Fin (n+1) ⊕ ℕ → ℂ,
          z ∘ Sum.inl ≠ 0 ∧ projPt (z ∘ Sum.inl) = x ∧
          (∀ A : Fin (k+2) × Fin (n+1) → ℂ,
            (∀ i, ∑ l, A (i,l) * z (Sum.inl l) = 0) →
            ¬ (∀ b : Fin (k+2), ∃ v : Fin (n+1) ⊕ ℕ → ℂ,
              (∀ i, ∑ l, A (i,l) * v (Sum.inl l) = if i = b then 1 else 0) ∧
              ∀ p ∈ Q, MvPolynomial.eval z p = 0 →
                let w : Fin (n+1) ⊕ ℕ → TrivSqZeroExt ℂ ℂ := fun l => ⟨z l, v l⟩
                MvPolynomial.aeval w p = 0))}
  have mono : Monotone U := by
    rintro Q P h _ ⟨z,hz,rfl,hd⟩
    refine ⟨z,hz,rfl,?_⟩
    intro A hA hfull
    apply hd A hA
    intro b
    obtain ⟨v,hv,he⟩ := hfull b
    exact ⟨v,hv,fun p hp => he p (h hp)⟩
  let S := {s : Simplex (2*k) (HSpace n) | ∃ Q, ∀ t, s t ∈ X ∩ U Q}
  have test : ∀ ψ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ a, IsCycle a → ψ a = L a) → ∃ s ∈ S, ψ (Finsupp.single s 1) ≠ 0 := by
    intro ψ hψ
    obtain ⟨s,ns,hs,z,y,hz,hf⟩ :=
      detect n d X hx k hk kd kn c hc sc zc hod no old L nz closed ψ hψ
    obtain ⟨Q,w,hw⟩ := certify vertical linear z y hf
    refine ⟨s,⟨Q,fun t => ⟨hs t,w t,?_,?_,fun A _ => (hw t).2 A⟩⟩,ns⟩
    · rw [(hw t).1]
      exact (hz t).1
    · rw [(hw t).1]
      exact (hz t).2
  obtain ⟨a,ha,za,na⟩ := getCycle c zc L nz S test
  have localQ : ∀ s ∈ a.support, ∃ Q, ∀ t, s t ∈ X ∩ U Q :=
    fun s hs => ha s (Finsupp.mem_support_iff.mp hs)
  choose! Q hQ using localQ
  refine ⟨a.support.biUnion Q,a,?_,za,na⟩
  intro s hs t
  have mem := Finsupp.mem_support_iff.mpr hs
  exact ⟨(hQ s mem t).1,mono (show Q s ⊆ a.support.biUnion Q from
    fun _ hp => Finset.mem_biUnion.mpr ⟨s,mem,hp⟩) (hQ s mem t).2⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1_H1_R1
end
