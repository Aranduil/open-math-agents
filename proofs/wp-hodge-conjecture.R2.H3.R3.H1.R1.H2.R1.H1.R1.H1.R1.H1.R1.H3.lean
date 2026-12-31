import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-!
# Rank-preserving projective hull

Cut the Segre model by every degree-t form vanishing on the cloud.
The lifted evaluations on the resulting projective support lie in the
span of the original evaluations by finite dimensional reflexivity.
-/
open OMA.S_wp_hodge_conjecture MvPolynomial Module Set
open OMA.R_wp_hodge_conjecture_R2_H3_R3
namespace DetectHull
noncomputable section

-- Segre model adapted from @William7743, wp-hodge-conjecture.R1.H3.R2.H3.lean,
-- blob 91540800ec9b95d971f6cb392949e944ec2ee08d.
abbrev Vec (n:ℕ) := Fin (n+1) → ℂ
abbrev Poly (n:ℕ) := MvPolynomial (Fin (n+1)) ℂ
variable {n m N d : ℕ}

abbrev Indices (n m N : ℕ) := Fin (n+1) × Fin (m+1) ≃ Fin (N+1)
variable (e : Indices n m N)

def tens (z : Vec n) (w : Vec m) : Vec N := fun j => z (e.symm j).1 * w (e.symm j).2

def segre (X : Set (HSpace n)) : Set (HSpace N) :=
  {p | ∃ z : Vec n, ∃ w : Vec m, z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧ projPt (tens e z w) = p}

lemma tensor_nonzero {z : Vec n} {w : Vec m} (nz : z ≠ 0) (nw : w ≠ 0) :
    tens e z w ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nw
  intro ht
  have eq := congrFun ht (e (i,a))
  simp only [tens,Equiv.symm_apply_apply,Pi.zero_apply] at eq
  exact mul_ne_zero hi ha eq
lemma algebraic_segre {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ProjAlg N (segre e X) := by
  classical
  obtain ⟨T,hom,desc⟩ := alg
  let entry (i : Fin (n+1)) (a : Fin (m+1)) : Poly N := MvPolynomial.X (e (i,a))
  let minor (i j : Fin (n+1)) (a b : Fin (m+1)) :=
    entry i a * entry j b - entry i b * entry j a
  let col (a : Fin (m+1)) : Fin (n+1) → Fin (N+1) := fun i => e (i,a)
  let S : Set (Poly N) := {f | ∃ i j a b, minor i j a b = f} ∪
    {f | ∃ a, ∃ g ∈ T, rename (col a) g = f}
  refine ⟨S,?_,?_⟩
  · have ent (i) (a) : (entry i a).IsHomogeneous 1 := isHomogeneous_X _ _
    rintro _ (⟨i,j,a,b,rfl⟩|⟨a,g,hg,rfl⟩)
    · exact ⟨1+1,((ent i a).mul (ent j b)).sub ((ent i b).mul (ent j a))⟩
    · obtain ⟨d,hd⟩ := hom _ hg
      exact ⟨d,hd.rename_isHomogeneous⟩
  intro p
  constructor
  · rintro ⟨z,w,nz,nw,xz,rfl⟩
    have van := (equations_at hom desc z nz).mp xz
    refine ⟨tens e z w,tensor_nonzero e nz nw,rfl,?_⟩
    rintro _ (⟨i,j,a,b,rfl⟩|⟨a,g,hg,rfl⟩)
    · simp only [minor,entry,map_sub,map_mul,eval_X,tens,Equiv.symm_apply_apply]
      ring
    · obtain ⟨d,hd⟩ := hom _ hg
      rw [eval_rename]
      have ew : tens e z w ∘ col a = w a • z := by
        funext i
        simp only [Function.comp_apply,tens,col,Equiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
        exact mul_comm _ _
      rw [ew,eval_smul hd,van g hg,mul_zero]
  rintro ⟨v,nv,rfl,van⟩
  obtain ⟨q,hq⟩ := Function.ne_iff.mp nv
  let r := (e.symm q).1
  let c := (e.symm q).2
  have pivot : v (e (r,c)) ≠ 0 := by
    simpa only [r,c,Prod.mk.eta,Equiv.apply_symm_apply,Pi.zero_apply] using hq
  let z : Vec n := fun i => v (e (i,c))
  let w : Vec m := fun a => v (e (r,a)) / v (e (r,c))
  have nz : z ≠ 0 := fun h => pivot (congrFun h r)
  have nw : w ≠ 0 := fun h => (div_ne_zero pivot pivot) (congrFun h c)
  have decomp : tens e z w = v := by
    funext t
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective t
    have h := van (minor i r c a) (.inl ⟨i,r,c,a,rfl⟩)
    simp only [minor,entry,map_sub,map_mul,eval_X,sub_eq_zero] at h
    simp only [tens,z,w,Equiv.symm_apply_apply,mul_div_assoc',div_eq_iff pivot]
    exact h
  refine ⟨z,w,nz,nw,?_,congrArg projPt decomp⟩
  apply (desc _).mpr
  refine ⟨z,nz,rfl,?_⟩
  intro g hg
  have h := van (rename (col c) g) (.inr ⟨c,g,hg,rfl⟩)
  rw [eval_rename] at h
  exact h

/-!
@William7743 (R2.H3.R3.H3.lean, blob 744141ac7230b09095bf1cb472e55ca7e2d0aed9) writes:
The compactness argument below is from my proof of R3.H2.R1.H2,
adapting @tharunekam, @AnilAlapati and @matthewalbert-tech.
-/
namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0
theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
end PairCompact
end
end DetectHull
open OMA.S_wp_hodge_conjecture MvPolynomial Module Set
open OMA.R_wp_hodge_conjecture_R2_H3_R3
namespace DetectHull
noncomputable section

lemma dependent {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Type} {m : ℕ} (u : S → Dual ℂ E)
    (h : ∀ x : Fin m → S, ∃ d : Fin m → ℂ,
      d ≠ 0 ∧ ∀ p : E, ∑ i, d i * u (x i) p = 0)
    (v : Fin m → Dual ℂ E) (van : ∀ p, (∀ s, u s p=0) → ∀ i, v i p=0) :
    ∃ d : Fin m → ℂ, d ≠ 0 ∧ ∀ p : E, ∑ i, d i * v i p = 0 := by
  classical
  let U := Submodule.span ℂ (Set.range u)
  have mem (i) : v i ∈ U := by
    by_contra hv
    obtain ⟨L,nz,ker⟩ := Submodule.exists_le_ker_of_notMem hv
    obtain ⟨p,rfl⟩ := (Module.evalEquiv ℂ E).surjective L
    exact nz (van p (fun s => LinearMap.mem_ker.mp
      (ker (Submodule.subset_span (Set.mem_range_self s)))) i)
  have small : finrank ℂ U < m := by
    obtain ⟨b,hb,eq,li⟩ := exists_linearIndependent ℂ (Set.range u)
    let : Finite b := li.finite
    let := Fintype.ofFinite b
    have card : finrank ℂ U = Fintype.card b := by
      have same : U = Submodule.span ℂ (range (fun x:b => x.val)) := by rw [Subtype.range_coe,eq]
      rw [same]
      exact finrank_eq_card_basis (Basis.span li)
    rw [card]
    by_contra! hm
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin m) ≤ Fintype.card b
      from (Fintype.card_fin m).trans_le hm)
    choose x hx using fun i => hb (e i).property
    obtain ⟨d,nd,hd⟩ := h x
    apply nd
    exact _root_.funext (Fintype.linearIndependent_iff.mp (li.comp e e.injective) d (by
      apply LinearMap.ext
      intro p
      simp only [Function.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        LinearMap.zero_apply]
      simpa only [hx] using hd p))
  let g := fun i => (⟨v i,mem i⟩:U)
  have nli : ¬ LinearIndependent ℂ g := by
    intro hg
    have le := hg.fintype_card_le_finrank
    rw [Fintype.card_fin] at le
    exact Nat.not_le.mpr small le
  rw [Fintype.linearIndependent_iff] at nli
  push Not at nli
  obtain ⟨d,hd,i,hi⟩ := nli
  refine ⟨d,fun e => hi (congrFun e i),fun p => ?_⟩
  have h0 := congrArg U.subtype hd
  rw [map_sum,map_zero] at h0
  simpa only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.zero_apply,Submodule.subtype_apply,g] using LinearMap.congr_fun h0 p

abbrev F (n d : ℕ) := ↥(homogeneousSubmodule (Fin (n+1)) ℂ d)
def ev {n : ℕ} (t : ℕ) (z : Fin (n+1) → ℂ) : Dual ℂ (F n t) :=
  (aeval z).toLinearMap.comp (homogeneousSubmodule (Fin (n+1)) ℂ t).subtype

lemma ev_apply {n t : ℕ} (z : Fin (n+1) → ℂ) (p : F n t) :
    ev t z p = eval z p.val := by simp [ev]

lemma enclose {N:ℕ} {T:Set (HSpace N)} (alg:ProjAlg N T) (m t:ℕ)
    (W:Set (Fin (N+1)→ℂ)) (sub:projPt '' W⊆T)
    (dep:∀ z:Fin m→W,∃ d:Fin m→ℂ,d≠0 ∧
      ∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i).val p=0) :
    ∃ K,ProjAlg N K ∧ K⊆T ∧ projPt '' W⊆K ∧
      ∀ z:Fin m→Fin (N+1)→ℂ,(∀ i,z i≠0 ∧ projPt (z i)∈K) →
      ∃ d:Fin m→ℂ,d≠0 ∧
      ∀ p:MvPolynomial (Fin (N+1)) ℂ,p.IsHomogeneous t→∑ i,d i * eval (z i) p=0 := by
  obtain ⟨H,hom,desc⟩ := alg
  let S := H ∪ {p : MvPolynomial (Fin (N+1)) ℂ | p.IsHomogeneous t ∧ ∀ z∈W,eval z p=0}
  have hs (p) (hp:p∈S) : ∃ d,p.IsHomogeneous d := by
    rcases hp with h|h
    · exact hom p h
    · exact ⟨t,h.1⟩
  let K := {x | ∃ z : Fin (N+1) → ℂ,z≠0 ∧ projPt z=x ∧ ∀ p∈S,eval z p=0}
  have eq : ∀ x,x∈K ↔ ∃ z : Fin (N+1) → ℂ,z≠0 ∧ projPt z=x ∧ ∀ p∈S,eval z p=0 :=
    fun _ => Iff.rfl
  refine ⟨K,⟨S,hs,eq⟩,?_,?_,?_⟩
  · rintro x ⟨z,hz,proj,v⟩
    exact (desc x).mpr ⟨z,hz,proj,fun p hp => v p (.inl hp)⟩
  · rintro _ ⟨z,hz,rfl⟩
    have mem := sub (mem_image_of_mem projPt hz)
    obtain ⟨w,nw,eqw,_⟩ := (desc _).mp mem
    have nz : z≠0 := by
      intro bad
      subst z
      have z0 : projPt (0:Fin (N+1)→ℂ) = 0 := by ext; simp [projPt]
      rw [z0] at eqw
      obtain ⟨i,hi⟩ := Function.ne_iff.mp nw
      have test := congrFun eqw (i,i)
      simp only [projPt,Pi.zero_apply,div_eq_zero_iff] at test
      rcases test with h|h
      · exact mul_ne_zero hi (star_ne_zero.mpr hi) h
      · exact PairCompact.normSum_ne_zero' nw h
    refine (equations_at hs eq z nz).mpr ?_
    rintro p (h|h)
    · exact (equations_at hom desc z nz).mp mem p h
    · exact h.2 z hz
  · intro z hz
    have : Module.Finite ℂ (F N t) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
    obtain ⟨d,nd,rel⟩ := dependent (m:=m) (fun x:W => ev t x.val) (by
      intro x
      obtain ⟨d,nd,rel⟩ := dep x
      exact ⟨d,nd,fun p => by simpa only [ev_apply] using rel p.val p.property⟩)
      (fun i => ev t (z i)) (by
        intro p vanish i
        rw [ev_apply]
        apply (equations_at hs eq _ (hz i).1).mp (hz i).2
        exact .inr ⟨p.property,fun x hx => by simpa only [ev_apply] using vanish ⟨x,hx⟩⟩)
    exact ⟨d,nd,fun p hp => by simpa only [ev_apply] using rel ⟨p,hp⟩⟩
end
end DetectHull

open DetectHull in
theorem finalize : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n N e X T alg h points full
  have eq : T = segre e X := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,w,eq,hz,hw,hx⟩ := points y hy
      exact ⟨z,w,hz,hw,hx,eq⟩
    · rintro ⟨z,w,hz,hw,hx,rfl⟩
      exact full z w hz hw hx
  have ht := eq.symm ▸ algebraic_segre e alg
  exact ⟨ht,(PairCompact.projective_compact ht).isClosed,enclose ht⟩

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := finalize
