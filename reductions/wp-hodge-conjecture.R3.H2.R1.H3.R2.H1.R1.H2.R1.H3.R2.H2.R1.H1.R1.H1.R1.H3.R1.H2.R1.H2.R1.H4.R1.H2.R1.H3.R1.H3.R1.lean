import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# A single hyperplane for all source varieties
Credit: @Zihanbubu. H1 is motivated by smoothing below the middle
dimension (Kollár and Voisin, arXiv:2311.04714, Theorem 1.2), then
taking smooth containing hypersurfaces of high degree. This would
also need a bridge from supported singular chains to cycle classes.
H2 asks for a low-degree weak Lefschetz test on a generic section.
H3 uses support localization as in #420022 and #421068.
All three are hypotheses. Intersect the dense opens and use inclusions
of graded chain quotients. The two induced composites agree since
they carry the same chain into the same ambient quotient.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  ∀ n d X, SmoothProj n (d+2) X → ∀ k, 2*(k+1) ≤ d →
    ∃ (m : ℕ) (Z U : Fin m → Set (HSpace n)),
    (∀ i, Z i ⊆ X ∧ SmoothProj n (d+1) (Z i) ∧ U i ⊆ Z i ∧ SmallSupport n (k+1) (U i)) ∧
    C n X (k+1) ≤ B n X (k+1) ⊔ span ℚ {c : Chain (2*(k+1)) (HSpace n) |
      ∃ i, ChainIn (U i) c ∧ IsCycle c}

def H2 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let H := fun n (l : Fin (n+1) → ℂ) =>
    {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}
  ∀ n d T, SmoothProj n (d+1) T → ∀ k, 2*k < d →
    ∃ O : Set (Fin (n+1) → ℂ), IsOpen O ∧ Dense O ∧ ∀ l ∈ O,
      let Y := T ∩ H n l
      SmoothProj n d Y ∧ C n Y k ⊓ B n T k ≤ B n Y k

def H3 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let H := fun n (l : Fin (n+1) → ℂ) =>
    {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  ∀ n d T, SmoothProj n d T →
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    ∀ α : Dual ℚ (Chain 2 (HSpace n)), (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    let cap := fun j => Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega))
    (∃ D : Module.End ℚ (G n T), ∀ j, ∀ c : Chain (2*(j+1)) (HSpace n),
      D (I n T (j+1) ((B n T (j+1)).mkQ c)) = I n T j ((B n T j).mkQ (cap j c))) ∧
    ∀ k U, U ⊆ T → SmallSupport n (k+1) U →
      ∃ O : Set (Fin (n+1) → ℂ), IsOpen O ∧ Dense O ∧ ∀ l ∈ O,
        ∀ c : Chain (2*(k+1)) (HSpace n), ChainIn U c → IsCycle c →
          ∃ b ∈ C n (T ∩ H n l) k, cap k c - b ∈ B n T k


set_option maxHeartbeats 1000000 in
lemma incl :
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let e := fun n T j => (I n T j).comp (B n T j).mkQ
  ∀ n X Y, X ⊆ Y → ∃ f : G n X →ₗ[ℚ] G n Y,
    ∀ j c, f (e n X j c) = e n Y j c := by
  intro B _ Q G I e n X Y h
  have sub (j : ℕ) : B n X j ≤ B n Y j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,i,rfl⟩
    exact Submodule.subset_span ⟨b,fun s hs v => h (i s hs v),rfl⟩
  let M : ∀ j, Q n X j →ₗ[ℚ] Q n Y j :=
    fun j => (B n X j).mapQ (B n Y j) LinearMap.id (sub j)
  let f : G n X →ₗ[ℚ] G n Y := LinearMap.pi fun j =>
    (M j).comp (LinearMap.proj j)
  refine ⟨f,?_⟩
  intro j c
  ext i
  change M i ((Pi.single j ((B n X j).mkQ c) : G n X) i) =
    (Pi.single j ((B n Y j).mkQ c) : G n Y) i
  by_cases hij : i=j
  · subst i
    rw [Pi.single_eq_same,Pi.single_eq_same]
    rfl
  rw [Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hij,map_zero]

set_option maxHeartbeats 1100000 in
lemma faithful :
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let e := fun n T j => (I n T j).comp (B n T j).mkQ
  ∀ n X Y, ∀ f : G n X →ₗ[ℚ] G n Y, (∀ j c, f (e n X j c) = e n Y j c) →
    ∀ k, C n X k ⊓ B n Y k ≤ B n X k →
    Set.InjOn f (((C n X k).map (B n X k).mkQ).map (I n X k)) := by
  intro B C Q G I e n X Y f act k reflect
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩ _ ⟨_,⟨b,hb,rfl⟩,rfl⟩ h
  change f (e n X k a)=f (e n X k b) at h
  rw [act,act] at h
  have z : (B n Y k).mkQ a = (B n Y k).mkQ b := by
    have g := congrArg (fun v : G n Y => v k) h
    change (Pi.single k ((B n Y k).mkQ a) : G n Y) k =
        (Pi.single k ((B n Y k).mkQ b) : G n Y) k at g
    simpa only [Pi.single_eq_same] using g
  have u : a-b ∈ B n Y k := (Submodule.Quotient.eq _).mp z
  apply congrArg (I n X k)
  exact (Submodule.Quotient.eq _).mpr (reflect ⟨(C n X k).sub_mem ha hb,u⟩)

set_option maxHeartbeats 1100000 in
lemma with_cap :
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let e := fun n T j => (I n T j).comp (B n T j).mkQ
  ∀ n X Y, X ⊆ Y →
    ∀ cap : ∀ j, Chain (2*(j+1)) (HSpace n) → Chain (2*j) (HSpace n),
    ∀ (D : Module.End ℚ (G n X)) (F : Module.End ℚ (G n Y)),
    (∀ j c, D (e n X (j+1) c) = e n X j (cap j c)) →
    (∀ j c, F (e n Y (j+1) c) = e n Y j (cap j c)) →
    let S := fun n T j => ((C n T j).map (B n T j).mkQ).map (I n T j)
    ∃ f : G n X →ₗ[ℚ] G n Y, (∀ j c, f (e n X j c) = e n Y j c) ∧
      (∀ j, ∀ x ∈ S n X j, f x ∈ S n Y j) ∧
      (∀ j, ∀ x ∈ S n X (j+1), f (D x) = F (f x)) := by
  intro B C Q G I e n X Y h cap D F ad af S
  obtain ⟨f,act⟩ := incl n X Y h
  refine ⟨f,act,?_,?_⟩
  · rintro j _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    have sub : C n X j ≤ C n Y j := by
      refine Submodule.span_le.mpr ?_
      rintro c ⟨Z,hZ,sm,i,z⟩
      exact Submodule.subset_span ⟨Z,hZ.trans h,sm,i,z⟩
    exact ⟨_,⟨c,sub hc,rfl⟩,(act j c).symm⟩
  · rintro j _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    change f (D (e n X (j+1) c)) = F (f (e n X (j+1) c))
    rw [ad,act,act,af]


lemma simultaneous {m n : ℕ} (O : Set (Fin (n+1) → ℂ))
    (U V : Fin m → Set (Fin (n+1) → ℂ))
    (op : IsOpen O) (dense : Dense O)
    (ou : ∀ i, IsOpen (U i)) (du : ∀ i, Dense (U i))
    (ov : ∀ i, IsOpen (V i)) (dv : ∀ i, Dense (V i)) :
    ∃ l ∈ O, ∀ i, l ∈ U i ∧ l ∈ V i := by
  have g := dense_iInter_of_isOpen (fun i => (ou i).inter (ov i))
    (fun i => (du i).inter_of_isOpen_left (dv i) (ou i))
  obtain ⟨l,h,t⟩ := (dense.inter_of_isOpen_left g op).nonempty
  exact ⟨l,h,Set.mem_iInter.mp t⟩


set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro finite weak cut
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3
  intro B Q G I S face A O V R P C X d D hX k hd
  rcases X with ⟨n,X⟩
  let H := fun (l : Fin (n+1) → ℂ) =>
    {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}
  let E := fun T j => (I n T j).comp (B n T j).mkQ
  let alg := fun (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  obtain ⟨smooth,α,cl,nz,ad⟩ := hX
  let cap := fun j => Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega))
  obtain ⟨m,Z,U,hz,cover⟩ := finite n d X smooth k hd
  obtain ⟨T,ot,dt,wt⟩ := weak n (d+1) X smooth k (by omega)
  choose J oj dj wj using fun i => weak n d (Z i) (hz i).2.1 0 (by omega)
  choose K ok dk wk using fun i => (cut n (d+1) (Z i) (hz i).2.1 α cl).2 k (U i)
    (hz i).2.2.1 (hz i).2.2.2
  obtain ⟨l,t,all⟩ := simultaneous T J K ot dt oj dj ok dk
  let Y := X ∩ H l
  have sy : SmoothProj n (d+1) Y := (wt l t).1
  obtain ⟨F,af⟩ := (cut n (d+1) Y sy α cl).1
  obtain ⟨f,fa,cf⟩ := with_cap n Y X inter_subset_left (fun j c => cap j c) F D af ad
  have inj := faithful n Y X f fa k (wt l t).2
  refine ⟨⟨n,Y⟩,F,⟨sy,α,cl,nz,af⟩,f,cf,inj,?_⟩
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.map_le_iff_le_comap.mpr
  refine le_trans cover (sup_le ?_ (Submodule.span_le.mpr ?_))
  · intro c hc
    rw [Submodule.mem_comap,Submodule.mem_comap]
    have zero : (B n X (k+1)).mkQ c=0 := (Submodule.Quotient.mk_eq_zero _).mpr hc
    rw [zero,map_zero]
    exact Submodule.zero_mem _
  rintro c ⟨i,hi,cy⟩
  refine Submodule.mem_comap.mpr (Submodule.mem_comap.mpr ?_)
  apply Submodule.subset_span
  obtain ⟨sub,sz,inc,small⟩ := hz i
  let W := Z i ∩ H l
  have sw : SmoothProj n d W := (wj i l (all i).1).1
  obtain ⟨L,al⟩ := (cut n (d+1) _ sz α cl).1
  obtain ⟨M,am⟩ := (cut n d W sw α cl).1
  obtain ⟨g,ga,cg⟩ := with_cap n (Z i) X sub (fun j c => cap j c) L D al ad
  obtain ⟨p,pa,cp⟩ := with_cap n W (Z i) inter_subset_left (fun j c => cap j c) M L am al
  have inY : W ⊆ Y := fun _ hv => ⟨sub hv.1,hv.2⟩
  obtain ⟨q,qa,cq⟩ := with_cap n W Y inY (fun j c => cap j c) M F am af
  have hc : c ∈ alg (Z i) (k+1) := Submodule.subset_span ⟨U i,inc,small,hi,cy⟩
  refine ⟨⟨n,Z i⟩,L,⟨sz,α,cl,nz,al⟩,g,cg,⟨n,W⟩,M,⟨sw,α,cl,nz,am⟩,
    p,cp,q,cq,?_,E (Z i) (k+1) c,⟨_,⟨c,hc,rfl⟩,rfl⟩,ga _ _,?_⟩
  · rintro _ ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact (congrArg g (pa _ b)).trans ((ga _ b).trans
      ((fa _ b).symm.trans (congrArg f (qa _ b).symm)))
  obtain ⟨b,hb,eq⟩ := wk i l (all i).2 c hi cy
  refine ⟨E W k b,⟨_,⟨b,hb,rfl⟩,rfl⟩,?_⟩
  have rep : (B n (Z i) k).mkQ (cap k c) = (B n (Z i) k).mkQ b :=
    (Submodule.Quotient.eq _).mpr eq
  exact (pa _ b).trans ((congrArg (I n (Z i) k) rep.symm).trans (al k c).symm)



end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
