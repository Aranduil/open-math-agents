import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
# Descending through a common section
Credit: @Zihanbubu. This is a conditional reduction.

For an individual source its cut lifts on an intersection by induction
on the layer. Subtract that lift to make the generator primitive.
The corrections for all generators land in a single comparison section,
where injectivity detects primitivity of their sum. Both primitive
problems now have smaller dimension. At the critical dimension only
the first two kernel layers need to be compared.

The comparison maps do not depend on a choice of lift. The intended
model for H2 is repeated product with a projective line, using the two
coordinates of #421240. The primitive input is in the same layer k.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let S := fun n T j => ((span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}).map
    (B n T j).mkQ).map (I n T j)
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let A := fun n T (D : Module.End ℚ (G n T)) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j, ∀ c : Chain (2*(j+1)) (HSpace n),
      D (I n T (j+1) ((B n T (j+1)).mkQ c)) =
        I n T j ((B n T j).mkQ (Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
          let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
          α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega)) c))
  ∀ n d T, SmoothProj n d T → ∀ D, A n T D →
    (∀ j, ∀ x ∈ S n T (j+1), D x ∈ S n T j) ∧
    (0 < d → ∀ x ∈ S n T 0, ∃ y ∈ S n T 1, D y=x)

def H2 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let S := fun n T j => ((span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}).map
    (B n T j).mkQ).map (I n T j)
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let A := fun n T (D : Module.End ℚ (G n T)) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j, ∀ c : Chain (2*(j+1)) (HSpace n),
      D (I n T (j+1) ((B n T (j+1)).mkQ c)) =
        I n T j ((B n T j).mkQ (Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
          let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
          α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega)) c))
  ∀ n d T, SmoothProj n d T → ∀ D, A n T D →
    ∀ k r : ℕ, 2*k < d → 0 < r → r ≤ k →
    ∃ m U F, SmoothProj m (d+r) U ∧ A m U F ∧
    ∃ L M : G m U →ₗ[ℚ] G n T,
    (∀ w ∈ S m U (k+1), M w ∈ S n T (k+1) ∧ L (F w) = (D^(r+1)) (M w)) ∧
    ∀ x ∈ S n T k, (k=r ∨ (D^(r+1)) x=0) →
    ∃ v ∈ S m U k, F v=0 ∧ L v=(D^r) x

def H3 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let S := fun n T j => ((span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}).map
    (B n T j).mkQ).map (I n T j)
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let A := fun n T (D : Module.End ℚ (G n T)) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j, ∀ c : Chain (2*(j+1)) (HSpace n),
      D (I n T (j+1) ((B n T (j+1)).mkQ c)) =
        I n T j ((B n T j).mkQ (Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
          let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
          α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega)) c))
  let O := Σ n, Set (HSpace n)
  let V := fun X : O => G X.1 X.2
  let R := fun X : O => S X.1 X.2
  let P := fun (X : O) d D => SmoothProj X.1 d X.2 ∧ A X.1 X.2 D
  let C := fun X Y (D : Module.End ℚ (V X)) (E : Module.End ℚ (V Y)) (f : V X →ₗ[ℚ] V Y) =>
    (∀ j, ∀ x ∈ R X j, f x ∈ R Y j) ∧ (∀ j, ∀ x ∈ R X (j+1), f (D x)=E (f x))
  ∀ X d D, P X (d+2) D → ∀ k, 2*(k+1) ≤ d →
    ∃ Y E, P Y (d+1) E ∧ ∃ f, C Y X E D f ∧ Set.InjOn f (R Y k) ∧
    R X (k+1) ≤ span ℚ {x | ∃ Z F, P Z (d+1) F ∧ ∃ g, C Z X F D g ∧
      ∃ W J, P W d J ∧ ∃ p, C W Z J F p ∧ ∃ q, C W Y J E q ∧
      (∀ b ∈ R W (k+1), g (p b)=f (q b)) ∧
      ∃ z ∈ R Z (k+1), g z=x ∧ ∃ a ∈ R W k, p a=F z}

def H4 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let Q := fun n T j => Chain (2*j) (HSpace n) ⧸ B n T j
  let G := fun n T => ∀ j, Q n T j
  let I := fun n T j => LinearMap.single ℚ (Q n T) j
  let S := fun n T j => ((span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}).map
    (B n T j).mkQ).map (I n T j)
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let A := fun n T (D : Module.End ℚ (G n T)) =>
    let P := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x}
    ∃ α : Dual ℚ (Chain 2 (HSpace n)),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) ∧
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) ∧
    ∀ j, ∀ c : Chain (2*(j+1)) (HSpace n),
      D (I n T (j+1) ((B n T (j+1)).mkQ c)) =
        I n T j ((B n T j).mkQ (Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) (HSpace n) =>
          let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
          α (v 2 id (by intro i; dsimp; omega)) • v (2*j) (2+·) (by intro i; omega)) c))
  ∀ n T k, 0 < k → SmoothProj n (2*k+1) T → ∀ D, A n T D →
    let P := S n T k ⊓ LinearMap.ker D
    let W := S n T (k+1) ⊓ LinearMap.ker (D^2)
    FiniteDimensional ℚ P ∧ FiniteDimensional ℚ W ∧ Set.InjOn D (S n T (k+1)) ∧
    finrank ℚ P ≤ finrank ℚ W

section
-- At the critical dimension only the kernels in two adjacent layers
-- have to be compared. There is no dimension assumption on the ambient G.
lemma critical_lift {G : Type} [AddCommGroup G] [Module ℚ G]
    (D : Module.End ℚ G) (S : ℕ → Submodule ℚ G) (k : ℕ)
    (down : ∀ x ∈ S (k+1), D x ∈ S k)
    (finite : FiniteDimensional ℚ ↥(S k ⊓ LinearMap.ker D))
    (finite2 : FiniteDimensional ℚ ↥(S (k+1) ⊓ LinearMap.ker (D^2)))
    (inj : Set.InjOn D (S (k+1)))
    (h : Module.finrank ℚ ↥(S k ⊓ LinearMap.ker D) ≤
      Module.finrank ℚ ↥(S (k+1) ⊓ LinearMap.ker (D^2)))
    (x : G) (hx : x ∈ S k) (bot : D x = 0) :
    ∃ y ∈ S (k+1), D y = x := by
  let P := S k ⊓ LinearMap.ker D
  let W := S (k+1) ⊓ LinearMap.ker (D^2)
  letI : FiniteDimensional ℚ P := finite
  letI : FiniteDimensional ℚ W := finite2
  have sends (y : W) : D y.val ∈ P := by
    refine ⟨down _ y.property.1, LinearMap.mem_ker.mpr ?_⟩
    have e : (D^2) y.val = 0 := LinearMap.mem_ker.mp y.property.2
    rwa [pow_two, Module.End.mul_apply] at e
  let f : W →ₗ[ℚ] P := (D.comp W.subtype).codRestrict P sends
  have fi : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    exact inj a.property.1 b.property.1 (congrArg (fun u : P => u.val) eq)
  have dim : Module.finrank ℚ W = Module.finrank ℚ P :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective fi) h
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f) dim).mp fi
  obtain ⟨y, hy⟩ := onto ⟨x, hx, LinearMap.mem_ker.mpr bot⟩
  exact ⟨y.val, y.property.1, congrArg (fun u : P => u.val) hy⟩

end

section
variable {G : Type} [AddCommGroup G] [Module ℚ G]

lemma recover_all (D : Module.End ℚ G) (S : ℕ → Submodule ℚ G) (k : ℕ)
    (down : ∀ y ∈ S (k+1), D y ∈ S k)
    (extract : ∀ r ≤ k, ∀ x ∈ S k, (k=r ∨ (D^(r+1)) x=0) →
      ∃ y ∈ S (k+1), (D^(r+1)) y = (D^r) x) :
    ∀ x ∈ S k, ∃ y ∈ S (k+1), D y=x := by
  suffices aux : ∀ r ≤ k, ∀ x ∈ S k, (k=r ∨ (D^(r+1)) x=0) →
      ∃ y ∈ S (k+1), D y=x from fun x hx => aux k le_rfl x hx (Or.inl rfl)
  intro r
  induction r with
  | zero =>
    intro h x hx e
    obtain ⟨y,hy,eq⟩ := extract _ h x hx e
    exact ⟨y,hy,by simpa using eq⟩
  | succ r ih =>
    intro h x hx e
    obtain ⟨y,hy,eq⟩ := extract _ h x hx e
    have res : (D^(r+1)) (x-D y)=0 := by
      rw [map_sub,← Module.End.mul_apply,← pow_succ,eq,sub_self]
    obtain ⟨z,hz,f⟩ := ih (by omega) _ ((S _).sub_mem hx (down _ hy)) (Or.inr res)
    exact ⟨z+y,(S _).add_mem hz hy,by rw [map_add,f,sub_add_cancel]⟩
end


section
variable {O : Type} {V : O → Type} [∀ X, AddCommGroup (V X)] [∀ X, Module ℚ (V X)]
variable (R : ∀ X, ℕ → Submodule ℚ (V X))
variable (P : ∀ X, ℕ → Module.End ℚ (V X) → Prop)

set_option maxHeartbeats 2500000 in
lemma common_section (k d : ℕ) (X : O) (D : Module.End ℚ (V X))
    (lower : ∀ W J, P W d J → ∀ a ∈ R W k, ∃ b ∈ R W (k+1), J b=a)
    (prior : ∀ Z F, P Z (d+1) F → ∀ z ∈ R Z (k+1), F z=0 →
       ∃ w ∈ R Z (k+1+1), F w=z)
    (base : ∀ Y E, P Y (d+1) E → ∀ b ∈ R Y (k+1), E b ∈ R Y k)
    (geom :
      let C := fun X Y (D : Module.End ℚ (V X)) (E : Module.End ℚ (V Y))
          (f : V X →ₗ[ℚ] V Y) =>
        (∀ j, ∀ x ∈ R X j, f x ∈ R Y j) ∧
        (∀ j, ∀ x ∈ R X (j+1), f (D x)=E (f x))
      ∃ Y E, P Y (d+1) E ∧ ∃ f, C Y X E D f ∧ Set.InjOn f (R Y k) ∧
      R X (k+1) ≤ span ℚ {x | ∃ Z F, P Z (d+1) F ∧ ∃ g, C Z X F D g ∧
        ∃ W J, P W d J ∧ ∃ p, C W Z J F p ∧ ∃ q, C W Y J E q ∧
        (∀ b ∈ R W (k+1), g (p b)=f (q b)) ∧
        ∃ z ∈ R Z (k+1), g z=x ∧ ∃ a ∈ R W k, p a=F z})
    (x : V X) (hx : x ∈ R X (k+1)) (dx : D x=0) :
    ∃ y ∈ R X (k+1+1), D y=x := by
  obtain ⟨Y,E,sy,f,hf,inj,cover⟩ := geom
  have split : x ∈ ((R X (k+1+1)).map D ⊓ LinearMap.ker D) ⊔ (R Y (k+1)).map f := by
    refine Submodule.span_le.mpr ?_ (cover hx)
    rintro _ ⟨Z,F,sz,g,hg,W,J,sw,p,hp,q,hq,compat,z,hz,rfl,a,ha,e⟩
    obtain ⟨b,hb,eb⟩ := lower W J sw a ha
    have hb' := hp.1 _ b hb
    have prim : F (z - p b)=0 := by rw [map_sub,← hp.2 k b hb,eb,e,sub_self]
    obtain ⟨w,hw,ew⟩ := prior Z F sz _ ((R Z _).sub_mem hz hb') prim
    refine Submodule.mem_sup.mpr ⟨D (g w),⟨⟨_,hg.1 _ _ hw,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,
      f (q b),⟨_,hq.1 _ b hb,rfl⟩,?_⟩
    · rw [← hg.2 (k+1) _ hw,ew,← hg.2 k _ ((R Z _).sub_mem hz hb'),prim,map_zero]
    · rw [← hg.2 (k+1) _ hw,ew,map_sub,compat b hb,sub_add_cancel]
  obtain ⟨_,⟨⟨y,hy,rfl⟩,hy0⟩,_,⟨b,hb,rfl⟩,e⟩ := Submodule.mem_sup.mp split
  have corr : D (D y + f b) = 0 := by rw [e, dx]
  rw [map_add,LinearMap.mem_ker.mp hy0,zero_add,← hf.2 _ _ hb] at corr
  have prim : E b=0 := inj (base Y E sy _ hb) (R Y k).zero_mem (by rw [corr,map_zero])
  obtain ⟨c,hc,ec⟩ := prior Y E sy _ hb prim
  exact ⟨y+f c,(R X _).add_mem hy (hf.1 _ _ hc),by rw [map_add,← hf.2 _ _ hc,ec,e]⟩
end


set_option maxHeartbeats 4700000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro basic compare geometry critical
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3
  intro B Q G I S face A
  let O := Σ n, Set (HSpace n)
  let V := fun X : O => G X.1 X.2
  let R := fun X : O => S X.1 X.2
  let P := fun (X : O) d D => SmoothProj X.1 d X.2 ∧ A X.1 X.2 D
  suffices all : ∀ k : ℕ, ∀ d, 2*k < d → ∀ X : O, ∀ D, P X d D →
      ∀ x ∈ R X k, ∃ y ∈ R X (k+1), D y=x by
    intro n d T sm D ad k h x hx _
    exact all k d h ⟨n,T⟩ D ⟨sm,ad⟩ x hx
  intro k
  induction k with
  | zero =>
    intro d h X D hp x hx
    exact (basic X.1 d X.2 hp.1 D hp.2).2 (by omega) x hx
  | succ k ih =>
    have prim : ∀ d, 2*(k+1)<d → ∀ X : O, ∀ D, P X d D →
        ∀ x ∈ R X (k+1), D x=0 → ∃ y ∈ R X (k+1+1), D y=x := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d prior =>
        intro h X D hp x hx dx
        by_cases eq : d=2*(k+1)+1
        · subst d
          obtain ⟨fin,fin',inj,rank⟩ := critical X.1 X.2 (k+1) (by omega) hp.1 D hp.2
          exact critical_lift D (R X) (k+1) ((basic X.1 _ X.2 hp.1 D hp.2).1 (k+1))
            fin fin' inj rank x hx dx
        · obtain ⟨a,rfl⟩ : ∃ a, d=a+2 := ⟨d-2,by omega⟩
          refine common_section R P k a X D (ih a (by omega))
            (prior (a+1) (by omega) (by omega)) ?_ (geometry X a D hp k (by omega)) x hx dx
          intro Y E ye
          exact (basic Y.1 _ Y.2 ye.1 E ye.2).1 k
    intro d h X D hp
    refine recover_all D (R X) (k+1) ((basic X.1 _ X.2 hp.1 D hp.2).1 (k+1)) ?_
    intro r hr x hx z
    by_cases h0 : r=0
    · subst r
      have dx : D x=0 := by simpa using z
      obtain ⟨y,hy,e⟩ := prim d h X D hp x hx dx
      exact ⟨y,hy,by simpa using e⟩
    obtain ⟨m,U,F,su,af,L,M,shift,top⟩ :=
      compare X.1 d X.2 hp.1 D hp.2 (k+1) r h (by omega) hr
    obtain ⟨v,hv,fv,lv⟩ := top x hx z
    obtain ⟨w,hw,eq⟩ := prim (d+r) (by omega) ⟨m,U⟩ F ⟨su,af⟩ v hv fv
    obtain ⟨hm,em⟩ := shift w hw
    exact ⟨M w,hm,by rw [← em,eq,lv]⟩



end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
