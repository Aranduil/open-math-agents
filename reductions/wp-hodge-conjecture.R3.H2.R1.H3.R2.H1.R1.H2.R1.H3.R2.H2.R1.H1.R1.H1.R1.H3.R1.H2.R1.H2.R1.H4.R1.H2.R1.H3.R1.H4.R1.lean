import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# The critical rank from numerical detection

Credit: @Zihanbubu. H2 is motivated by Grothendieck's standard
conjecture D on numerical and homological equivalence. Here a test
class is represented by a closed cochain whose cap with a fixed
top cycle has small algebraic support modulo boundaries. The test
does not involve the hyperplane operator. H3 is the injective part
of Poincare duality. The argument below needs no lift of a supported
class through the hyperplane operator as input.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
  ∀ n T k, 0 < k → SmoothProj n (2*k+1) T → ∀ D, A n T D →
    FiniteDimensional ℚ ↥(S n T (k+1)) ∧
    Set.InjOn D (S n T (k+1)) ∧ (∀ x ∈ S n T (k+1), D x ∈ S n T k)

def H2 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let C := fun n X j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let M := fun n k (w : Chain (2*(2*k+1)) (HSpace n))
      (u : Dual ℚ (Chain (2*k) (HSpace n))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*(2*k+1)) (HSpace n) =>
      let v := fun j a h => single (s.comp (face j _ a h)) (1:ℚ)
      u (v (2*k) id (by intro i; dsimp; omega)) •
        v (2*(k+1)) (2*k+·) (by intro i; omega)) w
  ∀ n k, 0 < k → ∀ X, SmoothProj n (2*k+1) X →
  ∃ w : Chain (2*(2*k+1)) (HSpace n), ChainIn X w ∧ IsCycle w ∧ w ∉ B n X (2*k+1) ∧
    ∀ x ∈ C n X k, x ∉ B n X k →
    ∃ u : Dual ℚ (Chain (2*k) (HSpace n)), (∀ b, ChainIn X b → u (boundary (2*k) b) = 0) ∧
      M n k w u ∈ B n X (k+1) ⊔ C n X (k+1) ∧ u x ≠ 0

def H3 : Prop :=
  let B := fun n (T : Set (HSpace n)) j => span ℚ {c : Chain (2*j) (HSpace n) |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) => (⟨u i,h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let M := fun n k (w : Chain (2*(2*k+1)) (HSpace n))
      (u : Dual ℚ (Chain (2*k) (HSpace n))) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*(2*k+1)) (HSpace n) =>
      let v := fun j a h => single (s.comp (face j _ a h)) (1:ℚ)
      u (v (2*k) id (by intro i; dsimp; omega)) •
        v (2*(k+1)) (2*k+·) (by intro i; omega)) w
  ∀ n k, 0 < k → ∀ X, SmoothProj n (2*k+1) X →
  ∀ w : Chain (2*(2*k+1)) (HSpace n), ChainIn X w → IsCycle w → w ∉ B n X (2*k+1) →
  ∀ u : Dual ℚ (Chain (2*k) (HSpace n)), (∀ b, ChainIn X b → u (boundary (2*k) b) = 0) →
    M n k w u ∈ B n X (k+1) → ∀ x, ChainIn X x → IsCycle x → u x = 0

-- Evaluation descends along the map to the upper space. No assumption
-- about the dimension of the spaces of chains or cochains is needed.
lemma bound_by_tests {L T P Q : Type}
    [AddCommGroup L] [Module ℚ L] [AddCommGroup T] [Module ℚ T]
    [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
    (f : L →ₗ[ℚ] P) (hf : Function.Surjective f)
    (g : T →ₗ[ℚ] Q) (e : L →ₗ[ℚ] Dual ℚ T)
    (null : ∀ t, g t = 0 → ∀ l, e l t = 0)
    (detect : ∀ l, f l ≠ 0 → ∃ t, e l t ≠ 0)
    [FiniteDimensional ℚ Q] :
    FiniteDimensional ℚ P ∧ finrank ℚ P ≤ finrank ℚ Q := by
  obtain ⟨a,ha⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  obtain ⟨b,hb⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  let U : P →ₗ[ℚ] Dual ℚ (LinearMap.range g) := b.dualMap.comp (e.comp a)
  have inj : Function.Injective U := by
    apply (LinearMap.ker_eq_bot).mp
    apply bot_unique
    intro p hp
    change U p = 0 at hp
    change p = 0
    by_contra np
    have ap : f (a p) = p := LinearMap.congr_fun ha p
    obtain ⟨t,ht⟩ := detect (a p) (by rwa [ap])
    have bt : g (b (g.rangeRestrict t)) = g t :=
      congrArg Subtype.val (LinearMap.congr_fun hb (g.rangeRestrict t))
    have eq := null (t-b (g.rangeRestrict t)) (by rw [map_sub,bt,sub_self]) (a p)
    have zero : e (a p) (b (g.rangeRestrict t)) = 0 :=
      LinearMap.congr_fun hp (g.rangeRestrict t)
    exact ht (by simpa only [map_sub,zero,sub_zero] using eq)
  exact ⟨FiniteDimensional.of_injective U inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans (by
      rw [Subspace.dual_finrank_eq]
      exact Submodule.finrank_le _)⟩

lemma kernel_rank {G : Type} [AddCommGroup G] [Module ℚ G]
    (L U : Submodule ℚ G) (D : Module.End ℚ G)
    [FiniteDimensional ℚ L] [FiniteDimensional ℚ U]
    (inj : Set.InjOn D U) (sub : ∀ u ∈ U, D u ∈ L)
    (bound : finrank ℚ L ≤ finrank ℚ U) :
    FiniteDimensional ℚ ↥(L ⊓ LinearMap.ker D) ∧
    FiniteDimensional ℚ ↥(U ⊓ LinearMap.ker (D^2)) ∧ Set.InjOn D U ∧
    finrank ℚ ↥(L ⊓ LinearMap.ker D) ≤ finrank ℚ ↥(U ⊓ LinearMap.ker (D^2)) := by
  let F : U →ₗ[ℚ] L := (D.comp U.subtype).codRestrict L fun u => sub u u.property
  have i : Function.Injective F := by
    intro x y eq
    exact Subtype.ext (inj x.property y.property (congrArg Subtype.val eq))
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective i) bound
  obtain ⟨J,hJ⟩ := F.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) eq).mp i))
  let P := L ⊓ LinearMap.ker D
  let W := U ⊓ LinearMap.ker (D^2)
  let p : P →ₗ[ℚ] L := Submodule.inclusion inf_le_left
  have dJ (x : P) : D (J (p x)) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hJ (p x))
  have lift (x : P) : (J (p x)).val ∈ W := by
    refine ⟨(J (p x)).property,LinearMap.mem_ker.mpr ?_⟩
    rw [pow_two,Module.End.mul_apply,dJ]
    exact x.property.2
  let T := (U.subtype.comp (J.comp p)).codRestrict W lift
  have Tinj : Function.Injective T := by
    intro x y e
    exact Subtype.ext ((dJ x).symm.trans ((congrArg (fun z : W => D z.val) e).trans (dJ y)))
  exact ⟨FiniteDimensional.of_injective p (Submodule.inclusion_injective _),
    FiniteDimensional.of_injective (Submodule.inclusion (show W ≤ U from inf_le_left))
      (Submodule.inclusion_injective _),inj,LinearMap.finrank_le_finrank_of_injective Tinj⟩


set_option maxHeartbeats 3600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro inj detect dual
  unfold OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4
  intro B Q G I S face A n X k hk sm D act
  obtain ⟨fd,i,down⟩ := inj n X k hk sm D act
  obtain ⟨w,iw,zw,nw,sep⟩ := detect n k hk X sm
  let C := fun j => span ℚ {x : Chain (2*j) (HSpace n) |
    ∃ Z ⊆ X, SmallSupport n j Z ∧ ChainIn Z x ∧ IsCycle x}
  let J := fun j => (I n X j).comp (B n X j).mkQ
  have zero (j) (x : Chain (2*j) (HSpace n)) : J j x = 0 ↔ x ∈ B n X j := by
    constructor
    · intro h
      have e := congrFun h j
      change (Pi.single j ((B n X j).mkQ x) : G n X) j = 0 at e
      rw [Pi.single_eq_same] at e
      exact (Submodule.Quotient.mk_eq_zero _).mp e
    · intro h
      change I n X j ((B n X j).mkQ x) = 0
      rw [(show (B n X j).mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h),map_zero]
  have yes (j) (x : Chain (2*j) (HSpace n)) (h : x ∈ C j) : J j x ∈ S n X j :=
    ⟨_,⟨x,h,rfl⟩,rfl⟩
  let f : C k →ₗ[ℚ] S n X k :=
    ((J k).comp (C k).subtype).codRestrict _ fun l => yes k l l.property
  have sur : Function.Surjective f := by
    rintro ⟨_,y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let M : Dual ℚ (Chain (2*k) (HSpace n)) →ₗ[ℚ] Chain (2*(k+1)) (HSpace n) :=
    { toFun := fun u => Finsupp.linearCombination ℚ
        (fun s : Simplex (2*(2*k+1)) (HSpace n) =>
          let v := fun j a h => single (s.comp (face j _ a h)) (1:ℚ)
          u (v (2*k) id (by intro t; dsimp; omega)) •
            v (2*(k+1)) (2*k+·) (by intro t; omega)) w
      map_add' := by
        intro u v
        simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.add_apply,add_smul,
          smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r u
        simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.smul_apply,
          RingHom.id_apply,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [smul_assoc r, smul_comm (w s) r] }
  let U : Submodule ℚ (Dual ℚ (Chain (2*k) (HSpace n))) :=
    { carrier := {u | (∀ b, ChainIn X b → u (boundary (2*k) b) = 0) ∧
        M u ∈ B n X (k+1) ⊔ C (k+1)}
      zero_mem' := ⟨fun _ _ => rfl, by rw [map_zero];exact zero_mem _⟩
      add_mem' := by
        rintro u v ⟨hu,ux⟩ ⟨hv,vx⟩
        exact ⟨fun b h => by rw [LinearMap.add_apply,hu _ h,hv _ h,add_zero],
          by rw [map_add]; exact add_mem ux vx⟩
      smul_mem' := by
        rintro r u ⟨hu,ux⟩
        exact ⟨fun b h => by rw [LinearMap.smul_apply,hu _ h,smul_zero],
          by rw [map_smul]; exact Submodule.smul_mem _ r ux⟩ }
  have upper (t : U) : J (k+1) (M t.val) ∈ S n X (k+1) := by
    obtain ⟨b,hb,y,hy,h⟩ := Submodule.mem_sup.mp t.property.2
    rw [← h,map_add,(zero _ _).mpr hb,zero_add]
    exact yes _ _ hy
  let g := ((J (k+1)).comp (M.comp U.subtype)).codRestrict (S n X (k+1)) upper
  let e : C k →ₗ[ℚ] Dual ℚ U := (U.subtype.dualMap.comp (Module.Dual.eval ℚ _)).comp (C k).subtype
  have null (t : U) (h : g t = 0) (l : C k) : e l t = 0 := by
    have hz := (zero (k+1) (M t.val)).mp (congrArg Subtype.val h)
    have van := dual n k hk X sm w iw zw nw t.val t.property.1 hz
    have inside : C k ≤ LinearMap.ker t.val := by
      apply Submodule.span_le.mpr
      rintro x ⟨Y,s,_,ix,z⟩
      exact van x (fun v hv a => s (ix v hv a)) z
    exact inside l.property
  have tst (l : C k) (h : f l ≠ 0) : ∃ t, e l t ≠ 0 := by
    obtain ⟨u,cl,c,nz⟩ := sep _ l.property fun b => h (Subtype.ext ((zero k l).mpr b))
    exact ⟨⟨u,cl,c⟩,nz⟩
  letI : FiniteDimensional ℚ ↥(S n X (k+1)) := fd
  obtain ⟨fin,dim⟩ := bound_by_tests (P:=↥(S n X k)) (Q:=↥(S n X (k+1))) f sur g e null tst
  letI : FiniteDimensional ℚ ↥(S n X k) := fin
  exact kernel_rank _ _ D i down dim


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
