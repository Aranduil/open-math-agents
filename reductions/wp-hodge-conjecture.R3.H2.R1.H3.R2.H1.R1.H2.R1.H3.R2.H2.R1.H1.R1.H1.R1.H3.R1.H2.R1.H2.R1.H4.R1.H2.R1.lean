import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Trading length for one projective line
Credit: @Zihanbubu. The geometric model for H2 is a Segre product with
a projective line (cf. the different projection statement in #401967).
Use signed fiber coordinates (u,v), so a cap has coordinates (Du-v,Dv).
The two coordinates must detect classes only in the forward-stable
subspaces W generated in the model by sections and external products.
The arbitrary inductive preimage needs no membership in W.
Only a one-step lift for primitive supported classes is needed in H3.
If x has r further cuts to a primitive class, the pair (r x,Dx) has
only r-1 further cuts to one, on the variety of dimension one higher.
Projecting the inductive lift gives an extra lift of the original
class, up to the nonzero scalar r+1. No inverse power is assumed.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
  ∀ n p T, SmoothProj n (2*p+1) T →
    ∃ D, A n T D ∧ (∀ k, ∀ x ∈ S n T (k+1), D x ∈ S n T k) ∧
      ∀ j m, 2*j+m=2*p+1 → Set.InjOn (⇑(D ^ m)) (S n T (j+m))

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
  ∃ m U F, SmoothProj m (d+1) U ∧ A m U F ∧
  ∃ (L N : G m U →ₗ[ℚ] G n T) (W : ℕ → Submodule ℚ (G m U)),
    (∀ k, ∀ v ∈ S m U k, L v ∈ S n T k) ∧
    (∀ k, W k ≤ S m U k) ∧
    (∀ k, ∀ v ∈ W (k+1), F v ∈ W k) ∧
    (∀ k, ∀ v ∈ W k, L v = 0 → (k=0 ∨ N v = 0) → v = 0) ∧
    (∀ k, ∀ x ∈ S n T (k+1), ∀ y ∈ S n T k,
      ∃ v ∈ W (k+1), L v = x ∧ N v = y) ∧
    ∀ k, ∀ v ∈ S m U (k+1), F v ∈ S m U k ∧
      L (F v) = D (L v) - N v ∧ (0 < k → N (F v) = D (N v))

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
  ∀ n d T, SmoothProj n d T → ∀ D, A n T D → ∀ k, 2*k < d →
    ∀ x ∈ S n T k, (k=0 ∨ D x = 0) → ∃ y ∈ S n T (k+1), D y = x

section
variable {G : Type} [AddCommGroup G] [Module ℚ G]
variable (d : ℕ) (S : ℕ → Submodule ℚ G) (D : Module.End ℚ G)
variable (down : ∀ k, ∀ x ∈ S (k+1), D x ∈ S k)

include down in
lemma descend (k m : ℕ) (x : G) (h : x ∈ S (k+m)) :
    (D ^ m) x ∈ S k := by
  induction m generalizing x with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply]
    exact ih _ (down (k+m) _ h)

variable {H : Type} [AddCommGroup H] [Module ℚ H]
variable (V : ℕ → Submodule ℚ H) (F : Module.End ℚ H) (L N : H →ₗ[ℚ] G)
variable (shift : ∀ k, ∀ v ∈ V (k+1), F v ∈ V k ∧
    L (F v) = D (L v) - N v ∧ (0 < k → N (F v) = D (N v)))

-- The second coordinate is not evaluated after reaching degree zero.
include shift in
lemma fiber_power (k i : ℕ) (v : H) (hv : v ∈ V (k+i)) :
    (F ^ i) v ∈ V k ∧
    (0 < k → N ((F ^ i) v) = (D ^ i) (N v)) ∧
    (∀ c : ℕ, i=c+1 → L ((F ^ i) v) =
      (D ^ i) (L v) - (i:ℚ) • (D ^ c) (N v)) := by
  induction i generalizing k with
  | zero => exact ⟨hv,fun _ => rfl,fun _ h => by omega⟩
  | succ i ih =>
    have v' : v ∈ V (k+1+i) := by rwa [show k+1+i=k+(i+1) by omega]
    obtain ⟨mem,right,left⟩ := ih (k+1) v'
    obtain ⟨down',lhs,rhs⟩ := shift k _ mem
    rw [pow_succ' F i,Module.End.mul_apply]
    refine ⟨down',?_,?_⟩
    · intro h
      rw [rhs h,right (by omega),pow_succ' D i,Module.End.mul_apply]
    · intro c hc
      have same : c=i := by omega
      subst c
      rw [lhs,right (by omega)]
      cases i with
      | zero => simp
      | succ i =>
        have step (n : ℕ) (x : G) : D ((D ^ n) x) = (D ^ (n+1)) x := by
          rw [pow_succ',Module.End.mul_apply]
        rw [left i rfl,map_sub,map_smul,step,step,sub_sub,
          Nat.cast_succ (i+1),add_smul,one_smul]

include down shift in
lemma pair_step
    (W : ℕ → Submodule ℚ H)
    (project : ∀ k, ∀ v ∈ V k, L v ∈ S k)
    (sub : ∀ k, W k ≤ V k)
    (stable : ∀ k, ∀ v ∈ W (k+1), F v ∈ W k)
    (detect : ∀ k, ∀ v ∈ W k, L v = 0 → (k=0 ∨ N v = 0) → v = 0)
    (onto : ∀ k, ∀ x ∈ S (k+1), ∀ y ∈ S k, ∃ v ∈ W (k+1), L v = x ∧ N v = y)
    (a r : ℕ)
    (prev : ∀ v ∈ V (a+1+r), (F ^ (r+1)) v = 0 →
      ∃ w ∈ V (a+1+(r+1)), (F ^ (r+1)) w = (F ^ r) v)
    (x : G) (hx : x ∈ S (a+(r+1))) (bottom : a=0 ∨ (D ^ (r+1+1)) x=0) :
    ∃ u ∈ S (a+(r+1+1)), (D ^ (r+1+1)) u = (D ^ (r+1)) x := by
  have cap (n : ℕ) : (D ^ n) (D x) = (D ^ (n+1)) x := by
    rw [pow_succ,Module.End.mul_apply]
  obtain ⟨v,hv,left,right⟩ := onto (a+r) _ ((S _).smul_mem (((r+1:ℕ):ℚ)) hx)
    (D x) (down (a+r) x hx)
  have hv' : v ∈ V (a+1+r) := by
    rw [show a+1+r=a+r+1 by omega]
    exact sub _ hv
  have prim : (F ^ (r+1)) v = 0 := by
    have m := descend W F stable a (r+1) v hv
    obtain ⟨_,t,u⟩ := fiber_power D V F L N shift a (r+1) v (sub _ hv)
    apply detect a _ m
    · rw [u r rfl,left,right,map_smul,cap,sub_self]
    by_cases z : a=0
    · exact Or.inl z
    · right
      rw [t (by omega),right,cap]
      exact bottom.resolve_left z
  obtain ⟨w,hw,g⟩ := prev v hv' prim
  obtain ⟨_,t,u⟩ := fiber_power D V F L N shift (a+1) r v hv'
  have read : L ((F ^ r) v) = (D ^ r) x := by
    cases r with
    | zero => simpa using left
    | succ r =>
      rw [u r rfl,left,right,map_smul,cap,Nat.cast_succ (r+1),add_smul,
        one_smul,add_sub_cancel_left]
  obtain ⟨_,m,h⟩ := fiber_power D V F L N shift (a+1) (r+1) w hw
  have e : (D ^ (r+1)) (N w) = (D ^ (r+1)) x := by
    rw [← m (by omega),g,t (by omega),right,cap]
  have z := h r rfl
  rw [g,read] at z
  have p : (D ^ (r+1+1)) (L w) = (((r+1:ℕ):ℚ)+1) • (D ^ (r+1)) x := by
    rw [pow_succ' D (r+1),Module.End.mul_apply,sub_eq_iff_eq_add.mp z.symm,
      map_add,map_smul,← Module.End.mul_apply,← pow_succ',
      ← Module.End.mul_apply,← pow_succ',e,add_smul,one_smul,add_comm]
  have nz : (((r+1:ℕ):ℚ)+1) ≠ 0 := by positivity
  have mem : L w ∈ S (a+(r+1+1)) := by
    rw [show a+(r+1+1)=a+1+(r+1) by omega]
    exact project _ w hw
  refine ⟨(((r+1:ℕ):ℚ)+1)⁻¹ • L w,(S _).smul_mem _ mem,?_⟩
  rw [map_smul,p,inv_smul_smul₀ nz]


variable (longer : ∀ a r : ℕ, 2*a+r < d → ∀ x ∈ S (a+r),
  (a=0 ∨ (D ^ (r+1)) x=0) → ∃ z ∈ S (a+(r+1)), (D ^ (r+1)) z=(D ^ r) x)

include longer in
lemma lift (a : ℕ) (b : G) (hb : b ∈ S a) (bot : a=0 ∨ D b=0)
    (m : ℕ) (h : 2*a+m ≤ d) : ∃ z ∈ S (a+m), (D ^ m) z = b := by
  induction m with
  | zero => exact ⟨b,hb,by simp⟩
  | succ m ih =>
    obtain ⟨x,hx,e⟩ := ih (by omega)
    have z : a=0 ∨ (D ^ (m+1)) x=0 := by
      rw [pow_succ',Module.End.mul_apply,e]
      exact bot
    obtain ⟨y,hy,f⟩ := longer a m (by omega) x hx z
    exact ⟨y,hy,f.trans e⟩

include down longer in
lemma fill (a m : ℕ) (h : 2*a+m=d) (x : G) (hx : x ∈ S a) :
    ∃ z ∈ S (a+m), (D ^ m) z = x := by
  induction a generalizing m x with
  | zero => exact lift d S D longer 0 x hx (Or.inl rfl) m h.le
  | succ a ih =>
    obtain ⟨z,hz,e⟩ := ih (m+2) (by omega) (D x) (down a _ hx)
    have y : (D ^ (m+1)) z ∈ S (a+1) := by
      apply descend S D down
      rwa [show a+1+(m+1)=a+(m+2) by omega]
    have eq : D (x - (D ^ (m+1)) z) = 0 := by
      rw [map_sub,← Module.End.mul_apply,← pow_succ',e,sub_self]
    obtain ⟨b,hb,g⟩ := lift d S D longer (a+1) _ ((S _).sub_mem hx y)
      (Or.inr eq) m h.le
    refine ⟨b+D z,(S _).add_mem hb (down _ _ ?_),?_⟩
    · rwa [show a+1+m+1=a+(m+2) by omega]
    · rw [map_add,g,← Module.End.mul_apply,← pow_succ,sub_add_cancel]

include down longer in
lemma reflect_layers (inj : ∀ j m, 2*j+m=d → Set.InjOn (⇑(D ^ m)) (S (j+m)))
    (y : ℕ → G) (f : ℕ → Dual ℚ G)
    (inside : ∀ k ≤ d, y k ∈ S k)
    (norm : ∀ k ≤ d, y k = 0 ∨ f k (y k) = 1)
    (sync : ∀ k < d, ∀ v ∈ S (k+1), f (k+1) v • D (y (k+1)) = f k (D v) • y k) :
    ∀ k ≤ d, y k ≠ 0 → y (d-k) ≠ 0 := by
  have move (j m : ℕ) (le : j+m ≤ d) (v : G) (hv : v ∈ S (j+m)) :
      f (j+m) v • (D ^ m) (y (j+m)) = f j ((D ^ m) v) • y j := by
    induction m generalizing v with
    | zero => simp
    | succ m ih =>
      have u := congrArg (⇑(D ^ m)) (sync (j+m) (by omega) v hv)
      rw [map_smul,map_smul,← Module.End.mul_apply,← pow_succ] at u
      rw [← Nat.add_assoc, u,ih (by omega) (D v) (down _ _ hv),← Module.End.mul_apply,← pow_succ]
  intro k hk live gone
  have e := (norm k hk).resolve_left live
  by_cases lo : 2*k ≤ d
  · obtain ⟨z,hz,ez⟩ := fill d S D down longer k (d-2*k) (by omega) _ (inside k hk)
    have u := move k (d-2*k) (by omega) z hz
    rw [ez,e,one_smul,show k+(d-2*k)=d-k by omega,gone,map_zero,smul_zero] at u
    exact live u.symm
  · let a := d-k
    let m := k-a
    have h : a+m=k := by unfold m a; omega
    have dim : 2*a+m=d := by unfold m a; omega
    have mem : y k ∈ S (a+m) := by rw [h]; exact inside k hk
    have u := move a m (by omega) _ mem
    rw [h,e,one_smul,show y a = 0 from gone,smul_zero] at u
    exact live (inj a m dim mem (S _).zero_mem (u.trans (map_zero _).symm))
end

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro cls pack singleStep
  have ladder :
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
      ∀ r n d T, SmoothProj n d T → ∀ D, A n T D →
      (∀ k, ∀ x ∈ S n T (k+1), D x ∈ S n T k) →
      ∀ a, 2*a+r < d → ∀ x ∈ S n T (a+r), (a=0 ∨ (D ^ (r+1)) x=0) →
        ∃ w ∈ S n T (a+(r+1)), (D ^ (r+1)) w=(D ^ r) x := by
    intro B Q G I S face A r
    induction r with
    | zero =>
      intro n d T sm D cap _ a h x hx bot
      have prim : a=0 ∨ D x=0 := by simpa using bot
      obtain ⟨y,hy,eq⟩ := singleStep n d T sm D cap a (by omega) x hx prim
      exact ⟨y,hy,by rw [pow_one,pow_zero,Module.End.one_apply]; exact eq⟩
    | succ r ih =>
      intro n d T sm D cap down a h x hx bot
      obtain ⟨m,U,F,su,cf,L,N,W,project,sub,stable,detect,onto,shift⟩ := pack n d T sm D cap
      have lower (k : ℕ) (v : G m U) (hv : v ∈ S m U (k+1)) : F v ∈ S m U k :=
        (shift k _ hv).1
      refine pair_step (S n T) D down (S m U) F L N shift W project sub stable detect onto a r ?_ x hx bot
      intro v hv z
      exact ih m (d+1) U su F cf lower (a+1) (by omega) v hv (Or.inr z)
  intro n p T sm E B A V Q face P cap G I S d y f inside norm sync
  obtain ⟨D,⟨α,cl,nz,acts⟩,down,high⟩ := cls n p T sm
  have longer (a r : ℕ) (h : 2*a+r < d) (x : G) (hx : x ∈ S (a+r))
      (z : a=0 ∨ (D ^ (r+1)) x=0) :
      ∃ w ∈ S (a+(r+1)), (D ^ (r+1)) w=(D ^ r) x :=
    ladder r n d T sm D ⟨α,cl,nz,acts⟩ down a h x hx z
  exact reflect_layers d S D down longer high y f inside norm (sync α cl D acts)

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1



