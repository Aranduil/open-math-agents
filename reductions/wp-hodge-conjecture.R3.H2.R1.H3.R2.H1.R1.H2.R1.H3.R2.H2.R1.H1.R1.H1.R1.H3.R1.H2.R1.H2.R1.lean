import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-!
# Primitive inverse support from an action in adjacent degrees
Credit: @Zihanbubu. We use the Lefschetz commutator normalization with
homological grading (compare Kleiman, The standard conjectures, §4).
The first three inputs concern descent, hard Lefschetz injectivity and
cap transposition. The last is a geometric requirement on single steps
inside the supported subspaces. In particular, no supported inverse to
any Lefschetz power is assumed. We work on a product solely to avoid
dependent casts when multiplying consecutive operators.
-/

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Finsupp (single)

def H1 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  ∀ α : Dual ℚ (Chain 2 E),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) →
  ∃ D : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      D (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k α c))) ∧
    (∀ k, ∀ x ∈ S (k+1), D x ∈ S k)

def H2 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  let Z := fun k => span ℚ {c : Chain (2*k) E | ChainIn T c ∧ IsCycle c}
  ∀ α : Dual ℚ (Chain 2 E),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) →
  ∀ D : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      D (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k α c))) →
  ∀ j m : ℕ, 2*j+m = 2*p+1 →
    Set.InjOn (⇑(D ^ m)) (((Z (j+m)).map (B (j+m)).mkQ).map (I (j+m)) : Submodule ℚ G)

def H3 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let hit := fun k l (w : Chain (2*l+2*k) E) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*l+2*k) E =>
      let v := fun j u h => (B j).mkQ (single (s.comp (face (2*j) _ u h)) 1)
      (Dual.eval ℚ _ (v k id (by intro i; dsimp; omega))).smulRight
        (v l (2*k+·) (by intro i; omega))) w
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  let Z := fun k => span ℚ {c : Chain (2*k) E | ChainIn T c ∧ IsCycle c}
  ∀ α : Dual ℚ (Chain 2 E),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) →
  ∀ D : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      D (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k α c))) →
  ∀ j r, p = j+r → ∀ g : Dual ℚ (Q j),
  ∀ f : Dual ℚ (Q p), (∀ x, f x = g (((D ^ r) (I p x)) j)) →
  ∀ w : Chain (2*(p+1)+2*p) E, ChainIn T w → IsCycle w →
    ∃ c ∈ Z (j+(2*r+1)),
      (D ^ r) (I (j+(2*r+1)) ((B (j+(2*r+1))).mkQ c)) = I (p+1) (hit p (p+1) w f)

def H4 : Prop :=
  ∀ n p T, SmoothProj n (2*p+1) T →
  let E := HSpace n
  let B := fun j => span ℚ {c : Chain (2*j) E |
    ∃ b, ChainIn T b ∧ boundary (2*j) b = c}
  let A := fun j => span ℚ {c : Chain (2*j) E |
    ∃ Z ⊆ T, SmallSupport n j Z ∧ ChainIn Z c ∧ IsCycle c}
  let V := fun j => (A j).map (B j).mkQ
  let Q := fun j => Chain (2*j) E ⧸ B j
  let face := fun (a b : ℕ) (u : ℕ → ℕ) (h : ∀ i : Fin (a+1), u i < b+1) =>
    (⟨stdSimplex.map (fun i : Fin (a+1) =>
      (⟨u i, h i⟩ : Fin (b+1))),
      stdSimplex.continuous_map _⟩ : C(BarySimplex a,BarySimplex b))
  let P := {x : E | ∃ z, z ≠ 0 ∧ projPt z = x}
  let cap := fun j (β : Dual ℚ (Chain 2 E)) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let v := fun k u h => single (s.comp (face k _ u h)) (1:ℚ)
      β (v 2 id (by intro i; dsimp; omega)) •
        v (2*j) (2+·) (by intro i; omega))
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  ∀ α : Dual ℚ (Chain 2 E),
    (∀ b, ChainIn P b → α (boundary 2 b) = 0) →
    (∃ c, ChainIn P c ∧ IsCycle c ∧ α c ≠ 0) →
  ∀ D : Module.End ℚ G,
    (∀ k, ∀ c : Chain (2*(k+1)) E,
      D (I (k+1) ((B (k+1)).mkQ c)) = I k ((B k).mkQ (cap k α c))) →
  ∃ R : Module.End ℚ G, ∀ k : ℕ, 0 < k → k < 2*p+1 →
    ∀ x ∈ S k, R x ∈ S (k+1) ∧
      D (R x) = R (D x) + ((2*(p:ℚ)+1)-2*k) • x

section
variable {A : Type} [AddCommGroup A] [Module ℚ A] (D R : Module.End ℚ A)
    (V : ℕ → Submodule ℚ A) (j m : ℕ) (b : A)
    (hb : b ∈ V j) (bottom : D b = 0)
    (action : ∀ i < m, ∀ a ∈ V (j+i), R a ∈ V (j+i+1) ∧
      D (R a) = R (D a) + ((m:ℚ)-2*i) • a)

include action hb in
lemma raise_in (i : ℕ) (hi : i ≤ m) : (R ^ i) b ∈ V (j+i) := by
  induction i with
  | zero => simpa using hb
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact (action i hi _ (ih (by omega))).1

include action hb bottom in
lemma lower_raise (i : ℕ) (hi : i < m) :
    D ((R ^ (i+1)) b) = (((i:ℚ)+1)*((m:ℚ)-i)) • (R ^ i) b := by
  induction i with
  | zero =>
    simpa [bottom] using (action 0 hi b hb).2
  | succ i ih =>
    rw [pow_succ' R (i+1),Module.End.mul_apply,
        (action (i+1) hi _ (raise_in D R V j m b hb action (i+1) hi.le)).2,
        ih (by omega),map_smul,← Module.End.mul_apply,← pow_succ',← add_smul]
    push_cast
    congr 1
    ring

include action hb bottom in
lemma factorial_scale (i : ℕ) (hi : i ≤ m) :
    (D ^ i) ((R ^ i) b) =
      ((i.factorial : ℚ)*(m.descFactorial i : ℚ)) • b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ D,Module.End.mul_apply,lower_raise D R V j m b hb bottom action i hi,
      map_smul,ih (by omega),smul_smul,Nat.descFactorial_succ,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_succ]
    congr 1
    ring

include action hb bottom in
theorem build_lift : ∃ v ∈ V (j+m), (D ^ m) v = b := by
  let c := (m.factorial:ℚ)*(m.factorial:ℚ)
  have nz : c ≠ 0 := by unfold c; positivity
  refine ⟨c⁻¹ • (R ^ m) b,(V (j+m)).smul_mem _ (raise_in D R V j m b hb action m le_rfl),?_⟩
  rw [map_smul,factorial_scale D R V j m b hb bottom action m le_rfl,Nat.descFactorial_self]
  exact inv_smul_smul₀ nz b
end


theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro descend faithful slide raise n p T sm E B A V Q face hit P cap cuts prim
  rintro L U ⟨⟨α,cl,nz,acts⟩,up,step⟩ j le pos g w hw cw z b hb bottom
  let G := ∀ i, Q i
  let I := fun k => LinearMap.single ℚ Q k
  let S := fun k => (V k).map (I k)
  let Z := fun k => span ℚ {c : Chain (2*k) E | ChainIn T c ∧ IsCycle c}
  obtain ⟨D,action,down⟩ := descend n p T sm α cl nz
  obtain ⟨R,comm⟩ := raise n p T sm α cl nz D action
  have one (k : ℕ) (hk : k ≤ p) (x : Q (k+1)) :
      D (I (k+1) x) = I k (L k x) := by
    obtain ⟨c,rfl⟩ := (B (k+1)).mkQ_surjective x
    rw [acts k hk]
    exact action k c
  have steps (k r : ℕ) (e : p=k+r) (x : Q p) :
      (D ^ r) (I p x) = I k (U k x) := by
    induction r generalizing k with
    | zero =>
      rw [Nat.add_zero] at e
      subst k
      rw [up,pow_zero,Module.End.one_apply,LinearMap.id_apply]
    | succ r ih =>
      rw [pow_succ',Module.End.mul_apply,ih (k+1) (by omega),one _ (by omega),
        step k (by omega),LinearMap.comp_apply]
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le le
  have evalU (x : Q p) : (g.comp (U j)) x = g (((D ^ r) (I p x)) j) := by
    rw [steps j r er]
    simp [I]
  obtain ⟨c,hc,hz⟩ := slide n p T sm α cl nz D action j r er g _ evalU w hw cw
  have cut : (D ^ (r+1)) (I (p+1) z) = I j b := by
    rw [pow_succ,Module.End.mul_apply,one p le_rfl,steps j r er]
  have bot : D (I j b) = 0 := by
    obtain ⟨q,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    subst j
    rw [one q (by omega),show L q b = 0 from bottom q rfl,map_zero]
  have hb' : I j b ∈ S j := ⟨b,hb,rfl⟩
  have act (i : ℕ) (hi : i < 2*r+1) (y : G) (hy : y ∈ S (j+i)) :
      R y ∈ S (j+i+1) ∧ D (R y) = R (D y) + (((2*r+1:ℕ):ℚ)-2*i) • y := by
    obtain ⟨mem,eq⟩ := comm (j+i) (by omega) (by omega) y hy
    refine ⟨mem,eq.trans ?_⟩
    rw [er]
    push_cast
    congr 2
    ring
  obtain ⟨v,hv,ev⟩ := build_lift D R S j (2*r+1) _ hb' bot act
  have sub (k : ℕ) : A k ≤ Z k := by
    apply Submodule.span_le.mpr
    rintro a ⟨Y,h,_,ha,cy⟩
    exact subset_span ⟨fun s hs t => h (ha s hs t),cy⟩
  have eq : I (j+(2*r+1)) ((B (j+(2*r+1))).mkQ c) = v := by
    apply faithful n p T sm α cl nz D action j (2*r+1) (by omega)
    · exact ⟨_,⟨c,hc,rfl⟩,rfl⟩
    · exact (map_mono (map_mono (sub _))) hv
    have powers : D ^ (2*r+1) = D ^ (r+1) * D ^ r := by rw [← pow_add,show r+1+r=2*r+1 by omega]
    rw [ev,powers,Module.End.mul_apply,hz]
    exact cut
  have walk (k m : ℕ) (x : G) (h : x ∈ S (k+m)) : (D ^ m) x ∈ S k := by
    induction m generalizing x with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ,Module.End.mul_apply]
      exact ih _ (down (k+m) _ h)
  have out : I (p+1) z ∈ S (p+1) := by
    change (D ^ r) (I (j+(2*r+1)) ((B (j+(2*r+1))).mkQ c)) = I (p+1) z at hz
    rw [← hz,eq]
    exact walk _ _ _ (by rw [show p+1+r=j+(2*r+1) by omega]; exact hv)
  obtain ⟨y,hy,hyz⟩ := out
  have same : y = z := by simpa [I] using congrFun hyz (p+1)
  exact same ▸ hy


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
