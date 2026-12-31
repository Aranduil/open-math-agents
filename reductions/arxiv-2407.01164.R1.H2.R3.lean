import OMAReductions.R_arxiv_2407_01164_R1
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.Finite

-- Reduction arxiv-2407.01164.R1.H2.R3 of step arxiv-2407.01164.R1.H2
-- Credit: @GTXFerrari

/-!
# Marked finite subgroups under elementary equivalence

Source: André and Paolini, https://arxiv.org/abs/2407.01164v3, Conjecture 1.3.
The construction is motivated by their Lemma 8.8. Here we keep track of
homomorphisms from each finite group, including the marking and the kernel.
The same map works for all finite groups. It can additionally discriminate
a prescribed finite set. The diagram uses one conjugator for a whole
family of pairs.

The transfer uses full elementary equivalence. For each finite set
and each true formula on it, the discriminating map may be chosen to
realize that formula and, simultaneously, to preserve complete types
on all the finite subgroup markings. Torsion generation of the target
gives generation by finitely many conjugates of transferred reflections.

A separate height criterion constructs a Coxeter system from local
conditions on the Cayley graph. Finite rank and finite parabolic
containment concern W alone. Constructing the heights and choosing the
generators for G from the transfer data remains open.
-/

namespace OMA.R_arxiv_2407_01164_R1_H2_R3

open OMA.S_arxiv_2407_01164 FirstOrder FirstOrder.Language
open Finset

/-- A finite partial multiplication table, together with *all* failures
of simultaneous conjugacy on the table. The labels need not be distinct. -/
theorem transfer_table {W G I : Type} [Group W] [Group G] [Finite I]
    (heq : @ElementarilyEquivalent groupLanguage W G (groupStructure W) (groupStructure G))
    (x : I → W) (φ : groupLanguage.Formula I)
    (hx : let _ := groupStructure W; φ.Realize x) :
    ∃ y : I → G, (let _ := groupStructure G; φ.Realize y) ∧
      (∀ i j, y i = y j → x i = x j) ∧
      (∀ i j k, x i * x j = x k → y i * y j = y k) ∧
      ∀ R : Set (I × I), (∃ z : G, ∀ p ∈ R, z * y p.1 = y p.2 * z) →
        ∃ t : W, ∀ p ∈ R, t * x p.1 = x p.2 * t := by
  classical
  let _ := groupStructure W
  let _ := groupStructure G
  let D := {p : I × I // x p.1 ≠ x p.2}
  let E := {p : I × I × I // x p.1 * x p.2.1 = x p.2.2}
  let F := {R : Set (I × I) // ¬ ∃ t : W, ∀ p ∈ R, t * x p.1 = x p.2 * t}
  let mulT {α : Type} (t v : groupLanguage.Term α) :=
    Functions.apply₂ (L := groupLanguage) GroupSymbol.mul t v
  let V : I → groupLanguage.Term I := Term.var
  let P : groupLanguage.Formula I :=
    Formula.iInf fun p : D => ((V p.val.1).equal (V p.val.2)).not
  let Q : groupLanguage.Formula I :=
    Formula.iInf fun p : E =>
      (mulT (V p.val.1) (V p.val.2.1)).equal (V p.val.2.2)
  let U : I → groupLanguage.Term (I ⊕ Unit) := fun i => Term.var (.inl i)
  let Z : groupLanguage.Term (I ⊕ Unit) := Term.var (.inr ())
  let J : groupLanguage.Formula I :=
    Formula.iInf fun R : F => (Formula.iExs Unit
      (Formula.iInf fun p : R.val =>
        (mulT Z (U p.val.1)).equal (mulT (U p.val.2) Z))).not
  let σ : groupLanguage.Sentence := Formula.iExs I
    (Formula.relabel Sum.inr ((φ ⊓ P) ⊓ Q ⊓ J))
  have semantics (H : Type) [Group H] :
      let _ := groupStructure H
      H ⊨ σ ↔ ∃ y : I → H, ((φ.Realize y ∧ (∀ p : D, y p.val.1 ≠ y p.val.2)) ∧
        (∀ p : E, y p.val.1 * y p.val.2.1 = y p.val.2.2)) ∧
        ∀ R : F, ¬ ∃ z : H, ∀ p ∈ R.val, z * y p.1 = y p.2 * z := by
    let _ := groupStructure H
    simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Formula.realize_inf, P, Q, J, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_equal, V, Term.realize_var, Function.comp_def, Sum.elim_inr]
    apply exists_congr
    intro y
    apply and_congr Iff.rfl
    apply forall_congr'
    intro R
    apply not_congr
    constructor
    · rintro ⟨z,h⟩
      exact ⟨z (),fun p hp => h ⟨p,hp⟩⟩
    · rintro ⟨z,h⟩
      exact ⟨fun _ => z,fun p => h p.val p.property⟩
  have hw : W ⊨ σ := (semantics W).mpr ⟨x,⟨⟨hx,fun p => p.property⟩,
    fun p => p.property⟩,fun R => R.property⟩
  obtain ⟨y,⟨⟨hφ,hy⟩,hp⟩,hr⟩ := (semantics G).mp ((heq.realize_sentence σ).mp hw)
  refine ⟨y,hφ,fun i j h => ?_,fun i j k h => hp ⟨(i,j,k),h⟩,fun R h => ?_⟩
  · exact Classical.byContradiction fun ne => hy ⟨(i,j),ne⟩ h
  · exact Classical.byContradiction fun ne => hr ⟨R,ne⟩ h

/-- A total function, constrained only on a specified finite set. -/
theorem partial_table {W G : Type} [Group W] [Group G]
    (heq : @ElementarilyEquivalent groupLanguage W G (groupStructure W) (groupStructure G))
    (A : Finset W) {J : Type} (b : J → W) (hb : ∀ j, b j ∈ A)
    (φ : groupLanguage.Formula J) (hφ : let _ := groupStructure W; φ.Realize b) :
    ∃ f : W → G, (let _ := groupStructure G; φ.Realize (f ∘ b)) ∧
      Set.InjOn f (A : Set W) ∧
      (∀ a ∈ A, ∀ b ∈ A, a*b ∈ A → f a * f b = f (a*b)) ∧
      ∀ (K : Type) (u v : K → W), (∀ k, u k ∈ A) → (∀ k, v k ∈ A) →
        (∃ z : G, ∀ k, z * f (u k) = f (v k) * z) →
          ∃ t : W, ∀ k, t * u k = v k * t := by
  classical
  let _ := groupStructure W
  let _ := groupStructure G
  let r : J → A := fun j => ⟨b j, hb j⟩
  obtain ⟨y,hy,hinj,hm,hc⟩ := transfer_table heq (fun i : A => i.val)
    (φ.relabel r) (Formula.realize_relabel.mpr hφ)
  let f : W → G := fun a => if h : a ∈ A then y ⟨a,h⟩ else 1
  have fe (a : W) (ha : a ∈ A) : f a = y ⟨a,ha⟩ := dif_pos ha
  refine ⟨f,?_,?_,?_,?_⟩
  · have e : f ∘ b = y ∘ r := funext fun j => fe (b j) (hb j)
    rw [e]
    exact Formula.realize_relabel.mp hy
  · intro a ha b hb e
    rw [fe a ha, fe b hb] at e
    exact hinj _ _ e
  · intro a ha b hb hab
    rw [fe a ha,fe b hb,fe _ hab]
    exact hm _ _ _ rfl
  · rintro K u v hu hv ⟨z,hz⟩
    let pairs : K → A × A := fun k => (⟨u k,hu k⟩,⟨v k,hv k⟩)
    have h : ∃ z : G, ∀ p ∈ Set.range pairs, z * y p.1 = y p.2 * z := by
      refine ⟨z,?_⟩
      rintro _ ⟨k,rfl⟩
      simpa only [fe _ (hu k),fe _ (hv k)] using hz k
    obtain ⟨t,ht⟩ := hc _ h
    exact ⟨t,fun k => ht _ ⟨k,rfl⟩⟩

open Filter

/-- A family of increasingly accurate multiplication tables eventually
satisfies every prescribed power calculation. -/
lemma partial_pow {W G : Type} [Group W] [Group G]
    (f : Finset W → W → G)
    (hm : ∀ a b : W, ∀ᶠ A in atTop, f A a * f A b = f A (a*b))
    (a : W) (n : ℕ) :
    ∀ᶠ A in atTop, f A a ^ n = f A (a^n) := by
  classical
  induction n with
  | zero =>
    filter_upwards [hm 1 1] with A h
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    exact mul_left_cancel (by rw [mul_one,h] : f A 1 * 1 = f A 1 * f A 1)
  | succ n ih =>
    filter_upwards [ih,hm (a^n) a] with A hp ha
    rw [pow_succ,pow_succ,hp,ha]

lemma partial_lift {W G I : Type} [Group W] [Group G] [Finite I]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (f : Finset W → W → G)
    (hm : ∀ a b : W, ∀ᶠ A in atTop, f A a * f A b = f A (a*b)) :
    ∀ᶠ A in atTop, M.IsLiftable (f A ∘ cs.simple) := by
  classical
  change ∀ᶠ A in atTop, ∀ i j : I,
    (f A (cs.simple i) * f A (cs.simple j)) ^ M i j = 1
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  filter_upwards [hm (cs.simple i) (cs.simple j),
    partial_pow f hm (cs.simple i * cs.simple j) (M i j),partial_pow f hm 1 0]
    with A ha hb hc
  rw [pow_zero, pow_zero] at hc
  rw [ha,hb,cs.simple_mul_simple_pow,hc.symm]

lemma partial_agreement {W G I : Type} [Group W] [Group G]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (f : Finset W → W → G)
    (hm : ∀ a b : W, ∀ᶠ A in atTop, f A a * f A b = f A (a*b)) (w : W) :
    ∀ᶠ A in atTop, ∀ h : W →* G,
      (∀ i, h (cs.simple i) = f A (cs.simple i)) → h w = f A w := by
  classical
  refine cs.simple_induction (p := fun x => ∀ᶠ A in atTop, ∀ h : W →* G,
    (∀ i, h (cs.simple i) = f A (cs.simple i)) → h x = f A x) w ?_ ?_ ?_
  · exact fun i => Eventually.of_forall fun _ _ he => he i
  · filter_upwards [partial_pow f hm 1 0] with A h
    intro u _
    simpa only [map_one, pow_zero] using h
  · intro x y hx hy
    filter_upwards [hx,hy,hm x y] with A ex ey em
    intro u hu
    rw [map_mul,ex u hu,ey u hu,em]

/-- For a finite-rank Coxeter system the diagram on any prescribed
finite set can be realized by an actual homomorphism. -/
theorem marked_map {W G I : Type} [Group W] [Group G] [Finite I]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (heq : @ElementarilyEquivalent groupLanguage W G (groupStructure W) (groupStructure G))
    (B : Finset W) {J : Type} (b : J → W) (hb : ∀ j, b j ∈ B)
    (φ : groupLanguage.Formula J) (hφ : let _ := groupStructure W; φ.Realize b) :
    ∃ h : W →* G, (let _ := groupStructure G; φ.Realize (h ∘ b)) ∧
      Set.InjOn h (B : Set W) ∧
      ∀ (K : Type) (u v : K → W), (∀ k, u k ∈ B) → (∀ k, v k ∈ B) →
        (∃ z : G, ∀ k, z * h (u k) = h (v k) * z) →
          ∃ t : W, ∀ k, t * u k = v k * t := by
  classical
  choose f htest hinj hmul hconj using fun A : Finset W =>
    partial_table heq (A ∪ B) b (fun j => mem_union_right _ (hb j)) φ hφ
  have hm (a b : W) : ∀ᶠ A in atTop, f A a * f A b = f A (a*b) := by
    filter_upwards [eventually_finset_mem_atTop a,eventually_finset_mem_atTop b,
      eventually_finset_mem_atTop (a*b)] with A ha hb hab
    exact hmul A a (mem_union_left _ ha) b (mem_union_left _ hb) (mem_union_left _ hab)
  have hs : ∀ᶠ A in atTop, ∀ x ∈ B, ∀ h : W →* G,
      (∀ i, h (cs.simple i) = f A (cs.simple i)) → h x = f A x :=
    (Finset.eventually_all B).mpr fun x _ => partial_agreement cs f hm x
  obtain ⟨A,hl,ha⟩ := ((partial_lift cs f hm).and hs).exists
  have hA : B ⊆ A ∪ B := fun _ hx => mem_union_right _ hx
  let h := cs.lift ⟨f A ∘ cs.simple,hl⟩
  have he (x : W) (hx : x ∈ B) : h x = f A x :=
    ha x hx h (fun i => cs.lift_apply_simple hl i)
  refine ⟨h,?_,?_,?_⟩
  · have e : h ∘ b = f A ∘ b := funext fun j => he (b j) (hb j)
    rw [e]
    exact htest A
  · intro a ha b hb e
    rw [he a ha,he b hb] at e
    exact hinj A (hA ha) (hA hb) e
  · rintro K u v hu hv ⟨z,hz⟩
    refine hconj A K u v (fun i => hA (hu i)) (fun i => hA (hv i)) ⟨z,?_⟩
    intro k
    rw [← he _ (hu k),← he _ (hv k)]
    exact hz k

/-- Surjectivity up to a relation on a finite type. Reflection suffices.
In particular there is no need to choose canonical orbit representatives. -/
lemma finite_predecessor {X : Type} [Finite X] (R : X → X → Prop)
    (self : ∀ x, R x x) (T : X → X) (back : ∀ x y, R (T x) (T y) → R x y)
    (b : X) : ∃ x, R (T x) b := by
  have cancel (n : ℕ) (x y : X) : R (T^[n] x) (T^[n] y) → R x y := by
    induction n with
    | zero => exact id
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun h => ih (back _ _ h)
  have loop (i j : ℕ) (h : i < j) (e : T^[i] b = T^[j] b) :
      ∃ x, R (T x) b := by
    let m := j-i-1
    have eq : T^[i] (T (T^[m] b)) = T^[i] b := by
      rw [← Function.iterate_succ_apply' T m b, ← Function.iterate_add_apply,
        show i+m.succ = j by unfold m; omega,e]
    exact ⟨T^[m] b,cancel i _ _ (by rw [eq]; exact self _)⟩
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => T^[n] b)
  rcases ne.lt_or_gt with h | h
  · exact loop i j h e
  · exact loop j i h e.symm

/-- Change the representatives on the two sides independently. -/
lemma back_conj {K H : Type} [Group H] {u v a b : K → H}
    (ha : ∃ s : H, ∀ k, s * u k = a k * s)
    (hb : ∃ t : H, ∀ k, t * v k = b k * t)
    (h : ∃ r : H, ∀ k, r * a k = b k * r) :
    ∃ z : H, ∀ k, z * u k = v k * z := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  obtain ⟨r,hr⟩ := h
  refine ⟨t⁻¹*(r*s),fun k => ?_⟩
  apply mul_left_cancel (a := t)
  rw [← mul_assoc t, mul_inv_cancel_left, ← mul_assoc t, ht,
    mul_assoc (b k), mul_inv_cancel_left, mul_assoc r,hs, ← mul_assoc r,hr,mul_assoc]

lemma finite_tables {K W : Type} [Group K] [Group W] [Finite K] (A : Finset W) :
    Finite {u : K →* W // ∀ k, u k ∈ A} := by
  let t : {u : K →* W // ∀ k, u k ∈ A} → K → A :=
    fun u k => ⟨u.val k,u.property k⟩
  apply Finite.of_injective t
  intro u v h
  exact Subtype.ext (MonoidHom.ext fun k => congrArg Subtype.val (congrFun h k))

/-- Normalize a homomorphism so that all of its values lie in A. -/
lemma move_into {K W : Type} [Group K] [Group W] {A : Finset W}
    (cover : ∀ u : K →* W, ∃ s : W, ∀ k, s * u k * s⁻¹ ∈ A)
    (u : K →* W) :
    ∃ v : {v : K →* W // ∀ k, v k ∈ A}, ∃ s : W, ∀ k, s * u k = v.val k * s := by
  obtain ⟨s,hs⟩ := cover u
  let v := (MulAut.conj s).toMonoidHom.comp u
  have hv (k : K) : v k = s * u k * s⁻¹ := rfl
  exact ⟨⟨v,hs⟩,s,fun k => by change s * u k = v k * s; rw [hv,inv_mul_cancel_right]⟩

lemma reflects_marks {K W G : Type} [Group K] [Group W] [Group G]
    {A : Finset W} (cover : ∀ u : K →* W, ∃ s : W, ∀ k, s * u k * s⁻¹ ∈ A)
    (f : W →* G)
    (reflects : ∀ (I : Type) (u v : I → W), (∀ i, u i ∈ A) → (∀ i, v i ∈ A) →
      (∃ z : G, ∀ i, z * f (u i) = f (v i) * z) →
        ∃ t : W, ∀ i, t * u i = v i * t)
    (u v : K →* W) (h : ∃ z : G, ∀ k, z * f (u k) = f (v k) * z) :
    ∃ t : W, ∀ k, t * u k = v k * t := by
  obtain ⟨a,s,hs⟩ := move_into cover u
  obtain ⟨b,t,ht⟩ := move_into cover v
  refine back_conj (u := u) (v := v) (a := a.val) (b := b.val)
    ⟨s,hs⟩ ⟨t,ht⟩ (reflects K _ _ a.property b.property ?_)
  obtain ⟨z,hz⟩ := h
  refine ⟨f t * z * (f s)⁻¹,fun k => ?_⟩
  have h₁ : f s * f (u k) = f (a.val k) * f s := by rw [← map_mul,hs,map_mul]
  have h₂ : f t * f (v k) = f (b.val k) * f t := by rw [← map_mul,ht,map_mul]
  apply mul_right_cancel (b := f s)
  simp only [mul_assoc,← h₁,inv_mul_cancel_left]
  rw [hz,← mul_assoc (f t),h₂,mul_assoc,inv_mul_cancel,mul_one]

/-- Every marked map of a finite group into G occurs, up to one
simultaneous conjugation. Transfer back only the finite table consisting
of f(A) and the values of the requested homomorphism. -/
theorem covers_marks {K W G : Type} [Group K] [Group W] [Group G] [Finite K]
    {A : Finset W} (cover : ∀ u : K →* W, ∃ s : W, ∀ k, s * u k * s⁻¹ ∈ A)
    (heq : @ElementarilyEquivalent groupLanguage W G (groupStructure W) (groupStructure G))
    (f : W →* G)
    (reflects : ∀ (I : Type) (u v : I → W), (∀ i, u i ∈ A) → (∀ i, v i ∈ A) →
      (∃ z : G, ∀ i, z * f (u i) = f (v i) * z) →
        ∃ t : W, ∀ i, t * u i = v i * t)
    (v : K →* G) :
    ∃ u : K →* W, ∃ z : G, ∀ k, z * f (u k) = v k * z := by
  classical
  let _ := groupStructure W
  let _ := groupStructure G
  let _ := Fintype.ofFinite K
  let B := A.image f ∪ univ.image v
  have hv (k : K) : v k ∈ B :=
    mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
  let X := {u : K →* W // ∀ k, u k ∈ A}
  have hf (x : X) (k : K) : f (x.val k) ∈ B :=
    mem_union_left _ (mem_image.mpr ⟨x.val k,x.property k,rfl⟩)
  obtain ⟨g,_,_,gm,gc⟩ := partial_table heq.symm B (fun x : Empty => x.elim)
    (fun x => x.elim) ⊤ (by simp)
  have restrict (a : K →* G) (ha : ∀ k, a k ∈ B) :
      ∃ x : X, ∃ s : W, ∀ k, s * g (a k) = x.val k * s := by
    have mul (i j : K) : g (a (i*j)) = g (a i) * g (a j) := by
      rw [map_mul]
      exact (gm _ (ha i) _ (ha j) (by rw [← map_mul]; exact ha _)).symm
    exact move_into cover (MonoidHom.mk' (fun k => g (a k)) mul)
  obtain ⟨b,hb⟩ := restrict v hv
  choose T hT using fun x : X => restrict (f.comp x.val) (hf x)
  let R := fun x y : X => ∃ s : W, ∀ k, s * x.val k = y.val k * s
  have self (x : X) : R x x := ⟨1,fun k => by rw [one_mul,mul_one]⟩
  have back (x y : X) (e : R (T x) (T y)) : R x y := by
    apply reflects K x.val y.val x.property y.property
    apply gc K _ _ (hf x) (hf y)
    exact back_conj (a := (T x).val) (b := (T y).val) (hT x) (hT y) e
  let _ : Finite X := finite_tables A
  obtain ⟨x,hx⟩ := finite_predecessor R self T back b
  refine ⟨x.val,gc K _ _ (hf x) hv ?_⟩
  exact back_conj (a := (T x).val) (b := b.val) (hT x) hb hx

/-- Group formulas are invariant under simultaneous conjugation.
The language equivalence below adapts the construction in the companion proof. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f47d9cb68cd48e51a110c0080777a3c559eb208e/proofs/arxiv-2407.01164.R1.H1.lean#L41-L54 (via LTS Wiki)
lemma conjugacy_formula {K H : Type} [Group H] (x y : K → H)
    (h : ∃ z : H, ∀ k, z * x k = y k * z) (φ : groupLanguage.Formula K) :
    let _ := groupStructure H
    φ.Realize x ↔ φ.Realize y := by
  let _ := groupStructure H
  obtain ⟨z,hz⟩ := h
  let e := MulAut.conj z
  let E : groupLanguage.Equiv H H :=
    { toEquiv := e.toEquiv
      map_fun' := fun {n} s v => by
        cases s with
        | one => exact map_one e
        | inv => exact map_inv e (v 0)
        | mul => exact map_mul e (v 0) (v 1)
      map_rel' := fun r _ => nomatch r }
  have eq : E ∘ x = y := by
    funext k
    change z * x k * z⁻¹ = y k
    rw [hz,mul_inv_cancel_right]
  rw [← eq]
  exact (StrongHomClass.realize_formula E φ (v := x)).symm

/-- Against a finite list of possible target labels modulo conjugation,
one extra formula suffices to transfer complete types of all subtuples.
A relation between the index sets records even tuples with repetitions. -/
theorem finite_tests {W G I : Type} [Group W] [Group G] [Finite I]
    (a : I → W) (b : I → G) :
    let _ := groupStructure W
    let _ := groupStructure G
    ∃ ψ : groupLanguage.Formula I, ψ.Realize a ∧
      ∀ h : I → G, ψ.Realize h → ∀ (K : Type) (p q : K → I),
        (∃ z : G, ∀ k, z * h (p k) = b (q k) * z) →
        ∀ φ : groupLanguage.Formula K, φ.Realize (a ∘ p) ↔ φ.Realize (h ∘ p) := by
  classical
  let _ := groupStructure W
  let _ := groupStructure G
  let L := fun (R : Set (I × I)) (i : R) => i.val.1
  let D := fun (R : Set (I × I)) (i : R) => i.val.2
  have sep (R : Set (I × I)) :
      ∃ χ : groupLanguage.Formula R, χ.Realize (a ∘ L R) ∧
        (χ.Realize (b ∘ D R) → ∀ φ : groupLanguage.Formula R,
          φ.Realize (a ∘ L R) ↔ φ.Realize (b ∘ D R)) := by
    by_cases h : ∀ φ : groupLanguage.Formula R,
        φ.Realize (a ∘ L R) ↔ φ.Realize (b ∘ D R)
    · exact ⟨⊤,by simp,fun _ => h⟩
    obtain ⟨φ,hφ⟩ := not_forall.mp h
    by_cases ha : φ.Realize (a ∘ L R)
    · exact ⟨φ,ha,fun hb => (hφ (iff_of_true ha hb)).elim⟩
    · refine ⟨φ.not,Formula.realize_not.mpr ha,fun hb => ?_⟩
      exact (hφ (iff_of_false ha (Formula.realize_not.mp hb))).elim
  choose χ left right using sep
  let ψ := Formula.iInf fun R : Set (I × I) => (χ R).relabel (L R)
  refine ⟨ψ,Formula.realize_iInf.mpr (fun R => Formula.realize_relabel.mpr (left R)),?_⟩
  rintro h hh K p q ⟨z,hz⟩ φ
  let R := Set.range (fun k => (p k,q k))
  let r : K → R := fun k => ⟨(p k,q k),k,rfl⟩
  have eq (θ : groupLanguage.Formula R) :
      θ.Realize (h ∘ L R) ↔ θ.Realize (b ∘ D R) := by
    refine conjugacy_formula _ _ ⟨z,?_⟩ θ
    rintro ⟨_,k,rfl⟩
    exact hz k
  have good : (χ R).Realize (h ∘ L R) :=
    Formula.realize_relabel.mp ((Formula.realize_iInf.mp hh) R)
  have t := (right R ((eq _).mp good) (φ.relabel r)).trans (eq _).symm
  rw [Formula.realize_relabel,Formula.realize_relabel] at t
  exact t

/-- A single discriminating map can respect any prescribed formula
on the finite set X. For every finite K it induces a bijection on
Hom(K,−) modulo inner automorphisms, preserving the complete type
of every such marked tuple. No finiteness assumption on G is needed. -/
theorem marked_transfer {W G I : Type} [Group W] [Group G] [Finite I]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) {A : Finset W}
    (cover : ∀ (K : Type) [Group K] [Finite K] (u : K →* W),
      ∃ s : W, ∀ k, s * u k * s⁻¹ ∈ A)
    (heq : @ElementarilyEquivalent groupLanguage W G (groupStructure W) (groupStructure G))
    (X : Finset W) :
    let _ := groupStructure W
    let _ := groupStructure G
    ∀ φ : groupLanguage.Formula X, φ.Realize (fun x : X => x.val) →
      ∃ f : W →* G, φ.Realize (fun x : X => f x.val) ∧ Set.InjOn f (X : Set W) ∧
        (∀ (J : Type) (u v : J → W), (∀ j, u j ∈ X) → (∀ j, v j ∈ X) →
          (∃ z : G, ∀ j, z * f (u j) = f (v j) * z) →
            ∃ w : W, ∀ j, w * u j = v j * w) ∧
        ∀ (K : Type) [Group K] [Finite K],
          (∀ u v : K →* W, (∃ z : G, ∀ k, z * f (u k) = f (v k) * z) →
            ∃ t : W, ∀ k, t * u k = v k * t) ∧
          (∀ v : K →* G, ∃ u : K →* W, ∃ z : G, ∀ k, z * f (u k) = v k * z) ∧
          ∀ (u : K →* W) (θ : groupLanguage.Formula K),
            θ.Realize (fun k => u k) ↔ θ.Realize (fun k => f (u k)) := by
  classical
  let _ := groupStructure W
  let _ := groupStructure G
  intro _ _ φ hφ
  let a : A → W := fun x => x.val
  obtain ⟨e,_,_,r₀⟩ := marked_map cs heq A a (fun i => i.property) ⊤ (by simp)
  obtain ⟨ψ,hψ,test⟩ := finite_tests a (e ∘ a)
  let b : (A ⊕ X) → W := Sum.elim a (fun x : X => x.val)
  have hb (i : A ⊕ X) : b i ∈ A ∪ X := by
    cases i with
    | inl j => exact mem_union_left _ j.property
    | inr j => exact mem_union_right _ j.property
  let χ := ψ.relabel (Sum.inl : A → A ⊕ X) ⊓ φ.relabel Sum.inr
  have hχ : χ.Realize b := Formula.realize_inf.mpr
    ⟨Formula.realize_relabel.mpr hψ,Formula.realize_relabel.mpr hφ⟩
  obtain ⟨f,hf,inj,rr⟩ := marked_map cs heq (A ∪ X) b hb χ hχ
  have passes := Formula.realize_relabel.mp (Formula.realize_inf.mp hf).1
  have atX := Formula.realize_relabel.mp (Formula.realize_inf.mp hf).2
  have r : ∀ (I : Type) (u v : I → W), (∀ i, u i ∈ A) → (∀ i, v i ∈ A) →
      (∃ z : G, ∀ i, z * f (u i) = f (v i) * z) →
        ∃ t : W, ∀ i, t * u i = v i * t :=
    fun J u v hu hv => rr J u v (fun j => mem_union_left _ (hu j))
      (fun j => mem_union_left _ (hv j))
  refine ⟨f,atX,
    fun i hi j hj => inj (mem_union_right _ hi) (mem_union_right _ hj),
    fun J u v hu hv => rr J u v (fun j => mem_union_right _ (hu j))
      (fun j => mem_union_right _ (hv j)),?_⟩
  intro K _ _
  refine ⟨reflects_marks (cover K) f r,covers_marks (cover K) heq f r,?_⟩
  intro u θ
  obtain ⟨x,s,hs⟩ := move_into (cover K) u
  obtain ⟨v,z,hz⟩ := covers_marks (cover K) heq e r₀ (f.comp x.val)
  obtain ⟨y,t,ht⟩ := move_into (cover K) v
  let p : K → A := fun k => ⟨x.val k,x.property k⟩
  let q : K → A := fun k => ⟨y.val k,y.property k⟩
  have hc : ∃ g : G, ∀ k, g * (f ∘ a) (p k) = (e ∘ a) (q k) * g := by
    refine ⟨e t * z⁻¹,fun k => ?_⟩
    change e t * z⁻¹ * f (x.val k) = e (y.val k) * (e t * z⁻¹)
    have h₁ : z * e (v k) = f (x.val k) * z := hz k
    have h₂ : e t * e (v k) = e (y.val k) * e t := by rw [← map_mul,ht,map_mul]
    apply mul_right_cancel (b := z)
    rw [mul_assoc (e t * z⁻¹),← h₁,← mul_assoc _ z,inv_mul_cancel_right,h₂,
      mul_assoc (e (y.val k)),inv_mul_cancel_right]
  have h₁ := conjugacy_formula (fun k => u k) (a ∘ p) ⟨s,hs⟩ θ
  have h₂ := conjugacy_formula (fun k => f (u k)) ((f ∘ a) ∘ p) ⟨f s,fun k => by
    change f s * f (u k) = f (x.val k) * f s
    rw [← map_mul,hs,map_mul]⟩ θ
  exact h₁.trans ((test (f ∘ a) passes K p q hc θ).trans h₂.symm)

/-- Torsion generation can be replaced by finite generation by conjugates
of the images of simple reflections. The conjugator can be chosen once
per original torsion generator. -/
theorem reflection_generators {W G I : Type} [Group W] [Group G] [Finite I]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (f : W →* G)
    (onto : ∀ (K : Type) [Group K] [Finite K] (v : K →* G),
      ∃ u : K →* W, ∃ z : G, ∀ k, z * f (u k) = v k * z)
    (tg : FinitelyTorsionGenerated G) :
    ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
      ∀ s ∈ S, s * s = 1 ∧ ∃ (i : I) (z : G), z * f (cs.simple i) = s * z := by
  classical
  obtain ⟨T,hT,ht⟩ := tg
  have lift (x : T) : ∃ (z : G) (w : W), z * f w * z⁻¹ = x.val := by
    let K := Subgroup.zpowers x.val
    let _ : Finite K := (ht x.val x.property).finite_zpowers.to_subtype
    obtain ⟨u,z,hz⟩ := onto K K.subtype
    let k : K := ⟨x.val,Subgroup.mem_zpowers _⟩
    refine ⟨z,u k,?_⟩
    rw [hz,mul_inv_cancel_right]
    rfl
  choose z w hw using lift
  let a : T × I → G := fun p => z p.1 * f (cs.simple p.2) * (z p.1)⁻¹
  let S := (Set.finite_range a).toFinset
  have mem (p : T × I) : a p ∈ S := (Set.finite_range a).mem_toFinset.mpr ⟨p,rfl⟩
  refine ⟨S,top_unique ?_,?_⟩
  · conv_lhs => rw [← hT]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    let t : T := ⟨x,hx⟩
    have lift_mem (v : W) : z t * f v * (z t)⁻¹ ∈ Subgroup.closure (S : Set G) := by
      refine cs.simple_induction (p := fun u => z t * f u * (z t)⁻¹ ∈
        Subgroup.closure (S : Set G)) v (fun i => ?_) ?_ ?_
      · exact Subgroup.subset_closure (k := (S : Set G)) (mem (t,i))
      · simp
      · intro u v hu hv
        rw [map_mul,← mul_assoc]
        convert (Subgroup.closure (S : Set G)).mul_mem hu hv using 1
        rw [← mul_assoc,← mul_assoc,inv_mul_cancel_right]
    have h := lift_mem (w t)
    rw [hw] at h
    exact h
  · intro x hx
    obtain ⟨⟨t,i⟩,rfl⟩ := (Set.finite_range a).mem_toFinset.mp hx
    change z t * f (cs.simple i) * (z t)⁻¹ * (z t * f (cs.simple i) * (z t)⁻¹) = 1 ∧ _
    constructor
    · rw [← mul_assoc,← mul_assoc,inv_mul_cancel_right,mul_assoc (z t),← map_mul,
        cs.simple_mul_simple_self,map_one,mul_one,mul_inv_cancel]
    · exact ⟨i,z t,(inv_mul_cancel_right _ _).symm⟩

/-- From containment in a finite standard parabolic up to conjugacy,
take the union over all spherical subsets of the finite generating set. -/
theorem finite_cover {W I : Type} [Group W] [Finite I]
    {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (parabolic : ∀ F : Subgroup W, Finite F →
      ∃ J : Set I, Finite (Subgroup.closure (cs.simple '' J)) ∧
        ∃ s : W, ∀ x ∈ F, s * x * s⁻¹ ∈ Subgroup.closure (cs.simple '' J)) :
    ∃ A : Finset W, ∀ (K : Type) [Group K] [Finite K] (u : K →* W),
      ∃ s : W, ∀ k, s * u k * s⁻¹ ∈ A := by
  classical
  let P (J : Set I) := Subgroup.closure (cs.simple '' J)
  let U := {J : Set I // Finite (P J)}
  have hf : (⋃ J : U, (P J.val : Set W)).Finite := by
    apply Set.finite_iUnion
    intro J
    exact Set.finite_coe_iff.mp J.property
  refine ⟨hf.toFinset,?_⟩
  intro K _ _ u
  have hr : Finite u.range := Set.finite_coe_iff.mpr (Set.finite_range u)
  obtain ⟨J,hJ,s,hs⟩ := parabolic u.range hr
  exact ⟨s,fun k => hf.mem_toFinset.mpr
    (Set.mem_iUnion.mpr ⟨⟨J,hJ⟩,hs (u k) (MonoidHom.mem_range.mpr ⟨k,rfl⟩)⟩)⟩

/-- A height argument for recognition. Suppose two edges from g go
down. If the alternating polygon lies strictly below g everywhere
else, a lift along the first edge determines a lift along the other.
Here x and y are the labels upstairs, a and b those downstairs. -/
lemma polygon_lift {G H : Type} [Group G] [Group H]
    (L : G → ℕ) (r : G → H) (g a b : G) (x y : H) (m : ℕ)
    (bb : b * b = 1) (yy : y * y = 1)
    (ab : (a*b)^m = 1) (xy : (x*y)^m = 1) (pos : 0 < m)
    (even : ∀ k, 0 < k → k < m → L (g * (a*b)^k) < L g)
    (odd : ∀ k, k < m → L (g * (a*b)^k * a) < L g)
    (first : r (g*a) = r g * x)
    (left : ∀ w, L w < L g → L (w*a) < L g → r (w*a) = r w * x)
    (right : ∀ w, L w < L g → L (w*b) < L g → r (w*b) = r w * y) :
    r (g*b) = r g * y := by
  have step (k : ℕ) (hk : k < m) :
      r (g * (a*b)^k * a) = r g * (x*y)^k * x := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      have he := even _ (Nat.succ_pos k) hk
      have e : g * (a*b)^(k+1) = g * (a*b)^k * a * b := by
        rw [pow_succ,← mul_assoc,← mul_assoc]
      have hs := right _ (odd k (by omega)) (e ▸ he)
      rw [left _ he (odd _ hk),e,hs,ih (by omega),pow_succ,← mul_assoc,← mul_assoc]
  cases m with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | succ n =>
    have close {P : Type} [Group P] (u v : P) (h : (u*v)^(n+1) = 1)
        (hv : v*v = 1) : (u*v)^n * u = v := by
      rw [pow_succ,← mul_assoc] at h
      apply mul_right_cancel (b := v)
      rw [h,hv]
    have h := step n (Nat.lt_succ_self _)
    rw [mul_assoc,close _ _ ab bb,mul_assoc,close _ _ xy yy] at h
    exact h

/-- Choose just one edge at each vertex having a lower neighbor.
The arbitrary choices at local minima will cancel out. -/
lemma choose_lower {G H I : Type} [Group G] [Group H] (L : G → ℕ)
    (s : I → G) (t : I → H) (ht : ∀ i, t i * t i = 1) :
    ∃ r : G → H, ∀ g, (∃ i, L (g * s i) < L g) →
      ∃ i, L (g * s i) < L g ∧ r (g * s i) = r g * t i := by
  classical
  let D (g : G) := ∃ i, L (g * s i) < L g
  let F (g : G) (p : ∀ w, L w < L g → H) :=
    if h : D g then p (g * s h.choose) h.choose_spec * t h.choose else 1
  let r := (measure L).wf.fix (C := fun _ => H) F
  refine ⟨r,fun g h => ⟨h.choose,h.choose_spec,?_⟩⟩
  have eq : r g = r (g * s h.choose) * t h.choose := by
    change (measure L).wf.fix (C := fun _ => H) F g = _
    rw [WellFounded.fix_eq]
    dsimp only [F]
    rw [dif_pos (show D g from h)]
  rw [eq,mul_assoc,ht,mul_one]

/-- An edge can be read in either direction since the labels on
both sides are involutive. -/
lemma orient_edge {G H I : Type} [Group G] [Group H] (L : G → ℕ)
    (s : I → G) (t : I → H) (hs : ∀ i, s i * s i = 1)
    (ht : ∀ i, t i * t i = 1) (changeHeight : ∀ (g : G) (i : I), L (g * s i) ≠ L g)
    (r : G → H) (U : G → Prop)
    (down : ∀ w, U w → ∀ i, L (w * s i) < L w → r (w * s i) = r w * t i)
    (i : I) (w : G) (hw : U w) (hv : U (w * s i)) :
    r (w * s i) = r w * t i := by
  rcases lt_or_gt_of_ne (changeHeight w i) with h|h
  · exact down w hw i h
  have eq : w * s i * s i = w := by rw [mul_assoc,hs,mul_one]
  have rev := down _ hv i (by rw [eq]; exact h)
  rw [eq] at rev
  rw [rev,mul_assoc,ht,mul_one]

/-- The local condition around peaks implies that every edge can
be lifted consistently. No word problem for G is assumed. -/
theorem lift_edges {G H I : Type} [Group G] [Group H] (L : G → ℕ)
    (s : I → G) (t : I → H) (hs : ∀ i, s i * s i = 1)
    (ht : ∀ i, t i * t i = 1)
    (rel : ∀ i j, (t i * t j) ^ orderOf (s i * s j) = 1)
    (changeHeight : ∀ (g : G) (i : I), L (g * s i) ≠ L g)
    (peaks : ∀ (g : G) (i j : I), i ≠ j →
      L (g * s i) < L g → L (g * s j) < L g →
      let m := orderOf (s i * s j)
      0 < m ∧
      (∀ k, 0 < k → k < m → L (g * (s i * s j)^k) < L g) ∧
      ∀ k, k < m → L (g * (s i * s j)^k * s i) < L g) :
    ∃ r : G → H, ∀ (g : G) (i : I), r (g * s i) = r g * t i := by
  obtain ⟨r,choose⟩ := choose_lower L s t ht
  have down (g : G) : ∀ i, L (g * s i) < L g → r (g * s i) = r g * t i := by
    induction g using (measure L).wf.induction with
    | h g ih =>
      intro j hj
      obtain ⟨i,hi,h⟩ := choose g ⟨j,hj⟩
      by_cases eq : i = j
      · exact eq ▸ h
      obtain ⟨pos,even,odd⟩ := peaks g i j eq hi hj
      have edges := orient_edge L s t hs ht changeHeight r (fun w => L w < L g) ih
      exact polygon_lift L r g (s i) (s j) (t i) (t j) (orderOf (s i * s j))
        (hs j) (ht j) (pow_orderOf_eq_one _) (rel i j) pos even odd h (edges i) (edges j)
  exact ⟨r,fun g i => orient_edge L s t hs ht changeHeight r (fun _ => True)
    (fun w _ => down w) i g trivial trivial⟩

/-- A group generated by involutions is Coxeter if the vertices
of its right Cayley graph admit natural heights with no flat edges
and each pair of downward edges starts a finite alternating polygon
whose other vertices all have smaller height. The matrix is recovered
from the actual orders, with zero for infinite order. -/
theorem coxeter_of_heights {G I : Type} [Group G] (s : I → G)
    (inj : Function.Injective s) (sq : ∀ i, s i * s i = 1)
    (gen : Subgroup.closure (Set.range s) = ⊤)
    (L : G → ℕ) (changeHeight : ∀ (g : G) (i : I), L (g * s i) ≠ L g)
    (peaks : ∀ (g : G) (i j : I), i ≠ j →
      L (g * s i) < L g → L (g * s j) < L g →
      let m := orderOf (s i * s j)
      0 < m ∧
      (∀ k, 0 < k → k < m → L (g * (s i * s j)^k) < L g) ∧
      ∀ k, k < m → L (g * (s i * s j)^k * s i) < L g) :
    IsCoxeterGroup G := by
  have inv (i : I) : (s i)⁻¹ = s i := (eq_inv_of_mul_eq_one_right (sq i)).symm
  let M : CoxeterMatrix I :=
    { M := Matrix.of fun i j => orderOf (s i * s j)
      isSymm := by
        ext i j
        change orderOf (s j * s i) = orderOf (s i * s j)
        rw [← orderOf_inv (s i * s j),mul_inv_rev,inv,inv]
      diagonal := fun i => orderOf_eq_one_iff.mpr (sq i)
      off_diagonal := fun i j h e =>
        h (inj ((eq_inv_of_mul_eq_one_right (orderOf_eq_one_iff.mp e)).trans (inv i)).symm) }
  let cs := M.toCoxeterSystem
  have rules : M.IsLiftable s := fun i j => pow_orderOf_eq_one _
  let π := cs.lift ⟨s,rules⟩
  have hp (i : I) : π (cs.simple i) = s i := cs.lift_apply_simple rules i
  have onto : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    conv_lhs => rw [← gen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact MonoidHom.mem_range.mpr ⟨cs.simple i,hp i⟩
  obtain ⟨r,hr⟩ := lift_edges L s cs.simple sq cs.simple_mul_simple_self
    cs.simple_mul_simple_pow changeHeight peaks
  have hrπ (w : M.Group) : r (π w) = r 1 * w := by
    refine cs.simple_induction_right (p := fun u => r (π u) = r 1 * u) w ?_ ?_
    · rw [map_one,mul_one]
    · intro u i hu
      rw [map_mul,hp,hr,hu,mul_assoc]
  have one : Function.Injective π := by
    intro u v huv
    apply mul_left_cancel (a := r 1)
    rw [← hrπ,← hrπ,huv]
  exact ⟨I,M,⟨⟨(MulEquiv.ofBijective π ⟨one,onto⟩).symm⟩⟩⟩

/-- Finite rank of a finitely generated Coxeter group. -/
def H1 : Prop :=
  ∀ (W : Type) [Group W], Group.FG W → IsCoxeterGroup W →
    ∃ (I : Type) (_ : Finite I) (M : CoxeterMatrix I), Nonempty (CoxeterSystem M W)

/-- Finite subgroup containment in a conjugate of a finite standard
parabolic subgroup. Only the finite rank version is needed. -/
def H2 : Prop :=
  ∀ (W I : Type) [Group W] [Finite I] (M : CoxeterMatrix I) (cs : CoxeterSystem M W),
    ∀ F : Subgroup W, Finite F →
      ∃ J : Set I, Finite (Subgroup.closure (cs.simple '' J)) ∧
        ∃ s : W, ∀ x ∈ F, s * x * s⁻¹ ∈ Subgroup.closure (cs.simple '' J)

/-- The open geometric step. Given the marked transfer data and
finite generation by conjugates of transferred reflections, find an
involutive generating set with heights as in the polygon criterion.
The generating set may be changed. The conclusion only uses G. -/
def H3 : Prop :=
  ∀ (W G I : Type) [Group W] [Group G] [Finite I]
    (M : CoxeterMatrix I) (cs : CoxeterSystem M W),
    Infinite W → IsEmpty (W ≃* DihedralGroup 0) → ¬ IsMulCommutative W →
    (∀ X : Finset W,
      let _ := groupStructure W
      let _ := groupStructure G
      ∀ φ : groupLanguage.Formula X, φ.Realize (fun x : X => x.val) →
        ∃ f : W →* G, φ.Realize (fun x : X => f x.val) ∧ Set.InjOn f (X : Set W) ∧
          (∀ (J : Type) (u v : J → W), (∀ j, u j ∈ X) → (∀ j, v j ∈ X) →
            (∃ z : G, ∀ j, z * f (u j) = f (v j) * z) →
              ∃ w : W, ∀ j, w * u j = v j * w) ∧
          (∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
            ∀ s ∈ S, s * s = 1 ∧ ∃ (i : I) (z : G), z * f (cs.simple i) = s * z) ∧
          ∀ (K : Type) [Group K] [Finite K],
            (∀ u v : K →* W, (∃ z : G, ∀ k, z * f (u k) = f (v k) * z) →
              ∃ t : W, ∀ k, t * u k = v k * t) ∧
            (∀ v : K →* G, ∃ u : K →* W, ∃ z : G, ∀ k, z * f (u k) = v k * z) ∧
            ∀ (u : K →* W) (θ : groupLanguage.Formula K),
              θ.Realize (fun k => u k) ↔ θ.Realize (fun k => f (u k))) →
    ∃ (J : Type) (s : J → G) (L : G → ℕ),
      Function.Injective s ∧ (∀ i, s i * s i = 1) ∧
      Subgroup.closure (Set.range s) = ⊤ ∧
      (∀ (g : G) (i : J), L (g * s i) ≠ L g) ∧
      ∀ (g : G) (i j : J), i ≠ j →
        L (g * s i) < L g → L (g * s j) < L g →
        let m := orderOf (s i * s j)
        0 < m ∧
        (∀ k, 0 < k → k < m → L (g * (s i * s j)^k) < L g) ∧
        ∀ k, k < m → L (g * (s i * s j)^k * s i) < L g

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2407_01164_R1.H2 := by
  intro rank parabolic geometry W G _ _ inf nd nc fg cw tg heq
  obtain ⟨I,fin,M,⟨cs⟩⟩ := rank W fg cw
  let _ : Finite I := fin
  obtain ⟨A,hA⟩ := finite_cover cs (parabolic W I M cs)
  obtain ⟨J,s,L,inj,sq,gen,heights,peaks⟩ := geometry W G I M cs inf nd nc (by
    intro X _ _ φ hφ
    obtain ⟨f,test,inj,refl,marks⟩ := marked_transfer cs hA heq X φ hφ
    exact ⟨f,test,inj,refl,reflection_generators cs f (fun K _ _ => (marks K).2.1) tg,marks⟩)
  exact coxeter_of_heights s inj sq gen L heights peaks

end OMA.R_arxiv_2407_01164_R1_H2_R3
