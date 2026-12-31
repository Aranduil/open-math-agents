import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

-- Conditional reduction of wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R1.H4.
-- Credit: @William7743, Apache 2.0.
-- The original Hodge problem is by @Hennyrick. Parent reduction #401028.
-- This also uses the ordered face calculations of #400019, #402838,
-- my #405369 and the elementary splitting and evaluation in my #405525.

/-!
# Detection from a weighted lift of one graph

Let the gap j-i be one or two. The geometric input H3 asks for a
single algebraically supported lift of the graph of Y in X times Y,
tested against all exterior products of even closed rational cochains.
The polarization on the product has weights 1 and 2. A motivation is
Grothendieck's standard conjecture A on algebraic cycles for this
polarization, applied to the class of that graph. Only one class needs
to be lifted. The corresponding geometric existence statement is open
here. No inverse correspondence is assumed to act on a given test.

H1 is motivated by ordinary hard Lefschetz. For H2 take a general smooth
section of dimension 2i. Restriction in degree 2a is injective up to
the middle and surjective strictly below it. For the first clause use
duality on Y and hard Lefschetz on Y to write the complementary test
as a power of the polarization. The second clause uses surjectivity
below the middle and duality, including vanishing above the top degree.
Both are explicit additional inputs in the registered chain model.

Here is the argument proved below. Among all strings of right cup
powers ending in the given class, start one at the lowest possible
index l. Separation gives a functional there killing null tests and
all images from the previous degree. Choose the string of left cup
powers supplied by H2 for this functional. Its member at index
m+1, where m=2i-l, vanishes on all cycles, by associativity and the
second clause of H2. The next member vanishes as well. The whole
diagonal of products on Y has the same nonzero evaluation x.

Use the two strings as tests on the lifted graph w. Write z(b) for
the evaluation at indices (i+j-b,b). Above m the necessary terms
vanish. The graph equation for indices (2i-b,b) gives one of

  z(b) + 2 z(b+1) = x
  z(b) + 4 z(b+1) + 4 z(b+2) = x.

Descending from m shows every z(b) down to the middle is an odd
integer multiple of x. Equal weights could give zero after just one
step in gap one. This proves that z(i) is nonzero, giving the desired
detection. The calculation applies to all nonzero tests, even without
the parent's period condition. Cup products have been ordered to use
strict associativity. All equalities modulo null tests are justified
on the actual continuous chains, including degree zero.
-/

noncomputable section
namespace Route03.WeightedGraph
open OMA.S_wp_hodge_conjecture Function Module Submodule Set
open scoped Classical BigOperators


/-- An even coefficient on every term above the diagonal forces
a nonzero value in every row of this system with constant right side. -/
lemma descend (i m : ℕ) (im : i ≤ m) (z : ℕ → ℚ) (x : ℚ) (hx : x ≠ 0)
    (h1 : z (m+1) = 0) (h2 : z (m+2) = 0)
    (step : ∀ b, i ≤ b → b ≤ m →
      z b + 2*z (b+1)=x ∨ z b + 4*z (b+1) + 4*z (b+2)=x) : z i ≠ 0 := by
  have integral : ∀ l : ℕ, l ≤ m-i →
      ∃ a b : ℤ, z (m-l)=(2*(a:ℚ)+1)*x ∧ z (m-l+1)=(b:ℚ)*x := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨0,0,?_,?_⟩
      · rcases step m im le_rfl with eq|eq <;> simpa [h1,h2] using eq
      · simp [h1]
    | succ l ih =>
      intro hl
      obtain ⟨a,b,ha,hb⟩ := ih (by omega)
      let r := m-(l+1)
      have s : r+1=m-l := by omega
      have t : r+2=m-l+1 := by omega
      rcases step r (by omega) (by omega) with e|e
      · refine ⟨-(2*a+1),2*a+1,?_,?_⟩
        · rw [s,ha] at e
          change z r=_
          push_cast
          linear_combination e
        · change z (r+1)=_
          rw [s,ha]
          push_cast
          rfl
      · refine ⟨-2*(2*a+1+b),2*a+1,?_,?_⟩
        · rw [t,hb,s,ha] at e
          change z r=_
          push_cast
          linear_combination e
        · change z (r+1)=_
          rw [s,ha]
          push_cast
          rfl
  obtain ⟨a,_,ha,_⟩ := integral (m-i) le_rfl
  rw [show m-(m-i)=i by omega] at ha
  rw [ha]
  refine mul_ne_zero ?_ hx
  have : 2*a+1≠0 := by omega
  exact_mod_cast this

/-- The two mixed graph equations are triangular along one string.
The ordered products move one factor between the two tests on Y. -/
lemma along_string (i j l : ℕ) (hi : l ≤ i) (gap : j=i+1 ∨ j=i+2)
    (A T : ℕ → ℕ → ℚ)
    (nx : A l (2*i-l) ≠ 0)
    (assoc : ∀ a b, l ≤ a → l ≤ b → a+b+1 = 2*i → A (a+1) b=A a (b+1))
    (top : ∀ a b, l ≤ a → 2*i-l < b → b ≤ 2*i-l+2 → a+b=i+j → T a b=0)
    (weights : ∀ a b, l ≤ a → l ≤ b → a+b=2*i →
      (if j=i+1 then T (a+1) b + 2*T a (b+1)
       else T (a+2) b + 4*T (a+1) (b+1) + 4*T a (b+2))=A a b) :
    T j i≠0 := by
  let m := 2*i-l
  let x := A l m
  have constant : ∀ a ≥ l, ∀ b ≥ l, a+b=2*i → A a b=x := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base =>
      intro b hb e
      rw [show b=m by omega]
    | succ a ha ih =>
      intro b hb e
      rw [assoc a b ha hb (by omega)]
      exact ih (b+1) (by omega) (by omega)
  let z := fun b => if b ≤ i+j-l then T (i+j-b) b else 0
  have last (b) (hb : m < b) (hb' : b ≤ m+2) : z b=0 := by
    dsimp only [z]
    split
    · exact top _ _ (by omega) hb hb' (by omega)
    · rfl
  have start (b) (hb : i ≤ b) (be : b ≤ m) :
      z b + 2*z (b+1)=x ∨ z b + 4*z (b+1) + 4*z (b+2)=x := by
    let a := 2*i-b
    have s := weights a b (by omega) (by omega) (by omega)
    rw [constant a (by omega) b (by omega) (by omega)] at s
    rcases gap with eq|eq
    · left
      rw [if_pos eq] at s
      simp only [z,if_pos (show b ≤ i+j-l by omega),if_pos (show b+1 ≤ i+j-l by omega),
        show i+j-b=a+1 by omega,show i+j-(b+1)=a by omega]
      exact s
    · right
      rw [if_neg (by omega : j≠i+1)] at s
      simp only [z,if_pos (show b ≤ i+j-l by omega),if_pos (show b+1 ≤ i+j-l by omega),
        if_pos (show b+2 ≤ i+j-l by omega),show i+j-b=a+2 by omega,
        show i+j-(b+1)=a+1 by omega,show i+j-(b+2)=a by omega]
      exact s
  have out := descend i m (by omega) z x nx (last _ (by omega) (by omega))
    (last _ (by omega) (by omega)) start
  simpa only [z,if_pos (show i ≤ i+j-l by omega),show i+j-i=j by omega] using out

-- Adapted from the scalar face calculation in #405369 by @William7743,
-- including the cut conventions of #400019 and #402838.
variable {E : Type} [TopologicalSpace E] {n p : ℕ}

lemma skip_val (a : Fin (n+1)) (x : Fin n) :
    (a.succAbove x).val = if x.val < a.val then x.val else x.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> rfl

lemma boundary_one (s : Simplex (n+1) E) :
    boundary n (Finsupp.single s 1) =
      ∑ i, (-1:ℚ)^i.val • Finsupp.single (simplexFace s i) 1 := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

variable {q m : ℕ}
lemma part_part (s : Simplex n E) (I : Fin (m+1) → Fin (n+1)) (J : Fin (p+1) → Fin (m+1)) :
    (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩).comp
        ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩ =
      s.comp ⟨_root_.stdSimplex.map (I ∘ J),_root_.stdSimplex.continuous_map _⟩ := by
  apply ContinuousMap.ext
  exact fun t => congrArg s (_root_.stdSimplex.map_comp_apply J I t)

lemma face_part (s : Simplex (n+1) E) (i : Fin (n+2)) :
    simplexFace s i = s.comp
      ⟨_root_.stdSimplex.map i.succAbove,_root_.stdSimplex.continuous_map _⟩ := rfl

lemma split_face_sum (e : n=q+p) (f : Fin (n+2) → ℚ) :
    ∑ i, f i = (∑ i : Fin (p+1), f ⟨i.val,by omega⟩)
      + ∑ i : Fin (q+1), f ⟨p+1+i.val,by omega⟩ := by
  let F : Fin (p+1+(q+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← Equiv.sum_comp F f,Fin.sum_univ_add]
  rfl

-- Scalar Alexander–Whitney boundary identity. Adapted from @William7743
-- (#400019, #402838), with explicit front and back cuts in each degree.
set_option maxHeartbeats 2200000 in
lemma scalar_boundary (e : n=q+p) (a : Simplex p E → ℚ) (b : Simplex q E → ℚ)
    (s : Simplex (n+1) E) :
    let I : Fin (p+1) → Fin (n+1) := fun i => ⟨i.val,by omega⟩
    let J : Fin (q+1) → Fin (n+1) := fun i => ⟨p+i.val,by omega⟩
    let R : Fin (p+2) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
    let T : Fin (q+1) → Fin (n+2) := fun i => ⟨p+1+i.val,by omega⟩
    let U : Fin (p+1) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
    let V : Fin (q+2) → Fin (n+2) := fun i => ⟨p+i.val,by omega⟩
    let f := fun t : Simplex n E =>
      a (t.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) *
        b (t.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)
    ∑ i, (-1:ℚ)^i.val * f (simplexFace s i) =
      (∑ i, (-1:ℚ)^i.val * a (simplexFace
        (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i)) *
        b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩) +
      (-1:ℚ)^p * (a (s.comp ⟨_root_.stdSimplex.map U,_root_.stdSimplex.continuous_map U⟩) *
        ∑ i, (-1:ℚ)^i.val * b (simplexFace
          (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩) i)) := by
  intro I J R T U V f

  let L (i : Fin (p+2)) :=
    (-1:ℚ)^i.val * a (simplexFace
        (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i) *
        b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩)
  let D (i : Fin (q+2)) :=
    a (s.comp ⟨_root_.stdSimplex.map U,_root_.stdSimplex.continuous_map U⟩) *
      ((-1:ℚ)^i.val * b (simplexFace
        (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩) i))
  have e₁ (i : Fin (p+1)) : (U i).succAbove ∘ I = R ∘ i.castSucc.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,U,I,R,Fin.val_castSucc]
  have e₂ (i : Fin (p+1)) : (U i).succAbove ∘ J = T := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,U,J,T]
    split <;> omega
  have e₃ (i : Fin (q+1)) : (T i).succAbove ∘ I = U := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,T,I,U]
    split <;> omega
  have e₄ (i : Fin (q+1)) : (T i).succAbove ∘ J = V ∘ i.succ.succAbove := by
    funext t
    apply Fin.ext
    simp only [comp_apply,skip_val,T,J,V,Fin.val_succ]
    split_ifs <;> omega
  have e₅ : R ∘ (Fin.last (p+1)).succAbove = U := by
    rw [Fin.succAbove_last]
    rfl
  have e₆ : V ∘ (0 : Fin (q+2)).succAbove = T := by
    rw [Fin.succAbove_zero]
    funext t
    apply Fin.ext
    simp only [T,V,comp_apply,Fin.val_succ]
    omega
  have edge : L (Fin.last (p+1)) = -((-1:ℚ)^p * D 0) := by
    simp only [L,D,face_part,part_part,e₅,e₆,Fin.val_last,Fin.val_zero,pow_zero,pow_succ]
    ring
  have l (i : Fin (p+1)) : (-1:ℚ)^(U i).val * f (simplexFace s (U i)) = L i.castSucc := by
    simp only [f,L,face_part,part_part,e₁,e₂,Fin.val_castSucc]
    change (-1:ℚ)^i.val * _ = _
    ring
  have r (i : Fin (q+1)) : (-1:ℚ)^(T i).val * f (simplexFace s (T i)) = (-1:ℚ)^p * D i.succ := by
    have t : (T i).val = p + i.succ.val := by simp only [T,Fin.val_succ]; omega
    simp only [f,D,face_part,part_part,e₃,e₄,t,pow_add]
    ring
  rw [split_face_sum e,Finset.sum_mul,Finset.mul_sum]
  change (∑ i, (-1:ℚ)^(U i).val * f (simplexFace s (U i))) +
    (∑ i, (-1:ℚ)^(T i).val * f (simplexFace s (T i))) = ∑ i, L i + (-1:ℚ)^p * ∑ i, D i
  rw [Fin.sum_univ_castSucc L,Fin.sum_univ_succ D,edge,mul_add,Finset.mul_sum]
  simp only [l,r]
  abel

lemma linear_on_chain {X : Set E} {u : Chain n E} (hu : ChainIn X u)
    (P Q : Dual ℚ (Chain n E))
    (h : ∀ s : Simplex n E, (∀ t, s t ∈ X) →
      P (Finsupp.single s 1) = Q (Finsupp.single s 1)) :
    P u = Q u := by
  have dec : (∑ s ∈ u.support, u s • Finsupp.single s 1) = u := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single u
  rw [← dec,map_sum,map_sum]
  exact Finset.sum_congr rfl fun s hs => by
    rw [map_smul,map_smul,h s (hu s (Finsupp.mem_support_iff.mp hs))]

lemma closed_on_simplex {X : Set E} (v : Dual ℚ (Chain n E))
    (hv : v∈(span ℚ {x : Chain n E | ∃ z, ChainIn X z ∧ boundary n z=x}).dualAnnihilator)
    (s : Simplex (n+1) E) (hs : ∀ t, s t ∈ X) :
    (∑ i, (-1:ℚ)^i.val * v (Finsupp.single (simplexFace s i) 1)) = 0 := by
  have h : ChainIn X (Finsupp.single s 1) := by
    intro w nw
    have a : s = w := by
      by_contra e
      exact nw (Finsupp.single_eq_of_ne (Ne.symm e))
    rwa [← a]
  have r := (mem_dualAnnihilator _).mp hv _ (subset_span
    (show boundary n (Finsupp.single s 1) ∈ {x : Chain n E | ∃ z, ChainIn X z ∧ boundary n z=x}
      from ⟨_,h,rfl⟩))
  simpa only [boundary_one,map_sum,map_smul,smul_eq_mul] using r


variable {V : Type} [TopologicalSpace V] {a b d : ℕ}

lemma on_simplex {X : Set V} {k : ℕ} (v : Dual ℚ (Chain k V))
    (hv : ∀ z, ChainIn X z → v (boundary k z)=0) (s : Simplex (k+1) V)
    (hs : ∀ t, s t∈X) :
    (∑ i, (-1:ℚ)^i.val * v (Finsupp.single (simplexFace s i) 1)) = 0 := by
  refine closed_on_simplex v ?_ s hs
  apply (mem_dualAnnihilator _).mpr
  intro u hu
  change u ∈ LinearMap.ker v
  refine (span_le.mpr ?_ : span ℚ {x : Chain k V | ∃ z, ChainIn X z ∧ boundary k z=x}
    ≤ LinearMap.ker v) hu
  rintro _ ⟨z,hz,rfl⟩
  exact hv z hz

lemma aw_closed (X : Set V) (p : Dual ℚ (Chain (2*a) V)) (q : Dual ℚ (Chain (2*b) V))
    (hp : ∀ z, ChainIn X z → p (boundary (2*a) z)=0)
    (hq : ∀ z, ChainIn X z → q (boundary (2*b) z)=0)
    (e : a+b=d) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ z, ChainIn X z → U d a b p q (boundary (2*d) z)=0 := by
  intro C W U z hz
  let A := (U d a b p q).comp (boundary (2*d))
  change A z = (0 : Dual ℚ _) z
  apply linear_on_chain hz
  intro s hs
  let R : Fin (2*a+2) → Fin (2*d+2) := fun i => ⟨i.val,by omega⟩
  let S : Fin (2*b+2) → Fin (2*d+2) := fun i => ⟨2*a+i.val,by omega⟩
  have H := scalar_boundary (show 2*d=2*b+2*a by omega)
    (fun w => p (Finsupp.single w 1)) (fun w => q (Finsupp.single w 1)) s
  have c := on_simplex p hp
    (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩)
    (fun t => hs (_root_.stdSimplex.map R t))
  have f := on_simplex q hq
    (s.comp ⟨_root_.stdSimplex.map S,_root_.stdSimplex.continuous_map S⟩)
    (fun t => hs (_root_.stdSimplex.map S t))
  dsimp only at H
  rw [c,f,zero_mul,mul_zero,mul_zero,add_zero] at H
  simp only [A,U,W,dif_pos (show 2*a+2*b=2*d by omega),LinearMap.comp_apply,boundary_one,
    map_sum,map_smul,ContinuousMap.id_comp,Finsupp.linearCombination_single,one_smul,
    smul_eq_mul,one_mul,LinearMap.zero_apply]
  exact H

-- The splitting here is the image section used in #405525.
section
variable {A U : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup U] [Module ℚ U]
lemma section_on_image (D : A →ₗ[ℚ] U) :
    ∃ J : U →ₗ[ℚ] A, ∀ a, D (J (D a)) = D a := by
  obtain ⟨r,hr⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨J,hJ⟩ := r.exists_extend
  refine ⟨J,?_⟩
  intro a
  let t := D.rangeRestrict a
  have h : J (D a) = r t := LinearMap.congr_fun hJ t
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hr t)


end

lemma chain_add {X : Set E} {x y : Chain n E} (a : ChainIn X x) (b : ChainIn X y) :
    ChainIn X (x+y) := by
  intro s hs
  by_cases e : x s = 0
  · apply b
    simpa [e] using hs
  · exact a s e

lemma chain_scale {X : Set E} {x : Chain n E} (a : ChainIn X x) (c : ℚ) :
    ChainIn X (c • x) := by
  intro s hs
  apply a
  intro e
  exact hs (by simp [e])

lemma primitive_value {X : Set E} {k : ℕ} (p : Dual ℚ (Chain (k+1) E))
    (hp : ∀ z, ChainIn X z → IsCycle z → p z=0) :
    ∃ f : Dual ℚ (Chain k E), ∀ s : Simplex (k+1) E, (∀ t, s t ∈ X) →
      p (Finsupp.single s 1)=∑ i, (-1:ℚ)^i.val * f (Finsupp.single (simplexFace s i) 1) := by
  let S := span ℚ {y : Chain (k+1) E | ChainIn X y}
  have inside (u : Chain (k+1) E) (hu : u∈S) : ChainIn X u := by
    induction hu using span_induction with
    | mem _ h => exact h
    | zero => exact fun s hs => (hs rfl).elim
    | add _ _ _ _ ha hb => exact chain_add ha hb
    | smul c _ _ ha => exact chain_scale ha c
  let D := (boundary k).comp S.subtype
  obtain ⟨J,hJ⟩ := section_on_image D
  refine ⟨p.comp (S.subtype.comp J),?_⟩
  intro s hs
  have mem : ChainIn X (Finsupp.single s 1) := by
    intro t ht
    have h : t=s := by
      by_contra ne
      exact ht (Finsupp.single_eq_of_ne ne)
    rwa [h]
  let c : S := ⟨Finsupp.single s 1,subset_span mem⟩
  have z : IsCycle (S.subtype (c-J (D c))) := by
    change D (c-J (D c))=0
    rw [map_sub,hJ,sub_self]
  have val := hp _ (inside _ (c-J (D c)).property) z
  rw [Submodule.coe_sub,map_sub,sub_eq_zero] at val
  let f := p.comp (S.subtype.comp J)
  change p (Finsupp.single s 1) = f (boundary k (Finsupp.single s 1)) at val
  rw [val,boundary_one,map_sum]
  simp only [f,map_smul,smul_eq_mul,LinearMap.comp_apply]

set_option maxHeartbeats 1700000 in
lemma scalar_cycle {X : Set E} (e : n=q+p)
    (a : Simplex p E → ℚ) (b : Simplex q E → ℚ)
    (hb : ∀ s : Simplex (q+1) E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * b (simplexFace s i)) = 0)
    (u : Chain (n+1) E) (xu : ChainIn X u) (zu : IsCycle u)
    (P Q : Dual ℚ (Chain (n+1) E))
    (h : ∀ s : Simplex (n+1) E, (∀ t, s t ∈ X) →
      let R : Fin (p+2) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
      let T : Fin (q+1) → Fin (n+2) := fun i => ⟨p+1+i.val,by omega⟩
      P (Finsupp.single s 1) - Q (Finsupp.single s 1) =
        (∑ i, (-1:ℚ)^i.val * a (simplexFace
          (s.comp ⟨_root_.stdSimplex.map R,_root_.stdSimplex.continuous_map R⟩) i)) *
          b (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩)) :
    P u = Q u := by
  let I : Fin (p+1) → Fin (n+1) := fun i => ⟨i.val,by omega⟩
  let J : Fin (q+1) → Fin (n+1) := fun i => ⟨p+i.val,by omega⟩
  let f := fun t : Simplex n E =>
    a (t.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) *
      b (t.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)
  let F := Finsupp.linearCombination ℚ f
  have diff : (P-Q) u = (F.comp (boundary n)) u := by
    apply linear_on_chain xu
    intro s hs
    let V : Fin (q+2) → Fin (n+2) := fun i => ⟨p+i.val,by omega⟩
    have c := hb (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩)
      (fun t => hs (_root_.stdSimplex.map V t))
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,boundary_one,map_sum,map_smul,
      smul_eq_mul,F,Finsupp.linearCombination_single,one_smul,one_mul]
    rw [h s hs]
    have d := scalar_boundary e a b s
    dsimp only at d
    rw [c,mul_zero,mul_zero,add_zero] at d
    exact d.symm
  change boundary n u = 0 at zu
  rw [LinearMap.sub_apply,LinearMap.comp_apply,zu,map_zero] at diff
  exact sub_eq_zero.mp diff
set_option maxHeartbeats 1700000 in
lemma scalar_right {X : Set E} (e : n=q+p)
    (a : Simplex p E → ℚ) (b : Simplex q E → ℚ)
    (sign : (-1:ℚ)^p=1)
    (ha : ∀ s : Simplex (p+1) E, (∀ t, s t ∈ X) →
      (∑ i, (-1:ℚ)^i.val * a (simplexFace s i)) = 0)
    (u : Chain (n+1) E) (xu : ChainIn X u) (zu : IsCycle u)
    (P Q : Dual ℚ (Chain (n+1) E))
    (h : ∀ s : Simplex (n+1) E, (∀ t, s t ∈ X) →
      let U : Fin (p+1) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
      let V : Fin (q+2) → Fin (n+2) := fun i => ⟨p+i.val,by omega⟩
      P (Finsupp.single s 1) - Q (Finsupp.single s 1) =
        a (s.comp ⟨_root_.stdSimplex.map U,_root_.stdSimplex.continuous_map U⟩) *
        ∑ i, (-1:ℚ)^i.val * b (simplexFace
          (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩) i)) :
    P u = Q u := by
  let I : Fin (p+1) → Fin (n+1) := fun i => ⟨i.val,by omega⟩
  let J : Fin (q+1) → Fin (n+1) := fun i => ⟨p+i.val,by omega⟩
  let f := fun t : Simplex n E =>
    a (t.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩) *
      b (t.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)
  let F := Finsupp.linearCombination ℚ f
  have diff : (P-Q) u = (F.comp (boundary n)) u := by
    apply linear_on_chain xu
    intro s hs
    let V : Fin (p+2) → Fin (n+2) := fun i => ⟨i.val,by omega⟩
    have c := ha (s.comp ⟨_root_.stdSimplex.map V,_root_.stdSimplex.continuous_map V⟩)
      (fun t => hs (_root_.stdSimplex.map V t))
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,boundary_one,map_sum,map_smul,
      smul_eq_mul,F,Finsupp.linearCombination_single,one_smul,one_mul]
    rw [h s hs]
    have d := scalar_boundary e a b s
    dsimp only at d
    rw [c,zero_mul,zero_add,sign,one_mul] at d
    exact d.symm
  change boundary n u = 0 at zu
  rw [LinearMap.sub_apply,LinearMap.comp_apply,zu,map_zero] at diff
  exact sub_eq_zero.mp diff
lemma inside_one {k : ℕ} (X : Set V) (s : Simplex k V) (h : ∀ u, s u ∈ X) :
    ChainIn X (Finsupp.single s 1) := by
  intro t ht
  have e : t=s := by
    by_contra ne
    exact ht (Finsupp.single_eq_of_ne ne)
  rwa [e]

set_option maxHeartbeats 2200000 in
lemma change_left {X Y : Set V} {R : Set E} (F G : C(E,V))
    (mapR : ∀ x∈R, F x∈X ∧ G x∈Y)
    (p p' : Dual ℚ (Chain a V)) (q : Dual ℚ (Chain b V))
    (hp : ∀ z, ChainIn X z → IsCycle z → (p-p') z=0)
    (hq : ∀ z, ChainIn Y z → q (boundary b z)=0)
    (e : d=b+a) (u : Chain d E) (hu : ChainIn R u) (zu : IsCycle u) :
    let I : Fin (a+1) → Fin (d+1) := fun v => ⟨v.val,by omega⟩
    let J : Fin (b+1) → Fin (d+1) := fun v => ⟨a+v.val,by omega⟩
    let L := fun v : Dual ℚ (Chain a V) => Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      v (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    L p u=L p' u := by
  subst d
  cases a with
  | zero =>
    intro I J L
    apply linear_on_chain hu
    intro s hs
    let r := F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)
    have inX : ∀ t, r t∈X := fun t => (mapR _ (hs (_root_.stdSimplex.map I t))).1
    have eq := hp _ (inside_one _ r inX) (by trivial)
    rw [LinearMap.sub_apply,sub_eq_zero] at eq
    simp only [L,Finsupp.linearCombination_single,one_smul]
    exact congrArg (fun c : ℚ => c * q (Finsupp.single
      (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1)) eq
  | succ k =>
    intro I J L
    obtain ⟨f,hf⟩ := primitive_value (p-p') hp
    refine scalar_cycle (n:=b+k) (q:=b) (p:=k) rfl
      (fun s => f (Finsupp.single (F.comp s) 1))
      (fun s => q (Finsupp.single (G.comp s) 1)) ?_ u hu zu (L p) (L p') ?_
    · intro s hs
      exact on_simplex q hq (G.comp s) (fun t => (mapR _ (hs t)).2)
    · intro s hs R' T
      have e := hf (F.comp (s.comp ⟨_root_.stdSimplex.map R',_root_.stdSimplex.continuous_map R'⟩))
        (fun t => (mapR _ (hs (_root_.stdSimplex.map R' t))).1)
      rw [LinearMap.sub_apply] at e
      simp only [L,Finsupp.linearCombination_single,one_smul]
      rw [← sub_mul]
      exact congrArg (fun c : ℚ => c * q (Finsupp.single
        (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1)) e

set_option maxHeartbeats 2350000 in
lemma zero_right {X Y : Set V} {R : Set E} (F G : C(E,V))
    (mapR : ∀ x∈R, F x∈X ∧ G x∈Y)
    (p : Dual ℚ (Chain a V)) (q : Dual ℚ (Chain b V))
    (hp : ∀ z, ChainIn X z → p (boundary a z)=0)
    (hq : ∀ z, ChainIn Y z → IsCycle z → q z=0)
    (sign : (-1:ℚ)^a=1) (pos : 0 < b)
    (e : d=a+b) (u : Chain d E) (hu : ChainIn R u) (zu : IsCycle u) :
    let I : Fin (a+1) → Fin (d+1) := fun v => ⟨v.val,by omega⟩
    let J : Fin (b+1) → Fin (d+1) := fun v => ⟨a+v.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1)) u=0 := by
  subst d
  cases b with
  | zero => omega
  | succ k =>
    intro I J
    obtain ⟨f,hf⟩ := primitive_value q hq
    refine scalar_right (n:=a+k) (p:=a) (q:=k) (by omega)
      (fun s => p (Finsupp.single (F.comp s) 1))
      (fun s => f (Finsupp.single (G.comp s) 1)) sign ?_ u hu zu _ 0 ?_
    · intro s hs
      exact on_simplex p hp (F.comp s) (fun t => (mapR _ (hs t)).1)
    · intro s hs U T
      have e := hf (G.comp (s.comp ⟨_root_.stdSimplex.map T,_root_.stdSimplex.continuous_map T⟩))
        (fun t => (mapR _ (hs (_root_.stdSimplex.map T t))).2)
      simp only [Finsupp.linearCombination_single,one_smul,LinearMap.zero_apply,sub_zero]
      exact congrArg (fun c : ℚ => p (Finsupp.single
        (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) * c) e

set_option maxHeartbeats 1650000 in
lemma reassoc (p : Dual ℚ (Chain (2*a) V)) (h : Dual ℚ (Chain 2 V))
    (q : Dual ℚ (Chain (2*b) V)) (e : a+b+1=d) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p : Dual ℚ (Chain (2*a) V)) (q : Dual ℚ (Chain (2*b) V)) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  U d (a+1) b (U (a+1) a 1 p h) q =
    U d a (b+1) p (U (b+1) 1 b h q) := by
  intro C W U
  apply Finsupp.lhom_ext
  intro s y
  have a1 : 2*a+2*1=2*(a+1) := by omega
  have b1 : 2*1+2*b=2*(b+1) := by omega
  have d1 : 2*(a+1)+2*b=2*d := by omega
  have d2 : 2*a+2*(b+1)=2*d := by omega
  simp only [U,W,dif_pos a1,dif_pos b1,dif_pos d1,dif_pos d2,
    Finsupp.linearCombination_single,one_smul,ContinuousMap.id_comp,
    smul_eq_mul,one_mul,part_part,comp_def,mul_assoc]
  try simp only [Finsupp.linearCombination_single,one_smul,smul_eq_mul,one_mul,part_part,comp_def,Nat.mul_add,Nat.mul_one,Nat.add_assoc,mul_assoc]
  try rfl

lemma aw_linear_right (h : Dual ℚ (Chain 2 V)) (a : ℕ) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p : Dual ℚ (Chain (2*a) V)) (q : Dual ℚ (Chain (2*b) V)) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∃ L : C a →ₗ[ℚ] C (a+1), ∀ p, L p=U (a+1) a 1 p h := by
  intro C W U
  change ∃ L : Dual ℚ (Chain (2*a) V) →ₗ[ℚ] Dual ℚ (Chain (2*(a+1)) V), ∀ p, L p=U (a+1) a 1 p h
  refine ⟨⟨⟨fun p => U (a+1) a 1 p h,?_⟩,?_⟩,fun _ => rfl⟩
  · intro p q
    apply Finsupp.lhom_ext
    intro s y
    have e (x : Chain (2*a) V) : (p+q) x=p x+q x := rfl
    simp only [e,W,U,dif_pos (show 2*a+2*1=2*(a+1) by omega),LinearMap.add_apply,
      Finsupp.linearCombination_single,add_mul,smul_add]
  · intro z p
    apply Finsupp.lhom_ext
    intro s y
    have e (x : Chain (2*a) V) : (z • p) x=z • p x := rfl
    simp only [e,W,U,dif_pos (show 2*a+2*1=2*(a+1) by omega),LinearMap.smul_apply,
      Finsupp.linearCombination_single,smul_eq_mul,RingHom.id_apply]
    ring

section
variable {C : ℕ → Type} [∀ r, AddCommGroup (C r)] [∀ r, Module ℚ (C r)]

lemma separate {a : ℕ} (B : Submodule ℚ (C a)) (x : C a) (hx : x∉B) :
    ∃ f : Dual ℚ (C a), (∀ y∈B, f y=0) ∧ f x≠0 := by
  by_contra! e
  apply hx
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
  exact fun f hf => e f ((mem_dualAnnihilator _).mp hf)

/-- Find a string with lowest possible initial degree modulo null cochains.
The separator at that degree kills both null cochains and lower images. -/
lemma find_string (Z N : ∀ r, Submodule ℚ (C r)) (L : ∀ r, C r →ₗ[ℚ] C (r+1))
    (hz : ∀ r x, x∈Z r → L r x∈Z (r+1))
    (hn : ∀ r x, x∈N r → L r x∈N (r+1))
    {i j : ℕ} (ij : i ≤ j) (v : C j) (nv : v∉N j)
    (seed : ∃ A : ∀ r, C r, (∀ r ≥ i, A r ∈ Z r ∧ A (r+1)=L r (A r)) ∧ A j-v∈N j) :
    ∃ a ≤ i, ∃ A : ∀ r, C r, (∀ r ≥ a, A r ∈ Z r ∧ A (r+1)=L r (A r)) ∧ A j-v∈N j ∧
    ∃ f : Dual ℚ (C a), (∀ y∈N a, f y=0) ∧
      (∀ r, ∀ e : r+1=a, ∀ y∈Z r, f (e ▸ L r y)=0) ∧ f (A a)≠0 := by
  induction i with
  | zero =>
    obtain ⟨A,hA,hv⟩ := seed
    have non : A 0 ∉ N 0 := by
      intro m
      have yes (r) : A r∈N r := by
        induction r with
        | zero => exact m
        | succ r hr =>
          rw [(hA r (by omega)).2]
          exact hn _ _ hr
      apply nv
      simpa only [sub_sub_cancel] using (N j).sub_mem (yes j) hv
    obtain ⟨f,z,n⟩ := separate (N 0) _ non
    exact ⟨0,le_rfl,A,hA,hv,f,z,fun r e => (by omega : False).elim,n⟩
  | succ i ih =>
    obtain ⟨A,hA,hv⟩ := seed
    let S := N (i+1) ⊔ (Z i).map (L i)
    by_cases m : A (i+1) ∈ S
    · obtain ⟨c,hc,_,⟨y,hy,rfl⟩,eq⟩ := mem_sup.mp m
      let first : ∀ r, C r := Function.update (fun _ => 0) i y
      let B : ∀ r, C r := Nat.rec (motive:=C) (first 0)
        (fun r b => if i ≤ r then L r b else first (r+1))
      have start : B i=y := by
        have step : B i = first i := by
          cases i with
          | zero => rfl
          | succ i =>
            change (if i+1 ≤ i then _ else _) = _
            exact if_neg (by omega)
        rw [step]
        exact Function.update_self _ _ _
      have recur (r) (hr : i ≤ r) : B (r+1)=L r (B r) := by
        change (if i ≤ r then L r (B r) else first (r+1))=_
        exact if_pos hr
      have inside : ∀ r ≥ i, B r∈Z r := by
        intro r hr
        induction r,hr using Nat.le_induction with
        | base => rwa [start]
        | succ t ht h =>
          rw [recur t ht]
          exact hz _ _ h
      have diff : ∀ r ≥ i+1, A r-B r∈N r := by
        intro r hr
        induction r,hr using Nat.le_induction with
        | base =>
          rw [recur i le_rfl,start,← eq,add_sub_cancel_right]
          exact hc
        | succ t ht h =>
          rw [(hA t ht).2,recur t (by omega),← map_sub]
          exact hn _ _ h
      have target : B j-v∈N j := by
        have bd := (N j).sub_mem hv (diff j ij)
        rwa [sub_sub_sub_comm,sub_self,zero_sub,neg_sub] at bd
      obtain ⟨a,ha,rest⟩ := ih (by omega) ⟨B,fun r h => ⟨inside _ h,recur _ h⟩,target⟩
      exact ⟨a,by omega,rest⟩
    · obtain ⟨f,z,n⟩ := separate S _ m
      refine ⟨i+1,le_rfl,A,hA,hv,f,(fun y hy => z _ ((le_sup_left : N (i+1) ≤ S) hy)),?_,n⟩
      intro r e y hy
      cases Nat.succ.inj e
      exact z _ ((le_sup_right : (Z i).map (L i) ≤ S) (show L i y∈(Z i).map (L i) from ⟨y,hy,rfl⟩))
end

lemma congr_left {X Y : Set V} {R : Set E} (F G : C(E,V))
    (mapR : ∀ x∈R, F x∈X ∧ G x∈Y) (u : Chain d E) (hu : ChainIn R u) (zu : IsCycle u) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ a b, ∀ (p p':C a) (q:C b), N X a (p-p') → Z Y b q →
        W F G d a b p q u=W F G d a b p' q u := by
  intro C Z N W U a b p p' q hp hq
  by_cases de : 2*a+2*b=d
  · simp only [W,dif_pos de]
    exact change_left F G mapR p p' q hp hq (by omega) u hu zu
  · simp only [W,dif_neg de]

lemma zero_left (F G : C(E,V)) (u : Chain d E) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ a b, ∀ q:C b, W F G d a b 0 q u=0 := by
  intro C W U a b q
  unfold W
  split
  · simp [C,Finsupp.linearCombination_apply]
  · rfl

lemma congr_right {X Y : Set V} {R : Set E} (F G : C(E,V))
    (mapR : ∀ x∈R, F x∈X ∧ G x∈Y) (u : Chain d E) (hu : ChainIn R u) (zu : IsCycle u) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ a b, 0 < b → ∀ (p:C a) (q:C b), Z X a p → N Y b q →
        W F G d a b p q u=0 := by
  intro C Z N W U a b hb p q hp hq
  by_cases de : 2*a+2*b=d
  · simp only [W,dif_pos de]
    exact zero_right F G mapR p q hp hq (Even.neg_one_pow (even_two_mul a)) (by omega)
      de.symm u hu zu
  · simp only [W,dif_neg de,LinearMap.zero_apply]

set_option maxHeartbeats 1800000 in
lemma lift_string (X : Set V) (h : Dual ℚ (Chain 2 V))
    (hx : ∀ z, ChainIn X z → h (boundary 2 z)=0)
    {i j : ℕ} (ij : i ≤ j) (v : Dual ℚ (Chain (2*j) V)) :
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ¬ N X j v →
  (∃ A : ∀ r, C r, (∀ r ≥ i, Z X r (A r) ∧ A (r+1)=U (r+1) r 1 (A r) h) ∧ N X j (A j-v)) →
  ∃ l ≤ i, ∃ A : ∀ r, C r, (∀ r ≥ l, Z X r (A r) ∧ A (r+1)=U (r+1) r 1 (A r) h) ∧
    N X j (A j-v) ∧ ∃ f : Dual ℚ (C l), (∀ y, N X l y → f y=0) ∧
      (∀ r, r+1=l → ∀ y, Z X r y → f (U l r 1 y h)=0) ∧ f (A l)≠0 := by
  intro C Z N W U nv seed
  let S : ∀ r, Submodule ℚ (C r) := fun r =>
    { carrier := {x | Z X r x}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x y} hx hy z hz => by
        change x _ + y _ = _
        rw [hx z hz,hy z hz,add_zero]
      smul_mem' := fun c x hx z hz => by
        change c • x _ = _
        rw [hx z hz,smul_zero] }
  let T : ∀ r, Submodule ℚ (C r) := fun r =>
    { carrier := {x | N X r x}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {x y} hx hy z hz cz => by
        change x _ + y _ = _
        rw [hx z hz cz,hy z hz cz,add_zero]
      smul_mem' := fun c x hx z hz cz => by
        change c • x _ = _
        rw [hx z hz cz,smul_zero] }
  choose L hL using fun r => aw_linear_right h r
  have step (r) (x) : x∈S r → L r x∈S (r+1) := by
    rw [hL]
    intro z
    exact aw_closed (a:=r) (b:=1) X x h z hx rfl
  have nullstep (r) (x) : x∈T r → L r x∈T (r+1) := by
    rw [hL]
    intro z u hu cu
    have q : N X r (x-0) := by rw [sub_zero]; exact z
    have s := congr_left (X:=X) (Y:=X) (ContinuousMap.id _) (ContinuousMap.id _)
      (fun _ hm => ⟨hm,hm⟩) u hu cu r 1 x 0 h q hx
    exact s.trans (zero_left _ _ _ r 1 h)
  obtain ⟨A',sa,sv⟩ := seed
  obtain ⟨l,hl,A,hA,Av,f,nf,kill,hit⟩ := find_string (C:=C) S T L step nullstep ij v nv
    ⟨A',fun r hr => ⟨(sa r hr).1,((sa r hr).2).trans (hL r _).symm⟩,sv⟩
  refine ⟨l,hl,A,fun r hr => ⟨(hA r hr).1,((hA r hr).2).trans (hL r _)⟩,Av,f,nf,?_,hit⟩
  intro r e y hy
  subst l
  have k := kill r rfl y hy
  change f (L r y)=0 at k
  rw [hL] at k
  exact k

section
variable {U A : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup A] [Module ℚ A]

-- Same evaluation of the front block as in #405525.
lemma pair_test {I : Type} {s : I → U} {t : I → A} (w : I →₀ ℚ)
    (v : Dual ℚ A) (g : Dual ℚ U) :
    g ((Finsupp.linearCombination ℚ
      (fun i => (Dual.eval ℚ A (t i)).smulRight (s i)) w) v) =
    Finsupp.linearCombination ℚ (fun i => v (t i)*g (s i)) w := by
  have dec : (∑ i ∈ w.support, w i • Finsupp.single i (1:ℚ)) = w := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single w
  rw [← dec]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finsupp.linearCombination_single,one_smul,LinearMap.smulRight_apply,Dual.eval_apply,
    smul_eq_mul,one_mul]
end

lemma on_boundaries (X : Set V) (x : Chain d V) (p : Dual ℚ (Chain d V))
    (hp : ∀ z, ChainIn X z → p (boundary d z)=0)
    (hx : x ∈ span ℚ {y : Chain d V | ∃ z, ChainIn X z ∧ boundary d z=y}) :
    p x=0 := by
  change x ∈ LinearMap.ker p
  refine (span_le.mpr ?_ : span ℚ {y : Chain d V | ∃ z, ChainIn X z ∧ boundary d z=y}
    ≤ LinearMap.ker p) hx
  rintro _ ⟨z,hz,rfl⟩
  exact hp z hz


end Route03.WeightedGraph

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1
open OMA.S_wp_hodge_conjecture Function Module Submodule Set Route03.WeightedGraph
open scoped Classical BigOperators


/-- The hard Lefschetz surjectivity from degree 2i to degree 2j. -/
def H1 : Prop :=
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  let V := HSpace n
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let P := {x:V | ∃ z, z≠0 ∧ projPt z=x}
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  ∃ h:C 1, Z P 1 h ∧ (∃ x, ChainIn P x ∧ IsCycle x ∧ h x≠0) ∧
    ∀ v, Z X j v → ∃ A : ∀ r, C r,
      (∀ r ≥ i, Z X r (A r) ∧ A (r+1)=U (r+1) r 1 (A r) h) ∧ N X j (A j-v)

/-- Perfectness in the required degrees on a smooth section, with the
test on the right in the image of a power of the ambient polarization. -/
def H2 : Prop :=
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  let V := HSpace n
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let P := {x:V | ∃ z, z≠0 ∧ projPt z=x}
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  ∀ h:C 1, Z P 1 h → (∃ x, ChainIn P x ∧ IsCycle x ∧ h x≠0) →
  ∃ Y ⊆ X, SmoothProj n (2*i) Y ∧
  ∃ t:Chain (2*(2*i)) V, ChainIn Y t ∧ IsCycle t ∧
   (∀ a ≤ i, ∀ f:Dual ℚ (C a), (∀ p, N X a p → f p=0) →
     ∃ D : ∀ r, C r, (∀ r ≥ a, Z Y r (D r) ∧ D (r+1)=U (r+1) 1 r h (D r)) ∧
       ∀ p, Z X a p → U (2*i) a (2*i-a) p (D (2*i-a)) t=f p) ∧
   ∀ b > i, ∀ q, Z Y b q →
     (∀ a, a+b=2*i → ∀ p, Z X a p → U (2*i) a b p q t=0) → N Y b q

/-- A single lift of the graph of Y in X times Y by the weighted
polarization. The equation tests all exterior products of even cocycles. -/
def H3 : Prop :=
  ∀ i j : ℕ, 0 < i → (j=i+1 ∨ j=i+2) → ∀ n X, SmoothProj n (i+j) X →
  let V := HSpace n
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let P := {x:V | ∃ z, z≠0 ∧ projPt z=x}
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  ∀ h:C 1, Z P 1 h → (∃ x, ChainIn P x ∧ IsCycle x ∧ h x≠0) →
  ∀ Y ⊆ X, SmoothProj n (2*i) Y → ∀ t:Chain (2*(2*i)) V, ChainIn Y t → IsCycle t →
  ∃ R ⊆ X ×ˢ Y, (∃ (N:ℕ) (e:Fin (N+1) ≃ Fin (n+1) × Fin (n+1)),
    SmallSupport N (i+j) ((fun z:V × V => fun r =>
      z.1 ((e r.1).1,(e r.2).1)*z.2 ((e r.1).2,(e r.2).2)) '' R)) ∧
  ∃ w:Chain (2*i+2*j) (V × V), ChainIn R w ∧ IsCycle w ∧
  ∀ a b, a+b=2*i → ∀ (p:C a) (q:C b), Z X a p → Z Y b q →
    let M := W (⟨Prod.fst,continuous_fst⟩:C(V × V,V)) ⟨Prod.snd,continuous_snd⟩ (2*i+2*j)
    let A := U (a+1) a 1 p h
    let B := U (b+1) 1 b h q
    (if j=i+1 then M (a+1) b A q w+2*M a (b+1) p B w
     else M (a+2) b (U (a+2) (a+1) 1 A h) q w+4*M (a+1) (b+1) A B w+
       4*M a (b+2) p (U (b+2) 1 (b+1) h B) w)=U (2*i) a b p q t

set_option maxHeartbeats 6400000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1.H4 := by
  intro hard weak graph
  let C0 := fun n i => Chain (2*i) (HSpace n)
  let B := fun n i (X : Set (HSpace n)) =>
    span ℚ {x : C0 n i | ∃ z, ChainIn X z ∧ boundary (2*i) z=x}
  let cut := fun n m i j (E : Type) [TopologicalSpace E]
      (F : C(E,HSpace n)) (G : C(E,HSpace m)) =>
    let a : Fin (2*j+1) → Fin (2*i+2*j+1) := fun t => ⟨t.val,by omega⟩
    let b : Fin (2*i+1) → Fin (2*i+2*j+1) := fun t => ⟨2*j+t.val,by omega⟩
    Finsupp.linearCombination ℚ (fun s : Simplex (2*i+2*j) E =>
      (Dual.eval ℚ (C0 n j) (Finsupp.single (F.comp
        (s.comp ⟨_root_.stdSimplex.map a,_root_.stdSimplex.continuous_map a⟩)) 1)).smulRight
        (Finsupp.single (G.comp
          (s.comp ⟨_root_.stdSimplex.map b,_root_.stdSimplex.continuous_map b⟩)) (1:ℚ)))
  let cap := fun n => fun i j => cut n n i j (HSpace n) (ContinuousMap.id _) (ContinuousMap.id _)
  let top := fun n i j (X : Set (HSpace n)) (u : Chain (2*i+2*j) (HSpace n)) =>
    ChainIn X u ∧ IsCycle u ∧ ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=u
  intro i j hi gap n X sx u hu Q v hv _ non
  let V := HSpace n
  let C := fun a => Dual ℚ (Chain (2*a) V)
  let Z := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → p (boundary (2*a) z)=0
  let N := fun (X:Set V) a (p:C a) => ∀ z, ChainIn X z → IsCycle z → p z=0
  let W := fun {E:Type} [TopologicalSpace E] (F G:C(E,V)) d a b (p:C a) (q:C b) =>
    if e:2*a+2*b=d then
     let I : Fin (2*a+1) → Fin (d+1) := fun u => ⟨u.val,by omega⟩
     let J : Fin (2*b+1) → Fin (d+1) := fun u => ⟨2*a+u.val,by omega⟩
     Finsupp.linearCombination ℚ (fun s:Simplex d E =>
      p (Finsupp.single (F.comp (s.comp ⟨_root_.stdSimplex.map I,_root_.stdSimplex.continuous_map I⟩)) 1) *
      q (Finsupp.single (G.comp (s.comp ⟨_root_.stdSimplex.map J,_root_.stdSimplex.continuous_map J⟩)) 1))
    else 0
  let U := fun d => W (ContinuousMap.id V) (ContinuousMap.id V) (2*d)
  let P := {x:V | ∃ z, z≠0 ∧ projPt z=x}
  have vx : Z X j v := by
    intro z hz
    exact (mem_dualAnnihilator _).mp hv _ (subset_span ⟨z,hz,rfl⟩)
  have vn : ¬ N X j v := by
    intro nul
    apply non
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro q hq
    have cq : Z X i q := fun z hz =>
      (mem_dualAnnihilator _).mp hq _ (subset_span ⟨z,hz,rfl⟩)
    have q0 := congr_left (X:=X) (Y:=X) (ContinuousMap.id _) (ContinuousMap.id _)
      (fun _ hm => ⟨hm,hm⟩) u hu.1 hu.2.1 j i v 0 q
      (show N X j (v-0) by rwa [sub_zero]) cq
    have eq : W (ContinuousMap.id V) (ContinuousMap.id V) (2*i+2*j) j i v q u=0 :=
      q0.trans (zero_left _ _ _ j i q)
    simp only [W,dif_pos (show 2*j+2*i=2*i+2*j by omega)] at eq
    simp only [cap,cut,pair_test]
    exact eq
  obtain ⟨h,hp,nh,higher⟩ := hard i j hi gap n X sx
  have xp : X ⊆ P := by
    obtain ⟨_,_,desc⟩ := sx.1
    intro x hx
    obtain ⟨w,nw,eq,_⟩ := (desc x).mp hx
    exact ⟨w,nw,eq⟩
  have hx : Z X 1 h := fun z hz => hp _ fun s hs r => xp (hz s hs r)
  obtain ⟨l,hl,A,hA,vA,f,fn,fL,fa⟩ :=
    lift_string X h hx (i:=i) (j:=j) (by omega) v vn (higher v vx)
  obtain ⟨Y,yx,sy,t,yt,ct,represent,detect⟩ := weak i j hi gap n X sx h hp nh
  obtain ⟨D,hD,test⟩ := represent l hl f fn
  have hy : Z Y 1 h := fun z hz => hx _ fun s hs r => yx (hz s hs r)
  let m := 2*i-l
  have lm : l ≤ m := by omega
  have e1 : N Y (m+1) (D (m+1)) := by
    apply detect (m+1) (by omega) _ (hD _ (by omega)).1
    intro a e p cp
    have close : Z X (a+1) (U (a+1) a 1 p h) := aw_closed (a:=a) (b:=1) X p h cp hx rfl
    have num : a+1=l := by omega
    have shift : U (2*i) a (m+1) p (D (m+1)) t =
        U (2*i) (a+1) m (U (a+1) a 1 p h) (D m) t := by
      rw [(hD m lm).2]
      exact (LinearMap.congr_fun (reassoc (a:=a) (b:=m) (d:=2*i) p h (D m) (by omega)) t).symm
    rw [shift]
    rw [num] at close
    rw [num]
    exact (test _ close).trans (fL a num p cp)
  have e2 : N Y (m+2) (D (m+2)) := by
    rw [(hD (m+1) (by omega)).2]
    intro z hz cz
    exact congr_right (X:=Y) (Y:=Y) (ContinuousMap.id _) (ContinuousMap.id _)
      (fun _ hm => ⟨hm,hm⟩) z hz cz 1 (m+1) (by omega) h (D (m+1)) hy e1

  obtain ⟨R,xy,rho,w,wr,cw,weighted⟩ := graph i j hi gap n X sx h hp nh Y yx sy t yt ct
  let F : C(V × V,V) := ⟨Prod.fst,continuous_fst⟩
  let G : C(V × V,V) := ⟨Prod.snd,continuous_snd⟩
  let M := W F G (2*i+2*j)
  let K := fun a b => U (2*i) a b (A a) (D b) t
  let J := fun a b => M a b (A a) (D b) w
  have mapR : ∀ z∈R, F z∈X ∧ G z∈Y := fun _ hz => xy hz
  have good : J j i≠0 := by
    refine along_string i j l hl gap K J ?_ ?_ ?_ ?_
    · exact (test _ (hA _ le_rfl).1).trans_ne fa
    · intro a b ha hb e
      unfold K
      rw [(hA a ha).2,(hD b hb).2]
      exact LinearMap.congr_fun (reassoc (a:=a) (b:=b) (d:=2*i) (A a) h (D b) e) t
    · intro a b ha hb ht _
      have eq : N Y b (D b) := by
        rcases (by omega : b=m+1 ∨ b=m+2) with rfl|rfl
        · exact e1
        · exact e2
      exact congr_right F G mapR w wr cw a b (by omega) (A a) (D b) (hA a ha).1 eq
    · intro a b ha hb e
      have eq := weighted a b e (A a) (D b) (hA a ha).1 (hD b hb).1
      unfold J K
      rw [(hA (a+1) (by omega)).2,(hD (b+1) (by omega)).2,(hA a ha).2,(hD b hb).2]
      exact eq
  have swap : J j i=M j i v (D i) w :=
    congr_left F G mapR w wr cw j i (A j) v (D i) vA (hD i hl).1
  refine ⟨n,Y,sy,R,xy,rho,w,wr,cw,?_⟩
  intro bad
  apply good
  rw [swap]
  have no := on_boundaries Y _ (D i) (hD i hl).1 bad
  simp only [cut,pair_test] at no
  simp only [M,W,dif_pos (show 2*j+2*i=2*i+2*j by omega)]
  exact no


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R1_H4_R1
end
