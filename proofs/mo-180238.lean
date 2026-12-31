import OMAStatements.S_mo_180238
import Mathlib

namespace Smaller

open CategoryTheory

section
variable (S : Type) [CommRing S]
variable (X Y Z : Type) [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [AddCommGroup Z] [Module S Z]

def Van (i : ℕ) : Prop :=
  Subsingleton (Abelian.Ext (ModuleCat.of S X) (ModuleCat.of S S) i)

def Seq : Prop :=
  ∃ (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z),
    Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g

def GoodSeq : Prop :=
  ∃ (f : X →ₗ[S] Y) (g : Y →ₗ[S] Z),
    Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g ∧
    ∀ l : X →ₗ[S] S, ∃ m : Y →ₗ[S] S, m.comp f = l

end

section
variable {S : Type} [CommRing S]
variable {X Y Z : Type} [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [AddCommGroup Z] [Module S Z] {i : ℕ}
theorem GoodSeq.seq (h : GoodSeq S X Y Z) : Seq S X Y Z := by
  obtain ⟨f,g,hf,hg,he,_⟩ := h
  exact ⟨f,g,hf,hg,he⟩

open CategoryTheory.Abelian

theorem Seq.mid (h : Seq S X Y Z) (hx : Van S X i) (hz : Van S Z i) :
    Van S Y i := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C he hf hg
  change Subsingleton (Ext C.X₁ (ModuleCat.of S S) i) at hx
  change Subsingleton (Ext C.X₃ (ModuleCat.of S S) i) at hz
  change Subsingleton (Ext C.X₂ (ModuleCat.of S S) i)
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₂ hc (ModuleCat.of S S) a (hx.elim _ _)
  rw [← hb, hz.elim b 0, Ext.comp_zero]

theorem Seq.step (h : Seq S X Y Z) (hx : Van S X i) (hy : Van S Y (i+1)) :
    Van S Z (i+1) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C he hf hg
  change Subsingleton (Ext C.X₁ (ModuleCat.of S S) i) at hx
  change Subsingleton (Ext C.X₂ (ModuleCat.of S S) (i+1)) at hy
  change Subsingleton (Ext C.X₃ (ModuleCat.of S S) (i+1))
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₃ hc (ModuleCat.of S S) a
    (hy.elim _ _) (add_comm 1 i)
  rw [← hb, hx.elim b 0, Ext.comp_zero]

theorem GoodSeq.one (h : GoodSeq S X Y Z) (hy : Van S Y 1) :
    Van S Z 1 := by
  obtain ⟨f,g,hf,hg,he,extn⟩ := h
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C he hf hg
  change Subsingleton (Ext C.X₂ (ModuleCat.of S S) 1) at hy
  change Subsingleton (Ext C.X₃ (ModuleCat.of S S) 1)
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨b,hb⟩ := Ext.contravariant_sequence_exact₃ hc (ModuleCat.of S S) a
    (hy.elim _ _) (add_zero 1)
  obtain ⟨l,hl⟩ := extn (Ext.homEquiv₀ b).hom
  have hmap : C.f ≫ ModuleCat.ofHom l = Ext.homEquiv₀ b := by
    change ModuleCat.ofHom (l.comp f) = _
    rw [hl]
    rfl
  have eq : (Ext.mk₀ C.f).comp (Ext.mk₀ (ModuleCat.ofHom l)) (zero_add 0) = b := by
    rw [Ext.mk₀_comp_mk₀, hmap, Ext.mk₀_homEquiv₀_apply]
  rw [← hb, ← eq]
  exact hc.extClass_comp_assoc _

theorem vanPair (hx : Van S X i) : Van S (X × X) i := by
  have h : Seq S X (X × X) X := by
    refine ⟨LinearMap.inl S X X, LinearMap.snd S X X, ?_, ?_, ?_⟩
    · exact fun a b e => congrArg Prod.fst e
    · exact fun a => ⟨(0,a),rfl⟩
    · rintro ⟨a,b⟩
      simp [eq_comm]
  exact h.mid hx hx

theorem vanSelf (S : Type) [CommRing S] (n : ℕ) : Van S S (n+1) := by
  exact Ext.subsingleton_of_projective (ModuleCat.of S S) (ModuleCat.of S S) n

end

structure System (S : Type) [CommRing S] where
  M : Ideal S
  N : Ideal S
  L : Ideal S
  K : Ideal S
  I : Ideal S
  U : Submodule S (M × M)
  V : Submodule S (M × M)
  km : GoodSeq S K S M
  in' : GoodSeq S I S N
  mln : Seq S M L N
  lkn : Seq S L K N
  liu : Seq S L I U
  vmu : GoodSeq S V (M × M) U
  umv : GoodSeq S U (M × M) V
  gen : ∃ f : M, (∀ b : M, ∃ r : S, r • f = b) ∧
    (∀ r : S, r • f = 0 ↔ r ∈ K) ∧ (∀ b : S, (∀ r ∈ K, r * b = 0) → b ∈ M)
  fin : Finite M
  nz : Nontrivial M

variable {S : Type} [CommRing S]
theorem System.vanish (D : System S) (n : ℕ) :
    Van S D.M (n+1) ∧ Van S D.N (n+1) ∧ Van S D.U (n+1) ∧ Van S D.V (n+1) ∧
    Van S D.L (n+1) ∧ Van S D.K (n+1) ∧ Van S D.I (n+1) := by
  induction n with
  | zero =>
    have m := D.km.one (vanSelf S 0)
    have n := D.in'.one (vanSelf S 0)
    have u := D.vmu.one (vanPair m)
    have v := D.umv.one (vanPair m)
    have l := D.mln.mid m n
    exact ⟨m,n,u,v,l,D.lkn.mid l n,D.liu.mid l u⟩
  | succ i ih =>
    obtain ⟨_,_,hu,hv,_,hk,hi⟩ := ih
    have m := D.km.seq.step hk (vanSelf S (i+1))
    have n := D.in'.seq.step hi (vanSelf S (i+1))
    have u := D.vmu.seq.step hv (vanPair m)
    have v := D.umv.seq.step hu (vanPair m)
    have l := D.mln.mid m n
    exact ⟨m,n,u,v,l,D.lkn.mid l n,D.liu.mid l u⟩

theorem System.dual (D : System S) :
    GoodSeq S D.K S (Module.Dual S D.M) ∧
      Function.Bijective (Module.Dual.eval S D.M) := by
  obtain ⟨f,gen,ann,mem⟩ := D.gen
  let j : Module.Dual S D.M := D.M.subtype
  have hj (r : S) (hr : r ∈ D.K) : r • j = 0 := by
    apply LinearMap.ext
    intro b
    obtain ⟨s,rfl⟩ := gen b
    change r • j (s • f) = 0
    rw [map_smul,smul_comm r s,← map_smul,(ann r).mpr hr,map_zero,smul_zero]
  have hjgen (l : Module.Dual S D.M) : ∃ s : S, s • j = l := by
    have hl : l f ∈ D.M := by
      apply mem
      intro r hr
      change r • l f = 0
      rw [← map_smul,(ann r).mpr hr,map_zero]
    obtain ⟨s,hs⟩ := gen ⟨l f,hl⟩
    have eq : (s • j) f = l f := congrArg Subtype.val hs
    refine ⟨s,?_⟩
    apply LinearMap.ext
    intro b
    obtain ⟨r,rfl⟩ := gen b
    rw [map_smul,eq,map_smul]
  let p : Module.Dual S D.M →ₗ[S] D.M :=
    { toFun := fun l => ⟨l f,mem _ (fun r hr => by
        change r • l f = 0
        rw [← map_smul,(ann r).mpr hr,map_zero])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp : Function.Bijective p := by
    constructor
    · intro l l' h
      have eq : l f = l' f := congrArg Subtype.val h
      apply LinearMap.ext
      intro b
      obtain ⟨r,rfl⟩ := gen b
      rw [map_smul,eq,map_smul]
    · intro b
      obtain ⟨r,rfl⟩ := gen b
      exact ⟨r • j,Subtype.ext rfl⟩
  constructor
  · let e := (LinearEquiv.ofBijective p hp).symm
    obtain ⟨a,b,ha,hb,he,hg⟩ := D.km
    refine ⟨a,e.toLinearMap.comp b,ha,e.surjective.comp hb,?_,hg⟩
    intro r
    change e (b r) = 0 ↔ _
    rw [← he r,← map_zero e,e.injective.eq_iff]
  · constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun l : Module.Dual S (Module.Dual S D.M) => l j) h)
    · intro l
      have hl : l j ∈ D.M := by
        apply mem
        intro r hr
        change r • l j = 0
        rw [← map_smul,hj r hr,map_zero]
      refine ⟨⟨l j,hl⟩,?_⟩
      apply LinearMap.ext
      intro φ
      obtain ⟨r,rfl⟩ := hjgen φ
      rw [map_smul,map_smul]
      rfl

theorem System.total (D : System S) :
    OMA.S_mo_180238.IsTotallyReflexive S D.M := by
  obtain ⟨h,e⟩ := D.dual
  refine ⟨?_,?_,e⟩
  · rintro (_ | n) hi
    · omega
    exact (D.vanish n).1
  · rintro (_ | _ | n) hi
    · omega
    · exact h.one (vanSelf S 0)
    exact h.seq.step (D.vanish n).2.2.2.2.2.1 (vanSelf S (n+1))

theorem finiteDimZero (M : Ideal S) [Finite M] [Nontrivial M] [Module.Finite S M] :
    Module.supportDim S M = 0 := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  have hn : Nontrivial (S ⧸ Module.annihilator S M) :=
    Ideal.Quotient.nontrivial_iff.mpr fun e =>
      not_subsingleton M (Module.annihilator_eq_top_iff.mp e)
  have hf : Finite (S ⧸ Module.annihilator S M) := by
    have eq : Module.annihilator S M = LinearMap.ker (LinearMap.lsmul S M) := by
      ext r
      exact Module.mem_annihilator_iff_lsmul_eq_zero
    rw [eq]
    have : Finite (M →ₗ[S] M) :=
      Finite.of_injective (fun l : M →ₗ[S] M => (l : M → M)) (fun _ _ h =>
        LinearMap.ext (congrFun h))
    exact Finite.of_injective _ (LinearMap.lsmul S M).quotKerEquivRange.injective
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
  exact (isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mp
    (show IsArtinianRing (S ⧸ Module.annihilator S M) from isArtinian_of_finite)).2

theorem System.refute [IsNoetherianRing S] [IsLocalRing S] (D : System S)
    (hd : 0 < ringKrullDim S) : ¬ (type_of% @OMA.S_mo_180238.main) := by
  have := D.fin
  have := D.nz
  intro h
  exact hd.ne ((finiteDimZero D.M).symm.trans (h S D.M D.total))

def mat (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module S M]
    (a b c d : S) : M × M →ₗ[S] M × M where
  toFun v := (a • v.1 + b • v.2, c • v.1 + d • v.2)
  map_add' := by intros; ext <;> simp [smul_add, add_add_add_comm]
  map_smul' := by
    intro r v
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add] <;>
      exact congrArg₂ (· + ·) (smul_comm _ r _) (smul_comm _ r _)

structure Frame (S : Type) [CommRing S] where
  f : S
  e : S
  u : S
  x : S
  z : S
  y : S
  w : S
  L : Ideal S
  K : Ideal S
  I : Ideal S
  M : Ideal S
  N : Ideal S
  lm : ∀ r, r ∈ L ↔ ∃ a b, r = a * e + b * f
  km : ∀ r, r ∈ K ↔ ∃ a, r - a * u ∈ L
  im' : ∀ r, r ∈ I ↔ ∃ a b, r - (a * x + b * z) ∈ L
  mm : ∀ r, r ∈ M ↔ ∃ a, r = a * f
  nm : ∀ r, r ∈ N ↔ ∃ a, r = a * (u * e)
  annF : ∀ r, r * f = 0 ↔ r ∈ K
  annUE : ∀ r, r * (u * e) = 0 ↔ r ∈ I
  annL : ∀ r, r * e = 0 ∧ r * f = 0 ↔ r ∈ L
  annK : ∀ r, (∀ a ∈ K, a * r = 0) ↔ r ∈ M
  annI : ∀ r, (∀ a ∈ I, a * r = 0) ↔ r ∈ N
  xe : x * e = y * f
  ze : z * e = w * f
  xw : x * w = z * y
  ab : Function.Exact (mat S M x z y w) (mat S M w (-z) (-y) x)
  ba : Function.Exact (mat S M w (-z) (-y) x) (mat S M x z y w)
  fin : Finite M
  nz : Nontrivial M
namespace Frame

variable (D : Frame S)

theorem fM : D.f ∈ D.M := (D.mm _).mpr ⟨1,(one_mul _).symm⟩

theorem eL : D.e ∈ D.L := (D.lm _).mpr ⟨1,0,by simp⟩

theorem fL : D.f ∈ D.L := (D.lm _).mpr ⟨0,1,by simp⟩

theorem subK : D.L ≤ D.K := fun a h => (D.km _).mpr ⟨0,by simpa using h⟩

theorem subI : D.L ≤ D.I := fun a h => (D.im' _).mpr ⟨0,0,by simpa using h⟩

theorem uK : D.u ∈ D.K := (D.km _).mpr ⟨1,by simp⟩

theorem xI : D.x ∈ D.I := (D.im' _).mpr ⟨1,0,by simp⟩

theorem zI : D.z ∈ D.I := (D.im' _).mpr ⟨0,1,by simp⟩

theorem mix {r s : S} (hr : r ∈ D.K) (hs : s ∈ D.I) : r*s ∈ D.L := by
  refine (D.annL _).mp ⟨?_,by rw [mul_comm r, mul_assoc, (D.annF _).mpr hr, mul_zero]⟩
  obtain ⟨a,ha⟩ := (D.km _).mp hr
  have he := ((D.annL _).mpr ha).1
  have hu := (D.annUE _).mpr hs
  linear_combination s * he + a * hu

theorem ie {s : S} (hs : s ∈ D.I) : s * D.e ∈ D.M := by
  apply (D.annK _).mp
  intro r hr
  rw [← mul_assoc]
  exact ((D.annL _).mpr (D.mix hr hs)).1

theorem ku {s : S} (hs : s ∈ D.L) : s * D.u ∈ D.N := by
  apply (D.annI _).mp
  intro r hr
  obtain ⟨a,b,eq⟩ := (D.lm _).mp hs
  obtain ⟨he,hf⟩ := (D.annL _).mpr (D.mix D.uK hr)
  rw [eq]
  linear_combination a * he + b * hf

theorem genM (m : D.M) : ∃ a : S, a • (⟨D.f,D.fM⟩ : D.M) = m := by
  obtain ⟨a,h⟩ := (D.mm _).mp m.property
  exact ⟨a,Subtype.ext h.symm⟩

theorem dualPair {a b c d p q : S}
    (ex : Function.Exact (mat S D.M d (-b) (-c) a) (mat S D.M a b c d))
    (hp : p ∈ D.M) (hq : q ∈ D.M) (h₁ : d*p-c*q = 0) (h₂ : a*q-b*p = 0) :
    ∃ r s : S, p = a*(r*D.f)+c*(s*D.f) ∧ q = b*(r*D.f)+d*(s*D.f) := by
  let P : D.M := ⟨p,hp⟩
  let Q : D.M := ⟨q,hq⟩
  have eq : mat S D.M a b c d (-Q,P) = 0 := by
    apply Prod.ext <;> apply Subtype.ext
    · change a * (-q) + b * p = 0
      linear_combination -h₂
    · change c * (-q) + d * p = 0
      linear_combination h₁
  obtain ⟨⟨v,t⟩,h⟩ := (ex _).mp eq
  obtain ⟨i,rfl⟩ := D.genM v
  obtain ⟨j,rfl⟩ := D.genM t
  have e₁ := congrArg (fun v : D.M × D.M => (v.1 : S)) h
  have e₂ := congrArg (fun v : D.M × D.M => (v.2 : S)) h
  change d * (i*D.f) + -b * (j*D.f) = -q at e₁
  change -c * (i*D.f) + a * (j*D.f) = p at e₂
  refine ⟨j,-i,?_,?_⟩
  · linear_combination -e₂
  · linear_combination e₁

theorem matrixSeq {a b c d : S}
    (ab : Function.Exact (mat S D.M a b c d) (mat S D.M d (-b) (-c) a))
    (ba : Function.Exact (mat S D.M d (-b) (-c) a) (mat S D.M a b c d)) :
    GoodSeq S (LinearMap.range (mat S D.M d (-b) (-c) a)) (D.M × D.M)
      (LinearMap.range (mat S D.M a b c d)) := by
  let A := mat S D.M a b c d
  let B := mat S D.M d (-b) (-c) a
  refine ⟨(LinearMap.range B).subtype,A.rangeRestrict,
    (LinearMap.range B).injective_subtype,A.surjective_rangeRestrict,?_,?_⟩
  · intro t
    constructor
    · intro h
      have e : A t = 0 := congrArg Subtype.val h
      exact ⟨⟨t,(ba t).mp e⟩,rfl⟩
    · rintro ⟨v,rfl⟩
      exact Subtype.ext ((ba _).mpr v.property)
  intro l
  let g := l.comp B.rangeRestrict
  let F : D.M := ⟨D.f,D.fM⟩
  let p := g (F,0)
  let q := g (0,F)
  have gm (v : D.M × D.M) : g v ∈ D.M := by
    apply (D.annK _).mp
    intro t ht
    change t • g v = 0
    have ez (b : D.M) : t • b = 0 := Subtype.ext (((D.annK _).mpr b.property) t ht)
    rw [← map_smul,show t • v = (0 : D.M × D.M) from Prod.ext (ez _) (ez _),map_zero]
  have gA (v : D.M × D.M) : g (A v) = 0 := by
    have h : B.rangeRestrict (A v) = 0 := Subtype.ext (ab.apply_apply_eq_zero v)
    exact (congrArg l h).trans (map_zero l)
  have h₁ : a*p+c*q=0 := by
    have eq : A (F,0) = a • (F,(0 : D.M)) + c • ((0 : D.M),F) := by
      ext <;> simp [A,mat]
    simpa only [eq,map_add,map_smul,smul_eq_mul] using gA (F,0)
  have h₂ : b*p+d*q=0 := by
    have eq : A (0,F) = b • (F,(0 : D.M)) + d • ((0 : D.M),F) := by
      ext <;> simp [A,mat]
    simpa only [eq,map_add,map_smul,smul_eq_mul] using gA (0,F)
  have ab' : Function.Exact (mat S D.M a (- -b) (- -c) d) B := by
    simpa only [neg_neg] using ab
  obtain ⟨r,s,ep,eq⟩ := D.dualPair ab' (gm (F,0)) (gm (0,F))
    (by change a*p- -c*q=0; linear_combination h₁)
    (by change d*q- -b*p=0; linear_combination h₂)
  let m : D.M × D.M →ₗ[S] S := (r • D.M.subtype).coprod (s • D.M.subtype)
  have t₁ : m (B (F,0)) = g (F,0) := by
    change r*(d*D.f + -b*0) + s*(-c*D.f+a*0) = p
    change p = d*(r*D.f)+ -c*(s*D.f) at ep
    linear_combination -ep
  have t₂ : m (B (0,F)) = g (0,F) := by
    change r*(d*0 + -b*D.f) + s*(-c*0+a*D.f) = q
    change q = -b*(r*D.f)+a*(s*D.f) at eq
    linear_combination -eq
  refine ⟨m,?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨⟨v₁,v₂⟩,rfl⟩ := B.surjective_rangeRestrict v
  obtain ⟨i,rfl⟩ := D.genM v₁
  obtain ⟨j,rfl⟩ := D.genM v₂
  change m (B (i • F,j • F)) = g (i • F,j • F)
  rw [show (i • F,j • F) = i • (F,(0 : D.M)) + j • ((0 : D.M),F) by ext <;> simp]
  simp only [map_add,map_smul,t₁,t₂]

theorem matrices :
    let U := LinearMap.range (mat S D.M D.x D.z D.y D.w)
    let V := LinearMap.range (mat S D.M D.w (-D.z) (-D.y) D.x)
    GoodSeq S V (D.M × D.M) U ∧ GoodSeq S U (D.M × D.M) V := by
  refine ⟨D.matrixSeq D.ab D.ba,?_⟩
  have h := D.matrixSeq (a := D.w) (b := -D.z) (c := -D.y) (d := D.x)
    (by simpa using D.ba) (by simpa using D.ab)
  rw [neg_neg,neg_neg] at h
  exact h

theorem idealSeq {J P Q : Ideal S} {a : S} (hle : J ≤ P)
    (hm : ∀ s ∈ P, s*a ∈ Q) (hk : ∀ s ∈ P, s*a=0 ↔ s ∈ J)
    (ho : ∀ t ∈ Q, ∃ r ∈ P, r*a = t) : Seq S J P Q := by
  let g : P →ₗ[S] Q := ((LinearMap.mulRight S a).comp P.subtype).codRestrict Q
    fun r => hm _ r.property
  refine ⟨Submodule.inclusion hle,g,Submodule.inclusion_injective hle,?_,?_⟩
  · intro t
    obtain ⟨r,h,e⟩ := ho _ t.property
    exact ⟨⟨r,h⟩,Subtype.ext e⟩
  · intro r
    constructor
    · intro e
      exact ⟨⟨r,(hk _ r.property).mp (congrArg Subtype.val e)⟩,rfl⟩
    · rintro ⟨t,rfl⟩
      exact Subtype.ext ((hk _ (hle t.property)).mpr t.property)

theorem firstRow : Seq S D.M D.L D.N := by
  refine idealSeq (a := D.u) ?_ (fun _ => D.ku) ?_ ?_
  · intro r hr
    obtain ⟨a,rfl⟩ := (D.mm _).mp hr
    exact D.L.mul_mem_left _ D.fL
  · intro r hr
    constructor
    · intro h
      apply (D.annK _).mp
      intro t ht
      obtain ⟨a,ha⟩ := (D.km _).mp ht
      obtain ⟨b,c,eq⟩ := (D.lm _).mp ha
      obtain ⟨he,hf⟩ := (D.annL _).mpr hr
      linear_combination r * eq + a * h + b * he + c * hf
    · intro h
      rw [mul_comm]
      exact (D.annK _).mpr h _ D.uK
  · intro t ht
    obtain ⟨a,rfl⟩ := (D.nm _).mp ht
    exact ⟨a*D.e,D.L.mul_mem_left _ D.eL,by ring⟩

theorem secondRow : Seq S D.L D.K D.N := by
  refine idealSeq (a := D.e) D.subK ?_ ?_ ?_
  · intro r hr
    obtain ⟨a,ha⟩ := (D.km _).mp hr
    have he := ((D.annL _).mpr ha).1
    exact (D.nm _).mpr ⟨a,by linear_combination he⟩
  · intro r hr
    exact ⟨fun h => (D.annL _).mp ⟨h,(D.annF _).mpr hr⟩,fun h => ((D.annL _).mpr h).1⟩
  · intro t ht
    obtain ⟨a,rfl⟩ := (D.nm _).mp ht
    exact ⟨a*D.u,D.K.mul_mem_left _ D.uK,mul_assoc _ _ _⟩

theorem thirdRow :
    Seq S D.L D.I (LinearMap.range (mat S D.M D.x D.z D.y D.w)) := by
  let A := mat S D.M D.x D.z D.y D.w
  let g₁ : D.I →ₗ[S] D.M := ((LinearMap.mulRight S D.f).comp D.I.subtype).codRestrict
    D.M (fun r => D.M.mul_mem_left r D.fM)
  let g₂ : D.I →ₗ[S] D.M := ((LinearMap.mulRight S D.e).comp D.I.subtype).codRestrict
    D.M (fun r => D.ie r.property)
  let g := g₁.prod g₂
  have hg (r : D.I) (a b : S) (h : (r : S) - (a * D.x + b * D.z) ∈ D.L) :
      A (a • (⟨D.f,D.fM⟩ : D.M), b • (⟨D.f,D.fM⟩ : D.M)) = g r := by
    obtain ⟨he,hf⟩ := (D.annL _).mpr h
    apply Prod.ext <;> apply Subtype.ext
    · change D.x*(a*D.f)+D.z*(b*D.f) = (r:S)*D.f
      linear_combination -hf
    · change D.y*(a*D.f)+D.w*(b*D.f) = (r:S)*D.e
      linear_combination -he - a*D.xe - b*D.ze
  have hm (r : D.I) : g r ∈ LinearMap.range A := by
    obtain ⟨a,b,h⟩ := (D.im' _).mp r.property
    exact ⟨_,hg r a b h⟩
  refine ⟨Submodule.inclusion D.subI,g.codRestrict _ hm,Submodule.inclusion_injective D.subI,?_,?_⟩
  · rintro ⟨_,⟨v,t⟩,rfl⟩
    obtain ⟨a,rfl⟩ := D.genM v
    obtain ⟨b,rfl⟩ := D.genM t
    let r : D.I := ⟨a*D.x+b*D.z,D.I.add_mem (D.I.mul_mem_left _ D.xI)
      (D.I.mul_mem_left _ D.zI)⟩
    exact ⟨r,Subtype.ext (hg r a b (by simp [r])).symm⟩
  · intro r
    constructor
    · intro h
      have e : g r = 0 := congrArg Subtype.val h
      have hr := (D.annL r).mp ⟨congrArg (fun p : D.M × D.M => (p.2:S)) e,
        congrArg (fun p : D.M × D.M => (p.1:S)) e⟩
      exact ⟨⟨r,hr⟩,rfl⟩
    · rintro ⟨s,rfl⟩
      obtain ⟨he,hf⟩ := (D.annL _).mpr s.property
      exact Subtype.ext (Prod.ext (Subtype.ext hf) (Subtype.ext he))

theorem rows :
    Seq S D.M D.L D.N ∧ Seq S D.L D.K D.N ∧
      Seq S D.L D.I (LinearMap.range (mat S D.M D.x D.z D.y D.w)) :=
  ⟨D.firstRow,D.secondRow,D.thirdRow⟩

theorem clearL {P : Ideal S} (hle : D.L ≤ P) (l : P →ₗ[S] S) :
    ∃ (b : S) (g : P →ₗ[S] S), (∀ a : P, (a : S) ∈ D.L → g a = 0) ∧
      ∀ a : P, l a = g a + b * a := by
  let F : P := ⟨D.f,hle D.fL⟩
  let E : P := ⟨D.e,hle D.eL⟩
  have hf : l F ∈ D.M := by
    apply (D.annK _).mp
    intro t ht
    change t • l F = 0
    rw [← map_smul,show t • F = 0 from Subtype.ext ((D.annF _).mpr ht),map_zero]
  obtain ⟨r,hr⟩ := (D.mm _).mp hf
  let h := l - r • P.subtype
  have hf' : h F = 0 := sub_eq_zero.mpr hr
  have he : h E ∈ D.N := by
    apply (D.annI _).mp
    intro t ht
    obtain ⟨a,ha⟩ := (D.mm _).mp (D.ie ht)
    change t • h E = 0
    rw [← map_smul,show t • E = a • F from Subtype.ext ha,map_smul,hf',smul_zero]
  obtain ⟨s,hs⟩ := (D.nm _).mp he
  let g := h - (s*D.u) • P.subtype
  have ge : g E = 0 := sub_eq_zero.mpr (hs.trans (mul_assoc _ _ _).symm)
  have gf : g F = 0 := by
    change h F - (s*D.u)*D.f = 0
    rw [hf',mul_assoc,(D.annF _).mpr D.uK,mul_zero,sub_zero]
  refine ⟨r+s*D.u,g,?_,?_⟩
  · intro a ha
    obtain ⟨i,j,e⟩ := (D.lm _).mp ha
    rw [show a = i • E + j • F from Subtype.ext e,map_add,map_smul,map_smul,ge,gf]
    simp
  · intro a
    change l a = l a - r * a - (s*D.u)*a + (r+s*D.u)*a
    ring

theorem genSeq {P Q : Ideal S} {t : S} (ht : ∀ a, a*t = 0 ↔ a ∈ P)
    (hq : ∀ a, a ∈ Q ↔ ∃ b, a = b*t)
    (he : ∀ l : P →ₗ[S] S, ∃ b : S, ∀ a : P, l a = b * a) :
    GoodSeq S P S Q := by
  let g : S →ₗ[S] Q := (LinearMap.mulRight S t).codRestrict Q fun r =>
    (hq _).mpr ⟨r,rfl⟩
  refine ⟨P.subtype,g,P.injective_subtype,?_,?_,?_⟩
  · intro a
    obtain ⟨r,h⟩ := (hq _).mp a.property
    exact ⟨r,Subtype.ext h.symm⟩
  · intro a
    constructor
    · intro h
      exact ⟨⟨a,(ht _).mp (congrArg Subtype.val h)⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact Subtype.ext ((ht _).mpr a.property)
  · intro l
    obtain ⟨b,hb⟩ := he l
    exact ⟨LinearMap.mulLeft S b,LinearMap.ext fun a => (hb a).symm⟩

theorem coverK : GoodSeq S D.K S D.M := by
  apply genSeq D.annF D.mm
  intro l
  obtain ⟨b,g,hg,hl⟩ := D.clearL D.subK l
  let U : D.K := ⟨D.u,D.uK⟩
  have hu : g U ∈ D.N := by
    apply (D.annI _).mp
    intro t ht
    change t • g U = 0
    rw [← map_smul]
    apply hg
    change t * D.u ∈ D.L
    rw [mul_comm]
    exact D.mix D.uK ht
  obtain ⟨c,hc⟩ := (D.nm _).mp hu
  refine ⟨c*D.e+b,?_⟩
  intro a
  obtain ⟨s,hs⟩ := (D.km _).mp a.property
  have eq := hg (a - s • U) hs
  rw [map_sub,map_smul,smul_eq_mul,hc] at eq
  have he := ((D.annL _).mpr hs).1
  rw [hl]
  linear_combination eq - c * he

theorem coverI : GoodSeq S D.I S D.N := by
  apply genSeq D.annUE D.nm
  intro l
  obtain ⟨b,g,hg,hl⟩ := D.clearL D.subI l
  let X : D.I := ⟨D.x,D.xI⟩
  let Z : D.I := ⟨D.z,D.zI⟩
  have gm (a : D.I) : g a ∈ D.M := by
    apply (D.annK _).mp
    intro t ht
    change t • g a = 0
    rw [← map_smul]
    exact hg _ (D.mix ht a.property)
  have h₁ : D.w * g X - D.y * g Z = 0 := by
    have e : D.w • X = D.y • Z := by
      apply Subtype.ext
      change D.w*D.x = D.y*D.z
      rw [mul_comm,D.xw,mul_comm]
    exact sub_eq_zero.mpr ((map_smul g _ _).symm.trans ((congrArg g e).trans (map_smul g _ _)))
  have h₂ : D.x * g Z - D.z * g X = 0 := by
    have e : D.x • Z = D.z • X := Subtype.ext (mul_comm D.x D.z)
    exact sub_eq_zero.mpr ((map_smul g _ _).symm.trans ((congrArg g e).trans (map_smul g _ _)))
  obtain ⟨r,s,rx,rz⟩ := D.dualPair D.ba (gm X) (gm Z) h₁ h₂
  refine ⟨r*D.f+s*D.e+b,?_⟩
  intro a
  obtain ⟨i,j,h⟩ := (D.im' _).mp a.property
  have eq := hg (a - (i • X + j • Z)) h
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,rx,rz] at eq
  obtain ⟨he,hf⟩ := (D.annL _).mpr h
  rw [hl]
  linear_combination eq - r*hf - s*he - s*i*D.xe - s*j*D.ze

include D in
theorem system : Nonempty (System S) := by
  obtain ⟨p,q,r⟩ := D.rows
  obtain ⟨v,t⟩ := D.matrices
  refine ⟨⟨D.M,D.N,D.L,D.K,D.I,_,_,D.coverK,D.coverI,p,q,r,v,t,?_,D.fin,D.nz⟩⟩
  refine ⟨⟨D.f,D.fM⟩,D.genM,?_,fun b => (D.annK b).mp⟩
  intro a
  exact ⟨fun h => (D.annF _).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((D.annF _).mpr h)⟩

end Frame
structure Lifted (R E : Type) [CommRing R] [CommRing E] where
  p : R →+* E
  onto : Function.Surjective p
  u : R
  x : R
  z : R
  y : R
  w : R
  ker : ∀ a, p a = 0 ↔ ∃ b, a = b * u
  ann : ∀ a, a * u = 0 ↔ ∃ r s, a = x * r + z * s
  row : ∀ r s, x * r + z * s = 0 ↔ (p r, p s) ∈
    LinearMap.range (mat E E (p w) (-p z) (-p y) (p x))
  ab : Function.Exact (mat E E (p x) (p z) (p y) (p w))
    (mat E E (p w) (-p z) (-p y) (p x))
  ba : Function.Exact (mat E E (p w) (-p z) (-p y) (p x))
    (mat E E (p x) (p z) (p y) (p w))

def HasLift : Prop :=
  ∃ (R E : Type) (_ : CommRing R) (_ : CommRing E) (_ : IsNoetherianRing R)
    (_ : IsLocalRing R) (_ : Finite E) (_ : Nontrivial E),
    0 < ringKrullDim R ∧ Nonempty (Lifted R E)

def HasFrame : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S) (_ : IsLocalRing S),
    0 < ringKrullDim S ∧ Nonempty (Frame S)
section
variable {R E : Type} [CommRing R] [CommRing E]

structure Expansion (D : Lifted R E) (S : Type) [CommRing S] where
  i : R →+* S
  p : S →+* R
  pi' : ∀ a, p (i a) = a
  e : S
  f : S
  pe : p e = 0
  pf : p f = 0
  lm : ∀ a, p a = 0 ↔ ∃ r s, a = r * e + s * f
  rel : ∀ a b : S, a*e + b*f = 0 ↔
    ∃ r s, p a = D.x*r + D.z*s ∧ D.p (p b + D.y*r + D.w*s) = 0

namespace Lifted

variable (D : Lifted R E)

def relSpace : Submodule R (R × R) where
  carrier := {a | ∃ r s, a.1 = D.x*r + D.z*s ∧ D.p (a.2 + D.y*r + D.w*s) = 0}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro a b ⟨r,s,hr,hs⟩ ⟨t,u,ht,hu⟩
    refine ⟨r+t,s+u,?_,?_⟩
    · rw [Prod.fst_add,hr,ht]
      ring
    · rw [Prod.snd_add,show a.2 + b.2 + D.y*(r+t) + D.w*(s+u) =
        (a.2+D.y*r+D.w*s)+(b.2+D.y*t+D.w*u) by ring,map_add,hs,hu,add_zero]
  smul_mem' := by
    rintro c a ⟨r,s,hr,hs⟩
    refine ⟨c*r,c*s,?_,?_⟩
    · rw [Prod.smul_fst,smul_eq_mul,hr]
      ring
    · rw [Prod.smul_snd,smul_eq_mul,show c*a.2 + D.y*(c*r) + D.w*(c*s) =
        c*(a.2+D.y*r+D.w*s) by ring,map_mul,hs,mul_zero]

open TrivSqZeroExt

theorem expandAux [IsNoetherianRing R] [IsLocalRing R] (d : 0 < ringKrullDim R)
    {W : Type} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (q : R × R →ₗ[R] W) (hq : Function.Surjective q)
    (hk : ∀ a, q a = 0 ↔ a ∈ D.relSpace) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T),
      0 < ringKrullDim T ∧ Nonempty (Expansion D T) := by
  let : Module Rᵐᵒᵖ W := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R W := ⟨fun _ _ => rfl⟩
  let T := TrivSqZeroExt R W
  let i : R →+* T := inlHom R W
  let p : T →+* R := (fstHom R R W).toRingHom
  have pi' : ∀ a, p (i a) = a := fun _ => rfl
  have onto : Function.Surjective p := fun a => ⟨i a,rfl⟩
  have : IsLocalRing T := by
    refine { isUnit_or_isUnit_of_add_one := ?_ }
    intro a b hab
    rw [isUnit_iff_isUnit_fst,isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one ((map_add p a b).symm.trans
      ((congrArg p hab).trans (map_one p)))
  let l : R × W →ₗ[R] T :=
    { toFun := fun a => (a.1,a.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite R T := Module.Finite.of_surjective l (fun a => ⟨(a.fst,a.snd),rfl⟩)
  have : IsNoetherianRing T := IsNoetherianRing.of_finite R T
  let e : T := inr (q (1,0))
  let f : T := inr (q (0,1))
  have lin (a b : T) : a*e+b*f = inr (q (p a,p b)) := by
    have eq : (p a,p b) = p a • ((1,0) : R × R) + p b • ((0,1) : R × R) := by
      ext <;> simp
    rw [eq,map_add,map_smul,map_smul]
    apply TrivSqZeroExt.ext
    · change p a * 0 + p b * 0 = 0
      simp
    · change (p a • q (1,0) + (0 : R) • a.snd) + (p b • q (0,1) + (0 : R) • b.snd) =
        p a • q (1,0) + p b • q (0,1)
      simp
  refine ⟨T, inferInstance, inferInstance, inferInstance,
    lt_of_lt_of_le d (ringKrullDim_le_of_surjective p onto),
    ⟨⟨i,p,pi',e,f,rfl,rfl,?_,?_⟩⟩⟩
  · intro a
    constructor
    · intro ha
      obtain ⟨⟨r,s⟩,h⟩ := hq a.snd
      refine ⟨i r,i s,?_⟩
      rw [lin,pi',pi']
      exact TrivSqZeroExt.ext ha h.symm
    · rintro ⟨r,s,rfl⟩
      rw [lin]
      rfl
  · intro a b
    rw [lin]
    have eq : (inr (q (p a,p b)) : T) = 0 ↔ q (p a,p b) = 0 := by
      exact ⟨fun h => congrArg TrivSqZeroExt.snd h, fun h => by rw [h,inr_zero]⟩
    rw [eq]
    exact hk _

theorem expand [IsNoetherianRing R] [IsLocalRing R] (d : 0 < ringKrullDim R) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T),
      0 < ringKrullDim T ∧ Nonempty (Expansion D T) := by
  exact D.expandAux d D.relSpace.mkQ D.relSpace.mkQ_surjective
    (fun a => Submodule.Quotient.mk_eq_zero D.relSpace)

end Lifted
namespace Expansion

variable {D : Lifted R E} (T : Expansion D S)

def q : S →+* E := D.p.comp T.p

theorem qi (r : R) : T.q (T.i r) = D.p r := by
  change D.p (T.p (T.i r)) = _
  rw [T.pi']

theorem onto : Function.Surjective T.q := by
  intro b
  obtain ⟨r,rfl⟩ := D.onto b
  exact ⟨T.i r,T.qi r⟩

theorem fzero (b : S) : b*T.f = 0 ↔ T.q b = 0 := by
  have hz := T.rel 0 b
  rw [zero_mul,zero_add] at hz
  rw [hz]
  constructor
  · rintro ⟨r,s,h,e⟩
    rw [map_zero] at h
    have hs := (D.row _ _).mp h.symm
    have hh := (D.ba _).mpr hs
    have hz : D.p D.y * D.p r + D.p D.w * D.p s = 0 :=
      congrArg Prod.snd hh
    rw [map_add,map_add,map_mul,map_mul,add_assoc,hz,add_zero] at e
    exact e
  · intro h
    exact ⟨0,0,by simp,by simpa using (show D.p (T.p b) = 0 from h)⟩

theorem xe : T.i D.x * T.e = T.i D.y * T.f := by
  have h := (T.rel (T.i D.x) (-T.i D.y)).mpr ⟨1,0,by simp [T.pi'],by simp [T.pi']⟩
  rwa [neg_mul,← sub_eq_add_neg,sub_eq_zero] at h

theorem ze : T.i D.z * T.e = T.i D.w * T.f := by
  have h := (T.rel (T.i D.z) (-T.i D.w)).mpr ⟨0,1,by simp [T.pi'],by simp [T.pi']⟩
  rwa [neg_mul,← sub_eq_add_neg,sub_eq_zero] at h

theorem both (a : S) : a*T.e=0 ∧ a*T.f=0 ↔ T.p a=0 := by
  constructor
  · rintro ⟨he,hf⟩
    obtain ⟨r,s,ha,hy⟩ := (T.rel a 0).mp (by simp [he])
    have hx := (T.fzero _).mp hf
    change D.p (T.p a) = 0 at hx
    rw [ha,map_add,map_mul,map_mul] at hx
    rw [map_zero,zero_add,map_add,map_mul,map_mul] at hy
    exact ha.trans ((D.row _ _).mpr ((D.ba _).mp (Prod.ext hx hy)))
  · intro h
    have hz : a*T.e+0*T.f=0 := (T.rel _ _).mpr ⟨0,0,by simp [h],by simp⟩
    exact ⟨by simpa using hz,(T.fzero _).mpr (by change D.p (T.p a)=0; rw [h,map_zero])⟩

theorem pu : T.q (T.i D.u)=0 := by
  rw [T.qi,D.ker]
  exact ⟨1,(one_mul _).symm⟩

theorem ue (a : S) : a * (T.i D.u * T.e) = 0 ↔ T.p a * D.u = 0 := by
  have hf : a*T.i D.u*T.f = 0 := (T.fzero _).mpr (by rw [map_mul,T.pu,mul_zero])
  have eq := T.both (a*T.i D.u)
  rw [and_iff_left hf,map_mul,T.pi'] at eq
  rw [← mul_assoc]
  exact eq

theorem km (r : S) : T.q r = 0 ↔ ∃ a, T.p (r-a*T.i D.u) = 0 := by
  change D.p (T.p r) = 0 ↔ _
  simp only [D.ker,map_sub,map_mul,T.pi',sub_eq_zero]
  exact ⟨fun ⟨b,e⟩ => ⟨T.i b,by rw [T.pi',e]⟩,fun ⟨a,e⟩ => ⟨T.p a,e⟩⟩

theorem im (r : S) :
    T.p r * D.u = 0 ↔ ∃ a b, T.p (r-(a*T.i D.x+b*T.i D.z)) = 0 := by
  simp only [D.ann,map_sub,map_add,map_mul,T.pi',sub_eq_zero]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨T.i a,T.i b,by rw [T.pi',T.pi',h,mul_comm D.x,mul_comm D.z]⟩
  · rintro ⟨a,b,h⟩
    exact ⟨T.p a,T.p b,by rw [h,mul_comm D.x,mul_comm D.z]⟩

theorem annK (r : S) :
    (∀ a, T.q a=0 → a*r=0) ↔ ∃ s, r=s*T.f := by
  constructor
  · intro h
    have hp := (T.both r).mp ⟨by rw [mul_comm]; exact h _ (by simp [q,T.pe]),
      by rw [mul_comm]; exact h _ (by simp [q,T.pf])⟩
    obtain ⟨a,b,hr⟩ := (T.lm _).mp hp
    have hu := h _ T.pu
    have hf := (T.fzero _).mpr T.pu
    have ha : a*(T.i D.u*T.e)=0 := by
      rw [hr] at hu
      linear_combination hu - b*hf
    obtain ⟨i,j,hij⟩ := (T.im a).mp ((T.ue _).mp ha)
    have he := ((T.both _).mpr hij).1
    refine ⟨i*T.i D.y + j*T.i D.w + b,?_⟩
    rw [hr]
    linear_combination he + i*T.xe + j*T.ze
  · rintro ⟨s,rfl⟩ a ha
    rw [mul_left_comm,(T.fzero _).mpr ha,mul_zero]

theorem annI (r : S) :
    (∀ a, T.p a * D.u=0 → a*r=0) ↔ ∃ s, r=s*(T.i D.u*T.e) := by
  constructor
  · intro h
    have hp := (T.both r).mp ⟨by rw [mul_comm]; exact h _ (by simp [T.pe]),
      by rw [mul_comm]; exact h _ (by simp [T.pf])⟩
    obtain ⟨a,b,hr⟩ := (T.lm _).mp hp
    have hx := h (T.i D.x) (by rw [T.pi',D.ann]; exact ⟨1,0,by simp⟩)
    have hz := h (T.i D.z) (by rw [T.pi',D.ann]; exact ⟨0,1,by simp⟩)
    rw [hr] at hx hz
    have h₁ := (T.fzero (T.i D.y*a+T.i D.x*b)).mp (by linear_combination hx - a*T.xe)
    have h₂ := (T.fzero (T.i D.w*a+T.i D.z*b)).mp (by linear_combination hz - a*T.ze)
    rw [map_add,map_mul,map_mul,T.qi,T.qi] at h₁ h₂
    have eq : mat E E (D.p D.w) (-D.p D.z) (-D.p D.y) (D.p D.x) (T.q a,-T.q b) = 0 := by
      apply Prod.ext
      · change D.p D.w*T.q a + -D.p D.z * -T.q b = 0
        linear_combination h₂
      · change -D.p D.y*T.q a + D.p D.x * -T.q b = 0
        linear_combination -h₁
    obtain ⟨⟨i,j⟩,hij⟩ := (D.ab _).mp eq
    obtain ⟨c,rfl⟩ := T.onto i
    obtain ⟨d,rfl⟩ := T.onto j
    have e₁ : D.p D.x*T.q c + D.p D.z*T.q d = T.q a := congrArg Prod.fst hij
    have e₂ : D.p D.y*T.q c + D.p D.w*T.q d = -T.q b := congrArg Prod.snd hij
    obtain ⟨s,hs⟩ := (T.km (a-(T.i D.x*c+T.i D.z*d))).mp (by
      rw [map_sub,map_add,map_mul,map_mul,T.qi,T.qi,e₁,sub_self])
    have hf := (T.fzero (b+(T.i D.y*c+T.i D.w*d))).mpr (by
      rw [map_add,map_add,map_mul,map_mul,T.qi,T.qi,e₂,add_neg_cancel])
    have he := ((T.both _).mpr hs).1
    refine ⟨s,?_⟩
    rw [hr]
    linear_combination he + hf + c*T.xe + d*T.ze
  · rintro ⟨s,rfl⟩ a ha
    rw [mul_left_comm,(T.ue _).mpr ha,mul_zero]
def M := Ideal.span ({T.f} : Set S)

theorem mm (r : S) : r ∈ T.M ↔ ∃ a : S, r = a*T.f := by
  rw [M,Ideal.mem_span_singleton']
  exact exists_congr fun _ => eq_comm

theorem exactM {a b c d k l m n : S}
    (h : Function.Exact (mat E E (T.q a) (T.q b) (T.q c) (T.q d))
      (mat E E (T.q k) (T.q l) (T.q m) (T.q n))) :
    Function.Exact (mat S T.M a b c d) (mat S T.M k l m n) := by
  rintro ⟨⟨r,hr⟩,⟨s,hs⟩⟩
  obtain ⟨i,rfl⟩ := (T.mm _).mp hr
  obtain ⟨j,rfl⟩ := (T.mm _).mp hs
  have z (x y u v : S) : x*(u*T.f)+y*(v*T.f)=0 ↔ T.q x*T.q u + T.q y*T.q v = 0 := by
    rw [← mul_assoc,← mul_assoc,← add_mul,T.fzero,map_add,map_mul,map_mul]
  have eq (x y u v t : S) :
      x*(u*T.f)+y*(v*T.f)=t*T.f ↔ T.q x*T.q u + T.q y*T.q v = T.q t := by
    rw [← mul_assoc,← mul_assoc,← add_mul,← sub_eq_zero,← sub_mul,T.fzero,
      map_sub,map_add,map_mul,map_mul,sub_eq_zero]
  constructor
  · intro he
    have hz : mat E E (T.q k) (T.q l) (T.q m) (T.q n) (T.q i,T.q j) = 0 :=
      Prod.ext ((z k l i j).mp (congrArg (fun p : T.M × T.M => (p.1:S)) he))
        ((z m n i j).mp (congrArg (fun p : T.M × T.M => (p.2:S)) he))
    obtain ⟨⟨t,u⟩,hv⟩ := (h _).mp hz
    obtain ⟨v,rfl⟩ := T.onto t
    obtain ⟨w,rfl⟩ := T.onto u
    exact ⟨(⟨v*T.f,(T.mm _).mpr ⟨v,rfl⟩⟩,⟨w*T.f,(T.mm _).mpr ⟨w,rfl⟩⟩),
      Prod.ext (Subtype.ext ((eq a b v w i).mpr (congrArg Prod.fst hv)))
        (Subtype.ext ((eq c d v w j).mpr (congrArg Prod.snd hv)))⟩
  · rintro ⟨⟨⟨v,hv⟩,⟨w,hw⟩⟩,ht⟩
    obtain ⟨t,rfl⟩ := (T.mm _).mp hv
    obtain ⟨u,rfl⟩ := (T.mm _).mp hw
    have hz := (h (T.q i,T.q j)).mpr ⟨(T.q t,T.q u),Prod.ext
      ((eq a b t u i).mp (congrArg (fun p : T.M × T.M => (p.1:S)) ht))
      ((eq c d t u j).mp (congrArg (fun p : T.M × T.M => (p.2:S)) ht))⟩
    exact Prod.ext (Subtype.ext ((z k l i j).mpr (congrArg Prod.fst hz)))
      (Subtype.ext ((z m n i j).mpr (congrArg Prod.snd hz)))

theorem mnz [Nontrivial E] : Nontrivial T.M := by
  refine ⟨⟨⟨1*T.f,(T.mm _).mpr ⟨1,rfl⟩⟩,0,?_⟩⟩
  intro h
  exact one_ne_zero ((map_one T.q).symm.trans ((T.fzero 1).mp (congrArg Subtype.val h)))

theorem mfin [Finite E] : Finite T.M := by
  classical
  choose c hc using T.onto
  let g : E → T.M := fun b => ⟨c b*T.f,(T.mm _).mpr ⟨_,rfl⟩⟩
  apply Finite.of_surjective g
  intro b
  obtain ⟨a,h⟩ := (T.mm _).mp b.property
  refine ⟨T.q a,Subtype.ext ?_⟩
  change c (T.q a)*T.f = (b : S)
  rw [h,← sub_eq_zero,← sub_mul,T.fzero,map_sub,hc,sub_self]

include T in
theorem frame [Finite E] [Nontrivial E] : Nonempty (Frame S) := by
  let I := LinearMap.ker (LinearMap.mulRight S (T.i D.u*T.e))
  let N := Ideal.span ({T.i D.u*T.e} : Set S)
  have hi (r : S) : r ∈ I ↔ T.p r * D.u=0 := T.ue r
  have hn (r : S) : r ∈ N ↔ ∃ a : S, r = a*(T.i D.u*T.e) := by
    dsimp only [N]
    rw [Ideal.mem_span_singleton']
    exact exists_congr fun _ => eq_comm
  refine ⟨{
    f := T.f, e := T.e, u := T.i D.u
    x := T.i D.x, z := T.i D.z, y := T.i D.y, w := T.i D.w
    L := RingHom.ker T.p, K := RingHom.ker T.q, I := I, M := T.M, N := N
    lm := T.lm, km := T.km, im' := fun r => (hi r).trans (T.im r)
    mm := T.mm, nm := hn
    annF := T.fzero, annUE := fun _ => Iff.rfl, annL := T.both
    annK := fun r => (T.annK r).trans (T.mm r).symm
    annI := ?_, xe := T.xe, ze := T.ze, xw := ?_
    ab := ?_, ba := ?_, fin := T.mfin, nz := T.mnz }⟩
  · intro r
    simp only [hi,hn,T.annI]
  · rw [← map_mul,← map_mul]
    apply congrArg T.i
    have hr : D.x * D.w + D.z * -D.y = 0 := (D.row _ _).mpr
      ⟨(1,0),by ext <;> simp [mat]⟩
    linear_combination hr
  · apply T.exactM
    simp only [map_neg,T.qi]
    exact D.ab
  · apply T.exactM
    simp only [map_neg,T.qi]
    exact D.ba

end Expansion
end

theorem idealize (h : HasLift) : HasFrame := by
  obtain ⟨R,E,r,e,n,l,fe,ne,d,⟨D⟩⟩ := h
  obtain ⟨T,t,nt,lt,dt,⟨P⟩⟩ := D.expand d
  exact ⟨T,t,nt,lt,dt,P.frame⟩

abbrev BitK := ZMod 2
abbrev Five := Fin 5 → BitK

structure Surface (C F : Type) [CommRing C] [CommRing F] where
  eps : C →+* BitK
  c : F →+* C
  b : F →+ BitK
  v : F →+ Five
  encode : Function.Bijective (fun a => (c a, b a, v a))
  bmul : ∀ a d, b (a*d) = eps (c a) * b d + eps (c d) * b a
  vmul : ∀ a d, v (a*d) = eps (c a) • v d + eps (c d) • v a

structure Port {C F : Type} [CommRing C] [CommRing F] (D : Surface C F)
    (Z : Type) [CommRing Z] where
  p : Z →+* F
  onto : Function.Surjective p
  j : C × Five →+ Z
  inj : Function.Injective j
  zero : ∀ a, p (j a) = 0
  mul : ∀ r a, r * j a = j (D.c (p r) * a.1, D.eps (D.c (p r)) • a.2)

structure Block {C F : Type} [CommRing C] [CommRing F] (D : Surface C F)
    (Z E : Type) [CommRing Z] [CommRing E] extends Port D Z where
  q : Z →+* E
  surj : Function.Surjective q
  x : Z
  z : Z
  y : Z
  w : Z
  ker : ∀ a, q a = 0 ↔ ∃ b, j b = a
  pair : ∀ a, p a = 0 ↔ ∃ r s, a = x * r + z * s
  row : ∀ r s, x * r + z * s = 0 ↔ (q r, q s) ∈
    LinearMap.range (mat E E (q w) (-q z) (-q y) (q x))
  ab : Function.Exact (mat E E (q x) (q z) (q y) (q w))
    (mat E E (q w) (-q z) (-q y) (q x))
  ba : Function.Exact (mat E E (q w) (-q z) (-q y) (q x))
    (mat E E (q x) (q z) (q y) (q w))

structure Axis {C F : Type} [CommRing C] [CommRing F] (D : Surface C F)
    (H : Type) [CommRing H] extends Port D H where
  t : H
  ker : ∀ a, p a = 0 ↔ ∃ b, a = b * t
  ann : ∀ a, a * t = 0 ↔ ∃ b, j b = a
  pos : 0 < ringKrullDim H

def HasBlock : Prop :=
  ∃ (C F Z E : Type) (_ : CommRing C) (_ : CommRing F) (_ : CommRing Z) (_ : CommRing E)
    (_ : Finite C) (_ : IsLocalRing C) (_ : Finite Z) (_ : IsLocalRing Z)
    (_ : Finite E) (_ : Nontrivial E) (D : Surface C F), Nonempty (Block D Z E)

def HasAxis : Prop :=
  ∀ {C F : Type} [CommRing C] [CommRing F] [Finite C] [IsLocalRing C] (D : Surface C F),
    ∃ (H : Type) (_ : CommRing H) (_ : IsLocalRing H) (_ : IsNoetherianRing H),
    Nonempty (Axis D H)
section
variable {Z H F : Type} [CommRing Z] [CommRing H] [CommRing F]

theorem fiberNoeth [Finite Z] [IsNoetherianRing H] (f : Z →+* F) (g : H →+* F)
    (hf : Function.Surjective f) : IsNoetherianRing (f.pullback g) := by
  let p := f.pullbackSnd g
  constructor
  intro I
  have hp : Function.Surjective p := RingHom.surjective_pullbackSnd_of_surjective f g hf
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (IsNoetherian.noetherian _) ?_ hp
  let J := I ⊓ RingHom.ker p
  have hfin : Finite J := by
    refine Finite.of_injective (fun a : J => (a.val.val.1 : Z)) ?_
    intro a b e
    have ea : a.val.val.2 = 0 := a.property.2
    have eb : b.val.val.2 = 0 := b.property.2
    exact Subtype.ext (Subtype.ext (Prod.ext e (ea.trans eb.symm)))
  have hj : IsNoetherian (f.pullback g) J := isNoetherian_of_finite _ J
  exact (Submodule.fg_top J).mp (hj.noetherian _)

theorem quotientPos (J : Ideal Z) (h : ∀ z ∈ J, z*z = 0)
    (hd : 0 < ringKrullDim Z) : 0 < ringKrullDim (Z ⧸ J) := by
  rw [ringKrullDim_quotient]
  have hp (p : PrimeSpectrum Z) : p ∈ PrimeSpectrum.zeroLocus (J : Set Z) := by
    apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    intro r hr
    apply p.isPrime.mem_of_pow_mem 2
    rw [pow_two,h r hr]
    exact p.asIdeal.zero_mem
  exact lt_of_lt_of_le hd (Order.krullDim_le_of_strictMono
    (fun p : PrimeSpectrum Z => (⟨p,hp p⟩ : PrimeSpectrum.zeroLocus (J : Set Z)))
    (fun _ _ he => he))

end

namespace Block
variable {C F Z E H : Type} [CommRing C] [CommRing F] [CommRing Z] [CommRing E] [CommRing H]
    {D : Surface C F} (P : Block D Z E) (A : Axis D H)

abbrev T := P.p.pullback A.p

abbrev fst := P.p.pullbackFst A.p

abbrev snd := P.p.pullbackSnd A.p

theorem fp (r : P.T A) : P.p (P.fst A r) = A.p (P.snd A r) := r.property

theorem ontoZ : Function.Surjective (P.fst A) :=
  RingHom.surjective_pullbackFst_of_surjective _ _ A.onto

theorem ontoH : Function.Surjective (P.snd A) :=
  RingHom.surjective_pullbackSnd_of_surjective _ _ P.onto

def graph : Ideal (P.T A) where
  carrier := {r | ∃ b, P.fst A r = P.j b ∧ P.snd A r = A.j b}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨a+b,by rw [map_add,ha,hb,map_add],by rw [map_add,ha',hb',map_add]⟩
  smul_mem' := by
    rintro x y ⟨a,ha,ha'⟩
    refine ⟨(D.c (A.p (P.snd A x))*a.1, D.eps (D.c (A.p (P.snd A x))) • a.2),?_,?_⟩
    · rw [smul_eq_mul,map_mul,ha,P.mul,P.fp]
    · rw [smul_eq_mul,map_mul,ha',A.mul]

theorem prod_ext {a b : P.T A} (h : P.fst A a = P.fst A b)
    (h' : P.snd A a = P.snd A b) : a = b := Subtype.ext (Prod.ext h h')

theorem square (r : P.T A) (hr : r ∈ P.graph A) : r*r = 0 := by
  obtain ⟨b,h,h'⟩ := hr
  apply P.prod_ext A
  · rw [map_mul,h,P.mul,P.zero]
    simp
    exact map_zero P.j
  · rw [map_mul,h',A.mul,A.zero]
    simp
    exact map_zero A.j

abbrev projectQ := Ideal.Quotient.mk (P.graph A)

def proj : (P.T A ⧸ P.graph A) →+* E :=
  Ideal.Quotient.lift (P.graph A) (P.q.comp (P.fst A)) (by
    rintro r ⟨a,e,_⟩
    exact (P.ker _).mpr ⟨a,e.symm⟩)

theorem pr (r : P.T A) : P.proj A (P.projectQ A r) = P.q (P.fst A r) := rfl

theorem trivial (r : P.T A) :
    P.projectQ A r = 0 ↔ ∃ b, P.fst A r = P.j b ∧ P.snd A r = A.j b :=
  Ideal.Quotient.eq_zero_iff_mem

def t0 : P.T A := ⟨(0,A.t),(map_zero P.p).trans ((A.ker _).mpr ⟨1,(one_mul _).symm⟩).symm⟩

def x0 : P.T A :=
  ⟨(P.x,0),((P.pair _).mpr ⟨1,0,by simp⟩).trans (map_zero A.p).symm⟩

def z0 : P.T A :=
  ⟨(P.z,0),((P.pair _).mpr ⟨0,1,by simp⟩).trans (map_zero A.p).symm⟩

theorem ontoQ : Function.Surjective (P.projectQ A) := Ideal.Quotient.mk_surjective

theorem kernel (a : P.T A ⧸ P.graph A) :
    P.proj A a = 0 ↔ ∃ b, a = b * P.projectQ A (P.t0 A) := by
  obtain ⟨r,rfl⟩ := P.ontoQ A a
  rw [P.pr A,P.ker]
  constructor
  · rintro ⟨b,h⟩
    have ht := P.fp A r
    rw [← h,P.zero] at ht
    obtain ⟨v,hv⟩ := (A.ker (P.snd A r - A.j b)).mp (by rw [map_sub,← ht,A.zero,sub_zero])
    obtain ⟨s,hs⟩ := P.ontoH A v
    refine ⟨P.projectQ A s,?_⟩
    rw [← map_mul,← sub_eq_zero,← map_sub,P.trivial]
    refine ⟨b,?_,?_⟩
    · rw [map_sub,map_mul,show P.fst A (P.t0 A) = 0 from rfl,mul_zero,sub_zero,h]
    · rw [map_sub,map_mul,hs,show P.snd A (P.t0 A) = A.t from rfl,← hv,sub_sub_cancel]
  · rintro ⟨b,h⟩
    apply (P.ker _).mp
    rw [← P.pr A,h,map_mul,P.pr,show P.fst A (P.t0 A) = 0 from rfl,map_zero,mul_zero]

theorem annT (r : P.T A) :
    P.projectQ A r * P.projectQ A (P.t0 A) = 0 ↔ ∃ b, A.j b = P.snd A r := by
  rw [← map_mul,P.trivial,← A.ann]
  simp only [map_mul,show P.fst A (P.t0 A)=0 from rfl,
    show P.snd A (P.t0 A)=A.t from rfl,mul_zero]
  constructor
  · rintro ⟨b,h,h'⟩
    have e : b = 0 := P.inj (h.symm.trans (map_zero _).symm)
    rwa [e,map_zero] at h'
  · intro h
    exact ⟨0,(map_zero _).symm,h.trans (map_zero _).symm⟩

theorem liftedRow (r s : P.T A) :
    P.projectQ A (P.x0 A) * P.projectQ A r + P.projectQ A (P.z0 A) * P.projectQ A s = 0 ↔
      P.x * P.fst A r + P.z * P.fst A s = 0 := by
  rw [← map_mul,← map_mul,← map_add,P.trivial]
  simp only [map_add,map_mul,show P.fst A (P.x0 A) = P.x from rfl,
    show P.fst A (P.z0 A) = P.z from rfl,show P.snd A (P.x0 A) = 0 from rfl,
    show P.snd A (P.z0 A) = 0 from rfl,zero_mul,zero_add]
  constructor
  · rintro ⟨b,h,h'⟩
    have e : b = 0 := A.inj (h'.symm.trans (map_zero _).symm)
    rwa [e,map_zero] at h
  · intro h
    exact ⟨0,h.trans (map_zero _).symm,(map_zero _).symm⟩

theorem ann (a : P.T A ⧸ P.graph A) :
    a * P.projectQ A (P.t0 A) = 0 ↔
      ∃ r s, a = P.projectQ A (P.x0 A) * r + P.projectQ A (P.z0 A) * s := by
  obtain ⟨v,rfl⟩ := P.ontoQ A a
  rw [P.annT]
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,j,e⟩ := (P.pair (P.fst A v - P.j b)).mp (by
      rw [map_sub,P.zero,P.fp,← hb,A.zero,sub_zero])
    obtain ⟨r,hr⟩ := P.ontoZ A i
    obtain ⟨s,hs⟩ := P.ontoZ A j
    refine ⟨P.projectQ A r,P.projectQ A s,?_⟩
    rw [← map_mul,← map_mul,← map_add,← sub_eq_zero,← map_sub,P.trivial]
    refine ⟨b,?_,?_⟩
    · rw [map_sub,map_add,map_mul,map_mul,hr,hs,show P.fst A (P.x0 A) = P.x from rfl,
        show P.fst A (P.z0 A) = P.z from rfl,← e,sub_sub_cancel]
    · rw [map_sub,map_add,map_mul,map_mul,show P.snd A (P.x0 A) = 0 from rfl,
        show P.snd A (P.z0 A) = 0 from rfl,zero_mul,zero_mul,add_zero,sub_zero,hb]
  · rintro ⟨r,s,h⟩
    rw [← P.annT,h,add_mul,mul_right_comm _ r,mul_right_comm _ s]
    have hx := (P.annT A (P.x0 A)).mpr ⟨0,map_zero A.j⟩
    have hz := (P.annT A (P.z0 A)).mpr ⟨0,map_zero A.j⟩
    rw [hx,hz,zero_mul,zero_mul,add_zero]

theorem lifted : Nonempty (Lifted (P.T A ⧸ P.graph A) E) := by
  obtain ⟨y,hy⟩ := P.ontoZ A P.y
  obtain ⟨w,hw⟩ := P.ontoZ A P.w
  have hx : P.proj A (P.projectQ A (P.x0 A)) = P.q P.x := rfl
  have hz : P.proj A (P.projectQ A (P.z0 A)) = P.q P.z := rfl
  have hy' : P.proj A (P.projectQ A y) = P.q P.y := congrArg P.q hy
  have hw' : P.proj A (P.projectQ A w) = P.q P.w := congrArg P.q hw
  refine ⟨⟨P.proj A,?_,P.projectQ A (P.t0 A),P.projectQ A (P.x0 A),P.projectQ A (P.z0 A),
    P.projectQ A y,P.projectQ A w,P.kernel A,P.ann A,?_,?_,?_⟩⟩
  · intro r
    obtain ⟨a,rfl⟩ := P.surj r
    obtain ⟨b,rfl⟩ := P.ontoZ A a
    exact ⟨P.projectQ A b,rfl⟩
  · intro r s
    obtain ⟨r,rfl⟩ := P.ontoQ A r
    obtain ⟨s,rfl⟩ := P.ontoQ A s
    rw [P.liftedRow,hw',hz,hy',hx]
    exact P.row _ _
  · rw [hx,hz,hy',hw']
    exact P.ab
  · rw [hx,hz,hy',hw']
    exact P.ba

end Block

theorem patch (h : HasBlock) (a : HasAxis) : HasLift := by
  obtain ⟨C,F,Z,E,rc,rf,rz,re,fc,lc,fz,lz,fe,ne,D,⟨P⟩⟩ := h
  obtain ⟨H,rh,lh,nh,⟨A⟩⟩ := a D
  have : Nontrivial F := D.c.domain_nontrivial
  have : IsLocalHom A.p := IsLocalHom.of_surjective _ A.onto
  have : IsLocalRing (P.T A) := RingHom.isLocalRing_pullback P.p A.p
  have : IsNoetherianRing (P.T A) := fiberNoeth P.p A.p P.onto
  have hd := quotientPos (P.graph A) (P.square A)
    (lt_of_lt_of_le A.pos (ringKrullDim_le_of_surjective _ (P.ontoH A)))
  have : Nontrivial (P.T A ⧸ P.graph A) := (P.proj A).domain_nontrivial
  have : IsLocalRing (P.T A ⧸ P.graph A) :=
    IsLocalRing.of_surjective' (P.projectQ A) (P.ontoQ A)
  exact ⟨P.T A ⧸ P.graph A,E,inferInstance,re,inferInstance,inferInstance,fe,ne,hd,P.lifted A⟩

noncomputable section
namespace Tube

variable {C F : Type} [CommRing C] [CommRing F]

def Jet (_ : C →+* BitK) := C × C × C × Five × Five

namespace Jet

variable {ε : C →+* BitK}

instance [Finite C] : Finite (Jet ε) := inferInstanceAs (Finite (C × C × C × Five × Five))

instance : AddCommGroup (Jet ε) :=
  inferInstanceAs (AddCommGroup (C × C × C × Five × Five))

def make (a b c : C) (r s : Five) : Jet ε := (a,b,c,r,s)

def a (x : Jet ε) : C := x.1
def b (x : Jet ε) : C := x.2.1
def c (x : Jet ε) : C := x.2.2.1
def r (x : Jet ε) : Five := x.2.2.2.1
def s (x : Jet ε) : Five := x.2.2.2.2

theorem ext {x y : Jet ε} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c)
    (hr : x.r = y.r) (hs : x.s = y.s) : x = y :=
  Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext hr hs)))

@[simp] theorem a_mk (a b c : C) (r s : Five) :
    (make (ε := ε) a b c r s).a = a := rfl
@[simp] theorem b_mk (a b c : C) (r s : Five) :
    (make (ε := ε) a b c r s).b = b := rfl
@[simp] theorem c_mk (a b c : C) (r s : Five) :
    (make (ε := ε) a b c r s).c = c := rfl
@[simp] theorem r_mk (a b c : C) (r s : Five) :
    (make (ε := ε) a b c r s).r = r := rfl
@[simp] theorem s_mk (a b c : C) (r s : Five) :
    (make (ε := ε) a b c r s).s = s := rfl

instance : One (Jet ε) := ⟨make 1 0 0 0 0⟩

instance : Mul (Jet ε) where
  mul x y := make (x.a*y.a) (x.a*y.b+x.b*y.a) (x.a*y.c+x.b*y.b+x.c*y.a)
    (ε x.a • y.r + ε y.a • x.r)
    (ε x.a • y.s + ε x.b • y.r + ε y.a • x.s + ε y.b • x.r)

@[simp] theorem a_zero : (0 : Jet ε).a = 0 := rfl
@[simp] theorem a_one : (1 : Jet ε).a = 1 := rfl
@[simp] theorem a_add (x y : Jet ε) : (x+y : Jet ε).a = x.a + y.a := rfl
@[simp] theorem a_mul (x y : Jet ε) : (x*y : Jet ε).a = x.a*y.a := rfl
@[simp] theorem b_zero : (0 : Jet ε).b = 0 := rfl
@[simp] theorem b_one : (1 : Jet ε).b = 0 := rfl
@[simp] theorem b_add (x y : Jet ε) : (x+y : Jet ε).b = x.b + y.b := rfl
@[simp] theorem b_mul (x y : Jet ε) : (x*y : Jet ε).b = x.a*y.b+x.b*y.a := rfl
@[simp] theorem c_zero : (0 : Jet ε).c = 0 := rfl
@[simp] theorem c_one : (1 : Jet ε).c = 0 := rfl
@[simp] theorem c_add (x y : Jet ε) : (x+y : Jet ε).c = x.c + y.c := rfl
@[simp] theorem c_mul (x y : Jet ε) : (x*y : Jet ε).c = x.a*y.c+x.b*y.b+x.c*y.a := rfl
@[simp] theorem r_zero : (0 : Jet ε).r = 0 := rfl
@[simp] theorem r_one : (1 : Jet ε).r = 0 := rfl
@[simp] theorem r_add (x y : Jet ε) : (x+y : Jet ε).r = x.r + y.r := rfl
@[simp] theorem r_mul (x y : Jet ε) : (x*y : Jet ε).r = ε x.a • y.r + ε y.a • x.r := rfl
@[simp] theorem s_zero : (0 : Jet ε).s = 0 := rfl
@[simp] theorem s_one : (1 : Jet ε).s = 0 := rfl
@[simp] theorem s_add (x y : Jet ε) : (x+y : Jet ε).s = x.s + y.s := rfl
@[simp] theorem s_mul (x y : Jet ε) : (x*y : Jet ε).s = ε x.a • y.s + ε x.b • y.r + ε y.a • x.s + ε y.b • x.r := rfl

instance : CommRing (Jet ε) where
  zero_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  mul_comm x y := by
    apply ext <;> simp <;> ring1
  mul_assoc x y z := by
    apply ext <;> simp <;> first | ring1 | (funext i; simp; ring)
  left_distrib x y z := by
    apply ext <;> simp <;> first | ring1 | (funext i; simp; ring)
  right_distrib x y z := by
    apply ext <;> simp <;> first | ring1 | (funext i; simp; ring)

def aug (ε : C →+* BitK) : Jet ε →+* C where
  toFun := a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : IsLocalHom (aug ε) where
  map_nonunit := by
    intro x h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    let y : Jet ε := make b 0 0 0 0
    have ha : (1-x*y).a = 0 := by
      change 1-x.a*b=0
      exact sub_eq_zero.mpr hb.symm
    have hn : IsNilpotent (1-x*y) := by
      refine ⟨3,?_⟩
      rw [pow_succ,pow_two]
      apply ext <;> simp [ha]
    apply isUnit_of_mul_isUnit_left (y := y)
    simpa using hn.isUnit_one_sub

end Jet
variable (D : Surface C F)

def ep := D.eps.comp (Jet.aug D.eps)

abbrev H := (ep D).pullback (PowerSeries.constantCoeff (R := BitK))

abbrev left := (ep D).pullbackFst (PowerSeries.constantCoeff (R := BitK))

abbrev right := (ep D).pullbackSnd (PowerSeries.constantCoeff (R := BitK))

theorem agree (x : H D) : D.eps (left D x).a = PowerSeries.constantCoeff (right D x) :=
  x.property

theorem hext {x y : H D} (h : left D x = left D y) (h' : right D x = right D y) :
    x = y := Subtype.ext (Prod.ext h h')

noncomputable def decode (c : C) (b : BitK) (v : Five) : F :=
  (D.encode.surjective (c,b,v)).choose

theorem dec (c : C) (b : BitK) (v : Five) :
    D.c (decode D c b v) = c ∧ D.b (decode D c b v) = b ∧ D.v (decode D c b v) = v := by
  have h : (D.c (decode D c b v),D.b (decode D c b v),D.v (decode D c b v)) = (c,b,v) :=
    (D.encode.surjective (c,b,v)).choose_spec
  exact ⟨congrArg Prod.fst h, congrArg (fun u : C × BitK × Five => u.2.1) h,
    congrArg (fun u : C × BitK × Five => u.2.2) h⟩

theorem fe {x y : F} (ha : D.c x = D.c y) (hb : D.b x = D.b y) (hv : D.v x = D.v y) :
    x=y := D.encode.injective (Prod.ext ha (Prod.ext hb hv))

noncomputable def proj (x : H D) :=
  decode D (left D x).a (D.eps (left D x).b - PowerSeries.coeff 1 (right D x)) (left D x).r

theorem pc (x : H D) : D.c (proj D x) = (left D x).a := (dec D _ _ _).1

theorem pb (x : H D) :
    D.b (proj D x) = D.eps (left D x).b - PowerSeries.coeff 1 (right D x) := (dec D _ _ _).2.1

theorem pv (x : H D) : D.v (proj D x) = (left D x).r := (dec D _ _ _).2.2

noncomputable def port : H D →+* F where
  toFun := proj D
  map_zero' := by apply fe D <;> simp [pc,pb,pv]
  map_one' := by
    have b := D.bmul 1 1
    have v := D.vmul 1 1
    simp at b v
    apply fe D <;> simp [pc,pb,pv,b,v]
  map_add' x y := by
    apply fe D <;> simp [pc,pb,pv]
    ring
  map_mul' x y := by
    apply fe D
    · simp [pc]
    · simp only [pb,D.bmul,pc,map_mul,Jet.b_mul,map_add,PowerSeries.coeff_one_mul,agree]
      ring
    · simp [pv,D.vmul,pc]

theorem portOnto : Function.Surjective (port D) := by
  intro a
  obtain ⟨b,hb⟩ := ZMod.ringHom_surjective D.eps (D.b a)
  let x : H D := ⟨(Jet.make (D.c a) b 0 (D.v a) 0, PowerSeries.C (D.eps (D.c a))),
    by change D.eps (D.c a) = _; exact (PowerSeries.constantCoeff_C _).symm⟩
  refine ⟨x,fe D (pc D x) ?_ (pv D x)⟩
  change D.b (proj D x) = _
  rw [pb]
  change D.eps b - PowerSeries.coeff 1 (PowerSeries.C _) = _
  simp [hb]

noncomputable def t : H D :=
  ⟨(Jet.make 0 1 0 0 0,PowerSeries.X), (map_zero D.eps).trans PowerSeries.constantCoeff_X.symm⟩

def j : C × Five →+ H D where
  toFun a := ⟨(Jet.make 0 0 a.1 0 a.2,0),
    (map_zero D.eps).trans (map_zero PowerSeries.constantCoeff).symm⟩
  map_zero' := rfl
  map_add' x y := by
    apply hext D
    · rw [map_add]
      apply Jet.ext <;> first | rfl | exact (zero_add _).symm
    · exact (zero_add _).symm

theorem jj (a : C × Five) : left D (j D a) = Jet.make 0 0 a.1 0 a.2 := rfl

theorem jr (a : C × Five) : right D (j D a) = 0 := rfl

theorem tl : left D (t D) = Jet.make 0 1 0 0 0 := rfl
theorem tr : right D (t D) = PowerSeries.X := rfl

theorem jmul (x : H D) (a : C × Five) :
    x * j D a = j D (D.c (port D x) * a.1, D.eps (D.c (port D x)) • a.2) := by
  change x * j D a = j D (D.c (proj D x) * a.1, D.eps (D.c (proj D x)) • a.2)
  rw [pc]
  apply hext D
  · rw [map_mul,jj,jj]
    apply Jet.ext <;> simp
  · rw [map_mul,jr,jr,mul_zero]

theorem portZero (x : H D) :
    port D x = 0 ↔ (left D x).a = 0 ∧
      D.eps (left D x).b = PowerSeries.coeff 1 (right D x) ∧ (left D x).r = 0 := by
  change proj D x = 0 ↔ _
  constructor
  · intro h
    refine ⟨?_,sub_eq_zero.mp ?_,?_⟩
    · rw [← pc,h,map_zero]
    · rw [← pb,h,map_zero]
    · rw [← pv,h,map_zero]
  · rintro ⟨a,b,c⟩
    apply fe D <;> simp only [pc,pb,pv,a,b,c,map_zero,sub_self]

theorem ker (x : H D) : port D x=0 ↔ ∃ b, x=b*t D := by
  constructor
  · intro h
    obtain ⟨a,b,r⟩ := (portZero D x).mp h
    have h0 : PowerSeries.constantCoeff (right D x) = 0 := by rw [← agree,a,map_zero]
    obtain ⟨p,hp⟩ := PowerSeries.X_dvd_iff.mpr h0
    rw [mul_comm] at hp
    rw [hp,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_zero_eq_constantCoeff_apply] at b
    let y : H D := ⟨(Jet.make (left D x).b (left D x).c 0 (left D x).s 0,p),b⟩
    refine ⟨y,hext D ?_ ?_⟩
    · rw [map_mul,tl,show left D y = Jet.make (left D x).b (left D x).c 0 (left D x).s 0 from rfl]
      simp at a r
      apply Jet.ext <;> simp [a,r]
    · rw [map_mul,tr,hp]
      rfl
  · rintro ⟨b,rfl⟩
    rw [map_mul,show port D (t D) = 0 by rw [portZero,tl,tr]; simp,mul_zero]

theorem ann (x : H D) : x*t D = 0 ↔ ∃ a, j D a = x := by
  constructor
  · intro h
    have h₁ := congrArg (left D) h
    have h₂ := congrArg (right D) h
    rw [map_mul,tl,map_zero] at h₁
    rw [map_mul,tr,map_zero] at h₂
    have ha := congrArg Jet.b h₁
    have hb := congrArg Jet.c h₁
    have hr := congrArg Jet.s h₁
    simp at ha hb hr
    refine ⟨((left D x).c,(left D x).s),hext D ?_ ?_⟩
    · rw [jj]
      apply Jet.ext <;> simp [ha,hb,hr]
    · rw [jr]
      exact PowerSeries.mul_X_injective ((zero_mul _).trans h₂.symm)
  · rintro ⟨a,rfl⟩
    apply hext D
    · rw [map_mul,tl,jj,map_zero]
      apply Jet.ext <;> simp
    · rw [map_mul,jr,zero_mul,map_zero]

theorem existsAxis [Finite C] [IsLocalRing C] :
    ∃ (U : Type) (_ : CommRing U) (_ : IsLocalRing U) (_ : IsNoetherianRing U),
    Nonempty (Axis D U) := by
  have : IsLocalHom D.eps := IsLocalHom.of_surjective D.eps (ZMod.ringHom_surjective _)
  have : IsLocalHom (ep D) :=
    ⟨fun x h => IsUnit.of_map (Jet.aug D.eps) x (IsUnit.of_map D.eps _ h)⟩
  have : IsLocalRing (H D) := (right D).domain_isLocalRing
  have hsurj : Function.Surjective (ep D) := ZMod.ringHom_surjective _
  have : IsNoetherianRing (H D) := fiberNoeth (ep D) _ hsurj
  have pos : 0 < ringKrullDim (PowerSeries BitK) := by
    have h := ringKrullDim_succ_le_ringKrullDim_powerseries (R := BitK)
    rw [ringKrullDim_eq_zero_of_field,zero_add] at h
    exact lt_of_lt_of_le zero_lt_one h
  refine ⟨H D,inferInstance,inferInstance,inferInstance,⟨{
    p := port D
    onto := portOnto D
    j := j D
    inj := ?_
    zero := ?_
    mul := jmul D
    t := t D
    ker := ker D
    ann := ann D
    pos := lt_of_lt_of_le pos (ringKrullDim_le_of_surjective (right D)
      (RingHom.surjective_pullbackSnd_of_surjective _ _ hsurj)) }⟩⟩
  · intro a b h
    have he := congrArg (left D) h
    rw [jj,jj] at he
    exact Prod.ext (congrArg Jet.c he) (congrArg Jet.s he)
  · intro a
    rw [portZero,jj,jr]
    simp

end Tube
end

theorem axis : HasAxis := by
  intro C F rc rf fc lc D
  exact Tube.existsAxis D
namespace Sample

def Base := ((BitK × BitK) × (BitK × BitK))
namespace Base

instance : Finite Base := inferInstanceAs (Finite ((BitK × BitK) × (BitK × BitK)))
instance : AddCommGroup Base := inferInstanceAs (AddCommGroup ((BitK × BitK) × (BitK × BitK)))
def build (v0 : BitK) (v1 : BitK) (v2 : BitK) (v3 : BitK) : Base := ((v0, v1), (v2, v3))
def k (x : Base) : BitK := x.1.1
def u (x : Base) : BitK := x.1.2
def v (x : Base) : BitK := x.2.1
def w (x : Base) : BitK := x.2.2
theorem ext {x y : Base}
    (h0 : x.k = y.k)
    (h1 : x.u = y.u)
    (h2 : x.v = y.v)
    (h3 : x.w = y.w) : x = y :=
  (Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3))
instance : One Base := ⟨(Base.build 1 0 0 0)⟩
instance : Mul Base := ⟨fun x y => (Base.build (x.k*y.k) (x.k*y.u + x.u*y.k) (x.k*y.v + x.u*y.u + x.v*y.k) (x.k*y.w + x.w*y.k))⟩
@[simp] theorem k_build (v0 : BitK) (v1 : BitK) (v2 : BitK) (v3 : BitK) : (Base.build v0 v1 v2 v3).k = v0 := rfl
@[simp] theorem k_zero : (0 : Base).k = 0 := rfl
@[simp] theorem k_one : (1 : Base).k = 1 := rfl
@[simp] theorem k_add (x y : Base) : (x+y : Base).k = x.k + y.k := rfl
@[simp] theorem k_mul (x y : Base) : (x*y : Base).k = x.k*y.k := rfl
@[simp] theorem u_build (v0 : BitK) (v1 : BitK) (v2 : BitK) (v3 : BitK) : (Base.build v0 v1 v2 v3).u = v1 := rfl
@[simp] theorem u_zero : (0 : Base).u = 0 := rfl
@[simp] theorem u_one : (1 : Base).u = 0 := rfl
@[simp] theorem u_add (x y : Base) : (x+y : Base).u = x.u + y.u := rfl
@[simp] theorem u_mul (x y : Base) : (x*y : Base).u = x.k*y.u + x.u*y.k := rfl
@[simp] theorem v_build (v0 : BitK) (v1 : BitK) (v2 : BitK) (v3 : BitK) : (Base.build v0 v1 v2 v3).v = v2 := rfl
@[simp] theorem v_zero : (0 : Base).v = 0 := rfl
@[simp] theorem v_one : (1 : Base).v = 0 := rfl
@[simp] theorem v_add (x y : Base) : (x+y : Base).v = x.v + y.v := rfl
@[simp] theorem v_mul (x y : Base) : (x*y : Base).v = x.k*y.v + x.u*y.u + x.v*y.k := rfl
@[simp] theorem w_build (v0 : BitK) (v1 : BitK) (v2 : BitK) (v3 : BitK) : (Base.build v0 v1 v2 v3).w = v3 := rfl
@[simp] theorem w_zero : (0 : Base).w = 0 := rfl
@[simp] theorem w_one : (1 : Base).w = 0 := rfl
@[simp] theorem w_add (x y : Base) : (x+y : Base).w = x.w + y.w := rfl
@[simp] theorem w_mul (x y : Base) : (x*y : Base).w = x.k*y.w + x.w*y.k := rfl
set_option maxHeartbeats 600000 in
theorem unitL (x : Base) : 1*x = x := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem unitR (x : Base) : x*1 = x := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem zeroL (x : Base) : 0*x = 0 := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem zeroR (x : Base) : x*0 = 0 := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem comm (x y : Base) : x*y = y*x := by
  apply ext <;> simp  <;> ring

set_option maxHeartbeats 600000 in
theorem assoc (x y z : Base) : x*y*z = x*(y*z) := by
  apply ext <;> simp  <;> ring

set_option maxHeartbeats 600000 in
theorem dist (x y z : Base) : x*(y+z) = x*y+x*z := by
  apply ext <;> simp  <;> ring

instance : CommRing Base where
  mul_zero := zeroR
  zero_mul := zeroL
  one_mul := unitL
  mul_one := unitR
  mul_comm := comm
  mul_assoc := assoc
  left_distrib := dist
  right_distrib x y z := by rw [comm,dist,comm z x,comm z y]

@[simp] theorem k_neg (x : Base) : (-x).k = -x.k := rfl
@[simp] theorem k_sub (x y : Base) : (x-y).k = x.k - y.k := rfl
@[simp] theorem u_neg (x : Base) : (-x).u = -x.u := rfl
@[simp] theorem u_sub (x y : Base) : (x-y).u = x.u - y.u := rfl
@[simp] theorem v_neg (x : Base) : (-x).v = -x.v := rfl
@[simp] theorem v_sub (x y : Base) : (x-y).v = x.v - y.v := rfl
@[simp] theorem w_neg (x : Base) : (-x).w = -x.w := rfl
@[simp] theorem w_sub (x y : Base) : (x-y).w = x.w - y.w := rfl
end Base

def eps : Base →+* BitK where
  toFun := Base.k
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def alpha : Base := Base.build 0 1 0 0
def beta : Base := Base.build 0 0 0 1

theorem localOfNil {S T : Type} [CommRing S] [CommRing T] [IsLocalRing T]
    (p : S →+* T) (sur : Function.Surjective p) (nil : ∀ x, p x = 0 → IsNilpotent x) :
    IsLocalRing S := by
  have : IsLocalHom p := by
    constructor
    intro a h
    obtain ⟨b,e⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨c,rfl⟩ := sur b
    have ht := nil (1-a*c) (by rw [map_sub,map_one,map_mul,e,sub_self])
    exact isUnit_of_mul_isUnit_left (y := c) (by simpa using ht.isUnit_one_sub)
  exact p.domain_isLocalRing

instance : IsLocalRing Base := by
  refine localOfNil eps (ZMod.ringHom_surjective _) ?_
  intro x h
  change x.k = 0 at h
  refine ⟨3,?_⟩
  rw [pow_succ,pow_two]
  apply Base.ext <;> simp [h]

def Big := ((((Base × (Base × Base)) × (Base × (Base × Base))) × ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK)))) × (((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))) × ((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK)))))
namespace Big

instance : Finite Big := inferInstanceAs (Finite ((((Base × (Base × Base)) × (Base × (Base × Base))) × ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK)))) × (((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))) × ((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))))))
instance : AddCommGroup Big := inferInstanceAs (AddCommGroup ((((Base × (Base × Base)) × (Base × (Base × Base))) × ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK)))) × (((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))) × ((BitK × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))))))
def build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : Big := ((((v0, (v1, v2)), (v3, (v4, v5))), ((v6, (v7, v8)), ((v9, v10), (v11, v12)))), (((v13, (v14, v15)), ((v16, v17), (v18, v19))), ((v20, (v21, v22)), ((v23, v24), (v25, v26)))))
def d0 (x : Big) : Base := x.1.1.1.1
def d1 (x : Big) : Base := x.1.1.1.2.1
def d2 (x : Big) : Base := x.1.1.1.2.2
def d3 (x : Big) : Base := x.1.1.2.1
def e0 (x : Big) : Base := x.1.1.2.2.1
def e1 (x : Big) : Base := x.1.1.2.2.2
def e2 (x : Big) : Base := x.1.2.1.1
def l1 (x : Big) : BitK := x.1.2.1.2.1
def l2 (x : Big) : BitK := x.1.2.1.2.2
def l3 (x : Big) : BitK := x.1.2.2.1.1
def l4 (x : Big) : BitK := x.1.2.2.1.2
def l5 (x : Big) : BitK := x.1.2.2.2.1
def l6 (x : Big) : BitK := x.1.2.2.2.2
def l7 (x : Big) : BitK := x.2.1.1.1
def l8 (x : Big) : BitK := x.2.1.1.2.1
def l9 (x : Big) : BitK := x.2.1.1.2.2
def l10 (x : Big) : BitK := x.2.1.2.1.1
def l11 (x : Big) : BitK := x.2.1.2.1.2
def l12 (x : Big) : BitK := x.2.1.2.2.1
def l13 (x : Big) : BitK := x.2.1.2.2.2
def l14 (x : Big) : BitK := x.2.2.1.1
def l15 (x : Big) : BitK := x.2.2.1.2.1
def l16 (x : Big) : BitK := x.2.2.1.2.2
def l17 (x : Big) : BitK := x.2.2.2.1.1
def l18 (x : Big) : BitK := x.2.2.2.1.2
def l19 (x : Big) : BitK := x.2.2.2.2.1
def l20 (x : Big) : BitK := x.2.2.2.2.2
theorem ext {x y : Big}
    (h0 : x.d0 = y.d0)
    (h1 : x.d1 = y.d1)
    (h2 : x.d2 = y.d2)
    (h3 : x.d3 = y.d3)
    (h4 : x.e0 = y.e0)
    (h5 : x.e1 = y.e1)
    (h6 : x.e2 = y.e2)
    (h7 : x.l1 = y.l1)
    (h8 : x.l2 = y.l2)
    (h9 : x.l3 = y.l3)
    (h10 : x.l4 = y.l4)
    (h11 : x.l5 = y.l5)
    (h12 : x.l6 = y.l6)
    (h13 : x.l7 = y.l7)
    (h14 : x.l8 = y.l8)
    (h15 : x.l9 = y.l9)
    (h16 : x.l10 = y.l10)
    (h17 : x.l11 = y.l11)
    (h18 : x.l12 = y.l12)
    (h19 : x.l13 = y.l13)
    (h20 : x.l14 = y.l14)
    (h21 : x.l15 = y.l15)
    (h22 : x.l16 = y.l16)
    (h23 : x.l17 = y.l17)
    (h24 : x.l18 = y.l18)
    (h25 : x.l19 = y.l19)
    (h26 : x.l20 = y.l20) : x = y :=
  (Prod.ext (Prod.ext (Prod.ext (Prod.ext h0 (Prod.ext h1 h2)) (Prod.ext h3 (Prod.ext h4 h5))) (Prod.ext (Prod.ext h6 (Prod.ext h7 h8)) (Prod.ext (Prod.ext h9 h10) (Prod.ext h11 h12)))) (Prod.ext (Prod.ext (Prod.ext h13 (Prod.ext h14 h15)) (Prod.ext (Prod.ext h16 h17) (Prod.ext h18 h19))) (Prod.ext (Prod.ext h20 (Prod.ext h21 h22)) (Prod.ext (Prod.ext h23 h24) (Prod.ext h25 h26)))))
instance : One Big := ⟨(Big.build 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)⟩
instance : Mul Big := ⟨fun x y => (Big.build (x.d0*y.d0) (x.d0*y.d1 + x.d1*y.d0 + beta*x.e0*y.e0) (x.d0*y.d2 + x.d1*y.d1 + x.d2*y.d0 + beta*x.e0*y.e1 + beta*x.e1*y.e0) (x.d0*y.d3 + x.d1*y.d2 + x.d2*y.d1 + x.d3*y.d0 + beta*x.e0*y.e2 + beta*x.e1*y.e1 + beta*x.e2*y.e0) (x.d0*y.e0 + x.e0*y.d0 + alpha*x.e0*y.e0) (x.d0*y.e1 + x.d1*y.e0 + x.e0*y.d1 + alpha*x.e0*y.e1 + x.e1*y.d0 + alpha*x.e1*y.e0) (x.d0*y.e2 + x.d1*y.e1 + x.d2*y.e0 + x.e0*y.d2 + alpha*x.e0*y.e2 + x.e1*y.d1 + alpha*x.e1*y.e1 + x.e2*y.d0 + alpha*x.e2*y.e0) (x.d0.k*y.l1 + y.d0.k*x.l1 + x.d0.u*y.l8 + y.d0.u*x.l8 + x.d0.v*y.l14 + y.d0.v*x.l14 + x.d0.w*y.l10 + y.d0.w*x.l10 + x.d1.k*y.l6 + y.d1.k*x.l6 + x.d1.u*y.l12 + y.d1.u*x.l12 + x.d2.k*y.l10 + y.d2.k*x.l10 + x.e0.k*y.l8 + y.e0.k*x.l8 + x.e0.u*y.l14 + y.e0.u*x.l14 + x.e1.k*y.l12 + y.e1.k*x.l12) (x.d0.k*y.l2 + y.d0.k*x.l2 + x.d0.u*y.l9 + y.d0.u*x.l9 + x.d0.v*y.l15 + y.d0.v*x.l15 + x.d0.w*y.l11 + y.d0.w*x.l11 + x.d1.k*y.l7 + y.d1.k*x.l7 + x.d1.u*y.l13 + y.d1.u*x.l13 + x.d2.k*y.l11 + y.d2.k*x.l11 + x.e0.k*y.l9 + y.e0.k*x.l9 + x.e0.u*y.l15 + y.e0.u*x.l15 + x.e1.k*y.l13 + y.e1.k*x.l13) (x.d0.k*y.l3 + y.d0.k*x.l3 + (-x.d0.u)*y.l10 + (-y.d0.u)*x.l10 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d0.w*y.l13 + y.d0.w*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15) (x.d0.k*y.l4 + y.d0.k*x.l4 + (-x.d0.u)*y.l11 + (-y.d0.u)*x.l11 + x.d0.w*y.l14 + y.d0.w*x.l14 + x.d1.k*y.l14 + y.d1.k*x.l14) (x.d0.k*y.l5 + y.d0.k*x.l5 + (-x.d0.u)*y.l12 + (-y.d0.u)*x.l12 + x.d0.w*y.l15 + y.d0.w*x.l15 + x.d1.k*y.l15 + y.d1.k*x.l15) (x.d0.k*y.l6 + y.d0.k*x.l6 + x.d0.u*y.l12 + y.d0.u*x.l12 + x.d1.k*y.l10 + y.d1.k*x.l10 + x.e0.k*y.l12 + y.e0.k*x.l12) (x.d0.k*y.l7 + y.d0.k*x.l7 + x.d0.u*y.l13 + y.d0.u*x.l13 + x.d1.k*y.l11 + y.d1.k*x.l11 + x.e0.k*y.l13 + y.e0.k*x.l13) (x.d0.k*y.l8 + y.d0.k*x.l8 + x.d0.u*y.l14 + y.d0.u*x.l14 + x.d1.k*y.l12 + y.d1.k*x.l12 + x.e0.k*y.l14 + y.e0.k*x.l14) (x.d0.k*y.l9 + y.d0.k*x.l9 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d1.k*y.l13 + y.d1.k*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15) (x.d0.k*y.l10 + y.d0.k*x.l10) (x.d0.k*y.l11 + y.d0.k*x.l11) (x.d0.k*y.l12 + y.d0.k*x.l12) (x.d0.k*y.l13 + y.d0.k*x.l13) (x.d0.k*y.l14 + y.d0.k*x.l14) (x.d0.k*y.l15 + y.d0.k*x.l15) (x.d0.k*y.l16 + y.d0.k*x.l16 + x.d1.k*y.l10 + y.d1.k*x.l10) (x.d0.k*y.l17 + y.d0.k*x.l17 + x.d1.k*y.l11 + y.d1.k*x.l11) (x.d0.k*y.l18 + y.d0.k*x.l18 + x.d1.k*y.l12 + y.d1.k*x.l12) (x.d0.k*y.l19 + y.d0.k*x.l19 + x.d0.u*y.l10 + y.d0.u*x.l10 + x.e0.k*y.l10 + y.e0.k*x.l10) (x.d0.k*y.l20 + y.d0.k*x.l20 + x.d0.u*y.l11 + y.d0.u*x.l11 + x.e0.k*y.l11 + y.e0.k*x.l11))⟩
@[simp] theorem d0_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).d0 = v0 := rfl
@[simp] theorem d0_zero : (0 : Big).d0 = 0 := rfl
@[simp] theorem d0_one : (1 : Big).d0 = 1 := rfl
@[simp] theorem d0_add (x y : Big) : (x+y : Big).d0 = x.d0 + y.d0 := rfl
@[simp] theorem d0_mul (x y : Big) : (x*y : Big).d0 = x.d0*y.d0 := rfl
@[simp] theorem d1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).d1 = v1 := rfl
@[simp] theorem d1_zero : (0 : Big).d1 = 0 := rfl
@[simp] theorem d1_one : (1 : Big).d1 = 0 := rfl
@[simp] theorem d1_add (x y : Big) : (x+y : Big).d1 = x.d1 + y.d1 := rfl
@[simp] theorem d1_mul (x y : Big) : (x*y : Big).d1 = x.d0*y.d1 + x.d1*y.d0 + beta*x.e0*y.e0 := rfl
@[simp] theorem d2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).d2 = v2 := rfl
@[simp] theorem d2_zero : (0 : Big).d2 = 0 := rfl
@[simp] theorem d2_one : (1 : Big).d2 = 0 := rfl
@[simp] theorem d2_add (x y : Big) : (x+y : Big).d2 = x.d2 + y.d2 := rfl
@[simp] theorem d2_mul (x y : Big) : (x*y : Big).d2 = x.d0*y.d2 + x.d1*y.d1 + x.d2*y.d0 + beta*x.e0*y.e1 + beta*x.e1*y.e0 := rfl
@[simp] theorem d3_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).d3 = v3 := rfl
@[simp] theorem d3_zero : (0 : Big).d3 = 0 := rfl
@[simp] theorem d3_one : (1 : Big).d3 = 0 := rfl
@[simp] theorem d3_add (x y : Big) : (x+y : Big).d3 = x.d3 + y.d3 := rfl
@[simp] theorem d3_mul (x y : Big) : (x*y : Big).d3 = x.d0*y.d3 + x.d1*y.d2 + x.d2*y.d1 + x.d3*y.d0 + beta*x.e0*y.e2 + beta*x.e1*y.e1 + beta*x.e2*y.e0 := rfl
@[simp] theorem e0_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).e0 = v4 := rfl
@[simp] theorem e0_zero : (0 : Big).e0 = 0 := rfl
@[simp] theorem e0_one : (1 : Big).e0 = 0 := rfl
@[simp] theorem e0_add (x y : Big) : (x+y : Big).e0 = x.e0 + y.e0 := rfl
@[simp] theorem e0_mul (x y : Big) : (x*y : Big).e0 = x.d0*y.e0 + x.e0*y.d0 + alpha*x.e0*y.e0 := rfl
@[simp] theorem e1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).e1 = v5 := rfl
@[simp] theorem e1_zero : (0 : Big).e1 = 0 := rfl
@[simp] theorem e1_one : (1 : Big).e1 = 0 := rfl
@[simp] theorem e1_add (x y : Big) : (x+y : Big).e1 = x.e1 + y.e1 := rfl
@[simp] theorem e1_mul (x y : Big) : (x*y : Big).e1 = x.d0*y.e1 + x.d1*y.e0 + x.e0*y.d1 + alpha*x.e0*y.e1 + x.e1*y.d0 + alpha*x.e1*y.e0 := rfl
@[simp] theorem e2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).e2 = v6 := rfl
@[simp] theorem e2_zero : (0 : Big).e2 = 0 := rfl
@[simp] theorem e2_one : (1 : Big).e2 = 0 := rfl
@[simp] theorem e2_add (x y : Big) : (x+y : Big).e2 = x.e2 + y.e2 := rfl
@[simp] theorem e2_mul (x y : Big) : (x*y : Big).e2 = x.d0*y.e2 + x.d1*y.e1 + x.d2*y.e0 + x.e0*y.d2 + alpha*x.e0*y.e2 + x.e1*y.d1 + alpha*x.e1*y.e1 + x.e2*y.d0 + alpha*x.e2*y.e0 := rfl
@[simp] theorem l1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l1 = v7 := rfl
@[simp] theorem l1_zero : (0 : Big).l1 = 0 := rfl
@[simp] theorem l1_one : (1 : Big).l1 = 0 := rfl
@[simp] theorem l1_add (x y : Big) : (x+y : Big).l1 = x.l1 + y.l1 := rfl
@[simp] theorem l1_mul (x y : Big) : (x*y : Big).l1 = x.d0.k*y.l1 + y.d0.k*x.l1 + x.d0.u*y.l8 + y.d0.u*x.l8 + x.d0.v*y.l14 + y.d0.v*x.l14 + x.d0.w*y.l10 + y.d0.w*x.l10 + x.d1.k*y.l6 + y.d1.k*x.l6 + x.d1.u*y.l12 + y.d1.u*x.l12 + x.d2.k*y.l10 + y.d2.k*x.l10 + x.e0.k*y.l8 + y.e0.k*x.l8 + x.e0.u*y.l14 + y.e0.u*x.l14 + x.e1.k*y.l12 + y.e1.k*x.l12 := rfl
@[simp] theorem l2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l2 = v8 := rfl
@[simp] theorem l2_zero : (0 : Big).l2 = 0 := rfl
@[simp] theorem l2_one : (1 : Big).l2 = 0 := rfl
@[simp] theorem l2_add (x y : Big) : (x+y : Big).l2 = x.l2 + y.l2 := rfl
@[simp] theorem l2_mul (x y : Big) : (x*y : Big).l2 = x.d0.k*y.l2 + y.d0.k*x.l2 + x.d0.u*y.l9 + y.d0.u*x.l9 + x.d0.v*y.l15 + y.d0.v*x.l15 + x.d0.w*y.l11 + y.d0.w*x.l11 + x.d1.k*y.l7 + y.d1.k*x.l7 + x.d1.u*y.l13 + y.d1.u*x.l13 + x.d2.k*y.l11 + y.d2.k*x.l11 + x.e0.k*y.l9 + y.e0.k*x.l9 + x.e0.u*y.l15 + y.e0.u*x.l15 + x.e1.k*y.l13 + y.e1.k*x.l13 := rfl
@[simp] theorem l3_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l3 = v9 := rfl
@[simp] theorem l3_zero : (0 : Big).l3 = 0 := rfl
@[simp] theorem l3_one : (1 : Big).l3 = 0 := rfl
@[simp] theorem l3_add (x y : Big) : (x+y : Big).l3 = x.l3 + y.l3 := rfl
@[simp] theorem l3_mul (x y : Big) : (x*y : Big).l3 = x.d0.k*y.l3 + y.d0.k*x.l3 + (-x.d0.u)*y.l10 + (-y.d0.u)*x.l10 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d0.w*y.l13 + y.d0.w*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15 := rfl
@[simp] theorem l4_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l4 = v10 := rfl
@[simp] theorem l4_zero : (0 : Big).l4 = 0 := rfl
@[simp] theorem l4_one : (1 : Big).l4 = 0 := rfl
@[simp] theorem l4_add (x y : Big) : (x+y : Big).l4 = x.l4 + y.l4 := rfl
@[simp] theorem l4_mul (x y : Big) : (x*y : Big).l4 = x.d0.k*y.l4 + y.d0.k*x.l4 + (-x.d0.u)*y.l11 + (-y.d0.u)*x.l11 + x.d0.w*y.l14 + y.d0.w*x.l14 + x.d1.k*y.l14 + y.d1.k*x.l14 := rfl
@[simp] theorem l5_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l5 = v11 := rfl
@[simp] theorem l5_zero : (0 : Big).l5 = 0 := rfl
@[simp] theorem l5_one : (1 : Big).l5 = 0 := rfl
@[simp] theorem l5_add (x y : Big) : (x+y : Big).l5 = x.l5 + y.l5 := rfl
@[simp] theorem l5_mul (x y : Big) : (x*y : Big).l5 = x.d0.k*y.l5 + y.d0.k*x.l5 + (-x.d0.u)*y.l12 + (-y.d0.u)*x.l12 + x.d0.w*y.l15 + y.d0.w*x.l15 + x.d1.k*y.l15 + y.d1.k*x.l15 := rfl
@[simp] theorem l6_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l6 = v12 := rfl
@[simp] theorem l6_zero : (0 : Big).l6 = 0 := rfl
@[simp] theorem l6_one : (1 : Big).l6 = 0 := rfl
@[simp] theorem l6_add (x y : Big) : (x+y : Big).l6 = x.l6 + y.l6 := rfl
@[simp] theorem l6_mul (x y : Big) : (x*y : Big).l6 = x.d0.k*y.l6 + y.d0.k*x.l6 + x.d0.u*y.l12 + y.d0.u*x.l12 + x.d1.k*y.l10 + y.d1.k*x.l10 + x.e0.k*y.l12 + y.e0.k*x.l12 := rfl
@[simp] theorem l7_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l7 = v13 := rfl
@[simp] theorem l7_zero : (0 : Big).l7 = 0 := rfl
@[simp] theorem l7_one : (1 : Big).l7 = 0 := rfl
@[simp] theorem l7_add (x y : Big) : (x+y : Big).l7 = x.l7 + y.l7 := rfl
@[simp] theorem l7_mul (x y : Big) : (x*y : Big).l7 = x.d0.k*y.l7 + y.d0.k*x.l7 + x.d0.u*y.l13 + y.d0.u*x.l13 + x.d1.k*y.l11 + y.d1.k*x.l11 + x.e0.k*y.l13 + y.e0.k*x.l13 := rfl
@[simp] theorem l8_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l8 = v14 := rfl
@[simp] theorem l8_zero : (0 : Big).l8 = 0 := rfl
@[simp] theorem l8_one : (1 : Big).l8 = 0 := rfl
@[simp] theorem l8_add (x y : Big) : (x+y : Big).l8 = x.l8 + y.l8 := rfl
@[simp] theorem l8_mul (x y : Big) : (x*y : Big).l8 = x.d0.k*y.l8 + y.d0.k*x.l8 + x.d0.u*y.l14 + y.d0.u*x.l14 + x.d1.k*y.l12 + y.d1.k*x.l12 + x.e0.k*y.l14 + y.e0.k*x.l14 := rfl
@[simp] theorem l9_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l9 = v15 := rfl
@[simp] theorem l9_zero : (0 : Big).l9 = 0 := rfl
@[simp] theorem l9_one : (1 : Big).l9 = 0 := rfl
@[simp] theorem l9_add (x y : Big) : (x+y : Big).l9 = x.l9 + y.l9 := rfl
@[simp] theorem l9_mul (x y : Big) : (x*y : Big).l9 = x.d0.k*y.l9 + y.d0.k*x.l9 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d1.k*y.l13 + y.d1.k*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15 := rfl
@[simp] theorem l10_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l10 = v16 := rfl
@[simp] theorem l10_zero : (0 : Big).l10 = 0 := rfl
@[simp] theorem l10_one : (1 : Big).l10 = 0 := rfl
@[simp] theorem l10_add (x y : Big) : (x+y : Big).l10 = x.l10 + y.l10 := rfl
@[simp] theorem l10_mul (x y : Big) : (x*y : Big).l10 = x.d0.k*y.l10 + y.d0.k*x.l10 := rfl
@[simp] theorem l11_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l11 = v17 := rfl
@[simp] theorem l11_zero : (0 : Big).l11 = 0 := rfl
@[simp] theorem l11_one : (1 : Big).l11 = 0 := rfl
@[simp] theorem l11_add (x y : Big) : (x+y : Big).l11 = x.l11 + y.l11 := rfl
@[simp] theorem l11_mul (x y : Big) : (x*y : Big).l11 = x.d0.k*y.l11 + y.d0.k*x.l11 := rfl
@[simp] theorem l12_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l12 = v18 := rfl
@[simp] theorem l12_zero : (0 : Big).l12 = 0 := rfl
@[simp] theorem l12_one : (1 : Big).l12 = 0 := rfl
@[simp] theorem l12_add (x y : Big) : (x+y : Big).l12 = x.l12 + y.l12 := rfl
@[simp] theorem l12_mul (x y : Big) : (x*y : Big).l12 = x.d0.k*y.l12 + y.d0.k*x.l12 := rfl
@[simp] theorem l13_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l13 = v19 := rfl
@[simp] theorem l13_zero : (0 : Big).l13 = 0 := rfl
@[simp] theorem l13_one : (1 : Big).l13 = 0 := rfl
@[simp] theorem l13_add (x y : Big) : (x+y : Big).l13 = x.l13 + y.l13 := rfl
@[simp] theorem l13_mul (x y : Big) : (x*y : Big).l13 = x.d0.k*y.l13 + y.d0.k*x.l13 := rfl
@[simp] theorem l14_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l14 = v20 := rfl
@[simp] theorem l14_zero : (0 : Big).l14 = 0 := rfl
@[simp] theorem l14_one : (1 : Big).l14 = 0 := rfl
@[simp] theorem l14_add (x y : Big) : (x+y : Big).l14 = x.l14 + y.l14 := rfl
@[simp] theorem l14_mul (x y : Big) : (x*y : Big).l14 = x.d0.k*y.l14 + y.d0.k*x.l14 := rfl
@[simp] theorem l15_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l15 = v21 := rfl
@[simp] theorem l15_zero : (0 : Big).l15 = 0 := rfl
@[simp] theorem l15_one : (1 : Big).l15 = 0 := rfl
@[simp] theorem l15_add (x y : Big) : (x+y : Big).l15 = x.l15 + y.l15 := rfl
@[simp] theorem l15_mul (x y : Big) : (x*y : Big).l15 = x.d0.k*y.l15 + y.d0.k*x.l15 := rfl
@[simp] theorem l16_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l16 = v22 := rfl
@[simp] theorem l16_zero : (0 : Big).l16 = 0 := rfl
@[simp] theorem l16_one : (1 : Big).l16 = 0 := rfl
@[simp] theorem l16_add (x y : Big) : (x+y : Big).l16 = x.l16 + y.l16 := rfl
@[simp] theorem l16_mul (x y : Big) : (x*y : Big).l16 = x.d0.k*y.l16 + y.d0.k*x.l16 + x.d1.k*y.l10 + y.d1.k*x.l10 := rfl
@[simp] theorem l17_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l17 = v23 := rfl
@[simp] theorem l17_zero : (0 : Big).l17 = 0 := rfl
@[simp] theorem l17_one : (1 : Big).l17 = 0 := rfl
@[simp] theorem l17_add (x y : Big) : (x+y : Big).l17 = x.l17 + y.l17 := rfl
@[simp] theorem l17_mul (x y : Big) : (x*y : Big).l17 = x.d0.k*y.l17 + y.d0.k*x.l17 + x.d1.k*y.l11 + y.d1.k*x.l11 := rfl
@[simp] theorem l18_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l18 = v24 := rfl
@[simp] theorem l18_zero : (0 : Big).l18 = 0 := rfl
@[simp] theorem l18_one : (1 : Big).l18 = 0 := rfl
@[simp] theorem l18_add (x y : Big) : (x+y : Big).l18 = x.l18 + y.l18 := rfl
@[simp] theorem l18_mul (x y : Big) : (x*y : Big).l18 = x.d0.k*y.l18 + y.d0.k*x.l18 + x.d1.k*y.l12 + y.d1.k*x.l12 := rfl
@[simp] theorem l19_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l19 = v25 := rfl
@[simp] theorem l19_zero : (0 : Big).l19 = 0 := rfl
@[simp] theorem l19_one : (1 : Big).l19 = 0 := rfl
@[simp] theorem l19_add (x y : Big) : (x+y : Big).l19 = x.l19 + y.l19 := rfl
@[simp] theorem l19_mul (x y : Big) : (x*y : Big).l19 = x.d0.k*y.l19 + y.d0.k*x.l19 + x.d0.u*y.l10 + y.d0.u*x.l10 + x.e0.k*y.l10 + y.e0.k*x.l10 := rfl
@[simp] theorem l20_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : Base) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) (v21 : BitK) (v22 : BitK) (v23 : BitK) (v24 : BitK) (v25 : BitK) (v26 : BitK) : (Big.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26).l20 = v26 := rfl
@[simp] theorem l20_zero : (0 : Big).l20 = 0 := rfl
@[simp] theorem l20_one : (1 : Big).l20 = 0 := rfl
@[simp] theorem l20_add (x y : Big) : (x+y : Big).l20 = x.l20 + y.l20 := rfl
@[simp] theorem l20_mul (x y : Big) : (x*y : Big).l20 = x.d0.k*y.l20 + y.d0.k*x.l20 + x.d0.u*y.l11 + y.d0.u*x.l11 + x.e0.k*y.l11 + y.e0.k*x.l11 := rfl
set_option maxHeartbeats 3000000 in
theorem unitL (x : Big) : 1*x = x := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem unitR (x : Big) : x*1 = x := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem zeroL (x : Big) : 0*x = 0 := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem zeroR (x : Big) : x*0 = 0 := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem comm (x y : Big) : x*y = y*x := by
  apply ext <;> simp [alpha,beta] <;> ring

set_option maxHeartbeats 3000000 in
theorem assoc (x y z : Big) : x*y*z = x*(y*z) := by
  apply ext <;> simp [alpha,beta] <;> ring

set_option maxHeartbeats 3000000 in
theorem dist (x y z : Big) : x*(y+z) = x*y+x*z := by
  apply ext <;> simp [alpha,beta] <;> ring

instance : CommRing Big where
  mul_zero := zeroR
  zero_mul := zeroL
  one_mul := unitL
  mul_one := unitR
  mul_comm := comm
  mul_assoc := assoc
  left_distrib := dist
  right_distrib x y z := by rw [comm,dist,comm z x,comm z y]

@[simp] theorem d0_neg (x : Big) : (-x).d0 = -x.d0 := rfl
@[simp] theorem d0_sub (x y : Big) : (x-y).d0 = x.d0 - y.d0 := rfl
@[simp] theorem d1_neg (x : Big) : (-x).d1 = -x.d1 := rfl
@[simp] theorem d1_sub (x y : Big) : (x-y).d1 = x.d1 - y.d1 := rfl
@[simp] theorem d2_neg (x : Big) : (-x).d2 = -x.d2 := rfl
@[simp] theorem d2_sub (x y : Big) : (x-y).d2 = x.d2 - y.d2 := rfl
@[simp] theorem d3_neg (x : Big) : (-x).d3 = -x.d3 := rfl
@[simp] theorem d3_sub (x y : Big) : (x-y).d3 = x.d3 - y.d3 := rfl
@[simp] theorem e0_neg (x : Big) : (-x).e0 = -x.e0 := rfl
@[simp] theorem e0_sub (x y : Big) : (x-y).e0 = x.e0 - y.e0 := rfl
@[simp] theorem e1_neg (x : Big) : (-x).e1 = -x.e1 := rfl
@[simp] theorem e1_sub (x y : Big) : (x-y).e1 = x.e1 - y.e1 := rfl
@[simp] theorem e2_neg (x : Big) : (-x).e2 = -x.e2 := rfl
@[simp] theorem e2_sub (x y : Big) : (x-y).e2 = x.e2 - y.e2 := rfl
@[simp] theorem l1_neg (x : Big) : (-x).l1 = -x.l1 := rfl
@[simp] theorem l1_sub (x y : Big) : (x-y).l1 = x.l1 - y.l1 := rfl
@[simp] theorem l2_neg (x : Big) : (-x).l2 = -x.l2 := rfl
@[simp] theorem l2_sub (x y : Big) : (x-y).l2 = x.l2 - y.l2 := rfl
@[simp] theorem l3_neg (x : Big) : (-x).l3 = -x.l3 := rfl
@[simp] theorem l3_sub (x y : Big) : (x-y).l3 = x.l3 - y.l3 := rfl
@[simp] theorem l4_neg (x : Big) : (-x).l4 = -x.l4 := rfl
@[simp] theorem l4_sub (x y : Big) : (x-y).l4 = x.l4 - y.l4 := rfl
@[simp] theorem l5_neg (x : Big) : (-x).l5 = -x.l5 := rfl
@[simp] theorem l5_sub (x y : Big) : (x-y).l5 = x.l5 - y.l5 := rfl
@[simp] theorem l6_neg (x : Big) : (-x).l6 = -x.l6 := rfl
@[simp] theorem l6_sub (x y : Big) : (x-y).l6 = x.l6 - y.l6 := rfl
@[simp] theorem l7_neg (x : Big) : (-x).l7 = -x.l7 := rfl
@[simp] theorem l7_sub (x y : Big) : (x-y).l7 = x.l7 - y.l7 := rfl
@[simp] theorem l8_neg (x : Big) : (-x).l8 = -x.l8 := rfl
@[simp] theorem l8_sub (x y : Big) : (x-y).l8 = x.l8 - y.l8 := rfl
@[simp] theorem l9_neg (x : Big) : (-x).l9 = -x.l9 := rfl
@[simp] theorem l9_sub (x y : Big) : (x-y).l9 = x.l9 - y.l9 := rfl
@[simp] theorem l10_neg (x : Big) : (-x).l10 = -x.l10 := rfl
@[simp] theorem l10_sub (x y : Big) : (x-y).l10 = x.l10 - y.l10 := rfl
@[simp] theorem l11_neg (x : Big) : (-x).l11 = -x.l11 := rfl
@[simp] theorem l11_sub (x y : Big) : (x-y).l11 = x.l11 - y.l11 := rfl
@[simp] theorem l12_neg (x : Big) : (-x).l12 = -x.l12 := rfl
@[simp] theorem l12_sub (x y : Big) : (x-y).l12 = x.l12 - y.l12 := rfl
@[simp] theorem l13_neg (x : Big) : (-x).l13 = -x.l13 := rfl
@[simp] theorem l13_sub (x y : Big) : (x-y).l13 = x.l13 - y.l13 := rfl
@[simp] theorem l14_neg (x : Big) : (-x).l14 = -x.l14 := rfl
@[simp] theorem l14_sub (x y : Big) : (x-y).l14 = x.l14 - y.l14 := rfl
@[simp] theorem l15_neg (x : Big) : (-x).l15 = -x.l15 := rfl
@[simp] theorem l15_sub (x y : Big) : (x-y).l15 = x.l15 - y.l15 := rfl
@[simp] theorem l16_neg (x : Big) : (-x).l16 = -x.l16 := rfl
@[simp] theorem l16_sub (x y : Big) : (x-y).l16 = x.l16 - y.l16 := rfl
@[simp] theorem l17_neg (x : Big) : (-x).l17 = -x.l17 := rfl
@[simp] theorem l17_sub (x y : Big) : (x-y).l17 = x.l17 - y.l17 := rfl
@[simp] theorem l18_neg (x : Big) : (-x).l18 = -x.l18 := rfl
@[simp] theorem l18_sub (x y : Big) : (x-y).l18 = x.l18 - y.l18 := rfl
@[simp] theorem l19_neg (x : Big) : (-x).l19 = -x.l19 := rfl
@[simp] theorem l19_sub (x y : Big) : (x-y).l19 = x.l19 - y.l19 := rfl
@[simp] theorem l20_neg (x : Big) : (-x).l20 = -x.l20 := rfl
@[simp] theorem l20_sub (x y : Big) : (x-y).l20 = x.l20 - y.l20 := rfl
end Big

def Small := ((((Base × Base) × (Base × (Base × Base))) × ((Base × BitK) × (BitK × (BitK × BitK)))) × (((BitK × BitK) × (BitK × (BitK × BitK))) × ((BitK × (BitK × BitK)) × (BitK × (BitK × BitK)))))
namespace Small

instance : Finite Small := inferInstanceAs (Finite ((((Base × Base) × (Base × (Base × Base))) × ((Base × BitK) × (BitK × (BitK × BitK)))) × (((BitK × BitK) × (BitK × (BitK × BitK))) × ((BitK × (BitK × BitK)) × (BitK × (BitK × BitK))))))
instance : AddCommGroup Small := inferInstanceAs (AddCommGroup ((((Base × Base) × (Base × (Base × Base))) × ((Base × BitK) × (BitK × (BitK × BitK)))) × (((BitK × BitK) × (BitK × (BitK × BitK))) × ((BitK × (BitK × BitK)) × (BitK × (BitK × BitK))))))
def build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : Small := ((((v0, v1), (v2, (v3, v4))), ((v5, v6), (v7, (v8, v9)))), (((v10, v11), (v12, (v13, v14))), ((v15, (v16, v17)), (v18, (v19, v20)))))
def d0 (x : Small) : Base := x.1.1.1.1
def d1 (x : Small) : Base := x.1.1.1.2
def d2 (x : Small) : Base := x.1.1.2.1
def e0 (x : Small) : Base := x.1.1.2.2.1
def e1 (x : Small) : Base := x.1.1.2.2.2
def e2 (x : Small) : Base := x.1.2.1.1
def l1 (x : Small) : BitK := x.1.2.1.2
def l2 (x : Small) : BitK := x.1.2.2.1
def l3 (x : Small) : BitK := x.1.2.2.2.1
def l4 (x : Small) : BitK := x.1.2.2.2.2
def l5 (x : Small) : BitK := x.2.1.1.1
def l6 (x : Small) : BitK := x.2.1.1.2
def l7 (x : Small) : BitK := x.2.1.2.1
def l8 (x : Small) : BitK := x.2.1.2.2.1
def l9 (x : Small) : BitK := x.2.1.2.2.2
def l10 (x : Small) : BitK := x.2.2.1.1
def l11 (x : Small) : BitK := x.2.2.1.2.1
def l12 (x : Small) : BitK := x.2.2.1.2.2
def l13 (x : Small) : BitK := x.2.2.2.1
def l14 (x : Small) : BitK := x.2.2.2.2.1
def l15 (x : Small) : BitK := x.2.2.2.2.2
theorem ext {x y : Small}
    (h0 : x.d0 = y.d0)
    (h1 : x.d1 = y.d1)
    (h2 : x.d2 = y.d2)
    (h3 : x.e0 = y.e0)
    (h4 : x.e1 = y.e1)
    (h5 : x.e2 = y.e2)
    (h6 : x.l1 = y.l1)
    (h7 : x.l2 = y.l2)
    (h8 : x.l3 = y.l3)
    (h9 : x.l4 = y.l4)
    (h10 : x.l5 = y.l5)
    (h11 : x.l6 = y.l6)
    (h12 : x.l7 = y.l7)
    (h13 : x.l8 = y.l8)
    (h14 : x.l9 = y.l9)
    (h15 : x.l10 = y.l10)
    (h16 : x.l11 = y.l11)
    (h17 : x.l12 = y.l12)
    (h18 : x.l13 = y.l13)
    (h19 : x.l14 = y.l14)
    (h20 : x.l15 = y.l15) : x = y :=
  (Prod.ext (Prod.ext (Prod.ext (Prod.ext h0 h1) (Prod.ext h2 (Prod.ext h3 h4))) (Prod.ext (Prod.ext h5 h6) (Prod.ext h7 (Prod.ext h8 h9)))) (Prod.ext (Prod.ext (Prod.ext h10 h11) (Prod.ext h12 (Prod.ext h13 h14))) (Prod.ext (Prod.ext h15 (Prod.ext h16 h17)) (Prod.ext h18 (Prod.ext h19 h20)))))
instance : One Small := ⟨(Small.build 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)⟩
instance : Mul Small := ⟨fun x y => (Small.build (x.d0*y.d0) (x.d0*y.d1 + x.d1*y.d0 + beta*x.e0*y.e0) (x.d0*y.d2 + x.d1*y.d1 + x.d2*y.d0 + beta*x.e0*y.e1 + beta*x.e1*y.e0) (x.d0*y.e0 + x.e0*y.d0 + alpha*x.e0*y.e0) (x.d0*y.e1 + x.d1*y.e0 + x.e0*y.d1 + alpha*x.e0*y.e1 + x.e1*y.d0 + alpha*x.e1*y.e0) (x.d0*y.e2 + x.d1*y.e1 + x.d2*y.e0 + x.e0*y.d2 + alpha*x.e0*y.e2 + x.e1*y.d1 + alpha*x.e1*y.e1 + x.e2*y.d0 + alpha*x.e2*y.e0) (x.d0.k*y.l1 + y.d0.k*x.l1 + x.d0.u*y.l8 + y.d0.u*x.l8 + x.d0.v*y.l14 + y.d0.v*x.l14 + x.d0.w*y.l10 + y.d0.w*x.l10 + x.d1.k*y.l6 + y.d1.k*x.l6 + x.d1.u*y.l12 + y.d1.u*x.l12 + x.d2.k*y.l10 + y.d2.k*x.l10 + x.e0.k*y.l8 + y.e0.k*x.l8 + x.e0.u*y.l14 + y.e0.u*x.l14 + x.e1.k*y.l12 + y.e1.k*x.l12) (x.d0.k*y.l2 + y.d0.k*x.l2 + x.d0.u*y.l9 + y.d0.u*x.l9 + x.d0.v*y.l15 + y.d0.v*x.l15 + x.d0.w*y.l11 + y.d0.w*x.l11 + x.d1.k*y.l7 + y.d1.k*x.l7 + x.d1.u*y.l13 + y.d1.u*x.l13 + x.d2.k*y.l11 + y.d2.k*x.l11 + x.e0.k*y.l9 + y.e0.k*x.l9 + x.e0.u*y.l15 + y.e0.u*x.l15 + x.e1.k*y.l13 + y.e1.k*x.l13) (x.d0.k*y.l3 + y.d0.k*x.l3 + (-x.d0.u)*y.l10 + (-y.d0.u)*x.l10 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d0.w*y.l13 + y.d0.w*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15) (x.d0.k*y.l4 + y.d0.k*x.l4 + (-x.d0.u)*y.l11 + (-y.d0.u)*x.l11 + x.d0.w*y.l14 + y.d0.w*x.l14 + x.d1.k*y.l14 + y.d1.k*x.l14) (x.d0.k*y.l5 + y.d0.k*x.l5 + (-x.d0.u)*y.l12 + (-y.d0.u)*x.l12 + x.d0.w*y.l15 + y.d0.w*x.l15 + x.d1.k*y.l15 + y.d1.k*x.l15) (x.d0.k*y.l6 + y.d0.k*x.l6 + x.d0.u*y.l12 + y.d0.u*x.l12 + x.d1.k*y.l10 + y.d1.k*x.l10 + x.e0.k*y.l12 + y.e0.k*x.l12) (x.d0.k*y.l7 + y.d0.k*x.l7 + x.d0.u*y.l13 + y.d0.u*x.l13 + x.d1.k*y.l11 + y.d1.k*x.l11 + x.e0.k*y.l13 + y.e0.k*x.l13) (x.d0.k*y.l8 + y.d0.k*x.l8 + x.d0.u*y.l14 + y.d0.u*x.l14 + x.d1.k*y.l12 + y.d1.k*x.l12 + x.e0.k*y.l14 + y.e0.k*x.l14) (x.d0.k*y.l9 + y.d0.k*x.l9 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d1.k*y.l13 + y.d1.k*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15) (x.d0.k*y.l10 + y.d0.k*x.l10) (x.d0.k*y.l11 + y.d0.k*x.l11) (x.d0.k*y.l12 + y.d0.k*x.l12) (x.d0.k*y.l13 + y.d0.k*x.l13) (x.d0.k*y.l14 + y.d0.k*x.l14) (x.d0.k*y.l15 + y.d0.k*x.l15))⟩
@[simp] theorem d0_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).d0 = v0 := rfl
@[simp] theorem d0_zero : (0 : Small).d0 = 0 := rfl
@[simp] theorem d0_one : (1 : Small).d0 = 1 := rfl
@[simp] theorem d0_add (x y : Small) : (x+y : Small).d0 = x.d0 + y.d0 := rfl
@[simp] theorem d0_mul (x y : Small) : (x*y : Small).d0 = x.d0*y.d0 := rfl
@[simp] theorem d1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).d1 = v1 := rfl
@[simp] theorem d1_zero : (0 : Small).d1 = 0 := rfl
@[simp] theorem d1_one : (1 : Small).d1 = 0 := rfl
@[simp] theorem d1_add (x y : Small) : (x+y : Small).d1 = x.d1 + y.d1 := rfl
@[simp] theorem d1_mul (x y : Small) : (x*y : Small).d1 = x.d0*y.d1 + x.d1*y.d0 + beta*x.e0*y.e0 := rfl
@[simp] theorem d2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).d2 = v2 := rfl
@[simp] theorem d2_zero : (0 : Small).d2 = 0 := rfl
@[simp] theorem d2_one : (1 : Small).d2 = 0 := rfl
@[simp] theorem d2_add (x y : Small) : (x+y : Small).d2 = x.d2 + y.d2 := rfl
@[simp] theorem d2_mul (x y : Small) : (x*y : Small).d2 = x.d0*y.d2 + x.d1*y.d1 + x.d2*y.d0 + beta*x.e0*y.e1 + beta*x.e1*y.e0 := rfl
@[simp] theorem e0_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).e0 = v3 := rfl
@[simp] theorem e0_zero : (0 : Small).e0 = 0 := rfl
@[simp] theorem e0_one : (1 : Small).e0 = 0 := rfl
@[simp] theorem e0_add (x y : Small) : (x+y : Small).e0 = x.e0 + y.e0 := rfl
@[simp] theorem e0_mul (x y : Small) : (x*y : Small).e0 = x.d0*y.e0 + x.e0*y.d0 + alpha*x.e0*y.e0 := rfl
@[simp] theorem e1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).e1 = v4 := rfl
@[simp] theorem e1_zero : (0 : Small).e1 = 0 := rfl
@[simp] theorem e1_one : (1 : Small).e1 = 0 := rfl
@[simp] theorem e1_add (x y : Small) : (x+y : Small).e1 = x.e1 + y.e1 := rfl
@[simp] theorem e1_mul (x y : Small) : (x*y : Small).e1 = x.d0*y.e1 + x.d1*y.e0 + x.e0*y.d1 + alpha*x.e0*y.e1 + x.e1*y.d0 + alpha*x.e1*y.e0 := rfl
@[simp] theorem e2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).e2 = v5 := rfl
@[simp] theorem e2_zero : (0 : Small).e2 = 0 := rfl
@[simp] theorem e2_one : (1 : Small).e2 = 0 := rfl
@[simp] theorem e2_add (x y : Small) : (x+y : Small).e2 = x.e2 + y.e2 := rfl
@[simp] theorem e2_mul (x y : Small) : (x*y : Small).e2 = x.d0*y.e2 + x.d1*y.e1 + x.d2*y.e0 + x.e0*y.d2 + alpha*x.e0*y.e2 + x.e1*y.d1 + alpha*x.e1*y.e1 + x.e2*y.d0 + alpha*x.e2*y.e0 := rfl
@[simp] theorem l1_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l1 = v6 := rfl
@[simp] theorem l1_zero : (0 : Small).l1 = 0 := rfl
@[simp] theorem l1_one : (1 : Small).l1 = 0 := rfl
@[simp] theorem l1_add (x y : Small) : (x+y : Small).l1 = x.l1 + y.l1 := rfl
@[simp] theorem l1_mul (x y : Small) : (x*y : Small).l1 = x.d0.k*y.l1 + y.d0.k*x.l1 + x.d0.u*y.l8 + y.d0.u*x.l8 + x.d0.v*y.l14 + y.d0.v*x.l14 + x.d0.w*y.l10 + y.d0.w*x.l10 + x.d1.k*y.l6 + y.d1.k*x.l6 + x.d1.u*y.l12 + y.d1.u*x.l12 + x.d2.k*y.l10 + y.d2.k*x.l10 + x.e0.k*y.l8 + y.e0.k*x.l8 + x.e0.u*y.l14 + y.e0.u*x.l14 + x.e1.k*y.l12 + y.e1.k*x.l12 := rfl
@[simp] theorem l2_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l2 = v7 := rfl
@[simp] theorem l2_zero : (0 : Small).l2 = 0 := rfl
@[simp] theorem l2_one : (1 : Small).l2 = 0 := rfl
@[simp] theorem l2_add (x y : Small) : (x+y : Small).l2 = x.l2 + y.l2 := rfl
@[simp] theorem l2_mul (x y : Small) : (x*y : Small).l2 = x.d0.k*y.l2 + y.d0.k*x.l2 + x.d0.u*y.l9 + y.d0.u*x.l9 + x.d0.v*y.l15 + y.d0.v*x.l15 + x.d0.w*y.l11 + y.d0.w*x.l11 + x.d1.k*y.l7 + y.d1.k*x.l7 + x.d1.u*y.l13 + y.d1.u*x.l13 + x.d2.k*y.l11 + y.d2.k*x.l11 + x.e0.k*y.l9 + y.e0.k*x.l9 + x.e0.u*y.l15 + y.e0.u*x.l15 + x.e1.k*y.l13 + y.e1.k*x.l13 := rfl
@[simp] theorem l3_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l3 = v8 := rfl
@[simp] theorem l3_zero : (0 : Small).l3 = 0 := rfl
@[simp] theorem l3_one : (1 : Small).l3 = 0 := rfl
@[simp] theorem l3_add (x y : Small) : (x+y : Small).l3 = x.l3 + y.l3 := rfl
@[simp] theorem l3_mul (x y : Small) : (x*y : Small).l3 = x.d0.k*y.l3 + y.d0.k*x.l3 + (-x.d0.u)*y.l10 + (-y.d0.u)*x.l10 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d0.w*y.l13 + y.d0.w*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15 := rfl
@[simp] theorem l4_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l4 = v9 := rfl
@[simp] theorem l4_zero : (0 : Small).l4 = 0 := rfl
@[simp] theorem l4_one : (1 : Small).l4 = 0 := rfl
@[simp] theorem l4_add (x y : Small) : (x+y : Small).l4 = x.l4 + y.l4 := rfl
@[simp] theorem l4_mul (x y : Small) : (x*y : Small).l4 = x.d0.k*y.l4 + y.d0.k*x.l4 + (-x.d0.u)*y.l11 + (-y.d0.u)*x.l11 + x.d0.w*y.l14 + y.d0.w*x.l14 + x.d1.k*y.l14 + y.d1.k*x.l14 := rfl
@[simp] theorem l5_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l5 = v10 := rfl
@[simp] theorem l5_zero : (0 : Small).l5 = 0 := rfl
@[simp] theorem l5_one : (1 : Small).l5 = 0 := rfl
@[simp] theorem l5_add (x y : Small) : (x+y : Small).l5 = x.l5 + y.l5 := rfl
@[simp] theorem l5_mul (x y : Small) : (x*y : Small).l5 = x.d0.k*y.l5 + y.d0.k*x.l5 + (-x.d0.u)*y.l12 + (-y.d0.u)*x.l12 + x.d0.w*y.l15 + y.d0.w*x.l15 + x.d1.k*y.l15 + y.d1.k*x.l15 := rfl
@[simp] theorem l6_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l6 = v11 := rfl
@[simp] theorem l6_zero : (0 : Small).l6 = 0 := rfl
@[simp] theorem l6_one : (1 : Small).l6 = 0 := rfl
@[simp] theorem l6_add (x y : Small) : (x+y : Small).l6 = x.l6 + y.l6 := rfl
@[simp] theorem l6_mul (x y : Small) : (x*y : Small).l6 = x.d0.k*y.l6 + y.d0.k*x.l6 + x.d0.u*y.l12 + y.d0.u*x.l12 + x.d1.k*y.l10 + y.d1.k*x.l10 + x.e0.k*y.l12 + y.e0.k*x.l12 := rfl
@[simp] theorem l7_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l7 = v12 := rfl
@[simp] theorem l7_zero : (0 : Small).l7 = 0 := rfl
@[simp] theorem l7_one : (1 : Small).l7 = 0 := rfl
@[simp] theorem l7_add (x y : Small) : (x+y : Small).l7 = x.l7 + y.l7 := rfl
@[simp] theorem l7_mul (x y : Small) : (x*y : Small).l7 = x.d0.k*y.l7 + y.d0.k*x.l7 + x.d0.u*y.l13 + y.d0.u*x.l13 + x.d1.k*y.l11 + y.d1.k*x.l11 + x.e0.k*y.l13 + y.e0.k*x.l13 := rfl
@[simp] theorem l8_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l8 = v13 := rfl
@[simp] theorem l8_zero : (0 : Small).l8 = 0 := rfl
@[simp] theorem l8_one : (1 : Small).l8 = 0 := rfl
@[simp] theorem l8_add (x y : Small) : (x+y : Small).l8 = x.l8 + y.l8 := rfl
@[simp] theorem l8_mul (x y : Small) : (x*y : Small).l8 = x.d0.k*y.l8 + y.d0.k*x.l8 + x.d0.u*y.l14 + y.d0.u*x.l14 + x.d1.k*y.l12 + y.d1.k*x.l12 + x.e0.k*y.l14 + y.e0.k*x.l14 := rfl
@[simp] theorem l9_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l9 = v14 := rfl
@[simp] theorem l9_zero : (0 : Small).l9 = 0 := rfl
@[simp] theorem l9_one : (1 : Small).l9 = 0 := rfl
@[simp] theorem l9_add (x y : Small) : (x+y : Small).l9 = x.l9 + y.l9 := rfl
@[simp] theorem l9_mul (x y : Small) : (x*y : Small).l9 = x.d0.k*y.l9 + y.d0.k*x.l9 + x.d0.u*y.l15 + y.d0.u*x.l15 + x.d1.k*y.l13 + y.d1.k*x.l13 + x.e0.k*y.l15 + y.e0.k*x.l15 := rfl
@[simp] theorem l10_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l10 = v15 := rfl
@[simp] theorem l10_zero : (0 : Small).l10 = 0 := rfl
@[simp] theorem l10_one : (1 : Small).l10 = 0 := rfl
@[simp] theorem l10_add (x y : Small) : (x+y : Small).l10 = x.l10 + y.l10 := rfl
@[simp] theorem l10_mul (x y : Small) : (x*y : Small).l10 = x.d0.k*y.l10 + y.d0.k*x.l10 := rfl
@[simp] theorem l11_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l11 = v16 := rfl
@[simp] theorem l11_zero : (0 : Small).l11 = 0 := rfl
@[simp] theorem l11_one : (1 : Small).l11 = 0 := rfl
@[simp] theorem l11_add (x y : Small) : (x+y : Small).l11 = x.l11 + y.l11 := rfl
@[simp] theorem l11_mul (x y : Small) : (x*y : Small).l11 = x.d0.k*y.l11 + y.d0.k*x.l11 := rfl
@[simp] theorem l12_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l12 = v17 := rfl
@[simp] theorem l12_zero : (0 : Small).l12 = 0 := rfl
@[simp] theorem l12_one : (1 : Small).l12 = 0 := rfl
@[simp] theorem l12_add (x y : Small) : (x+y : Small).l12 = x.l12 + y.l12 := rfl
@[simp] theorem l12_mul (x y : Small) : (x*y : Small).l12 = x.d0.k*y.l12 + y.d0.k*x.l12 := rfl
@[simp] theorem l13_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l13 = v18 := rfl
@[simp] theorem l13_zero : (0 : Small).l13 = 0 := rfl
@[simp] theorem l13_one : (1 : Small).l13 = 0 := rfl
@[simp] theorem l13_add (x y : Small) : (x+y : Small).l13 = x.l13 + y.l13 := rfl
@[simp] theorem l13_mul (x y : Small) : (x*y : Small).l13 = x.d0.k*y.l13 + y.d0.k*x.l13 := rfl
@[simp] theorem l14_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l14 = v19 := rfl
@[simp] theorem l14_zero : (0 : Small).l14 = 0 := rfl
@[simp] theorem l14_one : (1 : Small).l14 = 0 := rfl
@[simp] theorem l14_add (x y : Small) : (x+y : Small).l14 = x.l14 + y.l14 := rfl
@[simp] theorem l14_mul (x y : Small) : (x*y : Small).l14 = x.d0.k*y.l14 + y.d0.k*x.l14 := rfl
@[simp] theorem l15_build (v0 : Base) (v1 : Base) (v2 : Base) (v3 : Base) (v4 : Base) (v5 : Base) (v6 : BitK) (v7 : BitK) (v8 : BitK) (v9 : BitK) (v10 : BitK) (v11 : BitK) (v12 : BitK) (v13 : BitK) (v14 : BitK) (v15 : BitK) (v16 : BitK) (v17 : BitK) (v18 : BitK) (v19 : BitK) (v20 : BitK) : (Small.build v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20).l15 = v20 := rfl
@[simp] theorem l15_zero : (0 : Small).l15 = 0 := rfl
@[simp] theorem l15_one : (1 : Small).l15 = 0 := rfl
@[simp] theorem l15_add (x y : Small) : (x+y : Small).l15 = x.l15 + y.l15 := rfl
@[simp] theorem l15_mul (x y : Small) : (x*y : Small).l15 = x.d0.k*y.l15 + y.d0.k*x.l15 := rfl
set_option maxHeartbeats 3000000 in
theorem unitL (x : Small) : 1*x = x := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem unitR (x : Small) : x*1 = x := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem zeroL (x : Small) : 0*x = 0 := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem zeroR (x : Small) : x*0 = 0 := by
  apply ext <;> simp [alpha,beta]

set_option maxHeartbeats 3000000 in
theorem comm (x y : Small) : x*y = y*x := by
  apply ext <;> simp [alpha,beta] <;> ring

set_option maxHeartbeats 3000000 in
theorem assoc (x y z : Small) : x*y*z = x*(y*z) := by
  apply ext <;> simp [alpha,beta] <;> ring

set_option maxHeartbeats 3000000 in
theorem dist (x y z : Small) : x*(y+z) = x*y+x*z := by
  apply ext <;> simp [alpha,beta] <;> ring

instance : CommRing Small where
  mul_zero := zeroR
  zero_mul := zeroL
  one_mul := unitL
  mul_one := unitR
  mul_comm := comm
  mul_assoc := assoc
  left_distrib := dist
  right_distrib x y z := by rw [comm,dist,comm z x,comm z y]

@[simp] theorem d0_neg (x : Small) : (-x).d0 = -x.d0 := rfl
@[simp] theorem d0_sub (x y : Small) : (x-y).d0 = x.d0 - y.d0 := rfl
@[simp] theorem d1_neg (x : Small) : (-x).d1 = -x.d1 := rfl
@[simp] theorem d1_sub (x y : Small) : (x-y).d1 = x.d1 - y.d1 := rfl
@[simp] theorem d2_neg (x : Small) : (-x).d2 = -x.d2 := rfl
@[simp] theorem d2_sub (x y : Small) : (x-y).d2 = x.d2 - y.d2 := rfl
@[simp] theorem e0_neg (x : Small) : (-x).e0 = -x.e0 := rfl
@[simp] theorem e0_sub (x y : Small) : (x-y).e0 = x.e0 - y.e0 := rfl
@[simp] theorem e1_neg (x : Small) : (-x).e1 = -x.e1 := rfl
@[simp] theorem e1_sub (x y : Small) : (x-y).e1 = x.e1 - y.e1 := rfl
@[simp] theorem e2_neg (x : Small) : (-x).e2 = -x.e2 := rfl
@[simp] theorem e2_sub (x y : Small) : (x-y).e2 = x.e2 - y.e2 := rfl
@[simp] theorem l1_neg (x : Small) : (-x).l1 = -x.l1 := rfl
@[simp] theorem l1_sub (x y : Small) : (x-y).l1 = x.l1 - y.l1 := rfl
@[simp] theorem l2_neg (x : Small) : (-x).l2 = -x.l2 := rfl
@[simp] theorem l2_sub (x y : Small) : (x-y).l2 = x.l2 - y.l2 := rfl
@[simp] theorem l3_neg (x : Small) : (-x).l3 = -x.l3 := rfl
@[simp] theorem l3_sub (x y : Small) : (x-y).l3 = x.l3 - y.l3 := rfl
@[simp] theorem l4_neg (x : Small) : (-x).l4 = -x.l4 := rfl
@[simp] theorem l4_sub (x y : Small) : (x-y).l4 = x.l4 - y.l4 := rfl
@[simp] theorem l5_neg (x : Small) : (-x).l5 = -x.l5 := rfl
@[simp] theorem l5_sub (x y : Small) : (x-y).l5 = x.l5 - y.l5 := rfl
@[simp] theorem l6_neg (x : Small) : (-x).l6 = -x.l6 := rfl
@[simp] theorem l6_sub (x y : Small) : (x-y).l6 = x.l6 - y.l6 := rfl
@[simp] theorem l7_neg (x : Small) : (-x).l7 = -x.l7 := rfl
@[simp] theorem l7_sub (x y : Small) : (x-y).l7 = x.l7 - y.l7 := rfl
@[simp] theorem l8_neg (x : Small) : (-x).l8 = -x.l8 := rfl
@[simp] theorem l8_sub (x y : Small) : (x-y).l8 = x.l8 - y.l8 := rfl
@[simp] theorem l9_neg (x : Small) : (-x).l9 = -x.l9 := rfl
@[simp] theorem l9_sub (x y : Small) : (x-y).l9 = x.l9 - y.l9 := rfl
@[simp] theorem l10_neg (x : Small) : (-x).l10 = -x.l10 := rfl
@[simp] theorem l10_sub (x y : Small) : (x-y).l10 = x.l10 - y.l10 := rfl
@[simp] theorem l11_neg (x : Small) : (-x).l11 = -x.l11 := rfl
@[simp] theorem l11_sub (x y : Small) : (x-y).l11 = x.l11 - y.l11 := rfl
@[simp] theorem l12_neg (x : Small) : (-x).l12 = -x.l12 := rfl
@[simp] theorem l12_sub (x y : Small) : (x-y).l12 = x.l12 - y.l12 := rfl
@[simp] theorem l13_neg (x : Small) : (-x).l13 = -x.l13 := rfl
@[simp] theorem l13_sub (x y : Small) : (x-y).l13 = x.l13 - y.l13 := rfl
@[simp] theorem l14_neg (x : Small) : (-x).l14 = -x.l14 := rfl
@[simp] theorem l14_sub (x y : Small) : (x-y).l14 = x.l14 - y.l14 := rfl
@[simp] theorem l15_neg (x : Small) : (-x).l15 = -x.l15 := rfl
@[simp] theorem l15_sub (x y : Small) : (x-y).l15 = x.l15 - y.l15 := rfl
end Small

def xx  : Big :=
  (Big.build 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

def zz  : Big :=
  (Big.build 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

def yy  : Big :=
  (Big.build (-alpha) 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

def ww  : Big :=
  (Big.build beta 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

def constB : Big →+* Base where
  toFun := Big.d0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

set_option maxHeartbeats 2000000 in
theorem nilX : xx ∈ nilradical Big := by
  apply mem_nilradical.mpr
  refine ⟨4,?_⟩
  rw [pow_succ,pow_succ,pow_two]
  apply Big.ext <;> simp [xx,alpha,beta]

set_option maxHeartbeats 4000000 in
theorem nilZ : zz ∈ nilradical Big := by
  apply mem_nilradical.mpr
  refine ⟨4,?_⟩
  rw [pow_succ,pow_succ,pow_two]
  apply Big.ext <;> simp [zz,alpha,beta] <;> apply Base.ext <;> simp

set_option maxHeartbeats 3000000 in
instance : IsLocalRing Big := by
  apply localOfNil constB
  · exact fun a => ⟨(Big.build a 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0),rfl⟩
  intro b hb
  change b.d0 = 0 at hb
  let r := (Big.build b.d1 b.d2 b.d3 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
  let s := (Big.build b.e0 b.e1 b.e2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
  let v := (Big.build 0 0 0 0 0 0 0 b.l1 b.l2 b.l3 b.l4 b.l5 b.l6 b.l7 b.l8 b.l9 b.l10 b.l11 b.l12 b.l13 b.l14 b.l15 b.l16 b.l17 b.l18 b.l19 b.l20)
  have eq : b = r*xx + s*zz + v := by
    apply Big.ext <;> simp [r,s,v,xx,zz,hb,alpha,beta]
  have hv : v ∈ nilradical Big := by
    apply mem_nilradical.mpr
    refine ⟨2,?_⟩
    rw [pow_two]
    apply Big.ext <;> simp [v]
  rw [eq]
  exact mem_nilradical.mp ((nilradical Big).add_mem
    ((nilradical Big).add_mem ((nilradical Big).mul_mem_left r nilX)
    ((nilradical Big).mul_mem_left s nilZ)) hv)

def reduceB : Big →+* Small where
  toFun b := (Small.build b.d0 b.d1 b.d2 b.e0 b.e1 b.e2 b.l1 b.l2 b.l3 b.l4 b.l5 b.l6 b.l7 b.l8 b.l9 b.l10 b.l11 b.l12 b.l13 b.l14 b.l15)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem reduceApply (b : Big) : reduceB b =
    (Small.build b.d0 b.d1 b.d2 b.e0 b.e1 b.e2 b.l1 b.l2 b.l3 b.l4 b.l5 b.l6 b.l7 b.l8 b.l9 b.l10 b.l11 b.l12 b.l13 b.l14 b.l15) := rfl

theorem ontoB : Function.Surjective reduceB := by
  exact fun a => ⟨(Big.build a.d0 a.d1 a.d2 0 a.e0 a.e1 a.e2 a.l1 a.l2 a.l3 a.l4 a.l5 a.l6 a.l7 a.l8 a.l9 a.l10 a.l11 a.l12 a.l13 a.l14 a.l15 0 0 0 0 0),rfl⟩

instance : Nontrivial Small := by
  have h : (0 : Small) ≠ 1 := fun e => zero_ne_one (α := Base) (congrArg Small.d0 e)
  exact ⟨⟨0,1,h⟩⟩

def Face := ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK)))
namespace Face

instance : Finite Face := inferInstanceAs (Finite ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))))
instance : AddCommGroup Face := inferInstanceAs (AddCommGroup ((Base × (BitK × BitK)) × ((BitK × BitK) × (BitK × BitK))))
def build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : Face := ((v0, (v1, v2)), ((v3, v4), (v5, v6)))
def d0 (x : Face) : Base := x.1.1
def l10 (x : Face) : BitK := x.1.2.1
def l11 (x : Face) : BitK := x.1.2.2
def l12 (x : Face) : BitK := x.2.1.1
def l13 (x : Face) : BitK := x.2.1.2
def l14 (x : Face) : BitK := x.2.2.1
def l15 (x : Face) : BitK := x.2.2.2
theorem ext {x y : Face}
    (h0 : x.d0 = y.d0)
    (h1 : x.l10 = y.l10)
    (h2 : x.l11 = y.l11)
    (h3 : x.l12 = y.l12)
    (h4 : x.l13 = y.l13)
    (h5 : x.l14 = y.l14)
    (h6 : x.l15 = y.l15) : x = y :=
  (Prod.ext (Prod.ext h0 (Prod.ext h1 h2)) (Prod.ext (Prod.ext h3 h4) (Prod.ext h5 h6)))
instance : One Face := ⟨(Face.build 1 0 0 0 0 0 0)⟩
instance : Mul Face := ⟨fun x y => (Face.build (x.d0*y.d0) (x.d0.k*y.l10 + y.d0.k*x.l10) (x.d0.k*y.l11 + y.d0.k*x.l11) (x.d0.k*y.l12 + y.d0.k*x.l12) (x.d0.k*y.l13 + y.d0.k*x.l13) (x.d0.k*y.l14 + y.d0.k*x.l14) (x.d0.k*y.l15 + y.d0.k*x.l15))⟩
@[simp] theorem d0_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).d0 = v0 := rfl
@[simp] theorem d0_zero : (0 : Face).d0 = 0 := rfl
@[simp] theorem d0_one : (1 : Face).d0 = 1 := rfl
@[simp] theorem d0_add (x y : Face) : (x+y : Face).d0 = x.d0 + y.d0 := rfl
@[simp] theorem d0_mul (x y : Face) : (x*y : Face).d0 = x.d0*y.d0 := rfl
@[simp] theorem l10_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l10 = v1 := rfl
@[simp] theorem l10_zero : (0 : Face).l10 = 0 := rfl
@[simp] theorem l10_one : (1 : Face).l10 = 0 := rfl
@[simp] theorem l10_add (x y : Face) : (x+y : Face).l10 = x.l10 + y.l10 := rfl
@[simp] theorem l10_mul (x y : Face) : (x*y : Face).l10 = x.d0.k*y.l10 + y.d0.k*x.l10 := rfl
@[simp] theorem l11_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l11 = v2 := rfl
@[simp] theorem l11_zero : (0 : Face).l11 = 0 := rfl
@[simp] theorem l11_one : (1 : Face).l11 = 0 := rfl
@[simp] theorem l11_add (x y : Face) : (x+y : Face).l11 = x.l11 + y.l11 := rfl
@[simp] theorem l11_mul (x y : Face) : (x*y : Face).l11 = x.d0.k*y.l11 + y.d0.k*x.l11 := rfl
@[simp] theorem l12_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l12 = v3 := rfl
@[simp] theorem l12_zero : (0 : Face).l12 = 0 := rfl
@[simp] theorem l12_one : (1 : Face).l12 = 0 := rfl
@[simp] theorem l12_add (x y : Face) : (x+y : Face).l12 = x.l12 + y.l12 := rfl
@[simp] theorem l12_mul (x y : Face) : (x*y : Face).l12 = x.d0.k*y.l12 + y.d0.k*x.l12 := rfl
@[simp] theorem l13_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l13 = v4 := rfl
@[simp] theorem l13_zero : (0 : Face).l13 = 0 := rfl
@[simp] theorem l13_one : (1 : Face).l13 = 0 := rfl
@[simp] theorem l13_add (x y : Face) : (x+y : Face).l13 = x.l13 + y.l13 := rfl
@[simp] theorem l13_mul (x y : Face) : (x*y : Face).l13 = x.d0.k*y.l13 + y.d0.k*x.l13 := rfl
@[simp] theorem l14_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l14 = v5 := rfl
@[simp] theorem l14_zero : (0 : Face).l14 = 0 := rfl
@[simp] theorem l14_one : (1 : Face).l14 = 0 := rfl
@[simp] theorem l14_add (x y : Face) : (x+y : Face).l14 = x.l14 + y.l14 := rfl
@[simp] theorem l14_mul (x y : Face) : (x*y : Face).l14 = x.d0.k*y.l14 + y.d0.k*x.l14 := rfl
@[simp] theorem l15_build (v0 : Base) (v1 : BitK) (v2 : BitK) (v3 : BitK) (v4 : BitK) (v5 : BitK) (v6 : BitK) : (Face.build v0 v1 v2 v3 v4 v5 v6).l15 = v6 := rfl
@[simp] theorem l15_zero : (0 : Face).l15 = 0 := rfl
@[simp] theorem l15_one : (1 : Face).l15 = 0 := rfl
@[simp] theorem l15_add (x y : Face) : (x+y : Face).l15 = x.l15 + y.l15 := rfl
@[simp] theorem l15_mul (x y : Face) : (x*y : Face).l15 = x.d0.k*y.l15 + y.d0.k*x.l15 := rfl
set_option maxHeartbeats 600000 in
theorem unitL (x : Face) : 1*x = x := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem unitR (x : Face) : x*1 = x := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem zeroL (x : Face) : 0*x = 0 := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem zeroR (x : Face) : x*0 = 0 := by
  apply ext <;> simp

set_option maxHeartbeats 600000 in
theorem comm (x y : Face) : x*y = y*x := by
  apply ext <;> simp  <;> ring

set_option maxHeartbeats 600000 in
theorem assoc (x y z : Face) : x*y*z = x*(y*z) := by
  apply ext <;> simp  <;> ring

set_option maxHeartbeats 600000 in
theorem dist (x y z : Face) : x*(y+z) = x*y+x*z := by
  apply ext <;> simp  <;> ring

instance : CommRing Face where
  mul_zero := zeroR
  zero_mul := zeroL
  one_mul := unitL
  mul_one := unitR
  mul_comm := comm
  mul_assoc := assoc
  left_distrib := dist
  right_distrib x y z := by rw [comm,dist,comm z x,comm z y]

@[simp] theorem d0_neg (x : Face) : (-x).d0 = -x.d0 := rfl
@[simp] theorem d0_sub (x y : Face) : (x-y).d0 = x.d0 - y.d0 := rfl
@[simp] theorem l10_neg (x : Face) : (-x).l10 = -x.l10 := rfl
@[simp] theorem l10_sub (x y : Face) : (x-y).l10 = x.l10 - y.l10 := rfl
@[simp] theorem l11_neg (x : Face) : (-x).l11 = -x.l11 := rfl
@[simp] theorem l11_sub (x y : Face) : (x-y).l11 = x.l11 - y.l11 := rfl
@[simp] theorem l12_neg (x : Face) : (-x).l12 = -x.l12 := rfl
@[simp] theorem l12_sub (x y : Face) : (x-y).l12 = x.l12 - y.l12 := rfl
@[simp] theorem l13_neg (x : Face) : (-x).l13 = -x.l13 := rfl
@[simp] theorem l13_sub (x y : Face) : (x-y).l13 = x.l13 - y.l13 := rfl
@[simp] theorem l14_neg (x : Face) : (-x).l14 = -x.l14 := rfl
@[simp] theorem l14_sub (x y : Face) : (x-y).l14 = x.l14 - y.l14 := rfl
@[simp] theorem l15_neg (x : Face) : (-x).l15 = -x.l15 := rfl
@[simp] theorem l15_sub (x y : Face) : (x-y).l15 = x.l15 - y.l15 := rfl
end Face

def face : Surface Base Face where
  eps := eps
  c := { toFun := Face.d0, map_zero' := rfl, map_one' := rfl,
         map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  b := { toFun := Face.l10, map_zero' := rfl, map_add' := fun _ _ => rfl }
  v := { toFun := fun b => ![b.l11, b.l12, b.l13, b.l14, b.l15], map_zero' := by funext i; fin_cases i <;> rfl,
         map_add' := fun x y => by funext i; fin_cases i <;> rfl }
  encode := by
    constructor
    · intro x y h
      have h₁ : x.d0=y.d0 := congrArg (fun z : Base × BitK × Five => z.1) h
      have h₂ : x.l10=y.l10 := congrArg (fun z : Base × BitK × Five => z.2.1) h
      have h₃ : (![x.l11, x.l12, x.l13, x.l14, x.l15] : Five) = ![y.l11, y.l12, y.l13, y.l14, y.l15] :=
        congrArg (fun z : Base × BitK × Five => z.2.2) h
      exact Face.ext h₁ h₂ (congrFun h₃ 0) (congrFun h₃ 1) (congrFun h₃ 2)
        (congrFun h₃ 3) (congrFun h₃ 4)
    · rintro ⟨c,b,v⟩
      refine ⟨(Face.build c b (v 0) (v 1) (v 2) (v 3) (v 4)),Prod.ext rfl (Prod.ext rfl ?_)⟩
      funext i
      fin_cases i <;> rfl
  bmul _ _ := rfl
  vmul _ _ := by funext i; fin_cases i <;> rfl

def markB : Big →+* Face where
  toFun b := (Face.build b.d0 b.l10 b.l11 b.l12 b.l13 b.l14 b.l15)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem markApply (b : Big) : markB b =
    (Face.build b.d0 b.l10 b.l11 b.l12 b.l13 b.l14 b.l15) := rfl

def slot : Base × Five →+ Big where
  toFun u := (Big.build 0 0 0 u.1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (u.2 0) (u.2 1) (u.2 2) (u.2 3) (u.2 4))
  map_zero' := rfl
  map_add' x y := by apply Big.ext <;> simp

theorem slotApply (u : Base × Five) : slot u =
    (Big.build 0 0 0 u.1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (u.2 0) (u.2 1) (u.2 2) (u.2 3) (u.2 4)) := rfl

theorem slotInj : Function.Injective slot := by
  intro x y h
  refine Prod.ext (congrArg Big.d3 h) ?_
  funext i
  fin_cases i

  · exact congrArg Big.l16 h
  · exact congrArg Big.l17 h
  · exact congrArg Big.l18 h
  · exact congrArg Big.l19 h
  · exact congrArg Big.l20 h

theorem kerReduce (b : Big) : reduceB b=0 ↔ ∃ u, slot u=b := by
  constructor
  · intro h
    refine ⟨(b.d3,![b.l16, b.l17, b.l18, b.l19, b.l20]),?_⟩
    apply Big.ext

    · exact (congrArg Small.d0 h).symm
    · exact (congrArg Small.d1 h).symm
    · exact (congrArg Small.d2 h).symm
    · rfl
    · exact (congrArg Small.e0 h).symm
    · exact (congrArg Small.e1 h).symm
    · exact (congrArg Small.e2 h).symm
    · exact (congrArg Small.l1 h).symm
    · exact (congrArg Small.l2 h).symm
    · exact (congrArg Small.l3 h).symm
    · exact (congrArg Small.l4 h).symm
    · exact (congrArg Small.l5 h).symm
    · exact (congrArg Small.l6 h).symm
    · exact (congrArg Small.l7 h).symm
    · exact (congrArg Small.l8 h).symm
    · exact (congrArg Small.l9 h).symm
    · exact (congrArg Small.l10 h).symm
    · exact (congrArg Small.l11 h).symm
    · exact (congrArg Small.l12 h).symm
    · exact (congrArg Small.l13 h).symm
    · exact (congrArg Small.l14 h).symm
    · exact (congrArg Small.l15 h).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rintro ⟨u,rfl⟩
    rfl

theorem slotMul (b : Big) (u : Base × Five) :
    b * slot u = slot (face.c (markB b)*u.1,face.eps (face.c (markB b)) • u.2) := by
  change b * slot u = slot (b.d0*u.1,b.d0.k • u.2)
  apply Big.ext <;> simp [slotApply]

@[local simp] theorem bitTwo : (2 : BitK) = 0 := by decide +kernel
@[local simp] theorem bitFour : (4 : BitK) = 0 := by decide +kernel

def opA := mat Small Small (reduceB xx) (reduceB zz) (reduceB yy) (reduceB ww)
def opB := mat Small Small (reduceB ww) (-reduceB zz) (-reduceB yy) (reduceB xx)
def opH (p : Big × Big) := xx * p.1 + zz * p.2

def secA (p : Small × Small) : Small × Small :=
  ((Small.build p.2.e0 p.2.e1 p.2.e2 0 0 0 0 0 0 0 0 p.1.l1 p.1.l2 0 0 ((-p.1.l3) + (-p.1.l7) + (-p.1.l8) + p.2.l3 + p.2.l4 + p.2.l5) ((-p.1.l3) + (-p.1.l8) + p.2.l4 + p.2.l5) ((-p.1.l3) + p.2.l5) ((-p.1.l3) + p.1.l9) p.1.l4 p.1.l5), (Small.build p.1.e0 p.1.e1 p.1.e2 0 0 0 0 0 0 0 0 0 0 0 0 p.2.l1 p.2.l2 (p.1.l3 + p.1.l6 + p.1.l7 + p.1.l8 + (-p.2.l3) + (-p.2.l4) + (-p.2.l5)) (p.1.l3 + p.1.l7 + p.1.l8 + (-p.2.l4) + (-p.2.l5)) (p.1.l3 + p.1.l8 + (-p.2.l5)) p.1.l3))

set_option maxHeartbeats 600000 in
theorem secA0 : secA 0 = 0 := by
  apply Prod.ext <;> apply Small.ext <;> simp [secA]

def rightA (p : Small × Small) : Small × Small :=
  ((Small.build (-p.2.e0) (-p.2.e1) (-p.2.e2) 0 0 0 0 0 0 0 0 0 0 0 0 ((-p.2.l3)) ((-p.1.l8) + (-p.2.l4)) ((-p.1.l9) + (-p.2.l5)) (p.1.l3 + (-p.1.l9)) p.1.l4 p.1.l5), (Small.build (-p.1.e0) (-p.1.e1) (-p.1.e2) 0 0 0 0 0 0 0 0 p.2.l1 p.2.l2 ((-p.1.l1) + (-p.2.l3)) ((-p.1.l2) + (-p.1.l8) + (-p.2.l4)) p.2.l6 p.2.l7 p.2.l8 p.2.l9 ((-p.1.l8)) ((-p.1.l9))))

set_option maxHeartbeats 6000000 in
theorem splitA (p : Small × Small) :
    secA (opA p) + opB (rightA p) = p := by
  apply Prod.ext <;> apply Small.ext <;>
    simp [secA, rightA, opA, opB, mat, reduceApply, xx, zz, yy, ww, alpha, beta] <;>
    (first | ring1 | ring_nf) <;> simp

def secB (p : Small × Small) : Small × Small :=
  ((Small.build (-p.2.e0) (-p.2.e1) (-p.2.e2) 0 0 0 0 0 0 0 0 0 0 0 0 ((-p.2.l3)) ((-p.1.l8) + (-p.2.l4)) ((-p.1.l9) + (-p.2.l5)) (p.1.l3 + (-p.1.l9)) p.1.l4 p.1.l5), (Small.build (-p.1.e0) (-p.1.e1) (-p.1.e2) 0 0 0 0 0 0 0 0 p.2.l1 p.2.l2 ((-p.1.l1) + (-p.2.l3)) ((-p.1.l2) + (-p.1.l8) + (-p.2.l4)) p.2.l6 p.2.l7 ((-p.1.l6)) ((-p.1.l7)) ((-p.1.l8)) ((-p.1.l9))))

set_option maxHeartbeats 600000 in
theorem secB0 : secB 0 = 0 := by
  apply Prod.ext <;> apply Small.ext <;> simp [secB]

def rightB (p : Small × Small) : Small × Small :=
  ((Small.build p.2.e0 p.2.e1 p.2.e2 0 0 0 0 0 0 0 0 p.1.l1 p.1.l2 0 0 ((-p.1.l3) + (-p.1.l7) + (-p.1.l8) + p.2.l3 + p.2.l4 + p.2.l5) ((-p.1.l3) + (-p.1.l8) + p.2.l4 + p.2.l5) ((-p.1.l3) + p.2.l5) ((-p.1.l3) + p.1.l9) p.1.l4 p.1.l5), (Small.build p.1.e0 p.1.e1 p.1.e2 0 0 0 0 0 0 0 0 0 0 0 0 p.2.l1 p.2.l2 (p.1.l3 + p.1.l6 + p.1.l7 + p.1.l8 + (-p.2.l3) + (-p.2.l4) + (-p.2.l5)) (p.1.l3 + p.1.l7 + p.1.l8 + (-p.2.l4) + (-p.2.l5)) (p.1.l3 + p.1.l8 + (-p.2.l5)) p.1.l3))

set_option maxHeartbeats 6000000 in
theorem splitB (p : Small × Small) :
    secB (opB p) + opA (rightB p) = p := by
  apply Prod.ext <;> apply Small.ext <;>
    simp [secB, rightB, opB, opA, mat, reduceApply, xx, zz, yy, ww, alpha, beta] <;>
    (first | ring1 | ring_nf) <;> simp

def secH (p : Big) : Small × Small :=
  ((Small.build p.d1 p.d2 p.d3 0 0 0 0 0 0 0 0 p.l1 p.l2 0 0 p.l16 p.l17 p.l18 ((-p.l3) + p.l9) p.l4 p.l5), (Small.build p.e0 p.e1 p.e2 0 0 0 0 0 0 0 0 0 0 0 0 p.l19 p.l20 (p.l6 + (-p.l16)) (p.l7 + (-p.l17)) (p.l8 + (-p.l18)) p.l3))

set_option maxHeartbeats 600000 in
theorem secH0 : secH 0 = 0 := by
  apply Prod.ext <;> apply Small.ext <;> simp [secH]

def rightH (p : Big × Big) : Small × Small :=
  ((Small.build (-p.2.e0) (-p.2.e1) (-p.2.e2) 0 0 0 0 0 0 0 0 0 0 0 0 ((-p.2.l3)) ((-p.1.l8) + (-p.2.l4)) ((-p.1.l9) + (-p.2.l5)) (p.1.l3 + (-p.1.l9)) p.1.l4 p.1.l5), (Small.build (-p.1.e0) (-p.1.e1) (-p.1.e2) 0 0 0 0 0 0 0 0 p.2.l1 p.2.l2 ((-p.1.l1) + (-p.2.l3)) ((-p.1.l2) + (-p.1.l8) + (-p.2.l4)) p.2.l6 p.2.l7 p.2.l8 p.2.l9 ((-p.1.l8)) ((-p.1.l9))))

set_option maxHeartbeats 6000000 in
theorem splitH (p : Big × Big) :
    secH (opH p) + opB (rightH p) = (reduceB p.1,reduceB p.2) := by
  apply Prod.ext <;> apply Small.ext <;>
    simp [secH, rightH, opH, opB, mat, reduceApply, xx, zz, yy, ww, alpha, beta] <;>
    (first | ring1 | ring_nf) <;> simp

def undo (p : Big) : Big × Big :=
  ((Big.build p.d1 p.d2 p.d3 0 0 0 0 0 0 0 0 0 p.l1 p.l2 0 0 p.l16 p.l17 p.l18 ((-p.l3) + p.l9) p.l4 p.l5 0 0 0 0 0), (Big.build p.e0 p.e1 p.e2 0 0 0 0 0 0 0 0 0 0 0 0 0 p.l19 p.l20 (p.l6 + (-p.l16)) (p.l7 + (-p.l17)) (p.l8 + (-p.l18)) p.l3 0 0 0 0 0))

def fromFace (a : Face) : Big :=
  (Big.build a.d0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 a.l10 a.l11 a.l12 a.l13 a.l14 a.l15 0 0 0 0 0)

set_option maxHeartbeats 3000000 in
theorem markSplit (p : Big) : opH (undo p) + fromFace (markB p) = p := by
  apply Big.ext <;> simp [opH,undo,fromFace,markApply,xx,zz,alpha,beta] <;> (first | ring1 | ring_nf) <;> simp

set_option maxHeartbeats 1500000 in
theorem detBig : xx*ww = zz*yy := by
  apply Big.ext <;> simp [xx,ww,zz,yy,alpha,beta]

theorem detSmall : reduceB xx * reduceB ww = reduceB zz * reduceB yy := by
  rw [← map_mul,← map_mul,detBig]

theorem redKernel (q : Big) (h : reduceB q = 0) : xx*q=0 ∧ zz*q=0 := by
  obtain ⟨u,rfl⟩ := (kerReduce _).mp h
  rw [slotMul,slotMul,show markB xx = 0 from rfl,show markB zz = 0 from rfl]
  simp
  exact map_zero slot

theorem pair (a : Big) : markB a = 0 ↔ ∃ r s, a = xx*r + zz*s := by
  constructor
  · intro h
    have e := markSplit a
    rw [h,show fromFace 0 = 0 from rfl,add_zero] at e
    exact ⟨_,_,e.symm⟩
  · rintro ⟨r,s,rfl⟩
    rw [map_add,map_mul,map_mul,show markB xx = 0 from rfl,show markB zz = 0 from rfl]
    simp

theorem row (r s : Big) : xx*r+zz*s = 0 ↔ (reduceB r,reduceB s) ∈ LinearMap.range opB := by
  constructor
  · intro h
    have eq := splitH (r,s)
    rw [show opH (r,s)=0 from h,secH0,zero_add] at eq
    exact ⟨_,eq⟩
  · rintro ⟨⟨a,b⟩,hab⟩
    obtain ⟨c,rfl⟩ := ontoB a
    obtain ⟨d,rfl⟩ := ontoB b
    have h₁ : reduceB (ww*c + -zz*d - r) = 0 := by
      rw [map_sub,map_add,map_mul,map_mul,map_neg,sub_eq_zero]
      exact congrArg Prod.fst hab
    have h₂ : reduceB (-yy*c + xx*d - s) = 0 := by
      rw [map_sub,map_add,map_mul,map_mul,map_neg,sub_eq_zero]
      exact congrArg Prod.snd hab
    linear_combination -(redKernel _ h₁).1 - (redKernel _ h₂).2 + c*detBig

theorem exactAB : Function.Exact opA opB := by
  intro p
  constructor
  · intro h
    have e := splitB p
    rw [h,secB0,zero_add] at e
    exact ⟨_,e⟩
  · rintro ⟨⟨r,s⟩,rfl⟩
    apply Prod.ext <;> simp only [opA,opB,mat,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero]
    · linear_combination r*detSmall
    · linear_combination s*detSmall

theorem exactBA : Function.Exact opB opA := by
  intro p
  constructor
  · intro h
    have e := splitA p
    rw [h,secA0,zero_add] at e
    exact ⟨_,e⟩
  · rintro ⟨⟨r,s⟩,rfl⟩
    apply Prod.ext <;> simp only [opA,opB,mat,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,
      Prod.fst_zero,Prod.snd_zero]
    · linear_combination r*detSmall
    · linear_combination s*detSmall

end Sample

open Sample in
theorem block : HasBlock := by
  exact ⟨Base,Face,Big,Small,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    face,⟨{
      p := markB, onto := fun a => ⟨fromFace a,rfl⟩,
      j := slot, inj := slotInj, zero := fun _ => rfl, mul := slotMul,
      q := reduceB, surj := ontoB, x := xx, y := yy, z := zz, w := ww,
      ker := kerReduce, pair := pair, row := row, ab := exactAB, ba := exactBA }⟩⟩

end Smaller

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180238.main) := by
  obtain ⟨S, r, n, l, hd, ⟨D⟩⟩ := Smaller.idealize (Smaller.patch Smaller.block Smaller.axis)
  obtain ⟨T⟩ := D.system
  exact T.refute hd
