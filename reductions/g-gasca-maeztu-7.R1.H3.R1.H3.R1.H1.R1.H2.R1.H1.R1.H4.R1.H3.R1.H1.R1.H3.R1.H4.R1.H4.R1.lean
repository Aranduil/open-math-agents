import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

/-!
# Primitive integer spectrum on three incidence axes

Translate the centre to zero and remove the common factor of both
direction components. On every axis there must be a slot holding
both a target and a spare. Each modulus constant on the slots
then divides either three times the product or both the product
squared and six times the product. H2 keeps these simultaneous
tests and expresses every remaining constraint in integers.

Original degree-seven statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
open Finset
open scoped Classical

/-- Contact and divisibility on one of the three slot axes. -/
def H1 : Prop :=
  ∀ {E : Type} (C : Finset ℤ) (w : E → ℤ) (D : ℤ) (slot : E → Fin 7)
      (used : Finset (Fin 7)) (k h U V : Fin 7 → ℤ) (m : ℤ),
    C.card=6 → D < 0 →
    (∀ i t, t∈C → ∃ e, slot e=i ∧ w e≠t ∧ (w e∈C ∨ w e*(t-w e)=D)) →
    used.card=5 → (∀ i∈used, ∃ e, slot e=i ∧ w e∈C) →
    (∀ t∈C, ∃ a b, w a+w b=t ∧ w a*w b=D) →
    (∀ e, ∃ j, w e=k (slot e)+U j) → (∀ e, ∃ j, w e=h (slot e)+V j) →
    (∀ i j, k i-k j=h i-h j → k i=k j) →
    (∀ x y, slot x=slot y → m ∣ w x-w y) →
    (m ∣ 3*D ∨ (m ∣ D^2 ∧ m ∣ 6*D)) ∧
      (∃ x y, slot x=slot y ∧ w x∈C ∧ ∃ t∈C, w y*(t-w y)=D)

/-- An integer spectrum with primitive direction and simultaneous axis tests. -/
def H2 : Prop :=
  ¬∃ (A B : Fin 7 → Fin 463) (i k j l p q u v : Fin 7),
    let X := fun i => ((A i).val:ℤ)
    let Y := fun i => ((B i).val:ℤ)
    let Z := fun i => X i+Y i
    let d := (Int.gcd (Y l-Y j) (X i-X k):ℤ)
    let s := (Y l-Y j)/d
    let r := (X i-X k)/d
    let W := fun i j => s*X i+r*Y j
    let L := W p p + W q q - W u v
    let w := fun i j => W i j-L
    let D := w p p*w q q
    let C := insert (w u v) ((univ \ {p,q}).image fun i => w i i)
    let E := (univ : Finset (Fin 7 × Fin 7)).filter fun a => X a.1+Y a.2 ∈ univ.image Z
    let I := {a : Fin 7 × Fin 7 × Fin 7 // X a.1+Y a.2.1=Z a.2.2}
    let f := fun a : I => w a.val.1 a.val.2.1
    let S := (univ.image f).filter fun x => x∈C ∨ ∃ t∈C, x*(t-x)=D
    StrictMono A ∧ A 0=0 ∧ (∃ n, B n=0) ∧
    (∀ b : Fin 463, 1<b.val → ¬∀ n, b.val ∣ (A n).val ∧ b.val ∣ (B n).val) ∧
    Function.Injective B ∧ 6≤(univ.image Z).card ∧ 16+(univ.image Z).card≤E.card ∧
    i≠k ∧ j≠l ∧ s≠r ∧ p≠q ∧ (u,v)∈E ∧ (∀ m,w m m≠w u v) ∧
    C.card=6 ∧ D < 0 ∧ (∀ t∈C, 2*s*r*(s-r) ∣ D*(t-w u v)) ∧
    14≤S.card ∧ (∃ a∈S,∃ b∈S,a+24≤b) ∧ (∀ t∈C,∃ x∈S,∃ y∈S,x+y=t ∧ x*y=D) ∧
    let good := fun (slot : I → Fin 7) =>
      (∀ m:ℤ,(∀ a b,slot a=slot b → m ∣ f a-f b) →
        m ∣ 3*D ∨ (m ∣ D^2 ∧ m ∣ 6*D)) ∧
      (∃ a b, slot a=slot b ∧ f a∈C ∧ ∃ t∈C,f b*(t-f b)=D) ∧
      ∀ i,∀ t∈C,∃ b,slot b=i ∧ f b≠t ∧ (f b∈C ∨ f b*(t-f b)=D)
    good (fun a => a.val.1) ∧ good (fun a => a.val.2.1) ∧ good (fun a => a.val.2.2)

lemma root_slot (L D : ℚ) (C A : Finset ℚ) (t : ℚ) (ht : t∈C) (nz : D ≠ 0) :
    let F := fun x => x+D/(x-L)
    2 ≤ (A ∩ C).card ∨ ¬Disjoint (A ∩ C) ((A.erase L).image F) ∨
      C ⊆ (A.erase L).image F →
    ∃ x ∈ A, x≠t ∧ (x∈C ∨ (x-L)*(t-x)=D) := by
  intro F
  have root (u) (hu : u ∈ (A.erase L).image F) : ∃ x∈A, x≠u ∧ (x-L)*(u-x)=D := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    have e : (x-L)*(F x-x)=D := by
      unfold F
      rw [add_sub_cancel_left,mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]
    exact ⟨_,mem,fun eq => nz (by rw [← e,← eq,sub_self,mul_zero]),e⟩
  rintro (big|meet|all)
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    by_cases h : x=t
    · exact ⟨_,(mem_inter.mp hy).1,ne.symm.trans_eq h,Or.inl (mem_inter.mp hy).2⟩
    exact ⟨_,(mem_inter.mp hx).1,h,Or.inl (mem_inter.mp hx).2⟩
  · obtain ⟨u,hu,f⟩ := not_disjoint_iff.mp meet
    by_cases e : u=t
    · subst u
      obtain ⟨x,hx,k,m⟩ := root _ f
      exact ⟨_,hx,k,Or.inr m⟩
    exact ⟨_,(mem_inter.mp hu).1,e,Or.inl (mem_inter.mp hu).2⟩
  obtain ⟨x,hx,k,m⟩ := root _ (all ht)
  exact ⟨_,hx,k,Or.inr m⟩

lemma full_packet (L D : ℚ) (C S : Finset ℚ) :
    let F := fun x => x+D/(x-L)
    C ⊆ ((S.erase L).filter fun x => L+D/(x-L) ∈ S).image F →
    ∀ t∈C, ∃ x∈S, ∃ y∈S, x+y=t+L ∧ (x-L)*(y-L)=D := by
  intro F h t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (h ht)
  obtain ⟨q,hy⟩ := mem_filter.mp hx
  obtain ⟨ne,mem⟩ := mem_erase.mp q
  refine ⟨_,mem,_,hy,?_,?_⟩
  · unfold F
    ring
  rw [add_sub_cancel_left,mul_div_cancel₀ _ (sub_ne_zero.mpr ne)]

lemma axes (rule : H1) {E : Type} (C : Finset ℤ) (w : E → ℤ) (D : ℤ)
    (sz : C.card=6) (sign : D < 0)
    (diag : Fin 7 → E) (used : Finset (Fin 7)) (five : used.card=5)
    (mark : ∀ i∈used, w (diag i)∈C)
    (pack : ∀ t∈C, ∃ x y, w x+w y=t ∧ w x*w y=D)
    (slot : E → Fin 7) (onDiag : ∀ i, slot (diag i)=i)
    (k h U V : Fin 7 → ℤ)
    (one : ∀ e, ∃ j, w e=k (slot e)+U j)
    (two : ∀ e, ∃ j, w e=h (slot e)+V j)
    (diff : ∀ i j, k i-k j=h i-h j → k i=k j)
    (cover : ∀ i,∀ t∈C,∃ b,slot b=i ∧ w b≠t ∧ (w b∈C ∨ w b*(t-w b)=D)) :
    (∀ m:ℤ,(∀ a b,slot a=slot b → m ∣ w a-w b) →
      m ∣ 3*D ∨ (m ∣ D^2 ∧ m ∣ 6*D)) ∧
    (∃ a b, slot a=slot b ∧ w a∈C ∧ ∃ t∈C,w b*(t-w b)=D) ∧
    ∀ i,∀ t∈C,∃ b,slot b=i ∧ w b≠t ∧ (w b∈C ∨ w b*(t-w b)=D) := by
  have go (m : ℤ) := rule C w D slot used k h U V m sz sign cover five (fun i hi => ⟨diag i,onDiag _,mark _ hi⟩) pack one two diff
  exact ⟨fun m flat => (go m flat).1,(go 1 (fun _ _ _ => one_dvd _)).2,cover⟩

lemma spectral_transfer (E : Type) [Fintype E] (f : E → ℤ) (d : ℤ) (dp : 0<d)
    (L D : ℤ) (C : Finset ℤ) (k n : ℕ) :
    let φ := fun x : ℤ => (d:ℚ)*(x+L)
    let C' := C.image φ
    let W := (univ.image f).image φ
    let L' := (d:ℚ)*L
    let D' := (d:ℚ)^2*D
    let S' := W.filter fun x => x∈C' ∨ ∃ t∈C', (x-L')*(t-x)=D'
    let S := (univ.image f).filter fun x => x∈C ∨ ∃ t∈C, x*(t-x)=D
    k ≤ S'.card →
    (∃ a∈S', ∃ b∈S', a+(n:ℚ)*d≤b) →
    (∀ t∈C', ∃ x∈S', ∃ y∈S', x+y=t+L' ∧ (x-L')*(y-L')=D') →
    k≤S.card ∧ (∃ a∈S,∃ b∈S,a+(n:ℤ)≤b) ∧
      (∀ t∈C,∃ x∈S,∃ y∈S,x+y=t ∧ x*y=D) := by
  intro φ C' W L' D' S' S size wide pairs
  have dx : 0<(d:ℚ) := by exact_mod_cast dp
  have inj : Function.Injective φ := by
    intro a b h
    exact Int.cast_injective (add_right_cancel (mul_left_cancel₀ dx.ne' h))
  have back (x) (hx : x∈S') : ∃ u∈S, φ u=x := by
    obtain ⟨mem,h⟩ := mem_filter.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
    refine ⟨_,mem_filter.mpr ⟨hu,?_⟩,rfl⟩
    rcases h with h|⟨v,hv,p⟩
    · obtain ⟨v,hv,e⟩ := mem_image.mp h
      exact Or.inl ((inj e) ▸ hv)
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    right
    refine ⟨_,ht,?_⟩
    have eq : (d:ℚ)^2*(u*((t:ℚ)-u))=(d:ℚ)^2*D := by
      change _=D'
      rw [← p]
      unfold φ L'
      ring
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ dx.ne') eq
  have sub : S' ⊆ S.image φ := fun x hx => mem_image.mpr (back x hx)
  refine ⟨size.trans ((card_le_card sub).trans card_image_le),?_,?_⟩
  · obtain ⟨x,hx,y,hy,h⟩ := wide
    obtain ⟨a,ha,rfl⟩ := back _ hx
    obtain ⟨b,hb,rfl⟩ := back _ hy
    refine ⟨_,ha,_,hb,?_⟩
    have small : (a:ℚ)+n≤b := by
      have s : (d:ℚ)*((a:ℚ)+n)≤(d:ℚ)*b := by
        unfold φ at h
        linarith only [h]
      exact le_of_mul_le_mul_left s dx
    exact_mod_cast small
  intro t ht
  obtain ⟨x,hx,y,hy,s,p⟩ := pairs _ (mem_image_of_mem _ ht)
  obtain ⟨a,ha,rfl⟩ := back _ hx
  obtain ⟨b,hb,rfl⟩ := back _ hy
  refine ⟨_,ha,_,hb,?_,?_⟩
  · have eq : (d:ℚ)*(a+(b:ℚ))=(d:ℚ)*t := by
      unfold φ L' at s
      linear_combination s
    exact_mod_cast mul_left_cancel₀ dx.ne' eq
  have eq : (d:ℚ)^2*(a*(b:ℚ))=(d:ℚ)^2*D := by
    change _=D'
    rw [← p]
    unfold φ L'
    ring
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ dx.ne') eq

set_option maxHeartbeats 1200000 in
theorem chart_axes (rule : H1) (X Y : Fin 7 → ℤ) (s r L D d : ℤ)
    (sn : s≠0) (rn : r≠0) (sr : s≠r) (nz : D≠0) (sign : D < 0) (dp : 0<d)
    (C : Finset ℤ) (six : C.card=6)
    (used : Finset (Fin 7)) (five : used.card=5) :
    let Z := fun i => X i+Y i
    let I := {a : Fin 7 × Fin 7 × Fin 7 // X a.1+Y a.2.1=Z a.2.2}
    let w := fun i j => s*X i+r*Y j-L
    let f := fun a : I => w a.val.1 a.val.2.1
    let φ := fun x : ℤ => (d:ℚ)*(x+L)
    let C' := C.image φ
    let L' := (d:ℚ)*L
    let D' := (d:ℚ)^2*D
    let F := fun x => x+D'/(x-L')
    let ok := fun A : Finset ℚ => 2 ≤ (A ∩ C').card ∨
      ¬Disjoint (A ∩ C') ((A.erase L').image F) ∨ C' ⊆ (A.erase L').image F
    let axis := fun P : Fin 7 → Fin 7 → Fin 7 → Prop =>
      ((univ : Finset (Fin 7 × Fin 7)).filter
        fun a => ∃ z, X a.1+Y a.2=Z z ∧ P a.1 a.2 z).image fun a => φ (w a.1 a.2)
    (∀ i∈used, w i i∈C) →
    (∀ t∈C,∃ a b,f a+f b=t ∧ f a*f b=D) →
    (∀ m,ok (axis fun i _ _ => i=m) ∧ ok (axis fun _ j _ => j=m) ∧
      ok (axis fun _ _ z => z=m)) →
    let good := fun (slot : I → Fin 7) =>
      (∀ m:ℤ,(∀ a b,slot a=slot b → m ∣ f a-f b) →
        m ∣ 3*D ∨ (m ∣ D^2 ∧ m ∣ 6*D)) ∧
      (∃ a b, slot a=slot b ∧ f a∈C ∧ ∃ t∈C,f b*(t-f b)=D) ∧
      ∀ i,∀ t∈C,∃ b,slot b=i ∧ f b≠t ∧ (f b∈C ∨ f b*(t-f b)=D)
    good (fun a => a.val.1) ∧ good (fun a => a.val.2.1) ∧ good (fun a => a.val.2.2) := by
  intro Z I w f φ C' L' D' F ok axis mark pack all good
  have dx : 0<(d:ℚ) := by exact_mod_cast dp
  have dz : D'≠0 := mul_ne_zero (pow_ne_zero _ dx.ne') (by exact_mod_cast nz)
  have inj : Function.Injective φ := by
    intro a b h
    exact Int.cast_injective (add_right_cancel (mul_left_cancel₀ dx.ne' h))
  let diag : Fin 7 → I := fun i => ⟨(i,i,i),rfl⟩
  have cover (slot : Fin 7 → Fin 7 → Fin 7 → Fin 7)
      (valid : ∀ m,ok (axis fun i j z => slot i j z=m)) :
      ∀ m,∀ t∈C,∃ b : I,slot b.val.1 b.val.2.1 b.val.2.2=m ∧
        f b≠t ∧ (f b∈C ∨ f b*(t-f b)=D) := by
    intro m t ht
    obtain ⟨x,hx,ne,typ⟩ := root_slot L' D' C' _ (φ t) (mem_image_of_mem _ ht) dz (valid m)
    obtain ⟨⟨i,j⟩,q,rfl⟩ := mem_image.mp hx
    simp only [mem_filter] at q
    obtain ⟨_,z,hz,l⟩ := q
    refine ⟨⟨(i,j,z),hz⟩,l,fun e => ne (congrArg φ e),?_⟩
    change w i j∈C ∨ w i j*(t-w i j)=D
    rcases typ with h|h
    · obtain ⟨u,hu,e⟩ := mem_image.mp h
      exact Or.inl ((inj e) ▸ hu)
    right
    have eq : (d:ℚ)^2*(w i j*((t:ℚ)-w i j))=(d:ℚ)^2*D := by
      change _=D'
      rw [← h]
      unfold φ L'
      ring
    exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ dx.ne') eq
  have go := axes rule C f D six sign diag used five mark pack
  refine ⟨go (fun a => a.val.1) (fun _ => rfl)
    (fun i => s*X i-L) (fun i => (s-r)*X i-L) (fun j => r*Y j) (fun z => r*Z z)
    ?_ ?_ ?_ (cover (fun i _ _ => i) (fun m => (all m).1)),
    go (fun a => a.val.2.1) (fun _ => rfl)
    (fun j => r*Y j-L) (fun j => (r-s)*Y j-L) (fun i => s*X i) (fun z => s*Z z)
    ?_ ?_ ?_ (cover (fun _ j _ => j) (fun m => (all m).2.1)),
    go (fun a => a.val.2.2) (fun _ => rfl)
    (fun z => r*Z z-L) (fun z => s*Z z-L) (fun i => (s-r)*X i) (fun j => (r-s)*Y j)
    ?_ ?_ ?_ (cover (fun _ _ z => z) (fun m => (all m).2.2))⟩
  · intro e
    exact ⟨e.val.2.1,by unfold f w;ring⟩
  · intro e
    exact ⟨e.val.2.2,by rw [← e.property]; unfold f w; ring⟩
  · intro i j h
    have eq : r*(X i-X j)=0 := by linear_combination h
    rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left rn)]
  · intro e
    exact ⟨e.val.1,by unfold f w;ring⟩
  · intro e
    exact ⟨e.val.2.2,by rw [← e.property]; unfold f w; ring⟩
  · intro i j h
    have eq : s*(Y i-Y j)=0 := by linear_combination h
    rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left sn)]
  · intro e
    exact ⟨e.val.1,by rw [← e.property]; unfold f w; ring⟩
  · intro e
    exact ⟨e.val.2.1,by rw [← e.property]; unfold f w; ring⟩
  intro i j h
  have eq : (s-r)*(Z i-Z j)=0 := by linear_combination -h
  rw [sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr sr))]

lemma parity (s r d D t u L : ℤ) (sn : s≠0) (rn : r≠0) (sr : s≠r) (dn : d≠0)
    (h : (((d:ℚ)^2*D)*((d:ℚ)*(t+L)-(d:ℚ)*(u+L)) /
      (2*((d:ℚ)*s)*((d:ℚ)*r)*((d:ℚ)*s-(d:ℚ)*r))).den=1) :
    2*s*r*(s-r) ∣ D*(t-u) := by
  have div := (Rat.den_eq_one_iff _).mp h
  generalize zdef : Rat.num _ = z at div
  have nz : 2*((d:ℚ)*s)*((d:ℚ)*r)*((d:ℚ)*s-(d:ℚ)*r) ≠ 0 := by
    rw [← mul_sub]
    have : (s:ℚ)-(r:ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr sr
    have ds : (d:ℚ) ≠ 0 := by exact_mod_cast dn
    have ss : (s:ℚ) ≠ 0 := by exact_mod_cast sn
    have rs : (r:ℚ) ≠ 0 := by exact_mod_cast rn
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero ds ss)) (mul_ne_zero ds rs))
      (mul_ne_zero ds this)
  have eq := (eq_div_iff nz).mp div
  refine ⟨z,?_⟩
  have q : (d:ℚ)^3*(D*((t:ℚ)-u))=(d:ℚ)^3*(2*s*r*((s:ℚ)-r)*z) := by linear_combination -eq
  have dd : (d:ℚ)≠0 := by exact_mod_cast dn
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero _ dd) q


set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro rule no
  rintro ⟨A,B,i,k,j,l,p,q,mo,zero,low,prim,yi,sz,density,ik,jl,dir,pq,t₀,tW,miss,
    six,sign,parity0,nS,wide,roots,cover⟩
  let X := fun i => ((A i).val:ℤ)
  let Y := fun i => ((B i).val:ℤ)
  let Z := fun i => X i+Y i
  let d := (Int.gcd (Y l-Y j) (X i-X k):ℤ)
  let s := (Y l-Y j)/d
  let r := (X i-X k)/d
  let w' := fun a b => (((B l).val:ℚ)-(B j).val)*(A a).val+
    (((A i).val:ℚ)-(A k).val)*(B b).val
  let E' := fun a b c => ((A a).val:ℚ)+(B b).val=(A c).val+(B c).val
  let P := (univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E' a.1 a.2 z
  let U := univ \ ({p,q}:Finset (Fin 7))
  let E := (univ : Finset (Fin 7 × Fin 7)).filter fun a => X a.1+Y a.2 ∈ univ.image Z
  let I := {a : Fin 7 × Fin 7 × Fin 7 // X a.1+Y a.2.1=Z a.2.2}
  have byinj : Function.Injective B := fun a b e => yi (show ((B a).val:ℚ)=(B b).val by rw [e])
  have yn : Y l-Y j≠0 := sub_ne_zero.mpr (fun e =>
    jl.symm (byinj (Fin.ext (Int.natCast_inj.mp e))))
  have xn : X i-X k≠0 := sub_ne_zero.mpr (fun e =>
    ik (mo.injective (Fin.ext (Int.natCast_inj.mp e))))
  have ds : d*s=Y l-Y j := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have dr : d*r=X i-X k := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have dp : 0<d := lt_of_le_of_ne (by unfold d; positivity) (left_ne_zero_of_mul (ds.trans_ne yn)).symm
  have dx : 0<(d:ℚ) := by exact_mod_cast dp
  have sn : s≠0 := right_ne_zero_of_mul (ds.trans_ne yn)
  have rn : r≠0 := right_ne_zero_of_mul (dr.trans_ne xn)
  have sr : s≠r := by
    intro e
    rw [e,dr] at ds
    apply dir
    have y : X i+Y j=X k+Y l := by omega
    unfold X Y at y
    change ((A i).val:ℚ)+(B j).val=(A k).val+(B l).val
    exact_mod_cast y
  have xs : ((B l).val:ℚ)-(B j).val=(d:ℚ)*s := by
    unfold Y at ds
    exact_mod_cast ds.symm
  have xr : ((A i).val:ℚ)-(A k).val=(d:ℚ)*r := by
    unfold X at dr
    exact_mod_cast dr.symm
  have eqE (a b z) : E' a b z ↔ X a+Y b=Z z := by
    unfold E' Z X Y
    norm_cast
  have pe : P=E := by
    ext a
    simp only [P,E,mem_filter,mem_univ,true_and,eqE,mem_image]
    exact exists_congr fun z => eq_comm
  have zcard : (univ.image fun n => ((A n).val:ℚ)+(B n).val).card = (univ.image Z).card := by
    have h : (univ.image fun n => ((A n).val:ℚ)+(B n).val) =
        (univ.image Z).image (fun z : ℤ => (z:ℚ)) := by
      rw [image_image]
      simp only [Function.comp_def,Z,X,Y,Int.cast_add,Int.cast_natCast]
    rw [h,card_image_of_injective _ Int.cast_injective]
  change 16+(univ.image fun n => ((A n).val:ℚ)+(B n).val).card ≤ P.card at density
  rw [zcard,pe] at density
  rw [zcard] at sz
  obtain ⟨⟨u,v⟩,uv,rfl⟩ := mem_image.mp tW
  let W := fun a b => s*X a+r*Y b
  let L := W p p + W q q - W u v
  let w := fun a b => W a b-L
  let D := w p p*w q q
  let C := insert (w u v) (U.image fun a => w a a)
  let φ := fun x : ℤ => (d:ℚ)*(x+L)
  let f := fun a : I => w a.val.1 a.val.2.1
  let S := (univ.image f).filter fun x => x∈C ∨ ∃ t∈C, x*(t-x)=D
  let C' := insert (w' u v) (U.image fun a => w' a a)
  let L' := w' p p+w' q q-w' u v
  let D' := (w' p p-L')*(w' q q-L')
  let F := fun x => x+D'/(x-L')
  let S' := (P.image fun a => w' a.1 a.2).filter fun x => x ∈ C' ∨ ∃ t ∈ C', (x-L')*(t-x)=D'
  have inj : Function.Injective φ := by
    intro a b h
    exact Int.cast_injective (add_right_cancel (mul_left_cancel₀ dx.ne' h))
  have liftW (a b) : w' a b=(d:ℚ)*(W a b) := by
    unfold w' W X Y
    rw [xs,xr]
    push_cast
    ring
  have level (a b) : w' a b=φ (w a b) := by
    rw [liftW]
    unfold φ w
    rw [Int.cast_sub,sub_add_cancel]
  have centre : L'=(d:ℚ)*L := by
    unfold L' L
    rw [liftW,liftW,liftW,Int.cast_sub,Int.cast_add (W p p)]
    ring
  have prod : D'=(d:ℚ)^2*D := by
    unfold D' D
    rw [centre,level,level,Int.cast_mul]
    unfold φ
    ring
  have target : C'=C.image φ := by
    unfold C' C
    rw [image_insert,image_image,level]
    simp only [Function.comp_def,level]
  have real : (P.image fun a => w' a.1 a.2)=(univ.image f).image φ := by
    rw [image_image]
    ext t
    simp only [P,mem_image,mem_filter,mem_univ,true_and,eqE,level]
    constructor
    · rintro ⟨⟨x,y⟩,⟨z,hz⟩,eq⟩
      exact ⟨⟨(x,y,z),hz⟩,eq⟩
    intro h
    obtain ⟨a,q'⟩ := h
    exact ⟨(a.val.1,a.val.2.1),⟨a.val.2.2,a.property⟩,q'⟩
  change C'.card=6 at six
  rw [target,card_image_of_injective _ inj] at six
  change D' < 0 at sign
  have nz : D'≠0 := by linarith only [sign]
  have sgn : D < 0 := by
    rw [prod] at sign
    have q : (D:ℚ) < 0 := neg_of_mul_neg_right sign (sq_nonneg _)
    exact_mod_cast q
  change 14 ≤ S'.card at nS
  change ∃ a∈S', ∃ b∈S', a+(24:ℚ)*(Int.gcd (Y l-Y j) (X i-X k):ℕ)≤b at wide
  change C' ⊆ ((S'.erase L').filter fun x => L'+D'/(x-L') ∈ S').image F at roots
  have packet := full_packet L' D' C' S' roots
  have se : S' = ((univ.image f).image φ).filter
      fun x => x∈C.image φ ∨ ∃ t∈C.image φ,(x-(d:ℚ)*L)*(t-x)=(d:ℚ)^2*D := by
    ext x
    simp only [S',mem_filter,real,target,centre,prod]
  rw [se] at nS wide packet
  rw [target,centre,prod] at packet
  have wx : ∃ a∈S', ∃ b∈S', a+(24:ℚ)*d≤b := by
    rw [se]
    unfold d
    rw [Int.cast_natCast]
    exact wide
  rw [se] at wx
  obtain ⟨ns,wd,pack⟩ := spectral_transfer I f d dp L D C 14 24 nS wx packet
  change ∃ a∈S,∃ b∈S,a+((24:ℕ):ℤ)≤b at wd
  norm_num only [Nat.cast_ofNat] at wd
  apply no
  refine ⟨A,B,i,k,j,l,p,q,u,v,mo,zero,low,prim,byinj,sz,density,ik,jl,sr,pq,
    show (u,v)∈E from pe ▸ (show (u,v)∈P from uv),?_,six,sgn,?_,ns,wd,pack,?_⟩
  · intro a h
    apply miss a
    change w' a a=w' u v
    change w a a=w u v at h
    rw [level,level,h]
  · intro t ht
    have eq := parity0 (φ t) (by
      change φ t∈C'
      rw [target]
      exact mem_image_of_mem _ ht)
    change (D'*(φ t-w' u v)/
      (2*(((B l).val:ℚ)-(B j).val)*(((A i).val:ℚ)-(A k).val)*
        ((((B l).val:ℚ)-(B j).val)-(((A i).val:ℚ)-(A k).val)))).den=1 at eq
    rw [prod,level,xs,xr] at eq
    exact parity s r d D t (w u v) L sn rn sr dp.ne' eq
  have five : U.card=5 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair pq]
  have mk (a) (ha : a∈U) : w a a∈C :=
    mem_insert_of_mem (mem_image_of_mem _ ha)
  have packed (t) (ht : t∈C) : ∃ a b, f a+f b=t ∧ f a*f b=D := by
    obtain ⟨x,hx,y,hy,sum,eq⟩ := pack _ ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact ⟨a,b,sum,eq⟩
  refine chart_axes rule X Y s r L D d sn rn sr (by linarith only [sgn]) sgn dp C six U five mk packed ?_
  let oldAxis := fun T : Fin 7 → Fin 7 → Fin 7 → Prop =>
    ((univ : Finset (Fin 7 × Fin 7)).filter
      fun a => ∃ z, E' a.1 a.2 z ∧ T a.1 a.2 z).image fun a => w' a.1 a.2
  have axesEq (T : Fin 7 → Fin 7 → Fin 7 → Prop) :
      oldAxis T = ((univ : Finset (Fin 7 × Fin 7)).filter
        fun a => ∃ z, X a.1+Y a.2=Z z ∧ T a.1 a.2 z).image fun a => φ (w a.1 a.2) := by
    ext x
    simp only [oldAxis,mem_image,mem_filter,eqE,level]
  let ok := fun A : Finset ℚ => 2 ≤ (A ∩ C').card ∨
    ¬Disjoint (A ∩ C') ((A.erase L').image F) ∨ C' ⊆ (A.erase L').image F
  intro m
  have h : ok (oldAxis fun i _ _ => i=m) ∧ ok (oldAxis fun _ j _ => j=m) ∧
      ok (oldAxis fun _ _ z => z=m) := cover m
  unfold ok F at h
  simp only [target,centre,prod,axesEq] at h
  exact h

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
