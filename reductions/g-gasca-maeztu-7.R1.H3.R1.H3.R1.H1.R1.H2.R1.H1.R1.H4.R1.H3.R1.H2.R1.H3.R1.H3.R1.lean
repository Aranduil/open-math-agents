import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
# A normalised incidence test for the same-side pairs

Write W for the projections of all cells whose sums are diagonal sums.
Each omission t has two spare levels x,y with x+y=t+L and
(x-L)(y-L)=D. Thus a spare x determines both y and t. A row, column
or sum slot with a unique target must also contain a spare for that
target. A slot without a target must supply spares for all six.

Sorting the first coordinate and removing both origins and the common
dilation leaves a primitive chart. Count the two sides separately to
force twelve distinct levels.
Original degree-seven statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
open Finset
open scoped Classical

/-- Lower bound on the number of different projected levels. -/
def H1 : Prop :=
  ∀ (C W : Finset ℚ) (L D : ℚ), C.card = 6 → C ⊆ W → 0 < D →
    (∀ t ∈ C, ∃ x ∈ W, ∃ y ∈ W, x+y=t+L ∧ (x-L)*(y-L)=D) →
    12 ≤ W.card

/-- Sorted primitive coordinates, with both minima at zero. -/
def H2 : Prop :=
  ∀ A B : Fin 7 → Fin 463, Function.Injective A →
    ∃ (U V : Fin 7 → Fin 463) (p : Equiv.Perm (Fin 7)) (d a b : ℚ),
      0 < d ∧ (∀ i, ((U i).val : ℚ) = d*(A (p i)).val + a) ∧
      (∀ i, ((V i).val : ℚ) = d*(B (p i)).val + b) ∧
      StrictMono U ∧ U 0 = 0 ∧ (∃ i, V i = 0) ∧
      (∀ q : Fin 463, 1 < q.val → ¬∀ i, q.val ∣ (U i).val ∧ q.val ∣ (V i).val)

/-- Minimum number of cells in the rigid additive incidence table. -/
def H3 : Prop :=
  ∀ (X Y : Fin 7 → ℚ) (a b : Fin 7),
    (∀ A B : Fin 7 → Fin (2*5^6+1),
        (∀ i j k, X i+Y j=X k+Y k → ((A i).val:ℚ)+(B j).val=(A k).val+(B k).val) →
        A a=A b → ∀ i, A i=A a ∧ B i=B a) →
    11+(univ.image fun n => X n+Y n).card ≤
      ((univ : Finset (Fin 7 × Fin 7)).filter fun e => ∃ z, X e.1+Y e.2=X z+Y z).card

/-- Reject the remaining charts using just the projected level sets. -/
def H4 : Prop :=
  ¬ ∃ (A B : Fin 7 → Fin 463) (i k j l p q : Fin 7),
    let X := fun n => ((A n).val : ℚ)
    let Y := fun n => ((B n).val : ℚ)
    let w := fun m n => (Y l-Y j)*X m + (X i-X k)*Y n
    let E := fun m n z => X m + Y n = X z + Y z
    let W := (((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E a.1 a.2 z).image
      fun a => w a.1 a.2)
    StrictMono A ∧ A 0=0 ∧ (∃ n, B n=0) ∧
    (∀ v : Fin 463, 1 < v.val → ¬∀ n, v.val ∣ (A n).val ∧ v.val ∣ (B n).val) ∧
    Function.Injective Y ∧ 6 ≤ (univ.image fun n => X n+Y n).card ∧
    11+(univ.image fun n => X n+Y n).card ≤
      ((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E a.1 a.2 z).card ∧
    i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
    ∃ t₀ ∈ W, (∀ m, w m m ≠ t₀) ∧
    let C := insert t₀ ((univ \ {p,q}).image fun n => w n n)
    let L := w p p + w q q - t₀
    let D := (w p p-L)*(w q q-L)
    let S := W.filter fun x => x ∈ C ∨ ∃ t ∈ C, (x-L)*(t-x)=D
    let δ := Int.gcd ((B l).val-(B j).val : ℤ) ((A i).val-(A k).val : ℤ)
    C.card=6 ∧ 0 < D ∧
    let F := fun x => x+D/(x-L)
    let ok := fun A : Finset ℚ => 2 ≤ (A ∩ C).card ∨
      ¬Disjoint (A ∩ C) ((A.erase L).image F) ∨ C ⊆ (A.erase L).image F
    let axis := fun P : Fin 7 → Fin 7 → Fin 7 → Prop =>
      ((univ : Finset (Fin 7 × Fin 7)).filter
        fun a => ∃ z, E a.1 a.2 z ∧ P a.1 a.2 z).image fun a => w a.1 a.2
    12 ≤ S.card ∧
    (∃ x ∈ S, ∃ y ∈ S, x+(26:ℚ)*δ ≤ y) ∧
    C ⊆ ((S.erase L).filter fun x => L+D/(x-L) ∈ S).image F ∧
    ∀ m, ok (axis fun i _ _ => i=m) ∧ ok (axis fun _ j _ => j=m) ∧
      ok (axis fun _ _ z => z=m)


lemma integral (A B : Fin 7 → Fin 463) (i k j l m n : Fin 7) :
    let X := fun x => ((A x).val : ℚ)
    let Y := fun x => ((B x).val : ℚ)
    let δ := Int.gcd ((B l).val-(B j).val : ℤ) ((A i).val-(A k).val : ℤ)
    ∃ z : ℤ, (Y l-Y j)*X m + (X i-X k)*Y n=δ*z := by
  intro X Y δ
  let s := ((B l).val-(B j).val : ℤ)
  let r := ((A i).val-(A k).val : ℤ)
  have dv : (δ:ℤ) ∣ s*(A m).val+r*(B n).val :=
    dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left s r) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right s r) _)
  obtain ⟨a,e⟩ := dv
  refine ⟨a,?_⟩
  have eq := congrArg (fun x : ℤ => (x:ℚ)) e
  unfold s r at eq
  push_cast at eq
  exact eq

lemma locate (C A : Finset ℚ) (L D : ℚ) (nz : D ≠ 0)
    (haveHit : ∀ t ∈ C, ∃ x ∈ A, x ≠ t ∧ (x ∈ C ∨ (x-L)*(t-x)=D)) :
    let F := fun x => x+D/(x-L)
    2 ≤ (A ∩ C).card ∨ ¬Disjoint (A ∩ C) ((A.erase L).image F) ∨
      C ⊆ (A.erase L).image F := by
  intro F
  have escape (t : ℚ) (ht : t ∈ C) (single : ∀ x ∈ A ∩ C, x = t) :
      t ∈ (A.erase L).image F := by
    obtain ⟨x,hx,ne,h⟩ := haveHit t ht
    have e := h.resolve_left (fun hc => ne (single _ (mem_inter.mpr ⟨hx,hc⟩)))
    have p := left_ne_zero_of_mul (e.trans_ne nz)
    refine mem_image.mpr ⟨x,mem_erase.mpr ⟨sub_ne_zero.mp p,hx⟩,?_⟩
    unfold F
    rw [← e,mul_div_cancel_left₀ _ p]
    ring
  by_cases enough : 2 ≤ (A ∩ C).card
  · exact Or.inl enough
  right
  rcases (A ∩ C).eq_empty_or_nonempty with e|⟨t,ht⟩
  · exact Or.inr (fun t h => escape t h (by simp [e]))
  · have le : (A ∩ C).card ≤ 1 := by omega
    exact Or.inl (not_disjoint_iff.mpr ⟨t,ht,escape t (mem_inter.mp ht).2
      (fun x hx => card_le_one.mp le x hx t ht)⟩)

lemma wide (S : Finset ℚ) (n δ : ℕ) (ne : S.Nonempty)
    (int : ∀ x ∈ S, ∃ z : ℤ, x=δ*z)
    (width : ∀ f g : ℚ, f≠0 → ¬∀ x ∈ S, ∃ z : Fin n, f*x+g=z.val) :
    ∃ x ∈ S, ∃ y ∈ S, x+(n:ℚ)*δ ≤ y := by
  obtain ⟨x,hx,low⟩ := exists_min_image S id ne
  by_cases zd : δ = 0
  · exact ⟨x,hx,x,hx,by simp [zd]⟩
  have dp : 0 < (δ:ℚ) := by positivity
  obtain ⟨a,ha⟩ := int x hx
  by_contra! bad
  apply width (1/δ) (-a) (by positivity)
  intro y hy
  obtain ⟨b,hb⟩ := int y hy
  have h : x ≤ y := low _ hy
  have h' := bad x hx y hy
  rw [ha,hb] at h h'
  have lo : a ≤ b := by exact_mod_cast (le_of_mul_le_mul_left h dp)
  rw [mul_comm (n:ℚ),← mul_add] at h'
  have hi : b < a+(n:ℤ) := by exact_mod_cast (lt_of_mul_lt_mul_left h' dp.le)
  refine ⟨⟨(b-a).toNat,by omega⟩,?_⟩
  rw [hb,← mul_assoc,one_div,inv_mul_cancel₀ dp.ne',one_mul]
  change (b:ℚ)+ -a=((b-a).toNat : ℚ)
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr lo),Int.cast_sub,sub_eq_add_neg]

set_option maxHeartbeats 1800000 in
lemma corners (X Y : Fin 7 → ℚ) (w : Fin 7 → Fin 7 → ℚ) (C : Finset ℚ) (L D : ℚ)
    (n k δ : ℕ) (nz : D ≠ 0) (size : C.card=6)
    (int : ∀ i j, ∃ z : ℤ, w i j=δ*z)
    (bound : ∀ S : Finset ℚ, C ⊆ S →
      (∀ t ∈ C, ∃ x ∈ S, ∃ y ∈ S, x+y=t+L ∧ (x-L)*(y-L)=D) → k ≤ S.card) :
    let E := fun i j z => X i+Y j=X z+Y z
    let W := (((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E a.1 a.2 z).image
      fun a => w a.1 a.2)
    let S := W.filter fun x => x ∈ C ∨ ∃ t ∈ C, (x-L)*(t-x)=D
    let H := fun t i j z => E i j z ∧ w i j ≠ t ∧ (w i j ∈ C ∨ (w i j-L)*(t-w i j)=D)
    C ⊆ W →
    (∀ t ∈ C, ∃ x ∈ W, ∃ y ∈ W, x+y=t+L ∧ (x-L)*(y-L)=D) →
    (∀ t ∈ C, ∀ m, (∃ j z, H t m j z) ∧ (∃ i z, H t i m z) ∧ (∃ i j, H t i j m)) →
    (∀ f g : ℚ, f≠0 → ¬∀ x ∈ S, ∃ z : Fin n, f*x+g=z.val) →
    let F := fun x => x+D/(x-L)
    let ok := fun A : Finset ℚ => 2 ≤ (A ∩ C).card ∨
      ¬Disjoint (A ∩ C) ((A.erase L).image F) ∨ C ⊆ (A.erase L).image F
    let axis := fun P : Fin 7 → Fin 7 → Fin 7 → Prop =>
      ((univ : Finset (Fin 7 × Fin 7)).filter
        fun a => ∃ z, E a.1 a.2 z ∧ P a.1 a.2 z).image fun a => w a.1 a.2
    k ≤ S.card ∧
    (∃ x ∈ S, ∃ y ∈ S, x+(n:ℚ)*δ ≤ y) ∧
    C ⊆ ((S.erase L).filter fun x => L+D/(x-L) ∈ S).image F ∧
    ∀ m, ok (axis fun i _ _ => i=m) ∧ ok (axis fun _ j _ => j=m) ∧
      ok (axis fun _ _ z => z=m) := by
  intro E W S H sub pairs coverage width F ok axis
  have incl : C ⊆ S := fun x h => mem_filter.mpr ⟨sub h,Or.inl h⟩
  have realPairs (t) (ht : t ∈ C) : ∃ x ∈ S, ∃ y ∈ S, x+y=t+L ∧ (x-L)*(y-L)=D := by
    obtain ⟨x,hx,y,hy,e,p⟩ := pairs t ht
    have left : (x-L)*(t-x)=D := by rw [show t-x=y-L by linarith,p]
    have right : (y-L)*(t-y)=D := by rw [show t-y=x-L by linarith,mul_comm,p]
    exact ⟨x,mem_filter.mpr ⟨hx,Or.inr ⟨t,ht,left⟩⟩,
      y,mem_filter.mpr ⟨hy,Or.inr ⟨t,ht,right⟩⟩,e,p⟩
  refine ⟨bound S incl realPairs,wide S n δ ?_ ?_ width,?_,?_⟩
  · exact (card_pos.mp (show 0 < C.card by omega)).mono incl
  · intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact int i j
  · intro t ht
    obtain ⟨x,hx,y,hy,e,p⟩ := realPairs t ht
    have ne := left_ne_zero_of_mul (p.trans_ne nz)
    have div : D/(x-L)=y-L := by rw [← p,mul_div_cancel_left₀ _ ne]
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨sub_ne_zero.mp ne,hx⟩,?_⟩,?_⟩
    · rwa [div,add_sub_cancel]
    · unfold F
      rw [div]
      linarith
  · have loc (P : Fin 7 → Fin 7 → Fin 7 → Prop)
        (every : ∀ t ∈ C, ∃ i j z, H t i j z ∧ P i j z) : ok (axis P) := by
      apply locate C _ L D nz
      intro t ht
      obtain ⟨i,j,z,⟨a,b,c⟩,p⟩ := every t ht
      exact ⟨w i j,mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,z,a,p⟩,rfl⟩,b,c⟩
    intro m
    refine ⟨loc (fun i _ _ => i=m) ?_,loc (fun _ j _ => j=m) ?_,loc (fun _ _ z => z=m) ?_⟩
    · intro t ht
      obtain ⟨j,z,h⟩ := (coverage t ht m).1
      exact ⟨m,j,z,h,rfl⟩
    · intro t ht
      obtain ⟨i,z,h⟩ := (coverage t ht m).2.1
      exact ⟨i,m,z,h,rfl⟩
    · intro t ht
      obtain ⟨i,j,h⟩ := (coverage t ht m).2.2
      exact ⟨i,j,m,h,rfl⟩

lemma diagonal_image (v V : Fin 7 → ℚ) (F : ℚ → ℚ) (p : Equiv.Perm (Fin 7))
    (x y : Fin 7) (val : ∀ i, V i = F (v (p i))) :
    (univ \ {p.symm x,p.symm y}).image V = ((univ \ {x,y}).image v).image F := by
  ext z
  rw [image_image]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨p i,by simpa [Equiv.eq_symm_apply] using hi,(val i).symm⟩
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨p.symm i,by simpa using hi,by rw [val,p.apply_symm_apply];rfl⟩

set_option maxHeartbeats 4500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro bound chooseNormal density reject
  rintro ⟨A,B,i,k,j,l,p,q,u,v,xi,yi,count,ik,jl,dir,pq,size,miss,pos,rig,pairs,width,slots,_⟩
  let X := fun m => ((A m).val : ℚ)
  let Y := fun m => ((B m).val : ℚ)
  let w := fun m n => (Y l-Y j)*X m + (X i-X k)*Y n
  let t₀ := w u v
  let C := insert t₀ ((univ \ {p,q}).image fun n => w n n)
  let L := w p p+w q q-t₀
  let D := (w p p-L)*(w q q-L)
  let E := fun m n z => X m+Y n=X z+Y z
  let H := fun t m n z => E m n z ∧ w m n ≠ t ∧ (w m n ∈ C ∨ (w m n-L)*(t-w m n)=D)
  change Function.Injective X at xi
  change Function.Injective Y at yi
  change 6 ≤ (univ.image fun m => X m+Y m).card at count
  change X i+Y j ≠ X k+Y l at dir
  change C.card=6 at size
  change ∀ m, w m m ≠ t₀ at miss
  change 0 < D at pos
  have ia : Function.Injective A := fun x y h => xi (show X x=X y by unfold X;rw [h])
  obtain ⟨U,V,r,d,a,b,dp,ux,vy,mono,zero,low,prim⟩ := chooseNormal A B ia
  let I := r.symm i
  let K := r.symm k
  let J := r.symm j
  let N := r.symm l
  let P := r.symm p
  let Q := r.symm q
  let X' := fun m => ((U m).val : ℚ)
  let Y' := fun m => ((V m).val : ℚ)
  let W := fun m n => (Y' N-Y' J)*X' m + (X' I-X' K)*Y' n
  let E' := fun m n z => X' m+Y' n=X' z+Y' z
  let G := fun t : ℚ => d*t+(a+b)
  let h := d*((Y l-Y j)*a+(X i-X k)*b)
  let F := fun t : ℚ => d^2*t+h
  have sq : 0 < d^2 := sq_pos_of_ne_zero dp.ne'
  have fi : Function.Injective F := fun _ _ e => mul_left_cancel₀ sq.ne' (add_right_cancel e)
  have gi : Function.Injective G := fun _ _ e => mul_left_cancel₀ dp.ne' (add_right_cancel e)
  change ∀ i, X' i = d*X (r i)+a at ux
  change ∀ i, Y' i = d*Y (r i)+b at vy
  have sum (m n) : X' m+Y' n=G (X (r m)+Y (r n)) := by rw [ux,vy];unfold G;ring
  have eq (m n) : W m n=F (w (r m) (r n)) := by
    unfold W I J K N
    rw [vy,vy,ux,ux,ux,vy]
    simp only [r.apply_symm_apply]
    unfold F w h
    ring
  have back (m n) : W (r.symm m) (r.symm n)=F (w m n) := by
    rw [eq,r.apply_symm_apply,r.apply_symm_apply]
  have matchE (m n z) (hm : E m n z) : E' (r.symm m) (r.symm n) (r.symm z) := by
    unfold E'
    rw [sum,sum,r.apply_symm_apply,r.apply_symm_apply,r.apply_symm_apply,hm]
  have incl (x) (hc : x ∈ C) : ∃ m n z, E m n z ∧ w m n=x := by
    obtain ⟨t,ht,ne⟩ := exists_mem_ne ((show 1 < C.card by omega)) x
    obtain ⟨m,n,z,_,_,_,_,_,_,good,_,_,_⟩ := pairs t ht
    by_cases wx : w m n=x
    · exact ⟨m,n,z,good.1.1,wx⟩
    obtain ⟨f,g,k,_,_,_,hfg,e⟩ := good.2 x hc ne.symm (Ne.symm wx)
    exact ⟨f,g,k,hfg.1,e⟩
  have iy : Function.Injective Y' := by
    intro m n e
    rw [vy,vy] at e
    exact r.injective (yi (mul_left_cancel₀ dp.ne' (add_right_cancel e)))
  have cnt : 6 ≤ (univ.image fun m => X' m+Y' m).card := by
    have sub : (univ.image fun m => X m+Y m).image G ⊆ univ.image fun m => X' m+Y' m := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      obtain ⟨m,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨r.symm m,mem_univ _,by rw [sum,r.apply_symm_apply]⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ gi] at le
    exact count.trans le
  have neq : X' I+Y' J ≠ X' K+Y' N := by
    unfold I J K N
    rw [sum,sum,r.apply_symm_apply,r.apply_symm_apply,r.apply_symm_apply,r.apply_symm_apply]
    exact gi.ne dir
  let Z := (((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E' a.1 a.2 z).image
    fun a => W a.1 a.2)
  have liftCell (m n z) (hm : E m n z) : F (w m n) ∈ Z := by
    rw [← back]
    exact mem_image.mpr ⟨(r.symm m,r.symm n),mem_filter.mpr
      ⟨mem_univ _,r.symm z,matchE _ _ _ hm⟩,rfl⟩
  have sub : C.image F ⊆ Z := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨m,n,z,e,wm⟩ := incl t ht
    rw [← wm]
    exact liftCell m n z e
  have tmem : t₀ ∈ C := mem_insert_self _ _
  have diag (m) : W m m ≠ F t₀ := by rw [eq];exact fi.ne (miss _)
  have spread : (C.image F).card=6 := by rw [card_image_of_injective _ fi,size]
  have im : insert (F t₀) ((univ \ {P,Q}).image fun m => W m m)=C.image F := by
    unfold C P Q
    rw [image_insert,diagonal_image (fun i => w i i) (fun i => W i i) F r p q (fun i => eq i i)]
  have lev : W P P+W Q Q-F t₀=F L := by
    unfold P Q
    rw [back,back]
    unfold F L
    ring
  have prod (x y) : (F x-F L)*(F y-F L) = d^4*((x-L)*(y-L)) := by unfold F; ring
  have same : (W P P-F L)*(W Q Q-F L) = d^4*D := by
    unfold P Q
    rw [back,back,prod]
  have positive := mul_pos (pow_pos dp 4) pos
  have transfer (t m n z) (hm : H t m n z) :
      E' (r.symm m) (r.symm n) (r.symm z) ∧ W (r.symm m) (r.symm n) ≠ F t ∧
      (W (r.symm m) (r.symm n) ∈ C.image F ∨
      (W (r.symm m) (r.symm n)-F L)*(F t-W (r.symm m) (r.symm n))=d^4*D) := by
    rw [back]
    refine ⟨matchE _ _ _ hm.1,fi.ne hm.2.1,hm.2.2.imp (mem_image_of_mem F) ?_⟩
    intro root
    rw [← root]
    unfold F
    ring
  have reg : (∀ A B : Fin 7 → Fin (2*5^6+1),
        (∀ i j k, X' i+Y' j=X' k+Y' k → ((A i).val:ℚ)+(B j).val=(A k).val+(B k).val) →
        A (r.symm 0)=A (r.symm 1) → ∀ i, A i=A (r.symm 0) ∧ B i=B (r.symm 0)) := by
    intro A' B' law pin x
    have e := rig (fun n => A' (r.symm n)) (fun n => B' (r.symm n))
      (fun m n z hm => law _ _ _ (matchE m n z hm)) pin (r x)
    simpa only [r.symm_apply_apply] using e
  have dense := density X' Y' (r.symm 0) (r.symm 1) reg
  apply reject
  refine ⟨U,V,I,K,J,N,P,Q,mono,zero,low,prim,iy,cnt,dense,r.symm.injective.ne ik,
    r.symm.injective.ne jl,neq,r.symm.injective.ne pq,F t₀,sub (mem_image_of_mem _ tmem),diag,?_⟩
  dsimp only
  rw [im,lev,same]
  refine ⟨spread,positive,corners X' Y' W (C.image F) (F L) (d^4*D) 26 12 (Int.gcd ((V N).val-(V J).val : ℤ) ((U I).val-(U K).val : ℤ)) positive.ne'
    spread (integral U V I K J N) (fun S h => bound _ S _ _ spread h positive) sub ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨f,g,k,m,n,z,_,_,_,hf,hm,s,p⟩ := pairs t ht
    change (w f g-L)+(w m n-L)=t-L at s
    change (w f g-L)*(w m n-L)=D at p
    refine ⟨_,liftCell _ _ _ hf.1.1,_,liftCell _ _ _ hm.1.1,?_,?_⟩
    · unfold F
      linear_combination d^2*s
    · rw [prod,p]
  · intro x hx m
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨b,c,hr⟩,⟨d,e,hc⟩,⟨f,g,hs⟩⟩ := slots t ht (r m)
    refine ⟨⟨r.symm b,r.symm c,?_⟩,⟨r.symm d,r.symm e,?_⟩,⟨r.symm f,r.symm g,?_⟩⟩
    · simpa only [r.symm_apply_apply] using transfer _ _ _ _ hr.1
    · simpa only [r.symm_apply_apply] using transfer _ _ _ _ hc.1
    · simpa only [r.symm_apply_apply] using transfer _ _ _ _ hs.1
  · intro f g nf enc
    apply width (f*h+g) (f*d^2) (mul_ne_zero nf sq.ne')
    intro x hx
    obtain ⟨t,ht,m,n,z,hm,rfl⟩ := hx
    have tx := transfer t m n z hm.1
    rw [back] at tx
    have good : F (w m n) ∈ C.image F ∨ ∃ t ∈ C.image F, (F (w m n)-F L)*(t-F (w m n))=d^4*D :=
      tx.2.2.imp_right (fun rt => ⟨F t,mem_image_of_mem _ ht,rt⟩)
    obtain ⟨j,hj⟩ := enc _ (mem_filter.mpr ⟨liftCell m n z hm.1.1,good⟩)
    exact ⟨j,by rw [← hj];unfold F w; ring⟩

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
