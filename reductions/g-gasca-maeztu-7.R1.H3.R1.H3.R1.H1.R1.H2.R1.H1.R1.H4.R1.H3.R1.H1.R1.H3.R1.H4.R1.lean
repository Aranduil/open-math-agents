import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# Removing the six permutations by a rational projection test

Write W for the projections of all cells whose sums are diagonal sums.
Each omission t has two spare levels x,y with x+y=t+L and
(x-L)(y-L)=D. Thus a spare x determines both y and t. A row, column
or sum slot with a unique target must also contain a spare for that
target. A slot without a target must supply spares for all six.

Clearing the common factor in the projected direction removes the mixed
moments. The opposite signs and bounded widths force fourteen distinct levels.
Original degree-seven statement by @thatoneguy006.
-/
namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
open Finset
open scoped Classical

/-- Lower bound on the number of different projected levels. -/
def H1 : Prop :=
  ∀ (C W : Finset ℚ) (L D : ℚ), C.card = 6 → C ⊆ W → D < 0 →
    (∀ x∈W, ∃ m : ℤ, x=m) → (∀ x∈W, ∀ y∈W, x-y ≤ 426888) →
    (∀ t ∈ C, ∃ x ∈ W, ∃ y ∈ W, x+y=t+L ∧ (x-L)*(y-L)=D) →
    14 ≤ W.card

/-- Parity of the third mixed moment along an additive rearrangement. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A B : Fin n → ℕ) (P Q : Equiv.Perm (Fin n)),
    let X := fun i => (A i:ℚ)
    let Y := fun i => (B i:ℚ)
    (∀ i, X i+Y (P i)=X (Q i)+Y (Q i)) →
    ∃ z : ℤ, (∑ i, X i^2*Y (P i))-(∑ i, X i^2*Y i)=2*z

/-- Minimum number of cells in the rigid additive incidence table. -/
def H3 : Prop :=
  ∀ (X Y : Fin 7 → ℚ) (a b : Fin 7),
    (∀ A B : Fin 7 → Fin (2*5^6+1),
        (∀ i j k, X i+Y j=X k+Y k → ((A i).val:ℚ)+(B j).val=(A k).val+(B k).val) →
        A a=A b → ∀ i, A i=A a ∧ B i=B a) →
    ∀ (P Q : Fin 6 → Equiv.Perm (Fin 7)),
    (∀ h i, X i+Y (P h i)=X (Q h i)+Y (Q h i)) →
    ∀ (s r : ℚ) (T : Fin 6 → ℚ) (L G : ℚ),
    Function.Injective T → 0<G →
    let w := fun i j => s*X i+r*Y j
    (∀ h k, (∃ i, w i (P h i)=T k) ↔ k≠h) →
    (∑ i, w i i)=(∑ k, T k)+L →
    (∑ i, (w i i)^2)=(∑ k, (T k)^2)+L^2+2*G →
    16+(univ.image fun n => X n+Y n).card ≤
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
    16+(univ.image fun n => X n+Y n).card ≤
      ((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E a.1 a.2 z).card ∧
    i ≠ k ∧ j ≠ l ∧ X i + Y j ≠ X k + Y l ∧ p ≠ q ∧
    ∃ t₀ ∈ W, (∀ m, w m m ≠ t₀) ∧
    let C := insert t₀ ((univ \ {p,q}).image fun n => w n n)
    let L := w p p + w q q - t₀
    let D := (w p p-L)*(w q q-L)
    let S := W.filter fun x => x ∈ C ∨ ∃ t ∈ C, (x-L)*(t-x)=D
    let δ := Int.gcd ((B l).val-(B j).val : ℤ) ((A i).val-(A k).val : ℤ)
    C.card=6 ∧ D < 0 ∧
    (∀ x ∈ C,
      let s := Y l-Y j
      let r := X i-X k
      (D*(x-t₀)/(2*s*r*(s-r))).den=1) ∧
    let F := fun x => x+D/(x-L)
    let ok := fun A : Finset ℚ => 2 ≤ (A ∩ C).card ∨
      ¬Disjoint (A ∩ C) ((A.erase L).image F) ∨ C ⊆ (A.erase L).image F
    let axis := fun P : Fin 7 → Fin 7 → Fin 7 → Prop =>
      ((univ : Finset (Fin 7 × Fin 7)).filter
        fun a => ∃ z, E a.1 a.2 z ∧ P a.1 a.2 z).image fun a => w a.1 a.2
    14 ≤ S.card ∧
    (∃ x ∈ S, ∃ y ∈ S, x+(24:ℚ)*δ ≤ y) ∧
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
    (bound : ∀ S : Finset ℚ, (∀ x ∈ S, ∃ m n, w m n=x) → C ⊆ S →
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
  have cover (x) (hx : x ∈ S) : ∃ m n, w m n=x := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    exact ⟨i,j,rfl⟩
  refine ⟨bound S cover incl realPairs,wide S n δ ?_ ?_ width,?_,?_⟩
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

lemma pairFacts (a b t L D : ℚ) (sum : a+b=t+L) (two : a^2+b^2=t^2+L^2-2*D) :
    (a-L)*(b-L)=D := by
  linear_combination ((a+b+t-L)/2)*sum - two/2

lemma extractPairs (T : Fin 6 → ℚ) (L D : ℚ) (inj : Function.Injective T)
    (h : Fin 6) (v : Fin 7 → ℚ)
    (hit : ∀ k, (∃ i, v i=T k) ↔ k≠h)
    (one : (∑ i, v i)=(∑ k, T k)+L)
    (two : (∑ i, (v i)^2)=(∑ k, (T k)^2)+L^2-2*D) :
    let C := univ.image T
    ∃ p q : Fin 7, p ≠ q ∧ (univ \ {p,q}).image v = C.erase (T h) ∧
      v p + v q = T h + L ∧ (v p-L)*(v q-L)=D ∧
      ∀ i, v i ≠ T h ∧ (v i ∈ C ∨ (v i-L)*(T h-v i)=D) := by
  intro C
  have size : C.card=6 := by
    unfold C
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  obtain ⟨p,q,pq,e,f⟩ := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.leftovers C size (T h)
    (mem_image_of_mem _ (mem_univ _)) v (by
      intro x hx ne
      obtain ⟨k,_,rfl⟩ := mem_image.mp hx
      exact (hit k).mpr (fun i => ne (congrArg T i)))
  have a := f id
  have b := f (fun x => x^2)
  unfold C at a b
  rw [sum_image inj.injOn] at a b
  simp only [id_eq] at a
  have s : v p+v q=T h+L := by linarith only [one,a]
  have d := pairFacts _ _ _ _ D s (by linarith only [two,b])
  refine ⟨p,q,pq,e,s,d,?_⟩
  intro i
  refine ⟨fun bad => (hit h).mp ⟨i,bad⟩ rfl,?_⟩
  by_cases ip : i=p
  · right
    rw [ip,show T h-v p = v q-L by linarith only [s],d]
  by_cases iq : i=q
  · right
    rw [iq,show T h-v q = v p-L by linarith only [s],mul_comm,d]
  left
  apply mem_of_mem_erase
  rw [← e]
  exact mem_image_of_mem _ (by simp [ip,iq])

lemma gap (A : Fin 7 → Fin 463) (m n : Fin 7) :
    |((A m).val:ℚ)-(A n).val|≤462 := by
  have h (x) : ((A x).val:ℚ)≤462 := by exact_mod_cast (show (A x).val≤462 by omega)
  rw [abs_le]
  constructor <;> linarith only [h m,h n,Nat.cast_nonneg (α:=ℚ) (A m).val, Nat.cast_nonneg (α:=ℚ) (A n).val]

lemma applyBound (bound : H1) (A B : Fin 7 → Fin 463) (i k j l : Fin 7)
    (C S : Finset ℚ) (L D : ℚ) (sz : C.card=6) (neg : D<0) :
    let X := fun x => ((A x).val : ℚ)
    let Y := fun x => ((B x).val : ℚ)
    let w := fun m n => (Y l-Y j)*X m+(X i-X k)*Y n
    (∀ x ∈ S, ∃ m n, w m n=x) → C ⊆ S →
    (∀ t ∈ C, ∃ x ∈ S, ∃ y ∈ S, x+y=t+L ∧ (x-L)*(y-L)=D) → 14 ≤ S.card := by
  intro X Y w image sub pairs
  refine bound C S L D sz sub neg ?_ ?_ pairs
  · intro x hx
    obtain ⟨m,n,rfl⟩ := image x hx
    refine ⟨((B l).val-(B j).val:ℤ)*(A m).val+((A i).val-(A k).val:ℤ)*(B n).val,?_⟩
    unfold w X Y
    push_cast
    rfl
  · intro x hx y hy
    obtain ⟨m,n,rfl⟩ := image x hx
    obtain ⟨p,q,rfl⟩ := image y hy
    have val (a b : ℚ) (h : |a|≤462) (g : |b|≤462) : a*b≤462*462 :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul h g (abs_nonneg _) (by norm_num)))
    rw [show w m n-w p q=(Y l-Y j)*(X m-X p)+(X i-X k)*(Y n-Y q) by unfold w;ring]
    exact (add_le_add (val _ _ (gap B l j) (gap A m p)) (val _ _ (gap A i k) (gap B n q))).trans
      (by norm_num)

set_option maxHeartbeats 1700000 in
lemma test (bound : H1) (reject : H4) (A B : Fin 7 → Fin 463)
    (i k j l : Fin 7) (P Q : Fin 6 → Equiv.Perm (Fin 7)) (T : Fin 6 → ℚ) (L D : ℚ) :
    let X := fun x => ((A x).val : ℚ)
    let Y := fun x => ((B x).val : ℚ)
    let w := fun m n => (Y l-Y j)*X m + (X i-X k)*Y n
    StrictMono A → A 0=0 → (∃ n, B n=0) →
    (∀ v : Fin 463, 1 < v.val → ¬∀ n, v.val ∣ (A n).val ∧ v.val ∣ (B n).val) →
    Function.Injective Y → 6 ≤ (univ.image fun n => X n+Y n).card →
    16+(univ.image fun n => X n+Y n).card ≤
      ((univ : Finset (Fin 7 × Fin 7)).filter fun e => ∃ z, X e.1+Y e.2=X z+Y z).card →
    i ≠ k → j ≠ l → X i + Y j ≠ X k + Y l →
    P 0=Equiv.refl _ → (∀ h m, X m+Y (P h m)=X (Q h m)+Y (Q h m)) →
    Function.Injective T → D < 0 →
    (∀ h, (D*(T h-T 0)/(2*(Y l-Y j)*(X i-X k)*((Y l-Y j)-(X i-X k)))).den=1) →
    (∀ h k, (∃ m, w m (P h m)=T k) ↔ k≠h) →
    (∀ h, (∑ m, w m (P h m))=(∑ h, T h)+L) →
    (∀ h, (∑ m, (w m (P h m))^2)=(∑ h, (T h)^2)+L^2-2*D) →
    (∀ f g : ℚ, f ≠ 0 → ¬∀ h m, ∃ z : Fin 24, f*w m (P h m)+g=z.val) → False := by
  intro X Y w mo zero low prim yi count dense ik jl dir first add inj neg parity hit one two width
  let E := fun m n z => X m+Y n=X z+Y z
  let W := (((univ : Finset (Fin 7 × Fin 7)).filter fun a => ∃ z, E a.1 a.2 z).image
      fun a => w a.1 a.2)
  let C := univ.image T
  have size : C.card = 6 := by
    unfold C
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have inside (h m) : w m (P h m) ∈ W :=
    mem_image.mpr ⟨(m,P h m),mem_filter.mpr ⟨mem_univ _,Q h m,add h m⟩,rfl⟩
  have incl : C ⊆ W := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨h,ne⟩ := exists_ne k
    obtain ⟨m,e⟩ := (hit h k).mpr ne.symm
    rw [← e]
    exact inside h m
  have packets (h) := extractPairs T L D inj h (fun m => w m (P h m)) (hit h) (one h) (two h)
  have base := packets 0
  rw [first] at base
  obtain ⟨p,q,pq,image,sum,prod,_⟩ := base
  have miss (m) : w m m ≠ T 0 := by
    intro e
    apply (hit 0 0).mp _ rfl
    exact ⟨m,by rw [first]; exact e⟩
  apply reject
  refine ⟨A,B,i,k,j,l,p,q,mo,zero,low,prim,yi,count,dense,ik,jl,dir,pq,
    T 0,incl (mem_image_of_mem _ (mem_univ _)),miss,?_⟩
  have hC : insert (T 0) ((univ \ {p,q}).image fun m => w m m) = C := by
    change (univ \ {p,q}).image (fun m => w m m) = C.erase (T 0) at image
    rw [image,insert_erase (mem_image_of_mem _ (mem_univ _))]
  have hL : w p p + w q q - T 0 = L := by
    change w p p+w q q=T 0+L at sum
    linarith only [sum]
  change (w p p-L)*(w q q-L)=D at prod
  dsimp only
  rw [hC,hL,prod]
  refine ⟨size,neg,?_,corners X Y w C L D 24 14 (Int.gcd ((B l).val-(B j).val : ℤ) ((A i).val-(A k).val : ℤ)) neg.ne size (integral A B i k j l)
    (fun S => applyBound bound A B i k j l C S L D size neg) incl ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    exact parity h
  · intro x hx
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b,_,_,s,d,_⟩ := packets h
    exact ⟨_,inside h a,_,inside h b,s,d⟩
  · intro x hx m
    obtain ⟨h,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,_,_,_,_,cell⟩ := packets h
    obtain ⟨a,ha⟩ := (P h).surjective m
    obtain ⟨b,hb⟩ := (Q h).surjective m
    refine ⟨⟨P h m,Q h m,add h m,cell m⟩,⟨a,Q h a,?_⟩,⟨b,P h b,?_⟩⟩
    · rw [← ha]
      exact ⟨add h a,cell a⟩
    · rw [← hb]
      exact ⟨add h b,cell b⟩
  · intro f g nf enc
    apply width f g nf
    intro h m
    obtain ⟨_,_,_,_,_,_,cell⟩ := packets h
    exact enc _ (mem_filter.mpr ⟨inside h m,((cell m).2.imp_right fun e =>
      ⟨T h,mem_image_of_mem _ (mem_univ _),e⟩)⟩)

set_option maxHeartbeats 1600000 in
lemma clearProjection (bound : H1) (density : H3) (reject : H4) (A B : Fin 7 → Fin 463)
    (i k j l : Fin 7) (P Q : Fin 6 → Equiv.Perm (Fin 7))
    (m : Fin 6 → ℚ) (d h c : ℚ) :
    let X := fun x => ((A x).val : ℚ)
    let Y := fun x => ((B x).val : ℚ)
    let s := Y l-Y j
    let r := X i-X k
    let u := s/d
    let v := r/d
    let G := u*v*(u-v)
    let w := fun a b => u*X a+v*Y b
    StrictMono A → A 0=0 → (∃ n, B n=0) →
    (∀ t : Fin 463, 1 < t.val → ¬∀ n, t.val ∣ (A n).val ∧ t.val ∣ (B n).val) →
    Function.Injective Y → 6 ≤ (univ.image fun n => X n+Y n).card →
    (∃ a b, a≠b ∧ (∀ A B : Fin 7 → Fin (2*5^6+1),
        (∀ i j k, X i+Y j=X k+Y k → ((A i).val:ℚ)+(B j).val=(A k).val+(B k).val) →
        A a=A b → ∀ i, A i=A a ∧ B i=B a)) →
    i ≠ k → P 0=Equiv.refl _ → (∀ n a, X a+Y (P n a)=X (Q n a)+Y (Q n a)) →
    Function.Injective m → (∀ j, ∃ z : ℤ, m j-m 0=2*z) → 0 < G →
    c = ((∑ i, w i i)-(∑ n, m n)-h)/4 →
    (∑ i, (w i i)^2)=(∑ n, (m n+c)^2)+(h-2*c)^2+2*G →
    (∀ n k, (∃ a, w a (P n a)=m k+c) ↔ k≠n) →
    (∀ f g : ℚ, f ≠ 0 → ¬∀ n a, ∃ z : Fin 24, f*w a (P n a)+g=z.val) → False := by
  intro X Y s r u v G w mo zero low prim yi size rig ik first add inj even centreSign centre energy hit width
  have sign := centreSign
  have un : u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul sign.ne')
  have dn : d ≠ 0 := fun e => un (by unfold u; rw [e,div_zero])
  have jl : j ≠ l := fun e => un (by unfold u s; rw [e,sub_self,zero_div])
  have dir : X i+Y j ≠ X k+Y l := by
    intro eq
    have sr : s = r := by unfold s r; linarith
    exact (right_ne_zero_of_mul sign.ne') (sub_eq_zero.mpr (congrArg (· / d) sr))
  let T := fun n => d*(m n+c)
  have it : Function.Injective T := fun _ _ e => inj (add_right_cancel (mul_left_cancel₀ dn e))
  let W := fun a b => s*X a+r*Y b
  have sc (a b) : W a b=d*w a b := by
    unfold W w u v
    field_simp
  have one : (∑ i, w i i)=(∑ n, (m n+c))+(h-2*c) := by
    rw [show (∑ n, (m n+c))=(∑ n, m n)+6*c by simp [sum_add_distrib,nsmul_eq_mul]]
    linarith only [centre]
  have both (n) := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.measured X Y P Q u v add n
  obtain ⟨α,β,_,reg⟩ := rig
  have dense := density X Y α β reg P Q add u v
    (fun n => m n+c) (h-2*c) G (fun _ _ eq => inj (add_right_cancel eq)) sign hit one energy
  refine test bound reject A B i k j l P Q T (d*(h-2*c)) (-(d^2*G))
    mo zero low prim yi size dense ik jl dir first add it (neg_neg_of_pos (mul_pos (sq_pos_of_ne_zero dn) sign))
    ?_ ?_ ?_ ?_ ?_
  · intro n
    obtain ⟨z,hz⟩ := even n
    change (-(d^2*G)*(T n-T 0)/(2*s*r*(s-r))).den=1
    have sn : s ≠ 0 := by intro e; exact un (by unfold u;rw [e,zero_div])
    have rn : r ≠ 0 := by
      intro e
      exact (right_ne_zero_of_mul (left_ne_zero_of_mul sign.ne')) (by unfold v;rw [e,zero_div])
    have sr : s-r ≠ 0 := fun e => (right_ne_zero_of_mul sign.ne')
      (sub_eq_zero.mpr (congrArg (· / d) (sub_eq_zero.mp e)))
    have val : -(d^2*G)*(T n-T 0)/(2*s*r*(s-r))=((-z:ℤ):ℚ) := by
      rw [show T n-T 0=d*(m n-m 0) by unfold T; ring,hz]
      unfold G u v
      push_cast
      field_simp
    rw [val]
    simp
  · intro n k
    change (∃ i, W i (P n i)=T k) ↔ k≠n
    simp only [T,sc,mul_right_inj' dn]
    exact hit n k
  · intro n
    change (∑ a, W a (P n a))=(∑ n, T n)+d*(h-2*c)
    have eq : (∑ a, w a (P n a))=∑ a, w a a := (both n).1
    simp only [T,sc,← mul_sum,eq,one]
    ring
  · intro n
    change (∑ a, (W a (P n a))^2)=(∑ n, (T n)^2)+(d*(h-2*c))^2-2*(-(d^2*G))
    have eq : (∑ a, (w a (P n a))^2)=∑ a, (w a a)^2 := (both n).2
    simp only [T,sc,mul_pow,← mul_sum,eq]
    rw [energy]
    ring
  · intro f g nf enc
    apply width (f*d) g (mul_ne_zero nf dn)
    intro n a
    obtain ⟨z,ez⟩ := enc n a
    change f*W a (P n a)+g=z.val at ez
    exact ⟨z,by rw [sc,← mul_assoc] at ez;exact ez⟩

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro bound parity density reject
  rintro ⟨A,B,P,Q,mo,zero,low,prim,yi,size,rig,first,_,add,inj,_,_,j,k,i,l,il,sign,_,_,_,energy,hit,width⟩
  refine clearProjection bound density reject A B i l (P j i) (P k l) P Q _ _ _ _
    mo zero low prim yi size rig il first add inj ?_ sign rfl energy hit width
  intro n
  have eq := parity 7 (fun i => (A i).val) (fun i => (B i).val) (P n) (Q n) (add n)
  rw [first]
  exact eq

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
