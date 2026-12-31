import OMAStatements.S_oeis_a087444

namespace OMA.S_oeis_a087444

open Finset

private def H (b t : ℤ) (p : Pt) : Prop :=
  b≤p.1 ∧ p.1≤t ∧ b≤p.2 ∧ p.2≤t ∧ b≤p.1+p.2 ∧ p.1+p.2≤t

private def profile (r : ℕ) (u v : Pt → Prop) : Prop :=
  (∀ x y, (ball r).1 x y ↔ u (x,y)) ∧ (∀ x y, (ball r).2 x y ↔ v (x,y))

private lemma advance {r u v u' v'} (h : profile r u v)
    (hu : ∀ x y, (u (x,y) ∨ v (x,y) ∨ v (x-1,y) ∨ v (x,y-1)) ↔ u' (x,y))
    (hv : ∀ x y, (v (x,y) ∨ u (x,y) ∨ u (x+1,y) ∨ u (x,y+1)) ↔ v' (x,y)) :
    profile (r+1) u' v' := by
  constructor
  · intro x y; simpa [ball,h.1,h.2] using hu x y
  · intro x y; simpa [ball,h.1,h.2] using hv x y

private lemma profiles (k : ℕ) :
    profile (2*k) (H (-k) k) (H (-k) (k-1)) ∧
    profile (2*k+1) (H (-k) k) (H (-k-1) k) := by
  have first (j : ℕ) (h : profile (2*j) (H (-j) j) (H (-j) (j-1))) :
      profile (2*j+1) (H (-j) j) (H (-j-1) j) := by
    apply advance h <;> intro x y <;> dsimp [H] <;> omega
  induction k with
  | zero =>
    have h : profile 0 (H 0 0) (H 0 (-1)) := by
      constructor <;> intro x y <;> simp [ball,H] <;> omega
    exact ⟨h, first 0 h⟩
  | succ k ih =>
    have h : profile (2*(k+1)) (H (-(k+1:ℕ)) (k+1)) (H (-(k+1:ℕ)) ((k+1:ℕ)-1 : ℤ)) := by
      rw [show 2*(k+1) = (2*k+1)+1 by omega]
      apply advance ih.2 <;> intro x y <;> dsimp [H] <;> push_cast <;> omega
    exact ⟨h,first _ h⟩

private def Patch (U D : Finset Pt) (b t : ℤ) : Prop :=
  (∀ p, p ∈ U ↔ H b t p) ∧ (∀ p, p ∈ D ↔ H b (t-1) p)

private lemma patches (k : ℕ) :
    Patch (centers (2*k) true) (centers (2*k) false) (-(k:ℤ)) k ∧
    Patch (centers (2*k+1) true) (centers (2*k+1) false) (-(k:ℤ)) (k+1) := by
  have a := (profiles k).1
  have b := (profiles k).2
  constructor <;> constructor <;> rintro ⟨x,y⟩ <;>
    simp [centers,a.1,a.2,b.1,b.2,H] <;> omega

private lemma full_box {U D b t} (h : Patch U D b t) (p : Pt) :
    full U D p ↔ (b+1≤p.1 ∧ p.1≤t-1 ∧ b+1≤p.2 ∧ p.2≤t-1 ∧ b+2≤p.1+p.2 ∧ p.1+p.2≤t) := by
  simp only [full,Fin.forall_fin_succ,h.1,h.2]
  simp [H,base,sh] <;> omega

private lemma all_down {U D b t} (h : Patch U D b t) (v : Pt) (hv : v ∈ D) (i : Dir) :
    v+sh i ∈ U := by
  rw [h.2] at hv
  rw [h.1]
  fin_cases i <;> simp [sh,H] at * <;> omega

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444
open Finset

/- The clipped-square cardinality lemma is adapted from the proof of A253547,
   lefttosolve2/open-math-agents #52001, originally submitted in #47315. -/
private noncomputable def sq (b t : ℤ) : Finset (ℤ×ℤ) := Icc b t ×ˢ Icc b t
private noncomputable def polygon (b t j h : ℤ) : Finset (ℤ×ℤ) :=
  (sq b t).filter fun p => 2*b+j ≤ p.1+p.2 ∧ p.1+p.2 ≤ 2*t-h

private lemma lowCount (b t j : ℤ) (_hj : 0≤j) (hw : j≤t-b) :
    ((sq b t).filter fun p => p.1+p.2 < 2*b+j).card = ((j+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (p.1,2*b+j-p.2)
  have inv : Function.Involutive f := by intro p; simp [f]
  calc
    _ = (((Icc b (b+j)) ×ˢ (Icc b (b+j))).filter fun p => p.1<p.2).card := by
      apply card_bijective f inv.bijective
      rintro ⟨x,y⟩
      simp only [sq,f,mem_filter,mem_product,mem_Icc]
      omega
    _ = _ := by rw [card_product_filter_lt, Int.card_Icc]; congr 2; omega

private lemma highCount (b t h : ℤ) (hh : 0≤h) (hw : h≤t-b) :
    ((sq b t).filter fun p => 2*t-h < p.1+p.2).card = ((h+1).toNat).choose 2 := by
  let f : (ℤ×ℤ) → ℤ×ℤ := fun p => (b+t-p.1,b+t-p.2)
  have inv : Function.Involutive f := by rintro ⟨x,y⟩; exact Prod.ext (by dsimp [f]; omega) (by dsimp [f]; omega)
  rw [← lowCount b t h hh hw]
  apply card_bijective f inv.bijective
  rintro ⟨x,y⟩
  simp only [sq,f,mem_filter,mem_product,mem_Icc]
  omega

private theorem polyCount (b t j h : ℤ) (hj : 0≤j) (hh : 0≤h)
    (hjw : j≤t-b) (hhw : h≤t-b) :
    2*((polygon b t j h).card:ℚ) =
      2*((t:ℚ)-b+1)^2-((j:ℚ)+1)*j-((h:ℚ)+1)*h := by
  have cardEq : ((sq b t).filter fun p => p.1+p.2 < 2*b+j).card +
      ((sq b t).filter fun p => 2*t-h < p.1+p.2).card +
      (polygon b t j h).card = (sq b t).card := by
    simp only [polygon,card_filter,←sum_add_distrib]
    rw [show (sq b t).card = ∑ _ ∈ sq b t, 1 by simp]
    apply sum_congr rfl
    intro p _
    split_ifs <;> omega
  rw [lowCount _ _ _ hj hjw,highCount _ _ _ hh hhw] at cardEq
  simp only [sq,card_product,Int.card_Icc] at cardEq
  have E := congrArg (fun k : ℕ => (k:ℚ)) cardEq
  push_cast [Nat.cast_choose_two] at E
  have castNonneg (x : ℤ) (hx : 0≤x) : ((x.toNat:ℕ):ℚ)=(x:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [castNonneg _ (by omega),castNonneg _ (by omega),castNonneg _ (by omega)] at E
  push_cast at E
  linarith


private theorem mem_fullFaces {U D : Finset Pt} (p : Pt) :
    p ∈ fullFaces U D ↔ full U D p := by
  classical
  simp only [fullFaces,mem_filter,mem_biUnion,mem_image,mem_univ,true_and]
  exact ⟨And.right,fun z => ⟨⟨p-sh 0,z.1 0,0,by simp [upFace]⟩,z⟩⟩

private theorem U_poly {U D b t} (h : Patch U D b t) :
    U = polygon b t (-b) t := by
  classical
  ext ⟨x,y⟩
  rw [h.1]
  simp [H,polygon,sq]; omega

private theorem F_poly {U D b t} (h : Patch U D b t) :
    fullFaces U D = polygon (b+1) (t-1) (-b) (t-2) := by
  classical
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp [polygon,sq]; omega

private theorem two_small {U D : Finset Pt} {t : ℤ} (h : Patch U D 0 t)
    (ht : t=0 ∨ t=1) : fullFaces U D = ∅ := by
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp; omega

private theorem three_small {U D : Finset Pt} (h : Patch U D (-1) 1) :
    fullFaces U D = ∅ := by
  ext ⟨x,y⟩
  rw [mem_fullFaces,full_box h]
  simp; omega

private theorem difference {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-(k:ℤ)) (k+s)) :
    (U.card : ℚ) - (fullFaces U D).card = 6*k + 1 + 2*s := by
  have hu := U_poly h
  have hf := F_poly h
  have cu := polyCount (-(k:ℤ)) (k+s) (-(-k)) (k+s) (by omega) (by omega) (by omega) (by omega)
  rw [←hu] at cu
  push_cast at cu
  by_cases hk : 2≤(k:ℤ)+s
  · have cf := polyCount (-(k:ℤ)+1) (k+s-1) (-(-k)) (k+s-2)
      (by omega) (by omega) (by omega) (by omega)
    rw [←hf] at cf
    push_cast at cf
    rcases hs with rfl|rfl <;> push_cast at * <;> linarith
  · rcases (show k=0 ∨ (k=1 ∧ s=0) by omega) with rfl | ⟨rfl,rfl⟩
    · rw [two_small (by simpa using h) hs]
      rcases hs with rfl|rfl <;> norm_num at * <;> linarith
    · rw [three_small (by simpa using h)]
      norm_num at * <;> linarith

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444

private abbrev route (ch : Bool) (U D : Finset Pt) := Relation.ReflTransGen (emptyStep ch U D)

variable {ch : Bool}

private lemma touch_up (u : Pt) (i : Dir) :
    upFace u (far i) = downFace (downAt u i) (near i) := by
  fin_cases i <;> ext <;> simp [far,near,upFace,downFace,downAt,base,sh] <;> omega

private lemma touch_down (v : Pt) (i : Dir) :
    downFace v (far i) = upFace (v+sh i) (near i) := by
  fin_cases i <;> ext <;> simp [far,near,upFace,downFace,base,sh] <;> omega

private lemma neighbor_route {U D : Finset Pt} (u : Pt) (i : Dir)
    (hu : u ∉ U) (hd : downAt u i ∉ D) :
    route ch U D (.up u) (.down (downAt u i)) ∧ route ch U D (.down (downAt u i)) (.up u) := by
  let f := upFace u (far i)
  have a : incidence ch (.up u) (.face f) := ⟨far i,rfl⟩
  have b : incidence ch (.down (downAt u i)) (.face f) := ⟨near i,(touch_up u i).symm⟩
  have nf : ¬covered U D (.face f) := id
  constructor
  · exact (Relation.ReflTransGen.single ⟨hu,nf,Or.inl a⟩).tail ⟨nf,hd,Or.inr b⟩
  · exact (Relation.ReflTransGen.single ⟨hd,nf,Or.inl b⟩).tail ⟨nf,hu,Or.inr a⟩

private lemma exterior_pre {U D a b}
    (h : emptyStep ch U D a b) (hb : Exterior ch U D b) : Exterior ch U D a := by
  refine ⟨h.1,fun M => ?_⟩
  obtain ⟨t,r,z⟩ := hb.2 M
  exact ⟨t,r.head h,z⟩

-- Each horizontal slice is an interval centred at (b+t-y)/2.
-- From a missing triangle, move away from that centre along the same row.
private lemma up_out {U D b t} (h : Patch U D b t) (p : Pt) (hp : p ∉ U) :
    Exterior ch U D (.up p) := by
  rcases p with ⟨x,y⟩
  have step (v : ℤ) (hv : (v,y) ∉ U) (hw : (v+1,y) ∉ U) :
      route ch U D (.up (v,y)) (.up (v+1,y)) ∧ route ch U D (.up (v+1,y)) (.up (v,y)) := by
    have hd : (v,y) ∉ D := fun m => hv (by simpa [sh] using all_down h _ m 0)
    have a := neighbor_route (ch:=ch) (v,y) 0 hv (by simpa [downAt,sh] using hd)
    have c := neighbor_route (ch:=ch) (v+1,y) 1 hw (by simpa [downAt,sh] using hd)
    simp [downAt,sh] at a c
    exact ⟨a.1.trans c.2,c.1.trans a.2⟩
  let g (v : ℤ) := |2*v+y-b-t|
  have go (n : ℕ) : ∃ v, (v,y) ∉ U ∧ (n : ℤ) ≤ g v ∧ route ch U D (.up (x,y)) (.up (v,y)) := by
    induction n with
    | zero => exact ⟨x,hp,by simp [g],.refl⟩
    | succ n ih =>
      obtain ⟨v,hv,hn,r⟩ := ih
      have : (v-1,y) ∉ U ∧ g v < g (v-1) ∨ (v+1,y) ∉ U ∧ g v < g (v+1) := by
        simp [h.1,H,g,abs_eq_max_neg] at hv ⊢
        omega
      rcases this with ⟨w,e⟩|⟨w,e⟩
      · refine ⟨v-1,w,by omega,r.trans ?_⟩
        simpa using (step (v-1) w (by simpa using hv)).2
      exact ⟨v+1,w,by omega,r.trans (step v hv w).1⟩
  refine ⟨hp,fun M => ?_⟩
  obtain ⟨v,_,a,r⟩ := go (2*M+|b+t|.toNat+1)
  refine ⟨.up (v,y),r,?_⟩
  change (M:ℤ) < |v|+|y|
  simp only [g,abs_eq_max_neg] at a ⊢
  omega

private lemma down_out {U D b t} (h : Patch U D b t) (v : Pt) :
    Exterior ch U D (.down v) ↔ v ∉ D := by
  refine ⟨fun e => e.1,fun hv => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, v+sh i ∉ U := by
    by_contra! z
    simp [h.1,h.2,Fin.forall_fin_succ,sh,H] at z hv
    omega
  have a := (neighbor_route (ch:=ch) _ i hi (by simpa [downAt] using hv)).2
  simp only [downAt,add_sub_cancel_right] at a
  refine ⟨hv,fun M => ?_⟩
  obtain ⟨w,r,m⟩ := (up_out (ch:=ch) h _ hi).2 M
  exact ⟨w,a.trans r,m⟩

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444

variable {ch : Bool}

private lemma face_blocked {U D f} (hf : full U D f) (t : Cell) :
    ¬ emptyStep ch U D (.face f) t := by
  rintro ⟨_,hn,h|h⟩
  · cases t <;> cases h
  · cases t with
    | up p =>
      obtain ⟨j,hj⟩ := h
      have h0:=hf.1 j
      rw [←hj] at h0
      exact hn (show p ∈ U by simpa [upFace] using h0)
    | down p =>
      obtain ⟨j,hj⟩ := h
      have h0:=hf.2 j
      have e : downFace p j - base + sh j = p := by unfold downFace; abel
      rw [←hj,e] at h0
      exact hn h0
    | face p => cases h

private lemma face_out {U D b t} (h : Patch U D b t) (f : Pt) :
    Exterior ch U D (.face f) ↔ ¬full U D f := by
  constructor
  · intro he hf
    have stays {w} (hw : route ch U D (.face f) w) : w=.face f := by
      induction hw with
      | refl => rfl
      | tail _ step ih => exact False.elim (face_blocked hf _ (ih ▸ step))
    obtain ⟨w,hw,hm⟩ := he.2 (|f.1|+|f.2|).toNat
    rw [stays hw] at hm
    change ((|f.1|+|f.2|).toNat : ℤ) < |f.1|+|f.2| at hm
    omega
  · intro hf
    by_cases hup : ∀ i : Dir, f-sh i ∈ U
    · have hdown : ¬ ∀ i : Dir, f-base+sh i ∈ D := fun e => hf ⟨hup,e⟩
      obtain ⟨i,hi⟩ := not_forall.mp hdown
      have inc : incidence ch (.down (f-base+sh i)) (.face f) :=
        ⟨i,by unfold downFace; abel⟩
      exact exterior_pre (b:=.down (f-base+sh i)) ⟨id,hi,Or.inr inc⟩ ((down_out h _).mpr hi)
    · obtain ⟨i,hi⟩ := not_forall.mp hup
      have inc : incidence ch (.up (f-sh i)) (.face f) := ⟨i,by simp [upFace]⟩
      exact exterior_pre (b:=.up (f-sh i)) ⟨id,hi,Or.inr inc⟩ (up_out h _ hi)

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444
open Finset
private theorem counts {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-(k:ℤ)) (k+s)) :
    (U.card : ℚ)-(D.card:ℚ)=3*k+1+s ∧
    ((fullFaces U D).card:ℚ)=3*k*((k:ℚ)+s-1) := by
  have hu := U_poly h
  have cu := polyCount (-(k:ℤ)) (k+s) (-(-k)) (k+s) (by omega) (by omega) (by omega) (by omega)
  rw [←hu] at cu
  have diff := difference k s hs h
  have cd0 : D = polygon (-(k:ℤ)) (k+s-1) (-(-k)) (k+s-1) := by
    ext ⟨x,y⟩
    rw [h.2]
    simp [H,polygon,sq]; omega
  push_cast at cu
  by_cases nz : 1≤(k:ℤ)+s
  · have cd := polyCount (-(k:ℤ)) (k+s-1) (-(-k)) (k+s-1) (by omega) (by omega) (by omega) (by omega)
    rw [←cd0] at cd
    push_cast at cd
    rcases hs with rfl|rfl <;> push_cast at * <;> constructor <;> linarith
  · obtain ⟨rfl,rfl⟩ : k=0 ∧ s=0 := by omega
    have hd : D=∅ := by
      ext ⟨x,y⟩; rw [h.2]; simp [H]; omega
    have hf := two_small (by simpa using h : Patch U D 0 0) (Or.inl rfl)
    rw [hf,hd]; norm_num at cu ⊢; exact cu

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444
open Finset

private theorem translated_out (S T : Finset Pt) (t : Pt)
    (h : ∀ w ∈ T, w-t ∈ S) :
    (∑ u ∈ S, if u+t ∉ T then 1 else 0) + T.card = S.card := by
  classical
  have im : S.filter (fun u => u+t ∈ T) = T.image (fun w => w-t) := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨_,hw⟩
      exact ⟨u+t,hw,by abel⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h w hw,by simpa using hw⟩
  have hc := congrArg Finset.card im
  rw [card_image_of_injective _ (by intro u v huv; exact sub_left_inj.mp huv)] at hc
  have ht := S.card_filter_add_card_filter_not (fun u => u+t ∈ T)
  rw [card_filter] at hc
  simp only [card_filter] at ht
  omega

private theorem full_iff_mem (U D : Finset Pt) (f : Pt) :
    full U D f ↔ f ∈ fullFaces U D := (mem_fullFaces f).symm

private theorem hits_eq_sum {α : Type} [Fintype α] (p : α → Prop) :
    hits p = ∑ i : α, @ite ℕ (p i) (Classical.propDecidable _) 1 0 := by
  classical
  unfold hits
  exact card_filter _ _

private noncomputable def mark (p : Prop) : ℕ := @ite ℕ p (Classical.propDecidable p) 1 0

private theorem mark_ite (p : Prop) [Decidable p] : mark p = (if p then 1 else 0) := by
  by_cases h : p <;> simp [mark,h]

private theorem hitMarks {α : Type} [Fintype α] (p : α → Prop) :
    hits p = ∑ i : α, mark (p i) := hits_eq_sum p

private theorem tagShift (S T : Finset Pt) (t : Pt) (h : ∀ w ∈ T, w-t ∈ S) :
    (∑ w ∈ S, mark (w+t ∉ T))+T.card = S.card := by
  classical
  simpa only [mark_ite] using translated_out S T t h

private theorem long_short {a b : Prop} (h : a → b) :
    mark (mark a + mark b = 2) = mark a ∧
    mark (mark a + mark b = 2) + mark (mark a + mark b = 1) = mark b := by
  by_cases ha : a
  · simp [mark,ha,h ha]
  · by_cases hb : b <;> simp [mark,ha,hb]

private theorem boundary_counts {U D b t} (h : Patch U D b t) :
    kagome U D + 6*(fullFaces U D).card = 3*(U.card+D.card) ∧
    chiralSides 2 U D + 3*D.card = 3*U.card ∧
    chiralSides 2 U D + chiralSides 1 U D = kagome U D := by
  classical
  let F := fullFaces U D
  have fe (c : Bool) (p : Pt) : Exterior c U D (.face p) ↔ p ∉ F :=
    (face_out h p).trans (not_congr (full_iff_mem U D p))
  have up (i : Dir) :
      (∑ u ∈ U, mark (upFace u i ∉ F)) + F.card = U.card := by
    exact tagShift U F (sh i) (fun f hf => ((full_iff_mem U D f).mpr hf).1 i)
  have dn (i : Dir) :
      (∑ v ∈ D, mark (downFace v i ∉ F)) + F.card = D.card := by
    simp only [downFace, add_sub_assoc]
    apply tagShift D F (base-sh i)
    intro f hf
    rw [show f - (base - sh i) = f - base + sh i by abel]
    exact ((full_iff_mem U D f).mpr hf).2 i
  have sq (i : Dir) :
      (∑ u ∈ U, mark (downAt u i ∉ D)) + D.card = U.card := by
    simp only [downAt,sub_eq_add_neg]
    apply tagShift U D (-sh i)
    intro v hv; simpa using all_down h v hv i
  have kag : kagome U D + 6*F.card = 3*(U.card+D.card) := by
    unfold kagome
    simp only [hitMarks,Fin.sum_univ_three,Finset.sum_add_distrib,fe]
    have u0 := up 0; have u1 := up 1; have u2 := up 2
    have d0 := dn 0; have d1 := dn 1; have d2 := dn 2
    omega
  have uu (u : Pt) (i : Dir) : downAt u i ∉ D → upFace u (far i) ∉ F := by
    intro hd hf
    have hh := ((full_iff_mem U D _).mpr hf).2 (near i)
    rw [touch_up u i] at hh
    exact hd (by convert hh using 1 <;> unfold downFace <;> abel)
  have ou (v : Pt) (i : Dir) : Exterior true U D (.up (v+sh i)) ↔ v+sh i ∉ U :=
    ⟨fun e => e.1,up_out h _⟩
  have dd (v : Pt) (i : Dir) : v+sh i ∉ U → downFace v (far i) ∉ F := by
    intro hu hf
    have hh := ((full_iff_mem U D _).mpr hf).1 (near i)
    rw [touch_down v i] at hh
    exact hu (by simpa [upFace] using hh)
  have upmark (u : Pt) (i : Dir) : upBonds U D u i =
      mark (downAt u i ∉ D) + mark (upFace u (far i) ∉ F) := by
    unfold upBonds
    rw [←mark_ite,←mark_ite]
    simp only [down_out h,fe]
  have downmark (v : Pt) (i : Dir) : downBonds U D v i =
      mark (v+sh i ∉ U) + mark (downFace v (far i) ∉ F) := by
    unfold downBonds
    rw [←mark_ite,←mark_ite]
    simp only [ou,fe]
  have upLong (u i) : mark (upBonds U D u i=2) = mark (downAt u i ∉ D) := by
    rw [upmark]; exact (long_short (uu u i)).1
  have downLong (v i) : mark (downBonds U D v i=2) = mark (v+sh i ∉ U) := by
    rw [downmark]; exact (long_short (dd v i)).1
  have upSum (u i) : mark (upBonds U D u i=2) + mark (upBonds U D u i=1) =
      mark (upFace u (far i) ∉ F) := by rw [upmark]; exact (long_short (uu u i)).2
  have downSum (v i) : mark (downBonds U D v i=2) + mark (downBonds U D v i=1) =
      mark (downFace v (far i) ∉ F) := by rw [downmark]; exact (long_short (dd v i)).2
  refine ⟨kag,?_,?_⟩
  · unfold chiralSides
    simp only [hitMarks,upLong,downLong,Fin.sum_univ_three,Finset.sum_add_distrib]
    have dz (i : Dir) : (∑ v ∈ D, mark (v+sh i ∉ U))=0 := by
      apply sum_eq_zero; intro v hv; simp [mark,all_down h v hv i]
    simp only [dz,zero_add,add_zero]
    have s0 := sq 0; have s1 := sq 1; have s2 := sq 2
    omega
  · have reindex (f : Dir → ℕ) : (∑ i, f (far i)) = ∑ i, f i := by
      simp [Fin.sum_univ_three,far]; omega
    unfold chiralSides kagome
    simp only [hitMarks,fe]
    rw [add_add_add_comm,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro v hv <;> rw [←Finset.sum_add_distrib]
    · simp only [upSum]; exact reindex (fun i => mark (upFace v i ∉ F))
    · simp only [downSum]; exact reindex (fun i => mark (downFace v i ∉ F))

end OMA.S_oeis_a087444
namespace OMA.S_oeis_a087444

private theorem layout : BondGeometry := by
  unfold BondGeometry
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u i; fin_cases i <;> ext <;> simp [downAt,downTip,upTip,lattice,corner,sideVec,sh] <;> omega
  · intro u i; fin_cases i <;> ext <;> simp [upTip,corner,sideVec,near] <;> omega
  · intro v i; fin_cases i <;> ext <;> simp [downTip,corner,sideVec,near] <;> omega
  · intro p q i z he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    fin_cases i <;> simp [lattice,sideVec] at hx hy <;> omega
  · intro p q he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp [lattice] at hx hy
    exact Prod.ext (by omega) (by omega)

private lemma stage_counts {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-k) (k+s)) :
    (kagome U D : ℚ)=3*(9*k+1+3*s) ∧
    (chiralSides 2 U D : ℚ)=9*k+3+3*s ∧
    (chiralSides 1 U D : ℚ)=18*k+6*s := by
  obtain ⟨kag,long,short⟩ := boundary_counts h
  have a := congrArg (fun n : ℕ => (n:ℚ)) kag
  have b := congrArg (fun n : ℕ => (n:ℚ)) long
  have c := congrArg (fun n : ℕ => (n:ℚ)) short
  push_cast at a b c
  have d := difference k s hs h
  have e := (counts k s hs h).1
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,c,d,e]

theorem result : Statement := by
  refine ⟨layout,?_⟩
  intro r
  rcases Nat.even_or_odd' r with ⟨k,h|h⟩
  · subst r
    let U := centers (2*k) true
    let D := centers (2*k) false
    have P : Patch U D (-(k:ℤ)) (k+0) := by simpa [U,D] using (patches k).1
    obtain ⟨a,b,c⟩ := stage_counts k 0 (Or.inl rfl) P
    norm_num at a b c
    have a' : kagome U D = 3*(9*k+1) := by exact_mod_cast a
    have b' : chiralSides 2 U D = 9*k+3 := by exact_mod_cast b
    have c' : chiralSides 1 U D = 18*k := by exact_mod_cast c
    change kagome U D = _ ∧ chiralSides 2 U D + chiralSides 1 U D = _ ∧
      chiralSides 2 U D = _ ∧ chiralSides 1 U D = _
    simp [a',b',c',term] <;> omega
  · subst r
    let U := centers (2*k+1) true
    let D := centers (2*k+1) false
    have P : Patch U D (-(k:ℤ)) (k+1) := by exact (patches k).2
    obtain ⟨a,b,c⟩ := stage_counts k 1 (Or.inr rfl) P
    norm_num at a b c
    have a' : kagome U D = 3*(9*k+1+3) := by exact_mod_cast a
    have b' : chiralSides 2 U D = 9*k+3+3 := by exact_mod_cast b
    have c' : chiralSides 1 U D = 18*k+6 := by exact_mod_cast c
    change kagome U D = _ ∧ chiralSides 2 U D + chiralSides 1 U D = _ ∧
      chiralSides 2 U D = _ ∧ chiralSides 1 U D = _
    simp [a',b',c',term] <;> omega

end OMA.S_oeis_a087444

theorem OMA.solution : type_of% @OMA.S_oeis_a087444.main := OMA.S_oeis_a087444.result
