import OMAStatements.S_oeis_a047241

namespace OMA.S_oeis_a047241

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

end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241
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

end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241

private abbrev route (U D : Finset Pt) := Relation.ReflTransGen (emptyStep U D)

private lemma neighbor_route {U D : Finset Pt} (u : Pt) (i : Dir)
    (hu : u ∉ U) (hd : downAt u i ∉ D) :
    route U D (.up u) (.down (downAt u i)) ∧ route U D (.down (downAt u i)) (.up u) := by
  have sq : ¬covered U D (.square u i) := not_or.mpr ⟨hu,hd⟩
  have a : incidence (.square u i) (.up u) := rfl
  have b : incidence (.square u i) (.down (downAt u i)) := rfl
  constructor
  · exact (Relation.ReflTransGen.single ⟨hu,sq,Or.inr a⟩).tail ⟨sq,hd,Or.inl b⟩
  · exact (Relation.ReflTransGen.single ⟨hd,sq,Or.inr b⟩).tail ⟨sq,hu,Or.inl a⟩

private lemma exterior_pre {U D a b}
    (h : emptyStep U D a b) (hb : Exterior U D b) : Exterior U D a := by
  refine ⟨h.1,fun M => ?_⟩
  obtain ⟨t,r,z⟩ := hb.2 M
  exact ⟨t,r.head h,z⟩

-- Each horizontal slice is an interval centred at (b+t-y)/2.
-- From a missing triangle, move away from that centre along the same row.
private lemma up_out {U D b t} (h : Patch U D b t) (p : Pt) (hp : p ∉ U) :
    Exterior U D (.up p) := by
  rcases p with ⟨x,y⟩
  have step (v : ℤ) (hv : (v,y) ∉ U) (hw : (v+1,y) ∉ U) :
      route U D (.up (v,y)) (.up (v+1,y)) ∧ route U D (.up (v+1,y)) (.up (v,y)) := by
    have hd : (v,y) ∉ D := fun m => hv (by simpa [sh] using all_down h _ m 0)
    have a := neighbor_route (v,y) 0 hv (by simpa [downAt,sh] using hd)
    have c := neighbor_route (v+1,y) 1 hw (by simpa [downAt,sh] using hd)
    simp [downAt,sh] at a c
    exact ⟨a.1.trans c.2,c.1.trans a.2⟩
  let g (v : ℤ) := |2*v+y-b-t|
  have go (n : ℕ) : ∃ v, (v,y) ∉ U ∧ (n : ℤ) ≤ g v ∧ route U D (.up (x,y)) (.up (v,y)) := by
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
    Exterior U D (.down v) ↔ v ∉ D := by
  refine ⟨fun e => e.1,fun hv => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, v+sh i ∉ U := by
    by_contra! z
    simp [h.1,h.2,Fin.forall_fin_succ,sh,H] at z hv
    omega
  have a := (neighbor_route _ i hi (by simpa [downAt] using hv)).2
  simp only [downAt,add_sub_cancel_right] at a
  refine ⟨hv,fun M => ?_⟩
  obtain ⟨w,r,m⟩ := (up_out h _ hi).2 M
  exact ⟨w,a.trans r,m⟩

end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241

private lemma face_blocked {U D f} (hf : full U D f) (t : Cell) :
    ¬ emptyStep U D (.dodec f) t := by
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
    | square u i =>
      obtain ⟨j,_,hj⟩ := h
      have h0:=hf.1 j
      rw [←hj] at h0
      exact hn (Or.inl (by simpa [upFace] using h0))
    | dodec p => cases h

private lemma face_out {U D b t} (h : Patch U D b t) (f : Pt) :
    Exterior U D (.dodec f) ↔ ¬full U D f := by
  constructor
  · intro he hf
    have stays {w} (hw : route U D (.dodec f) w) : w=.dodec f := by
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
      have inc : incidence (.down (f-base+sh i)) (.dodec f) :=
        ⟨i,by unfold downFace; abel⟩
      exact exterior_pre (b:=.down (f-base+sh i)) ⟨id,hi,Or.inr inc⟩ ((down_out h _).mpr hi)
    · obtain ⟨i,hi⟩ := not_forall.mp hup
      have inc : incidence (.up (f-sh i)) (.dodec f) := ⟨i,by simp [upFace]⟩
      exact exterior_pre (b:=.up (f-sh i)) ⟨id,hi,Or.inr inc⟩ (up_out h _ hi)

end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241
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

theorem boundary_count (U D : Finset Pt) (inside : ∀ v ∈ D, ∀ i : Dir, v+sh i ∈ U)
    (faces : ∀ f, Exterior U D (.dodec f) ↔ ¬ full U D f)
    (downs : ∀ v, Exterior U D (.down v) ↔ v ∉ D) :
    outsideLength U D + 12*(fullFaces U D).card = 12*U.card := by
  classical
  let F := fullFaces U D
  have fe (p : Pt) : Exterior U D (.dodec p) ↔ p ∉ F :=
    (faces p).trans (not_congr (full_iff_mem U D p))
  have up (i : Dir) :
      (∑ u ∈ U, if Exterior U D (.dodec (upFace u i)) then 1 else 0) + F.card = U.card := by
    simp only [fe,upFace]
    exact translated_out U F (sh i) (fun f hf => ((full_iff_mem U D f).mpr hf).1 i)
  have dn (i : Dir) :
      (∑ v ∈ D, if Exterior U D (.dodec (downFace v i)) then 1 else 0) + F.card = D.card := by
    simp only [fe,downFace, add_sub_assoc]
    apply translated_out D F (base-sh i)
    intro f hf
    rw [show f - (base - sh i) = f - base + sh i by abel]
    exact ((full_iff_mem U D f).mpr hf).2 i
  have sq (i : Dir) :
      (∑ u ∈ U, if Exterior U D (.down (downAt u i)) then 1 else 0) + D.card = U.card := by
    simp only [downs,downAt,sub_eq_add_neg]
    apply translated_out U D (-sh i)
    intro v hv
    simpa using inside v hv i
  change outsideLength U D + 12*F.card = 12*U.card
  unfold outsideLength
  simp only [hits_eq_sum,Fin.sum_univ_three]
  simp only [Fin.isValue, ne_eq, not_true_eq_false, false_and, if_false,
    Fin.reduceEq, not_false_eq_true, true_and, zero_add, add_zero, Finset.sum_add_distrib]
  have u0 := up 0
  have u1 := up 1
  have u2 := up 2
  have d0 := dn 0
  have d1 := dn 1
  have d2 := dn 2
  have s0 := sq 0
  have s1 := sq 1
  have s2 := sq 2
  omega
end OMA.S_oeis_a047241
namespace OMA.S_oeis_a047241

private theorem evaluate {U D : Finset Pt} (k : ℕ) (s : ℤ) (hs : s=0 ∨ s=1)
    (h : Patch U D (-k) (k+s)) :
    (outsideLength U D : ℚ) = 12*(6*(k:ℚ)+1+2*s) := by
  have cnt := boundary_count U D (all_down h) (face_out h) (down_out h)
  have rat := congrArg (fun n : ℕ => (n:ℚ)) cnt
  push_cast at rat
  linarith [difference k s hs h]

theorem result : Statement := by
  intro r
  rcases Nat.even_or_odd' r with ⟨k,h|h⟩
  · subst r
    have e := evaluate k 0 (Or.inl rfl) (by simpa using (patches k).1)
    have a : term (2*k+1) = 6*k+1 := by simp [term]
    have E : (outsideLength (centers (2*k) true) (centers (2*k) false) : ℚ) =
        12*(6*(k:ℚ)+1) := by simpa using e
    rw [a]; exact_mod_cast E
  · subst r
    have e := evaluate k 1 (Or.inr rfl) (patches k).2
    have a : term (2*k+1+1) = 6*k+3 := by simp [term]; omega
    have E : (outsideLength (centers (2*k+1) true) (centers (2*k+1) false) : ℚ) =
        12*(6*(k:ℚ)+3) := by push_cast at e; linarith
    rw [a]; exact_mod_cast E

end OMA.S_oeis_a047241

theorem OMA.solution : type_of% @OMA.S_oeis_a047241.main := OMA.S_oeis_a047241.result
