import OMAReductions.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Separate conforming polyhedral disk chartability from pure nearby spatial image existence

For the folded-vessel problem of Nandakumar R, formalized by Vol Case.
The first hypothesis is a genuine chartability theorem for finitely
triangulated spatial disks with arbitrary original continuous labels.
The second is pure nearby finite conforming geometric disk image
existence, without assuming any PL parametrization or local regularity.
Credit: @damred.
-/
namespace OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.S_mo_395834 Set Metric Topology
noncomputable section

def H1 : Prop :=
 let D:=closedBall (0:ℝ×ℝ) 1
 ∀P:C(D,Space),Function.Injective P →
 (∃C:Geometry.SimplicialComplex ℝ Space,C.faces.Finite ∧
   (∀s∈C.faces,∃t∈C.faces,t.card=3 ∧ s⊆t) ∧ C.space=range P) →
 ∀ε:ℝ,0<ε →
  ∃G:C(D,Space),Function.Injective G ∧
    (∃(m:ℕ)(R:Fin m→Set (ℝ×ℝ))(B:Fin m→(ℝ×ℝ)→ᵃ[ℝ] Space),
        D=⋃i,R i ∧ (∀i,IsClosed (R i) ∧ Convex ℝ (R i)) ∧
        ∀i (x:D),x.val∈R i → G x=B i x.val) ∧
    range G⊆range P ∧ ∀x:D,dist (G x) (P x)<ε

def H2 : Prop :=
 ∀(P:Blank)(g:C(P.region,Space)),Function.Injective g → ∀δ:ℝ,0<δ →
  ∃h:C(P.region,Space),Function.Injective h ∧ (∀x,dist (h x) (g x)<δ) ∧
   ∃C:Geometry.SimplicialComplex ℝ Space,C.faces.Finite ∧
      (∀s∈C.faces,∃t∈C.faces,t.card=3 ∧ s⊆t) ∧ C.space=range h

theorem private_centeredSquareHomeomorph:
 Nonempty (↥(closedBall (0:(ℝ × ℝ)) 1)≃ₜ(Time×Time)):=by
 let D:=closedBall (0:(ℝ × ℝ)) 1
 have normBounds(x:D):(-1≤x.val.1∧x.val.1≤1)∧(-1≤x.val.2∧x.val.2≤1):=by
   have h:=mem_closedBall_zero_iff.mp x.property
   rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le] at h
   exact h
 let f:D→Time×Time:=fun x=>
   (⟨(x.val.1+1)/2,⟨by linarith [(normBounds x).1.1],by linarith [(normBounds x).1.2]⟩⟩,
    ⟨(x.val.2+1)/2,⟨by linarith [(normBounds x).2.1],by linarith [(normBounds x).2.2]⟩⟩)
 let g:Time×Time→D:=fun t=>⟨(2*t.1.val-1,2*t.2.val-1),by
   rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
   exact ⟨⟨by linarith [t.1.property.1],by linarith [t.1.property.2]⟩,⟨by linarith [t.2.property.1],by linarith [t.2.property.2]⟩⟩⟩
 have left(x:D):g (f x)=x:=by
   apply Subtype.ext;apply Prod.ext <;>dsimp [g,f] <;>ring
 have right(x:Time×Time):f (g x)=x:=by
   apply Prod.ext <;>apply Subtype.ext <;>dsimp [g,f] <;>ring
 have fc:Continuous f:=by
   apply Continuous.prodMk
   · exact ((continuous_fst.comp continuous_subtype_val).add continuous_const |>.div_const _).subtype_mk _
   · exact ((continuous_snd.comp continuous_subtype_val).add continuous_const |>.div_const _).subtype_mk _
 have gc:Continuous g:=by
   apply Continuous.subtype_mk
   exact ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).prodMk
     ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const)
 exact ⟨⟨⟨f,g,left,right⟩,fc,gc⟩⟩

theorem main : H1 → H2 → OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
 intro charts images
 dsimp only [H1] at charts
 dsimp only [H2] at images
 dsimp only [OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2]
 intro P g gi δ dp
 let D:=closedBall (0:(ℝ × ℝ)) 1
 obtain ⟨h,hi,near,C,cf,cp,he⟩:=images P g gi (δ/2) (by linarith)
 obtain ⟨u⟩:=private_centeredSquareHomeomorph
 obtain ⟨v⟩:=P.disk
 let F:D≃ₜP.region:=u.trans v.symm
 let H:C(D,Space):=⟨fun x=>h (F x),h.continuous.comp F.continuous⟩
 have inj:Function.Injective H:=hi.comp F.injective
 have rng:range H=range h:=by
   ext y;constructor
   · rintro ⟨x,rfl⟩;exact ⟨F x,rfl⟩
   · rintro ⟨x,rfl⟩;exact ⟨F.symm x,by change h (F (F.symm x))=h x;rw [F.apply_symm_apply]⟩
 obtain ⟨G,ji,read,_,close⟩:=charts H inj ⟨C,cf,cp,he.trans rng.symm⟩ (δ/2) (by linarith)
 refine ⟨G,ji,read,F.symm,?_⟩
 intro x
 have c:=close (F.symm x)
 change dist (G (F.symm x)) (h (F (F.symm x)))<δ/2 at c
 rw [F.apply_symm_apply] at c
 linarith only [c,near x,dist_triangle (G (F.symm x)) (h x) (g x)]

end
end OMA.R_mo_395834_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

