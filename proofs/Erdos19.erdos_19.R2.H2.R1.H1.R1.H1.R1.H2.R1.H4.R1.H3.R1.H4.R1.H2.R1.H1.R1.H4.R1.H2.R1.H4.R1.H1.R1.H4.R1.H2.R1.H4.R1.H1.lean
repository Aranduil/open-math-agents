import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
/-! Reduction of H4.R1.H2 (B1_3: rdeg=6,ac=2,td=1,qd=0) to 4 balanced finite-check leaves. -/
open private Point Block Space large pairDegree largeDegree quadDegree
 QuadFrame QuadCore QuadCore.subset QuadCore.vertexBudget QuadCore.upper QuadCore.noAbsorption CanAbsorb
 QuadFrame.budget QuadFrame.hasQuad QuadFrame.linear
 QuadFrame.maxSize QuadFrame.fullSupport QuadFrame.vertexBudget
 QuadFrame.cover QuadFrame.minSize QuadFrame.enoughLarge
 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
open private V B S I Entry Assign Pairs Triples PairDegree Paint Proper Linear pd td
 Valid ti ai ac tc pc used remaining rdeg phi phi2 cblk csz balScore nb cover
 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
open private c2 b2n bit pop3 pop5 minC2 colCost X g dp3_0 dp3_1 dp3_2 dp3_3 dp3_4 tbl4_3 dp2_0 dp2_1 dp2_2 dp2_3 dp2_4 tbl4_2 dpe_0 dpe_1 dpe_2 dpe_3 dpe_4 tbl4_e1 eA eB mF degW d10 anyUp aR sub3 or3 and3 diff3 and5 or10 edgeBit sub5 bT2 pop3F g8 or3F popAnd3 diff3F bT2b bT2c2 evalN3 evalC2_3 anySup3 anySup3M anyF g17 minR3 minR2 fD mpr vrW vW ewOf9 uhOf0 ovOf score5 cuF clF ceF2 ceF stepCheck0 pminCheck0 stepCheck1 pminCheck1 DpB13Ok mp0 cln2 cU cny2 cm01 anyUp_eq_true aR_eq_true if_false_eq_true anyUp_exists aR_exists G1 G2 G3 G4
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1

open private B13Decide.Cny2sProp B13Decide.CutmProp from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1

namespace B13Decide

private lemma sc0e {mc: Nat} {f g: Nat->Nat->Nat} (h: stepCheck0 mc f g=true)
   {P R p k: Nat} (hP: P<=16) (hR: R<=12) (hp: p<=5) (hk: k<=mc)
   (hPp: P+p<=16) (hRk: R+k<=12) (hf: f P R<999) (hc: colCost mc p 0 k<999) :
   g (P+p) (R+k)<=f P R+colCost mc p 0 k:=by
 unfold stepCheck0 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R (by omega) p (by omega) k (by omega)
 have hcond: (P+p<=16&&R+k<=12&&f P R<999&&colCost mc p 0 k<999)=true:=by
   simp [hPp,hRk,hf,hc]
 rw [if_pos hcond,decide_eq_true_eq] at h1
 exact h1
private lemma pm0e {f g: Nat->Nat->Nat} (h: pminCheck0 f g=true)
   {P R1 R2: Nat} (hP: P<=16) (hR1: R1<=12) (hR2: R2<=12) (hle: R1<=R2) :
   g P R2<=f P R1:=by
 unfold pminCheck0 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R1 (by omega) R2 (by omega)
 rw [if_pos hle,decide_eq_true_eq] at h1
 exact h1
private lemma sc1e {f g: Nat->Nat->Nat->Nat} (h: stepCheck1 f g=true)
   {P e R p q k: Nat} (hP: P<=16) (he: e<=1) (hR: R<=12) (hp: p<=5) (hq: q<=1) (hk: k<=3)
   (hPp: P+p<=16) (heq: e+q<=1) (hRk: R+k<=12) (hf: f P e R<999) (hc: colCost 3 p q k<999) :
   g (P+p) (e+q) (R+k)<=f P e R+colCost 3 p q k:=by
 unfold stepCheck1 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) e (by omega) R (by omega) p (by omega) q (by omega) k (by omega)
 have hcond: (P+p<=16&&e+q<=1&&R+k<=12&&f P e R<999&&colCost 3 p q k<999)=true:=by
   simp [hPp,heq,hRk,hf,hc]
 rw [if_pos hcond,decide_eq_true_eq] at h1
 exact h1
private lemma pm1e {f: Nat->Nat->Nat->Nat} {g: Nat->Nat->Nat} (h: pminCheck1 f g=true)
   {P R1 R2: Nat} (hP: P<=16) (hR1: R1<=12) (hR2: R2<=12) (hle: R1<=R2) :
   g P R2<=f P 1 R1:=by
 unfold pminCheck1 at h
 simp only [List.all_eq_true,List.mem_range] at h
 have h1:=h P (by omega) R1 (by omega) R2 (by omega)
 rw [if_pos hle,decide_eq_true_eq] at h1
 exact h1
private lemma minC2_le_15 {k s: Nat} (hk1: 1<=k) (hk3: k<=3) (hs: s<=6) (hs4: s<=4*k) :
   minC2 k s<=15:=by
 rcases (show k=1\/k=2\/k=3 by omega) with rfl | rfl | rfl <;>
 rcases (show s=0\/s=1\/s=2\/s=3\/s=4\/s=5\/s=6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
 first | decide | omega
private lemma colCost_le_15 {mc p q k: Nat} (hp: p<=5) (hq: q<=1) (hs: p+2*q<=6)
   (hk1: 1<=k) (hkm: k<=mc) (hb: 2*p+2*q+3*k<=11) (hs4: 6 - p - 2*q<=4*k) :
   colCost mc p q k<=15:=by
 unfold colCost
 have h1: (5<p||1<q||6<p+2*q||k==0||mc<k||11<2*p+2*q+3*k)=false:=by
   simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
   refine ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
 rw [if_neg (by simp [h1])]
 exact minC2_le_15 hk1 (by omega) (by omega) hs4
private lemma te0s {mc: Nat} {d0 d1 d2 d3 d4 tbl: Nat->Nat->Nat}
   (hd0: d0 0 0=0)
   (hs1: stepCheck0 mc d0 d1=true) (hs2: stepCheck0 mc d1 d2=true)
   (hs3: stepCheck0 mc d2 d3=true) (hs4: stepCheck0 mc d3 d4=true)
   (hpm: pminCheck0 d4 tbl=true)
   {p1 p2 p3 p4 k1 k2 k3 k4 Rmax: Nat}
   (hp1: p1<=5) (hp2: p2<=5) (hp3: p3<=5) (hp4: p4<=5)
   (hk1: 1<=k1/\k1<=mc) (hk2: 1<=k2/\k2<=mc) (hk3: 1<=k3/\k3<=mc) (hk4: 1<=k4/\k4<=mc)
   (hb1: 2*p1+3*k1<=11) (hb2: 2*p2+3*k2<=11) (hb3: 2*p3+3*k3<=11) (hb4: 2*p4+3*k4<=11)
   (h41: 6 - p1<=4*k1) (h42: 6 - p2<=4*k2) (h43: 6 - p3<=4*k3) (h44: 6 - p4<=4*k4)
   (hP: p1+p2+p3+p4<=16) (hR: k1+k2+k3+k4<=Rmax) (hRmax: Rmax<=12) :
   tbl (p1+p2+p3+p4) Rmax <=
     colCost mc p1 0 k1+colCost mc p2 0 k2+colCost mc p3 0 k3+colCost mc p4 0 k4:=by
 have hc1:=colCost_le_15 (q:=0) hp1 (by omega) (by omega) hk1.1 hk1.2 (by omega) (by omega)
 have hc2:=colCost_le_15 (q:=0) hp2 (by omega) (by omega) hk2.1 hk2.2 (by omega) (by omega)
 have hc3:=colCost_le_15 (q:=0) hp3 (by omega) (by omega) hk3.1 hk3.2 (by omega) (by omega)
 have hc4:=colCost_le_15 (q:=0) hp4 (by omega) (by omega) hk4.1 hk4.2 (by omega) (by omega)
 have h1: d1 p1 k1<=colCost mc p1 0 k1:=by
   have:=sc0e hs1 (P:=0) (R:=0) (by omega) (by omega) hp1 hk1.2 (by omega) (by omega)
     (by omega) (by omega)
   simpa [hd0] using this
 have h2: d2 (p1+p2) (k1+k2)<=d1 p1 k1+colCost mc p2 0 k2 :=
   sc0e hs2 (by omega) (by omega) hp2 hk2.2 (by omega) (by omega) (by omega) (by omega)
 have h3: d3 (p1+p2+p3) (k1+k2+k3)<=d2 (p1+p2) (k1+k2)+colCost mc p3 0 k3 :=
   sc0e hs3 (by omega) (by omega) hp3 hk3.2 (by omega) (by omega) (by omega) (by omega)
 have h4: d4 (p1+p2+p3+p4) (k1+k2+k3+k4)<=d3 (p1+p2+p3) (k1+k2+k3)+colCost mc p4 0 k4 :=
   sc0e hs4 (by omega) (by omega) hp4 hk4.2 (by omega) (by omega) (by omega) (by omega)
 have h5:=pm0e hpm hP (by omega) hRmax hR
 omega
private lemma te1s (hDp : DpB13Ok)
   {p1 p2 p3 p4 q1 q2 q3 q4 k1 k2 k3 k4 Rmax: Nat}
   (hp1: p1<=5) (hp2: p2<=5) (hp3: p3<=5) (hp4: p4<=5)
   (hs1: p1+2*q1<=6) (hs2: p2+2*q2<=6) (hs3: p3+2*q3<=6) (hs4: p4+2*q4<=6)
   (hk1: 1<=k1/\k1<=3) (hk2: 1<=k2/\k2<=3) (hk3: 1<=k3/\k3<=3) (hk4: 1<=k4/\k4<=3)
   (hb1: 2*p1+2*q1+3*k1<=11) (hb2: 2*p2+2*q2+3*k2<=11)
   (hb3: 2*p3+2*q3+3*k3<=11) (hb4: 2*p4+2*q4+3*k4<=11)
   (h41: 6 - p1 - 2*q1<=4*k1) (h42: 6 - p2 - 2*q2<=4*k2)
   (h43: 6 - p3 - 2*q3<=4*k3) (h44: 6 - p4 - 2*q4<=4*k4)
   (hP: p1+p2+p3+p4<=16) (hQ: q1+q2+q3+q4=1)
   (hR: k1+k2+k3+k4<=Rmax) (hRmax: Rmax<=12) :
   tbl4_e1 (p1+p2+p3+p4) Rmax <=
     colCost 3 p1 q1 k1+colCost 3 p2 q2 k2+colCost 3 p3 q3 k3+colCost 3 p4 q4 k4:=by
 have hc1:=colCost_le_15 (mc:=3) hp1 (by omega) hs1 hk1.1 hk1.2 hb1 h41
 have hc2:=colCost_le_15 (mc:=3) hp2 (by omega) hs2 hk2.1 hk2.2 hb2 h42
 have hc3:=colCost_le_15 (mc:=3) hp3 (by omega) hs3 hk3.1 hk3.2 hb3 h43
 have hc4:=colCost_le_15 (mc:=3) hp4 (by omega) hs4 hk4.1 hk4.2 hb4 h44
 have h1: dpe_1 p1 q1 k1<=colCost 3 p1 q1 k1:=by
   have h00: dpe_0 0 0 0=0:=rfl
   have hlt0: dpe_0 0 0 0<999:=by rw [h00];omega
   have hst:=sc1e hDp.2.2.2.2.2.2.2.2.2.2.1 (P:=0) (e:=0) (R:=0) (p:=p1) (q:=q1) (k:=k1)
     (by omega) (by omega) (by omega) hp1 (by omega) hk1.2
     (by omega) (by omega) (by omega) hlt0 (by omega)
   rw [Nat.zero_add,Nat.zero_add,Nat.zero_add,h00,Nat.zero_add] at hst
   exact hst
 have h2: dpe_2 (p1+p2) (q1+q2) (k1+k2)<=dpe_1 p1 q1 k1+colCost 3 p2 q2 k2 :=
   sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1) (e:=q1) (R:=k1) (p:=p2) (q:=q2) (k:=k2)
     (by omega) (by omega) (by omega) hp2 (by omega) hk2.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
 have h3: dpe_3 (p1+p2+p3) (q1+q2+q3) (k1+k2+k3) <=
     dpe_2 (p1+p2) (q1+q2) (k1+k2)+colCost 3 p3 q3 k3 :=
   sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1+p2) (e:=q1+q2) (R:=k1+k2) (p:=p3) (q:=q3) (k:=k3)
     (by omega) (by omega) (by omega) hp3 (by omega) hk3.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
 have h4: dpe_4 (p1+p2+p3+p4) 1 (k1+k2+k3+k4) <=
     dpe_3 (p1+p2+p3) (q1+q2+q3) (k1+k2+k3)+colCost 3 p4 q4 k4:=by
   have hst:=sc1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (P:=p1+p2+p3) (e:=q1+q2+q3) (R:=k1+k2+k3)
     (p:=p4) (q:=q4) (k:=k4) (by omega) (by omega) (by omega) hp4 (by omega) hk4.2
     (by omega) (by omega) (by omega) (by omega) (by omega)
   rwa [show q1+q2+q3+q4=1 by omega] at hst
 have h5:=pm1e hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hP (by omega) hRmax hR
 omega
private lemma anyUp_eq_false {n lo: Nat} {f: Nat->Bool}
   (hf: ∀ x,lo<=x->x<lo+n->f x=false): anyUp n lo f=false:=by
 induction n generalizing lo with
 | zero=>rfl
 | succ k ih =>
   unfold anyUp
   rw [hf lo (le_refl _) (by omega),Bool.false_or]
   exact ih (fun x h1 h2=>hf x (by omega) (by omega))
private lemma aR_eq_false {lo hi: Nat} {f: Nat->Bool}
   (hf: ∀ x,lo<=x->x<=hi->f x=false): aR lo hi f=false:=by
 unfold aR
 split_ifs with h
 · rfl
 · exact anyUp_eq_false (fun x h1 h2=>hf x h1 (by omega))
private lemma bit_mask2 (b0 b1: Bool) :
   let m:=b2n b0+2*b2n b1
   m<=3/\bit m 0=b0/\bit m 1=b1:=by
 cases b0 <;> cases b1 <;> decide
private lemma bit_mask3 (b0 b1 b2: Bool) :
   let m:=b2n b0+2*b2n b1+4*b2n b2
   m<=7/\bit m 0=b0/\bit m 1=b1/\bit m 2=b2:=by
 cases b0 <;> cases b1 <;> cases b2 <;> decide
private lemma bit_mask5 (b0 b1 b2 b3 b4: Bool) :
   let m:=b2n b0+2*b2n b1+4*b2n b2+8*b2n b3+16*b2n b4
   m<=31/\bit m 0=b0/\bit m 1=b1/\bit m 2=b2/\bit m 3=b3/\bit m 4=b4:=by
 cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
private lemma bit_mask7 (e0 e1 e2 e3 e4 e5 e6: Bool) :
   let ew:=b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4 +
             32*b2n e5+64*b2n e6
   ew<=127 /\
   degW ew 0=b2n e0+b2n e1+b2n e2+b2n e3 /\
   degW ew 1=b2n e0+b2n e4+b2n e5+b2n e6 /\
   degW ew 2=b2n e1+b2n e4 /\
   degW ew 3=b2n e2+b2n e5 /\
   degW ew 4=b2n e3+b2n e6 /\
   bit ew 0=e0/\bit ew 1=e1/\bit ew 2=e2/\bit ew 3=e3/\bit ew 4=e4 /\
   bit ew 5=e5/\bit ew 6=e6/\bit ew 7=false/\bit ew 8=false/\bit ew 9=false:=by
 have hb: ∀ b: Bool,b2n b<=1:=fun b=>by cases b <;> decide
 have h0:=hb e0;have h1:=hb e1;have h2:=hb e2;have h3:=hb e3
 have h4:=hb e4;have h5:=hb e5;have h6:=hb e6
 dsimp only
 have hbits: bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 0=e0 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 1=e1 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 2=e2 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 3=e3 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 4=e4 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 5=e5 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 6=e6 /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 7=false /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 8=false /\
     bit (b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6) 9=false:=by
   unfold bit
   have hbt: b2n true=1:=rfl;have hbf: b2n false=0:=rfl
   refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · cases e0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · cases e6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
   · simp only [beq_eq_false_iff_ne];omega
   · simp only [beq_eq_false_iff_ne];omega
   · simp only [beq_eq_false_iff_ne];omega
 have hbf: b2n false=0:=rfl
 refine ⟨by omega,?_,?_,?_,?_,?_,hbits.1,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1,
   hbits.2.2.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,
   hbits.2.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2⟩
 · change b2n (bit _ 0)+b2n (bit _ 1)+b2n (bit _ 2)+b2n (bit _ 3)=_;rw [hbits.1,hbits.2.1,hbits.2.2.1,hbits.2.2.2.1]
 · change b2n (bit _ 0)+b2n (bit _ 4)+b2n (bit _ 5)+b2n (bit _ 6)=_;rw [hbits.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.1]
 · change b2n (bit _ 1)+b2n (bit _ 4)+b2n (bit _ 7)+b2n (bit _ 8)=_;rw [hbits.2.1,hbits.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbf];omega
 · change b2n (bit _ 2)+b2n (bit _ 5)+b2n (bit _ 7)+b2n (bit _ 9)=_;rw [hbits.2.2.1,hbits.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
 · change b2n (bit _ 3)+b2n (bit _ 6)+b2n (bit _ 8)+b2n (bit _ 9)=_;rw [hbits.2.2.2.1,hbits.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.1,hbits.2.2.2.2.2.2.2.2.2,hbf];omega
private lemma bit_lo_hi (lo hi: Nat) (hlo: lo<=127) (_hhi: hi<=3) :
   bit (lo+256*hi) 0=bit lo 0/\bit (lo+256*hi) 1=bit lo 1 /\
   bit (lo+256*hi) 2=bit lo 2/\bit (lo+256*hi) 3=bit lo 3 /\
   bit (lo+256*hi) 4=bit lo 4/\bit (lo+256*hi) 5=bit lo 5 /\
   bit (lo+256*hi) 6=bit lo 6/\bit (lo+256*hi) 7=false /\
   bit (lo+256*hi) 8=bit hi 0/\bit (lo+256*hi) 9=bit hi 1:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals (simp only [bit];try (congr 1;omega))
 · rw [beq_eq_false_iff_ne];omega
private lemma bit_ewOf9_props (e0 e1 e2 e3 e4 e5 e6 e8 e9: Bool) :
   let lo:=b2n e0+2*b2n e1+4*b2n e2+8*b2n e3+16*b2n e4+32*b2n e5+64*b2n e6
   let hi:=b2n e8+2*b2n e9
   let e9idx:=lo+128*hi
   let ew:=ewOf9 e9idx
   e9idx<=511/\ew<=1023 /\
   degW ew 0=b2n e0+b2n e1+b2n e2+b2n e3 /\
   degW ew 1=b2n e0+b2n e4+b2n e5+b2n e6 /\
   degW ew 2=b2n e1+b2n e4+b2n e8 /\
   degW ew 3=b2n e2+b2n e5+b2n e9 /\
   degW ew 4=b2n e3+b2n e6+b2n e8+b2n e9 /\
   bit ew 0=e0/\bit ew 1=e1/\bit ew 2=e2/\bit ew 3=e3/\bit ew 4=e4 /\
   bit ew 5=e5/\bit ew 6=e6/\bit ew 7=false/\bit ew 8=e8/\bit ew 9=e9:=by
 intro lo hi e9idx ew
 obtain ⟨hlo_le,_,_,_,_,_,hl0,hl1,hl2,hl3,hl4,hl5,hl6,_,_,_⟩:=bit_mask7 e0 e1 e2 e3 e4 e5 e6
 have hhi:=bit_mask2 e8 e9
 have _h192: ew=lo+256*hi:=by unfold ew ewOf9 e9idx;omega
 have hbits:=bit_lo_hi lo hi hlo_le hhi.1
 rw [← _h192] at hbits
 have hb0: bit ew 0=e0:=hbits.1.trans hl0
 have hb1: bit ew 1=e1:=hbits.2.1.trans hl1
 have hb2: bit ew 2=e2:=hbits.2.2.1.trans hl2
 have hb3: bit ew 3=e3:=hbits.2.2.2.1.trans hl3
 have hb4: bit ew 4=e4:=hbits.2.2.2.2.1.trans hl4
 have hb5: bit ew 5=e5:=hbits.2.2.2.2.2.1.trans hl5
 have hb6: bit ew 6=e6:=hbits.2.2.2.2.2.2.1.trans hl6
 have hb7: bit ew 7=false:=hbits.2.2.2.2.2.2.2.1
 have hb8: bit ew 8=e8:=hbits.2.2.2.2.2.2.2.2.1.trans hhi.2.1
 have hb9: bit ew 9=e9:=hbits.2.2.2.2.2.2.2.2.2.trans hhi.2.2
 refine ⟨by omega,by omega,?_,?_,?_,?_,?_,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9⟩
 all_goals (unfold degW;rw [hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9];simp only [b2n,Bool.false_eq_true,↓reduceIte,Nat.add_zero];try omega)
private lemma bit_mask10_val (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9: Bool) :
   let x:=b2n b0+2*b2n b1+4*b2n b2+8*b2n b3+16*b2n b4 +
            32*b2n b5+64*b2n b6+128*b2n b7+256*b2n b8+512*b2n b9
   bit x 0=b0/\bit x 1=b1/\bit x 2=b2/\bit x 3=b3/\bit x 4=b4 /\
   bit x 5=b5/\bit x 6=b6/\bit x 7=b7/\bit x 8=b8/\bit x 9=b9:=by
 have hb: ∀ b: Bool,b2n b<=1:=fun b=>by cases b <;> decide
 have h0:=hb b0;have h1:=hb b1;have h2:=hb b2;have h3:=hb b3;have h4:=hb b4
 have h5:=hb b5;have h6:=hb b6;have h7:=hb b7;have h8:=hb b8;have h9:=hb b9
 dsimp only;unfold bit
 have hbt: b2n true=1:=rfl;have hbf: b2n false=0:=rfl
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · cases b0 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b1 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b2 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b3 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b4 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b5 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b6 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b7 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b8 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
 · cases b9 <;> simp only [hbt,hbf,beq_iff_eq,beq_eq_false_iff_ne] <;> omega
private lemma bit_mF (m: Nat) (hm: m<=31) :
   ∀ e<10,bit (mF m) e=(bit m (eA e)&&bit m (eB e)):=by
 have hall: (List.range 32).all (fun m =>
     (List.range 10).all (fun e=>bit (mF m) e==(bit m (eA e)&&bit m (eB e))))=true:=by decide +kernel
 simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at hall
 intro e he
 exact hall m (by omega) e he
private lemma bit_or10_eq (a b: Nat) (_ha: a<=1023) (_hb: b<=1023) (e: Nat) (he: e<10) :
   bit (or10 a b) e=(bit a e||bit b e):=by
 have h:=bit_mask10_val
   (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2) (bit a 3||bit b 3) (bit a 4||bit b 4)
   (bit a 5||bit b 5) (bit a 6||bit b 6) (bit a 7||bit b 7) (bit a 8||bit b 8) (bit a 9||bit b 9)
 have heq: or10 a b =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2) +
     8*b2n (bit a 3||bit b 3)+16*b2n (bit a 4||bit b 4)+32*b2n (bit a 5||bit b 5) +
     64*b2n (bit a 6||bit b 6)+128*b2n (bit a 7||bit b 7)+256*b2n (bit a 8||bit b 8) +
     512*b2n (bit a 9||bit b 9):=by unfold or10;omega
 rw [heq]
 match e with
 | 0=>exact h.1
 | 1=>exact h.2.1
 | 2=>exact h.2.2.1
 | 3=>exact h.2.2.2.1
 | 4=>exact h.2.2.2.2.1
 | 5=>exact h.2.2.2.2.2.1
 | 6=>exact h.2.2.2.2.2.2.1
 | 7=>exact h.2.2.2.2.2.2.2.1
 | 8=>exact h.2.2.2.2.2.2.2.2.1
 | 9=>exact h.2.2.2.2.2.2.2.2.2
 | _+10=>omega
private lemma or10_le (a b: Nat): or10 a b<=1023:=by
 unfold or10
 have h: ∀ x: Bool,b2n x<=1:=fun x=>by cases x <;> decide
 have h0:=h (bit a 0||bit b 0);have h1:=h (bit a 1||bit b 1)
 have h2:=h (bit a 2||bit b 2);have h3:=h (bit a 3||bit b 3)
 have h4:=h (bit a 4||bit b 4);have h5:=h (bit a 5||bit b 5)
 have h6:=h (bit a 6||bit b 6);have h7:=h (bit a 7||bit b 7)
 have h8:=h (bit a 8||bit b 8);have h9:=h (bit a 9||bit b 9)
 omega
private lemma d10_iff (a b: Nat) :
   d10 a b=true ↔ ∀ e<10,(!(bit a e&&bit b e))=true:=by
 unfold d10
 constructor
 · intro h e he
   simp only [Bool.and_eq_true] at h
   match e with
   | 0=>exact h.1.1.1.1.1.1.1.1.1
   | 1=>exact h.1.1.1.1.1.1.1.1.2
   | 2=>exact h.1.1.1.1.1.1.1.2
   | 3=>exact h.1.1.1.1.1.1.2
   | 4=>exact h.1.1.1.1.1.2
   | 5=>exact h.1.1.1.1.2
   | 6=>exact h.1.1.1.2
   | 7=>exact h.1.1.2
   | 8=>exact h.1.2
   | 9=>exact h.2
   | _+10=>omega
 · intro h
   simp only [Bool.and_eq_true]
   exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h 0 (by omega),h 1 (by omega)⟩,h 2 (by omega)⟩,h 3 (by omega)⟩,
     h 4 (by omega)⟩,h 5 (by omega)⟩,h 6 (by omega)⟩,h 7 (by omega)⟩,h 8 (by omega)⟩,h 9 (by omega)⟩
private lemma d10_or10_right {a b c: Nat} (hb: b<=1023) (hc: c<=1023)
   (hab: d10 a b=true) (hac: d10 a c=true) :
   d10 a (or10 b c)=true:=by
 rw [d10_iff] at hab hac ⊢
 intro e he
 rw [bit_or10_eq b c hb hc e he]
 have h1:=hab e he;have h2:=hac e he
 cases ha': bit a e <;> cases hb': bit b e <;> cases hc': bit c e <;> simp_all
private lemma mF_le (m: Nat): mF m<=1023:=by
 unfold mF
 have h: ∀ x: Bool,b2n x<=1:=fun x=>by cases x <;> decide
 have h0:=h (bit m 0&&bit m 1);have h1:=h (bit m 0&&bit m 2)
 have h2:=h (bit m 0&&bit m 3);have h3:=h (bit m 0&&bit m 4)
 have h4:=h (bit m 1&&bit m 2);have h5:=h (bit m 1&&bit m 3)
 have h6:=h (bit m 1&&bit m 4);have h7:=h (bit m 2&&bit m 3)
 have h8:=h (bit m 2&&bit m 4);have h9:=h (bit m 3&&bit m 4)
 omega
private lemma bt2l (wMask badE S: Nat) (hS: S<32)
   (hsub: sub5 S wMask=true) (hdisj: d10 (mF S) badE=true)
   (h7: bit badE 7=true) (h8: bit badE 8=true) (h9: bit badE 9=true) :
   bT2 wMask badE<=3 - pop5 S:=by
 rw [d10_iff] at hdisj
 have hS01: bit S 0=true->bit S 1=true->bit badE 0=false:=by
   intro h0 h1;have:=hdisj 0 (by omega);rw [bit_mF S (by omega) 0 (by omega)] at this
   simp [eA,eB,h0,h1] at this;exact this
 have hS02: bit S 0=true->bit S 2=true->bit badE 1=false:=by
   intro h0 h2;have:=hdisj 1 (by omega);rw [bit_mF S (by omega) 1 (by omega)] at this
   simp [eA,eB,h0,h2] at this;exact this
 have hS03: bit S 0=true->bit S 3=true->bit badE 2=false:=by
   intro h0 h3;have:=hdisj 2 (by omega);rw [bit_mF S (by omega) 2 (by omega)] at this
   simp [eA,eB,h0,h3] at this;exact this
 have hS04: bit S 0=true->bit S 4=true->bit badE 3=false:=by
   intro h0 h4;have:=hdisj 3 (by omega);rw [bit_mF S (by omega) 3 (by omega)] at this
   simp [eA,eB,h0,h4] at this;exact this
 have hS12: bit S 1=true->bit S 2=true->bit badE 4=false:=by
   intro h1 h2;have:=hdisj 4 (by omega);rw [bit_mF S (by omega) 4 (by omega)] at this
   simp [eA,eB,h1,h2] at this;exact this
 have hS13: bit S 1=true->bit S 3=true->bit badE 5=false:=by
   intro h1 h3;have:=hdisj 5 (by omega);rw [bit_mF S (by omega) 5 (by omega)] at this
   simp [eA,eB,h1,h3] at this;exact this
 have hS14: bit S 1=true->bit S 4=true->bit badE 6=false:=by
   intro h1 h4;have:=hdisj 6 (by omega);rw [bit_mF S (by omega) 6 (by omega)] at this
   simp [eA,eB,h1,h4] at this;exact this
 have hS23: !(bit S 2&&bit S 3)=true:=by
   have:=hdisj 7 (by omega);rw [bit_mF S (by omega) 7 (by omega)] at this
   simp [eA,eB,h7] at this;simp [this]
 have hS24: !(bit S 2&&bit S 4)=true:=by
   have:=hdisj 8 (by omega);rw [bit_mF S (by omega) 8 (by omega)] at this
   simp [eA,eB,h8] at this;simp [this]
 have hS34: !(bit S 3&&bit S 4)=true:=by
   have:=hdisj 9 (by omega);rw [bit_mF S (by omega) 9 (by omega)] at this
   simp [eA,eB,h9] at this;simp [this]
 unfold sub5 at hsub;simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at hsub
 unfold bT2 pop5
 dsimp only
 have hbt: b2n true=1:=rfl;have hbf: b2n false=0:=rfl
 split_ifs with h0 h3 h2
 · simp only [Bool.and_eq_true,Bool.not_eq_true'] at h0
   have hs0: bit S 0=false:=by cases h: bit S 0 <;> simp_all
   have hs1: bit S 1=false:=by cases h: bit S 1 <;> simp_all
   have hs2: bit S 2=false:=by cases h: bit S 2 <;> simp_all
   have hs3: bit S 3=false:=by cases h: bit S 3 <;> simp_all
   have hs4: bit S 4=false:=by cases h: bit S 4 <;> simp_all
   rw [hs0,hs1,hs2,hs3,hs4,hbf]
 · exact Nat.zero_le _
 ·
   have hns: ∀ (b0 b1 b2 b3 b4: Bool),
       bit S 0=b0->bit S 1=b1->bit S 2=b2->bit S 3=b3->bit S 4=b4 ->
       b2n b0+b2n b1+b2n b2+b2n b3+b2n b4<=2:=by
     intro b0 b1 b2 b3 b4 e0 e1 e2 e3 e4
     by_contra hgt
     have h3ge: 3<=b2n b0+b2n b1+b2n b2+b2n b3+b2n b4:=by omega
     have h23: !(b2&&b3)=true:=e2▸e3▸hS23
     have h24: !(b2&&b4)=true:=e2▸e4▸hS24
     have h34: !(b3&&b4)=true:=e3▸e4▸hS34
     have h234: b2n b2+b2n b3+b2n b4<=1:=by
       cases b2 <;> cases b3 <;> cases b4 <;> simp_all [b2n]
     have hb_le (b: Bool): b2n b<=1:=by cases b <;> decide
     have hb0_1:=hb_le b0;have hb1_1:=hb_le b1
     have hb0: b0=true:=by cases b0 with | false=>simp only [hbf] at h3ge;omega | true=>rfl
     have hb1: b1=true:=by cases b1 with | false=>simp only [hbf] at h3ge;omega | true=>rfl
     have hb234: b2=true\/b3=true\/b4=true:=by
       cases b2 <;> cases b3 <;> cases b4 <;> simp [b2n] at h3ge ⊢ <;> omega
     have hw0: bit wMask 0=true:=by cases h: bit wMask 0 <;> simp_all
     have hw1: bit wMask 1=true:=by cases h: bit wMask 1 <;> simp_all
     have he01: bit badE 0=false:=hS01 (e0.trans hb0) (e1.trans hb1)
     rcases hb234 with hb2 | hb3 | hb4
     · have hw2: bit wMask 2=true:=by cases h: bit wMask 2 <;> simp_all
       have he02:=hS02 (e0.trans hb0) (e2.trans hb2);have he12:=hS12 (e1.trans hb1) (e2.trans hb2)
       simp [hw0,hw1,hw2,he01,he02,he12] at h3
     · have hw3: bit wMask 3=true:=by cases h: bit wMask 3 <;> simp_all
       have he03:=hS03 (e0.trans hb0) (e3.trans hb3);have he13:=hS13 (e1.trans hb1) (e3.trans hb3)
       simp [hw0,hw1,hw3,he01,he03,he13] at h3
     · have hw4: bit wMask 4=true:=by cases h: bit wMask 4 <;> simp_all
       have he04:=hS04 (e0.trans hb0) (e4.trans hb4);have he14:=hS14 (e1.trans hb1) (e4.trans hb4)
       simp [hw0,hw1,hw4,he01,he04,he14] at h3
   have:=hns _ _ _ _ _ rfl rfl rfl rfl rfl;omega
 ·
   have hns: b2n (bit S 0)+b2n (bit S 1)+b2n (bit S 2)+b2n (bit S 3)+b2n (bit S 4)<=1:=by
     have hw (k: Nat) (hk: bit S k=true) :
         (k=0->bit wMask 0=true)/\(k=1->bit wMask 1=true) /\
         (k=2->bit wMask 2=true)/\(k=3->bit wMask 3=true)/\(k=4->bit wMask 4=true):=by
       refine ⟨?_,?_,?_,?_,?_⟩ <;> (rintro rfl;simp_all)
     by_contra hgt
     have h01: !(bit S 0&&bit S 1)=true:=by
       cases hs0: bit S 0 <;> cases hs1: bit S 1 <;> simp
       have hw0:=(hw 0 hs0).1 rfl;have hw1:=(hw 1 hs1).2.1 rfl
       have he:=hS01 hs0 hs1;simp [hw0,hw1,he] at h2
     have h02: !(bit S 0&&bit S 2)=true:=by
       cases hs0: bit S 0 <;> cases hs2: bit S 2 <;> simp
       have hw0:=(hw 0 hs0).1 rfl;have hw2:=(hw 2 hs2).2.2.1 rfl
       have he:=hS02 hs0 hs2;simp [hw0,hw2,he] at h2
     have h03: !(bit S 0&&bit S 3)=true:=by
       cases hs0: bit S 0 <;> cases hs3: bit S 3 <;> simp
       have hw0:=(hw 0 hs0).1 rfl;have hw3:=(hw 3 hs3).2.2.2.1 rfl
       have he:=hS03 hs0 hs3;simp [hw0,hw3,he] at h2
     have h04: !(bit S 0&&bit S 4)=true:=by
       cases hs0: bit S 0 <;> cases hs4: bit S 4 <;> simp
       have hw0:=(hw 0 hs0).1 rfl;have hw4:=(hw 4 hs4).2.2.2.2 rfl
       have he:=hS04 hs0 hs4;simp [hw0,hw4,he] at h2
     have h12: !(bit S 1&&bit S 2)=true:=by
       cases hs1: bit S 1 <;> cases hs2: bit S 2 <;> simp
       have hw1:=(hw 1 hs1).2.1 rfl;have hw2:=(hw 2 hs2).2.2.1 rfl
       have he:=hS12 hs1 hs2;simp [hw1,hw2,he] at h2
     have h13: !(bit S 1&&bit S 3)=true:=by
       cases hs1: bit S 1 <;> cases hs3: bit S 3 <;> simp
       have hw1:=(hw 1 hs1).2.1 rfl;have hw3:=(hw 3 hs3).2.2.2.1 rfl
       have he:=hS13 hs1 hs3;simp [hw1,hw3,he] at h2
     have h14: !(bit S 1&&bit S 4)=true:=by
       cases hs1: bit S 1 <;> cases hs4: bit S 4 <;> simp
       have hw1:=(hw 1 hs1).2.1 rfl;have hw4:=(hw 4 hs4).2.2.2.2 rfl
       have he:=hS14 hs1 hs4;simp [hw1,hw4,he] at h2
     have hpair (a b: Bool) (h: !(a&&b)=true): b2n a+b2n b<=1:=by
       cases a <;> cases b <;> simp_all [b2n]
     have p01:=hpair _ _ h01;have p02:=hpair _ _ h02;have p03:=hpair _ _ h03;have p04:=hpair _ _ h04
     have p12:=hpair _ _ h12;have p13:=hpair _ _ h13;have p14:=hpair _ _ h14
     have p23:=hpair _ _ hS23;have p24:=hpair _ _ hS24;have p34:=hpair _ _ hS34
     omega
   omega
private lemma sub3_of_bits {a b: Nat}
   (h0: bit a 0=true->bit b 0=true)
   (h1: bit a 1=true->bit b 1=true)
   (h2: bit a 2=true->bit b 2=true): sub3 a b=true:=by
 unfold sub3
 cases ha0: bit a 0 <;> cases ha1: bit a 1 <;> cases ha2: bit a 2 <;> simp_all
private lemma sub5_of_bits {a b: Nat}
   (h0: bit a 0=true->bit b 0=true)
   (h1: bit a 1=true->bit b 1=true)
   (h2: bit a 2=true->bit b 2=true)
   (h3: bit a 3=true->bit b 3=true)
   (h4: bit a 4=true->bit b 4=true): sub5 a b=true:=by
 unfold sub5
 cases ha0: bit a 0 <;> cases ha1: bit a 1 <;> cases ha2: bit a 2 <;>
 cases ha3: bit a 3 <;> cases ha4: bit a 4 <;> simp_all
private lemma bit_or3 (a b: Nat) :
   bit (or3 a b) 0=(bit a 0||bit b 0) /\
   bit (or3 a b) 1=(bit a 1||bit b 1) /\
   bit (or3 a b) 2=(bit a 2||bit b 2):=by
 unfold or3
 have h:=bit_mask3 (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2)
 have heq: b2n (bit a 0||bit b 0)+b2n (bit a 1||bit b 1)*2+b2n (bit a 2||bit b 2)*4 =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2):=by omega
 rw [heq];exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩
private lemma or3_eq_7 {a b: Nat}
   (h0: (bit a 0||bit b 0)=true) (h1: (bit a 1||bit b 1)=true) (h2: (bit a 2||bit b 2)=true) :
   or3 a b=7:=by
 unfold or3;rw [h0,h1,h2];decide
private lemma bit_and3 (a b: Nat) :
   bit (and3 a b) 0=(bit a 0&&bit b 0) /\
   bit (and3 a b) 1=(bit a 1&&bit b 1) /\
   bit (and3 a b) 2=(bit a 2&&bit b 2):=by
 unfold and3
 have h:=bit_mask3 (bit a 0&&bit b 0) (bit a 1&&bit b 1) (bit a 2&&bit b 2)
 have heq: b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)*2+b2n (bit a 2&&bit b 2)*4 =
     b2n (bit a 0&&bit b 0)+2*b2n (bit a 1&&bit b 1)+4*b2n (bit a 2&&bit b 2):=by omega
 rw [heq];exact ⟨h.2.1,h.2.2.1,h.2.2.2⟩
private lemma pop3_and3 (a b: Nat) :
   pop3 (and3 a b)=b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)+b2n (bit a 2&&bit b 2):=by
 have h:=bit_and3 a b;unfold pop3;rw [h.1,h.2.1,h.2.2]
private lemma pop3_diff3_diff3 (a b c: Nat) :
   pop3 (diff3 (diff3 a b) c) =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1) +
     b2n (bit a 2&&!bit b 2&&!bit c 2):=by
 unfold diff3 pop3
 have h1:=bit_mask3 (bit a 0&&!bit b 0) (bit a 1&&!bit b 1) (bit a 2&&!bit b 2)
 have heq1: b2n (bit a 0&&!bit b 0)+b2n (bit a 1&&!bit b 1)*2+b2n (bit a 2&&!bit b 2)*4 =
     b2n (bit a 0&&!bit b 0)+2*b2n (bit a 1&&!bit b 1)+4*b2n (bit a 2&&!bit b 2):=by omega
 rw [heq1,h1.2.1,h1.2.2.1,h1.2.2.2]
 have h2:=bit_mask3 (bit a 0&&!bit b 0&&!bit c 0) (bit a 1&&!bit b 1&&!bit c 1) (bit a 2&&!bit b 2&&!bit c 2)
 have heq2: b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1)*2 +
     b2n (bit a 2&&!bit b 2&&!bit c 2)*4 =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+2*b2n (bit a 1&&!bit b 1&&!bit c 1) +
     4*b2n (bit a 2&&!bit b 2&&!bit c 2):=by omega
 rw [heq2,h2.2.1,h2.2.2.1,h2.2.2.2]
private lemma degW_le_fD {ew forb: Nat} (hd: d10 ew forb=true) :
   degW ew 0<=fD forb 0/\degW ew 1<=fD forb 1/\degW ew 2<=fD forb 2 /\
   degW ew 3<=fD forb 3/\degW ew 4<=fD forb 4:=by
 rw [d10_iff] at hd
 have hle (e: Nat) (he: e<10): b2n (bit ew e)<=b2n (!bit forb e):=by
   have:=hd e he;cases h1: bit ew e <;> cases h2: bit forb e <;> simp_all [b2n]
 have h0:=hle 0 (by omega);have h1:=hle 1 (by omega);have h2:=hle 2 (by omega)
 have h3:=hle 3 (by omega);have h4:=hle 4 (by omega);have h5:=hle 5 (by omega)
 have h6:=hle 6 (by omega);have h7:=hle 7 (by omega);have h8:=hle 8 (by omega);have h9:=hle 9 (by omega)
 change b2n (bit ew 0)+b2n (bit ew 1)+b2n (bit ew 2)+b2n (bit ew 3)<=b2n (!bit forb 0)+b2n (!bit forb 1)+b2n (!bit forb 2)+b2n (!bit forb 3) /\
        b2n (bit ew 0)+b2n (bit ew 4)+b2n (bit ew 5)+b2n (bit ew 6)<=b2n (!bit forb 0)+b2n (!bit forb 4)+b2n (!bit forb 5)+b2n (!bit forb 6) /\
        b2n (bit ew 1)+b2n (bit ew 4)+b2n (bit ew 7)+b2n (bit ew 8)<=b2n (!bit forb 1)+b2n (!bit forb 4)+b2n (!bit forb 7)+b2n (!bit forb 8) /\
        b2n (bit ew 2)+b2n (bit ew 5)+b2n (bit ew 7)+b2n (bit ew 9)<=b2n (!bit forb 2)+b2n (!bit forb 5)+b2n (!bit forb 7)+b2n (!bit forb 9) /\
        b2n (bit ew 3)+b2n (bit ew 6)+b2n (bit ew 8)+b2n (bit ew 9)<=b2n (!bit forb 3)+b2n (!bit forb 6)+b2n (!bit forb 8)+b2n (!bit forb 9)
 omega
private lemma mp0_le_mpr (tdw qdw e fd ba: Nat) (he: e<=fd) :
   mp0 tdw qdw e ba<=mpr tdw qdw fd ba:=by
 unfold mp0 mpr;dsimp only
 split_ifs <;> simp_all [Bool.or_eq_true,decide_eq_true_eq] <;> omega
private lemma vrW_of_vW (tdw qdw buPop e fd ba p r: Nat)
   (he: e<=fd) (hr: (if 0<p then 5 else e)<=r)
   (hv: vW tdw qdw buPop e ba p r=true) :
   vrW tdw qdw buPop fd ba p=true:=by
 unfold vW at hv;unfold vrW
 simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hv ⊢
 by_cases hp: 0<p
 · simp only [hp,↓reduceIte,or_true] at hr hv ⊢
   omega
 · have hp0: p=0:=by omega
   subst hp0
   simp only [Nat.lt_irrefl,↓reduceIte,or_true,true_and] at hr hv ⊢
   split_ifs at hv <;> omega
private lemma t3l2 (hDp : DpB13Ok) {P R1 R2: Nat} (hP: P<=16) (hR1: R1<=8) (h12: R1<=R2) (hR2: R2<=12) :
   tbl4_3 P R2<=tbl4_2 P R1:=by
 have h:=List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R1 (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R2 (List.mem_range.mpr (by omega))
 rw [if_pos h12,decide_eq_true_eq] at h;exact h
private lemma tea (hDp : DpB13Ok) {P R1 R2: Nat} (hP: P<=16) (h12: R1<=R2) (hR2: R2<=12) :
   tbl4_e1 P R2<=tbl4_e1 P R1:=by
 have h:=List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R1 (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R2 (List.mem_range.mpr (by omega))
 rw [if_pos h12,decide_eq_true_eq] at h;exact h
private lemma minR3_le (hDp : DpB13Ok) {c2B P R: Nat} (hP: P<=16) (hR4: 4<=R) (hR12: R<=12)
   (h15: c2B+tbl4_3 P R<=15) : minR3 c2B P<=R:=by
 have h:=List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c2B (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h P (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R (List.mem_range.mpr (by omega))
 have hc: (decide (4<=R)&&decide (c2B+tbl4_3 P R<=15))=true:=by simp [hR4,h15]
 rw [if_pos hc,decide_eq_true_eq] at h;exact h
private lemma minR2_le (hDp : DpB13Ok) {c2B P R: Nat} (hP: P<=16) (hR4: 4<=R) (hR8: R<=8)
   (h15: c2B+tbl4_2 P R<=15): minR2 c2B P<=R:=by
 have h:=List.all_eq_true.mp hDp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 c2B (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h P (List.mem_range.mpr (by omega))
 have h:=List.all_eq_true.mp h R (List.mem_range.mpr (by omega))
 have hc: (decide (4<=R)&&decide (c2B+tbl4_2 P R<=15))=true:=by simp [hR4,h15]
 rw [if_pos hc,decide_eq_true_eq] at h;exact h
private lemma minR2_gt15 {c2B P: Nat} (h: 16<=c2B): minR2 c2B P=13:=by
 rcases (⟨c2B - 12,by omega⟩: ∃ k,c2B = k + 12) with ⟨k,rfl⟩;rfl
private lemma minR3_gt15 {c2B P: Nat} (h: 16<=c2B): minR3 c2B P=13:=by
 rcases (⟨c2B - 12,by omega⟩: ∃ k,c2B = k + 12) with ⟨k,rfl⟩;rfl
private lemma minR3_le_13 (c2B P: Nat): minR3 c2B P<=13:=by
 by_cases h1: 12<=c2B
 · rcases (⟨c2B - 12,by omega⟩: ∃ k,c2B = k + 12) with ⟨k,rfl⟩;exact Nat.le_refl 13
 · by_cases h2: 17<=P
   · rcases (⟨P - 17,by omega⟩: ∃ k,P = k + 17) with ⟨k,rfl⟩
     interval_cases c2B <;> exact Nat.le_refl 13
   · have h: (List.range 12).all (fun c=>(List.range 17).all (fun p=>decide (minR3 c p<=13)))=true:=by decide +kernel
     exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c2B (List.mem_range.mpr (by omega))) P (List.mem_range.mpr (by omega)))
private lemma pop3F_eq {m: Nat} (h: m<=7): pop3F m=pop3 m:=by interval_cases m <;> rfl
private lemma popAnd3_eq {a b: Nat} (ha: a<=7) (hb: b<=7): popAnd3 a b=pop3 (and3 a b):=by interval_cases a <;> interval_cases b <;> rfl
private lemma diff3F_eq {a b: Nat} (ha: a<=7) (hb: b<=7): diff3F a b=diff3 a b:=by interval_cases a <;> interval_cases b <;> rfl
private lemma diff3_le_7 (a b: Nat): diff3 a b<=7:=by unfold diff3;cases bit a 0 <;> cases bit b 0 <;> cases bit a 1 <;> cases bit b 1 <;> cases bit a 2 <;> cases bit b 2 <;> decide
private lemma min_uh_eq (a b: Nat): min a (min 7 b)=min 7 (min a b):=by omega
private lemma or3F_le_7 {a b: Nat} (ha: a<=7) (hb: b<=7): or3F a b<=7:=by interval_cases a <;> interval_cases b <;> decide
private lemma req_sub3_all :
   (List.range 8).all (fun req=>(List.range 8).all (fun u=>(List.range 8).all (fun v =>
     if sub3 req u&&(or3 v u == 7) then decide (or3F req (7 - v) <= 7)&&sub3 (or3F req (7 - v)) u else true))) = true:=by decide +kernel
private lemma req_sub3 {req u v: Nat} (b: Bool) (hreq: req<=7) (hu: u<=7) (hv: v<=7)
   (hs: sub3 req u=true) (he: (b&&(or3 v u != 7))=false) :
   (if b then or3F req (7 - v) else req)<=7 /\ sub3 (if b then or3F req (7 - v) else req) u=true:=by
 cases b
 · exact ⟨hreq,hs⟩
 · simp only [↓reduceIte,Bool.true_and,bne_eq_false_iff_eq] at he ⊢
   have h:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp req_sub3_all req (List.mem_range.mpr (by omega))) u (List.mem_range.mpr (by omega))) v (List.mem_range.mpr (by omega))
   have hc: (sub3 req u&&(or3 v u == 7)) = true:=by simp [hs,he]
   rw [if_pos hc,Bool.and_eq_true,decide_eq_true_eq] at h
   exact h
private lemma evalN3_if_bT2b (c b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14: Bool) (k: Nat->Bool) :
   evalN3 (if c then bT2b b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14 else 0) k =
   k (if c then bT2b b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14 else 0):=by
 cases c
 · rfl
 · simp only [↓reduceIte];unfold bT2b;split_ifs <;> rfl
private lemma bit_mask5_mul (b0 b1 b2 b3 b4: Bool) :
   let m:=b2n b0+b2n b1*2+b2n b2*4+b2n b3*8+b2n b4*16
   bit m 0=b0 /\ bit m 1=b1 /\ bit m 2=b2 /\ bit m 3=b3 /\ bit m 4=b4:=by
 cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
private lemma bT2b_eq (b0 b1 b2 b3 b4: Bool) (badE: Nat) :
   bT2b b0 b1 b2 b3 b4 (!bit badE 0) (!bit badE 1) (!bit badE 2) (!bit badE 3) (!bit badE 4) (!bit badE 5) (!bit badE 6) =
   bT2 (b2n b0+b2n b1*2+b2n b2*4+b2n b3*8+b2n b4*16) badE:=by
 have h:=bit_mask5_mul b0 b1 b2 b3 b4
 unfold bT2b bT2;dsimp only;rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
private lemma evalC2_3_bT2c2 (b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14: Bool) (k: Nat->Bool) :
   evalC2_3 (bT2c2 b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14) k =
   k (bT2c2 b0 b1 b2 b3 b4 e01 e02 e03 e04 e12 e13 e14):=by
 unfold bT2c2;split_ifs <;> rfl
private lemma bT2c2_eq (b0 b1 b2 b3 b4: Bool) (badE: Nat) :
   bT2c2 b0 b1 b2 b3 b4 (!bit badE 0) (!bit badE 1) (!bit badE 2) (!bit badE 3) (!bit badE 4) (!bit badE 5) (!bit badE 6) =
   c2 (bT2 (b2n b0+b2n b1*2+b2n b2*4+b2n b3*8+b2n b4*16) badE):=by
 have h:=bit_mask5_mul b0 b1 b2 b3 b4
 unfold bT2c2 bT2;dsimp only;rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2];split_ifs <;> rfl
private lemma bit_and_false_of_d10 {a b: Nat} (h: d10 a b=true) {k: Nat} (hk: k<10) :
   (bit a k&&bit b k)=false:=by
 have h1:=(d10_iff a b).mp h k hk;cases hx: (bit a k&&bit b k) <;> simp_all
private lemma bit_m0_set0 (m: Nat) :
   bit (m+(if bit m 0 then 0 else 1)) 0=true /\ bit (m+(if bit m 0 then 0 else 1)) 1=bit m 1 /\
   bit (m+(if bit m 0 then 0 else 1)) 2=bit m 2 /\ bit (m+(if bit m 0 then 0 else 1)) 3=bit m 3 /\
   bit (m+(if bit m 0 then 0 else 1)) 4=bit m 4:=by
 unfold bit;by_cases h: m % 2=1
 · simp [h]
 · have h0: (m % 2==1)=false:=by simp [h]
   simp only [h0,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
   refine ⟨by omega,by congr 1;omega,by congr 1;omega,by congr 1;omega,by congr 1;omega⟩
private lemma bit_m1_set1 (m: Nat) :
   bit (m+(if bit m 1 then 0 else 2)) 0=bit m 0 /\ bit (m+(if bit m 1 then 0 else 2)) 1=true /\
   bit (m+(if bit m 1 then 0 else 2)) 2=bit m 2 /\ bit (m+(if bit m 1 then 0 else 2)) 3=bit m 3 /\
   bit (m+(if bit m 1 then 0 else 2)) 4=bit m 4:=by
 unfold bit;by_cases h: (m / 2) % 2=1
 · simp [h]
 · have h0: ((m / 2) % 2==1)=false:=by simp [h]
   simp only [h0,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
   refine ⟨by congr 1;omega,by omega,by congr 1;omega,by congr 1;omega,by congr 1;omega⟩
private lemma anySup3_eq_true {bu u: Nat} {f: Nat->Bool} (hbu: bu<=7) (hu: u<=7) (hs: sub3 bu u=true) (hf: f u=true) :
   anySup3 bu f=true:=by
 interval_cases bu <;> interval_cases u <;> simp_all [sub3,bit,anySup3]
private lemma anySup3M_eq_true {req mx u: Nat} {f: Nat->Bool}
   (hreq: req<=7) (hu: u<=7) (hs: sub3 req u=true) (hmx: pop3 u<=mx) (hf: f u=true) :
   anySup3M req mx f=true:=by
 by_cases hm: mx<=2
 · interval_cases mx <;> interval_cases req <;> interval_cases u <;> first | exact absurd hs (by decide) | exact absurd hmx (by decide) | simp [anySup3M,hf]
 · rcases (⟨mx - 3,by omega⟩: ∃ k,mx = k + 3) with ⟨k,rfl⟩
   exact anySup3_eq_true hreq hu hs hf
private lemma anyF_eq_true {forb b: Bool} {f: Bool->Bool} (h: (b&&forb)=false) (hf: f b=true) :
   anyF forb f=true:=by
 cases forb <;> cases b <;> simp_all [anyF]
private lemma anyF_eq_false {forb: Bool} {f: Bool->Bool} (h0: f false=false) (h1: forb=false -> f true=false) :
   anyF forb f=false:=by
 cases forb <;> simp [anyF,h0,h1]
private lemma minR3_mono_all :
   (List.range 16).all (fun a=>(List.range 16).all (fun b=>(List.range 17).all (fun P =>
     if a<=b then decide (minR3 a P<=minR3 b P) else true)))=true:=by decide +kernel
private lemma minR3_le_minR2_all :
   (List.range 16).all (fun a=>(List.range 16).all (fun b=>(List.range 17).all (fun P =>
     if a<=b then decide (minR3 a P<=minR2 b P) else true)))=true:=by decide +kernel
private lemma minR3_le_rMinN {c2B c2ExL P: Nat} (csz2: Nat) (hP: P<=16) :
   minR3 c2B P <= (if !bit csz2 2 then minR2 (c2B+c2ExL) P else minR3 (c2B+c2ExL) P):=by
 by_cases hb: c2B+c2ExL<=15
 · have ha: c2B<=15:=by omega
   cases hc2: bit csz2 2
   · simp
     have h:=List.all_eq_true.mp minR3_le_minR2_all c2B (List.mem_range.mpr (by omega))
     have h:=List.all_eq_true.mp h (c2B+c2ExL) (List.mem_range.mpr (by omega))
     have h:=List.all_eq_true.mp h P (List.mem_range.mpr (by omega))
     rw [if_pos (Nat.le_add_right _ _),decide_eq_true_eq] at h;exact h
   · simp
     have h:=List.all_eq_true.mp minR3_mono_all c2B (List.mem_range.mpr (by omega))
     have h:=List.all_eq_true.mp h (c2B+c2ExL) (List.mem_range.mpr (by omega))
     have h:=List.all_eq_true.mp h P (List.mem_range.mpr (by omega))
     rw [if_pos (Nat.le_add_right _ _),decide_eq_true_eq] at h;exact h
 · cases hc2: bit csz2 2
   · simp only [Bool.not_false,↓reduceIte,minR2_gt15 (show 16<=c2B+c2ExL by omega)];exact minR3_le_13 _ _
   · simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,minR3_gt15 (show 16<=c2B+c2ExL by omega)];exact minR3_le_13 _ _
private lemma bT2_anti {m1 m2 badE: Nat}
   (h0: bit m1 0=true->bit m2 0=true) (h1: bit m1 1=true->bit m2 1=true)
   (h2: bit m1 2=true->bit m2 2=true) (h3: bit m1 3=true->bit m2 3=true)
   (h4: bit m1 4=true->bit m2 4=true): bT2 m2 badE<=bT2 m1 badE:=by
 have hm: ∀ k,(bit m1 k = true -> bit m2 k = true) -> bit m2 k = false -> bit m1 k = false:=by
   intro k hk hf;cases h: bit m1 k;rfl;exact absurd (hk h) (by simp [hf])
 have hm0:=hm 0 h0;have hm1:=hm 1 h1;have hm2:=hm 2 h2;have hm3:=hm 3 h3;have hm4:=hm 4 h4
 have hle3: ∀ x,bT2 x badE <= 3:=fun x=>by unfold bT2;dsimp only;split_ifs <;> omega
 unfold bT2;dsimp only
 by_cases ha2: (!bit m2 0&&!bit m2 1&&!bit m2 2&&!bit m2 3&&!bit m2 4) = true
 · rw [if_pos ha2]
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at ha2
   have ha1: (!bit m1 0&&!bit m1 1&&!bit m1 2&&!bit m1 3&&!bit m1 4) = true:=by
     simp [hm0 ha2.1.1.1.1,hm1 ha2.1.1.1.2,hm2 ha2.1.1.2,hm3 ha2.1.2,hm4 ha2.2]
   rw [if_pos ha1]
 · rw [if_neg ha2]
   by_cases ha1: (!bit m1 0&&!bit m1 1&&!bit m1 2&&!bit m1 3&&!bit m1 4) = true
   · rw [if_pos ha1];split_ifs <;> omega
   · rw [if_neg ha1]
     by_cases hb2: (bit m2 0&&bit m2 1&&!bit badE 0&&((bit m2 2&&!bit badE 1&&!bit badE 4)||(bit m2 3&&!bit badE 2&&!bit badE 5)||(bit m2 4&&!bit badE 3&&!bit badE 6))) = true
     · rw [if_pos hb2];exact Nat.zero_le _
     · rw [if_neg hb2]
       have hb1: ¬((bit m1 0&&bit m1 1&&!bit badE 0&&((bit m1 2&&!bit badE 1&&!bit badE 4)||(bit m1 3&&!bit badE 2&&!bit badE 5)||(bit m1 4&&!bit badE 3&&!bit badE 6))) = true):=by
         intro h;apply hb2;simp only [Bool.and_eq_true,Bool.or_eq_true] at h
         rcases h.2 with (⟨⟨a,b⟩,c⟩|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩
         · simp [h0 h.1.1.1,h1 h.1.1.2,h.1.2,h2 a,b,c]
         · simp [h0 h.1.1.1,h1 h.1.1.2,h.1.2,h3 a,b,c]
         · simp [h0 h.1.1.1,h1 h.1.1.2,h.1.2,h4 a,b,c]
       rw [if_neg hb1]
       by_cases hc2: ((bit m2 0&&bit m2 1&&!bit badE 0)||(bit m2 0&&bit m2 2&&!bit badE 1)||(bit m2 0&&bit m2 3&&!bit badE 2)||(bit m2 0&&bit m2 4&&!bit badE 3)||(bit m2 1&&bit m2 2&&!bit badE 4)||(bit m2 1&&bit m2 3&&!bit badE 5)||(bit m2 1&&bit m2 4&&!bit badE 6)) = true
       · rw [if_pos hc2];split_ifs <;> omega
       · rw [if_neg hc2]
         have hc1: ¬(((bit m1 0&&bit m1 1&&!bit badE 0)||(bit m1 0&&bit m1 2&&!bit badE 1)||(bit m1 0&&bit m1 3&&!bit badE 2)||(bit m1 0&&bit m1 4&&!bit badE 3)||(bit m1 1&&bit m1 2&&!bit badE 4)||(bit m1 1&&bit m1 3&&!bit badE 5)||(bit m1 1&&bit m1 4&&!bit badE 6)) = true):=by
           intro h;apply hc2;simp only [Bool.and_eq_true,Bool.or_eq_true] at h
           rcases h with ((((((⟨⟨a,b⟩,c⟩|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩)|⟨⟨a,b⟩,c⟩)
           · simp [h0 a,h1 b,c]
           · simp [h0 a,h2 b,c]
           · simp [h0 a,h3 b,c]
           · simp [h0 a,h4 b,c]
           · simp [h1 a,h2 b,c]
           · simp [h1 a,h3 b,c]
           · simp [h1 a,h4 b,c]
         rw [if_neg hc1]
private lemma sub3_minPop {bu u c: Nat} (hbu: bu<=7) (hu: u<=7) (hc: c<3)
   (hsub: sub3 bu u=true) (hbit: bit u c=true) :
   (if bit bu c then pop3 bu else pop3 bu+1)<=pop3 u:=by
 interval_cases bu <;> interval_cases u <;> interval_cases c <;> revert hsub hbit <;> decide
private lemma wm_bit_imp {bu u c r td p mx excl k: Nat} (hbu: bu<=7) (hu: u<=7) (hc: c<3)
   (hsub: sub3 bu u=true) (hmx: pop3 u<=mx)
   (h: (!bit excl k&&bit u c&&decide (1<=11 - r - pop3 u - td - p))=true) :
   (!bit excl k&&(let mp:=if bit bu c then pop3 bu else pop3 bu+1;decide (mp<=mx)&&decide (r+mp+td+p<=10)))=true:=by
 simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
 have hmp:=sub3_minPop hbu hu hc hsub h.1.2
 exact ⟨h.1.1,hmp.trans hmx,by omega⟩
private lemma bT2_wm_le {bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 r0 r1 r2 r3 r4 td0 td1 td2 td3 td4
   p0 p1 p2 p3 p4 mx0 mx1 mx2 mx3 mx4 c excl badE: Nat}
   (hbu0: bu0<=7) (hbu1: bu1<=7) (hbu2: bu2<=7) (hbu3: bu3<=7) (hbu4: bu4<=7)
   (hu0: u0<=7) (hu1: u1<=7) (hu2: u2<=7) (hu3: u3<=7) (hu4: u4<=7) (hc: c<3)
   (hs0: sub3 bu0 u0=true) (hs1: sub3 bu1 u1=true) (hs2: sub3 bu2 u2=true)
   (hs3: sub3 bu3 u3=true) (hs4: sub3 bu4 u4=true)
   (hm0: pop3 u0<=mx0) (hm1: pop3 u1<=mx1) (hm2: pop3 u2<=mx2) (hm3: pop3 u3<=mx3) (hm4: pop3 u4<=mx4) :
   bT2 (b2n (!bit excl 0&&(let mp:=if bit bu0 c then pop3 bu0 else pop3 bu0+1;mp<=mx0&&r0+mp+td0+p0<=10)) +
     b2n (!bit excl 1&&(let mp:=if bit bu1 c then pop3 bu1 else pop3 bu1+1;mp<=mx1&&r1+mp+td1+p1<=10))*2 +
     b2n (!bit excl 2&&(let mp:=if bit bu2 c then pop3 bu2 else pop3 bu2+1;mp<=mx2&&r2+mp+td2+p2<=10))*4 +
     b2n (!bit excl 3&&(let mp:=if bit bu3 c then pop3 bu3 else pop3 bu3+1;mp<=mx3&&r3+mp+td3+p3<=10))*8 +
     b2n (!bit excl 4&&(let mp:=if bit bu4 c then pop3 bu4 else pop3 bu4+1;mp<=mx4&&r4+mp+td4+p4<=10))*16) badE <=
   bT2 (b2n (!bit excl 0&&bit u0 c&&1<=11 - r0 - pop3 u0 - td0 - p0) +
     b2n (!bit excl 1&&bit u1 c&&1<=11 - r1 - pop3 u1 - td1 - p1)*2 +
     b2n (!bit excl 2&&bit u2 c&&1<=11 - r2 - pop3 u2 - td2 - p2)*4 +
     b2n (!bit excl 3&&bit u3 c&&1<=11 - r3 - pop3 u3 - td3 - p3)*8 +
     b2n (!bit excl 4&&bit u4 c&&1<=11 - r4 - pop3 u4 - td4 - p4)*16) badE:=by
 have heq: ∀ a b c d e: Bool,
     b2n a+b2n b*2+b2n c*4+b2n d*8+b2n e*16 = b2n a+2*b2n b+4*b2n c+8*b2n d+16*b2n e:=by intros;ring
 rw [heq,heq]
 have hb1:=bit_mask5 (!bit excl 0&&bit u0 c&&1<=11 - r0 - pop3 u0 - td0 - p0)
   (!bit excl 1&&bit u1 c&&1<=11 - r1 - pop3 u1 - td1 - p1)
   (!bit excl 2&&bit u2 c&&1<=11 - r2 - pop3 u2 - td2 - p2)
   (!bit excl 3&&bit u3 c&&1<=11 - r3 - pop3 u3 - td3 - p3)
   (!bit excl 4&&bit u4 c&&1<=11 - r4 - pop3 u4 - td4 - p4)
 have hb2:=bit_mask5 (!bit excl 0&&(let mp:=if bit bu0 c then pop3 bu0 else pop3 bu0+1;mp<=mx0&&r0+mp+td0+p0<=10))
   (!bit excl 1&&(let mp:=if bit bu1 c then pop3 bu1 else pop3 bu1+1;mp<=mx1&&r1+mp+td1+p1<=10))
   (!bit excl 2&&(let mp:=if bit bu2 c then pop3 bu2 else pop3 bu2+1;mp<=mx2&&r2+mp+td2+p2<=10))
   (!bit excl 3&&(let mp:=if bit bu3 c then pop3 bu3 else pop3 bu3+1;mp<=mx3&&r3+mp+td3+p3<=10))
   (!bit excl 4&&(let mp:=if bit bu4 c then pop3 bu4 else pop3 bu4+1;mp<=mx4&&r4+mp+td4+p4<=10))
 refine bT2_anti ?_ ?_ ?_ ?_ ?_
 · rw [hb1.2.1,hb2.2.1];exact wm_bit_imp hbu0 hu0 hc hs0 hm0
 · rw [hb1.2.2.1,hb2.2.2.1];exact wm_bit_imp hbu1 hu1 hc hs1 hm1
 · rw [hb1.2.2.2.1,hb2.2.2.2.1];exact wm_bit_imp hbu2 hu2 hc hs2 hm2
 · rw [hb1.2.2.2.2.1,hb2.2.2.2.2.1];exact wm_bit_imp hbu3 hu3 hc hs3 hm3
 · rw [hb1.2.2.2.2.2,hb2.2.2.2.2.2];exact wm_bit_imp hbu4 hu4 hc hs4 hm4
private lemma e_bu1 (b: Bool): 1+b2n b*2<=7:=by cases b <;> decide
private lemma e_bu2 (b: Bool): 2+b2n b<=7:=by cases b <;> decide
private lemma e_bu3 (a b: Bool): 4+b2n a+b2n b*2<=7:=by cases a <;> cases b <;> decide
private lemma e_bu4 (a b: Bool): b2n a+b2n b*2<=7:=by cases a <;> cases b <;> decide
private lemma c2_m {a b: Nat} (h: a<=b): c2 a<=c2 b:=Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
private lemma e_c2Ex_le {a0 a1 a2 b0 b1 b2: Nat} (c0 c1 c2b: Bool)
   (h0: a0<=b0) (h1: a1<=b1) (h2: a2<=b2) :
   (if c0 then c2 a0 else 0)+(if c1 then c2 a1 else 0)+(if c2b then c2 a2 else 0) <=
   c2 (if c0 then b0 else 0)+c2 (if c1 then b1 else 0)+c2 (if c2b then b2 else 0):=by
 have g0: (if c0 then c2 a0 else 0) <= c2 (if c0 then b0 else 0):=by cases c0;exact Nat.zero_le _;exact c2_m h0
 have g1: (if c1 then c2 a1 else 0) <= c2 (if c1 then b1 else 0):=by cases c1;exact Nat.zero_le _;exact c2_m h1
 have g2: (if c2b then c2 a2 else 0) <= c2 (if c2b then b2 else 0):=by cases c2b;exact Nat.zero_le _;exact c2_m h2
 omega
private lemma e_rMinN_le (hDp : DpB13Ok) {csz2 c2B c2ExL c2Ex P maxR2: Nat} {t0 t1 tMin0 tMin1: Nat} {mc2: Bool}
   (hP: P<=16) (hR4: 4<=maxR2) (hR12: maxR2<=12)
   (ht0: tMin0<=t0) (ht1: tMin1<=t1) (hc2B: c2B = c2 tMin0 + c2 tMin1) (hEx: c2ExL<=c2Ex)
   (hmc: bit csz2 2 = false -> mc2 = true)
   (h94: c2 t0+c2 t1+c2Ex+(if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2)<=15) :
   (if !bit csz2 2 then minR2 (c2B+c2ExL) P else minR3 (c2B+c2ExL) P) <= maxR2:=by
 have hct0:=c2_m ht0;have hct1:=c2_m ht1
 cases hc2: bit csz2 2
 · simp
   rw [hmc hc2] at h94;simp only [↓reduceIte] at h94
   have h15: c2B+c2ExL+tbl4_2 P (min maxR2 8)<=15:=by omega
   exact (minR2_le hDp hP (Nat.le_min.mpr ⟨hR4,by omega⟩) (Nat.min_le_right _ _) h15).trans (Nat.min_le_left _ _)
 · simp
   have hdpv: tbl4_3 P maxR2 <= (if mc2 then tbl4_2 P (min maxR2 8) else tbl4_3 P maxR2):=by
     cases mc2
     · simp only [Bool.false_eq_true,↓reduceIte];exact le_rfl
     · simp only [↓reduceIte];exact t3l2 hDp hP (Nat.min_le_right _ _) (Nat.min_le_left _ _) hR12
   have h15: c2B+c2ExL+tbl4_3 P maxR2<=15:=by omega
   exact minR3_le hDp hP hR4 hR12 h15
private lemma e_maxSp_rMinN {exT rMin rMinN: Nat} (h: rMin<=rMinN) :
   min 72 (126 - 6*(3+exT+rMinN)) <= min 72 (126 - 6*(3+rMin)):=by
 omega
private lemma e_maxSp_rMinK {exT rMin rMinN: Nat} (h: rMin<=rMinN) :
   min 72 (126 - 6*(3+exT+rMinN)) <= min 72 (126 - 6*(3+exT+rMin)):=by
 omega
private lemma bit_and5_eq (a b k: Nat) (hk: k<5) :
   bit (and5 a b) k=(bit a k&&bit b k):=by
 unfold and5
 have h:=bit_mask5 (bit a 0&&bit b 0) (bit a 1&&bit b 1) (bit a 2&&bit b 2)
                     (bit a 3&&bit b 3) (bit a 4&&bit b 4)
 have heq: b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1)*2 +
     b2n (bit a 2&&bit b 2)*4+b2n (bit a 3&&bit b 3)*8 +
     b2n (bit a 4&&bit b 4)*16 =
     b2n (bit a 0&&bit b 0)+2*b2n (bit a 1&&bit b 1) +
     4*b2n (bit a 2&&bit b 2)+8*b2n (bit a 3&&bit b 3) +
     16*b2n (bit a 4&&bit b 4):=by ring
 rw [heq]
 interval_cases k
 · exact h.2.1
 · exact h.2.2.1
 · exact h.2.2.2.1
 · exact h.2.2.2.2.1
 · exact h.2.2.2.2.2
private lemma pop5_and5 (a b: Nat) :
   pop5 (and5 a b)=b2n (bit a 0&&bit b 0)+b2n (bit a 1&&bit b 1) +
     b2n (bit a 2&&bit b 2)+b2n (bit a 3&&bit b 3)+b2n (bit a 4&&bit b 4):=by
 unfold pop5
 rw [bit_and5_eq a b 0 (by omega),bit_and5_eq a b 1 (by omega),bit_and5_eq a b 2 (by omega),
     bit_and5_eq a b 3 (by omega),bit_and5_eq a b 4 (by omega)]
private lemma bit_or3_eq (a b k: Nat) (hk: k<3) :
   bit (or3 a b) k=(bit a k||bit b k):=by
 unfold or3
 have h:=bit_mask3 (bit a 0||bit b 0) (bit a 1||bit b 1) (bit a 2||bit b 2)
 have heq: b2n (bit a 0||bit b 0)+b2n (bit a 1||bit b 1)*2+b2n (bit a 2||bit b 2)*4 =
     b2n (bit a 0||bit b 0)+2*b2n (bit a 1||bit b 1)+4*b2n (bit a 2||bit b 2):=by ring
 rw [heq]
 interval_cases k
 · exact h.2.1
 · exact h.2.2.1
 · exact h.2.2.2
private lemma or3_eq_seven {a b: Nat}
   (h0: bit a 0=true\/bit b 0=true)
   (h1: bit a 1=true\/bit b 1=true)
   (h2: bit a 2=true\/bit b 2=true): or3 a b=7:=by
 unfold or3
 have hb0: (bit a 0||bit b 0)=true:=by rcases h0 with h | h <;> simp [h]
 have hb1: (bit a 1||bit b 1)=true:=by rcases h1 with h | h <;> simp [h]
 have hb2: (bit a 2||bit b 2)=true:=by rcases h2 with h | h <;> simp [h]
 rw [hb0,hb1,hb2];decide
private lemma pop3_diff3 (a b c: Nat) :
   pop3 (diff3 (diff3 a b) c) =
     b2n (bit a 0&&!bit b 0&&!bit c 0) +
     b2n (bit a 1&&!bit b 1&&!bit c 1) +
     b2n (bit a 2&&!bit b 2&&!bit c 2):=by
 unfold pop3 diff3
 have h1:=bit_mask3 (bit a 0&&!bit b 0) (bit a 1&&!bit b 1) (bit a 2&&!bit b 2)
 have heq1: b2n (bit a 0&&!bit b 0)+b2n (bit a 1&&!bit b 1)*2+b2n (bit a 2&&!bit b 2)*4 =
     b2n (bit a 0&&!bit b 0)+2*b2n (bit a 1&&!bit b 1)+4*b2n (bit a 2&&!bit b 2):=by ring
 rw [heq1,h1.2.1,h1.2.2.1,h1.2.2.2]
 have h2:=bit_mask3 (bit a 0&&!bit b 0&&!bit c 0) (bit a 1&&!bit b 1&&!bit c 1) (bit a 2&&!bit b 2&&!bit c 2)
 have heq2: b2n (bit a 0&&!bit b 0&&!bit c 0)+b2n (bit a 1&&!bit b 1&&!bit c 1)*2 +
     b2n (bit a 2&&!bit b 2&&!bit c 2)*4 =
     b2n (bit a 0&&!bit b 0&&!bit c 0)+2*b2n (bit a 1&&!bit b 1&&!bit c 1) +
     4*b2n (bit a 2&&!bit b 2&&!bit c 2):=by ring
 rw [heq2,h2.2.1,h2.2.2.1,h2.2.2.2]
private lemma hss {ew forb: Nat} (h7: bit ew 7=false) (hd: d10 ew forb=true)
   (s0 s1 s2 s3 s4: Bool) :
   let e0:=degW ew 0;let e1:=degW ew 1;let e2:=degW ew 2;let e3:=degW ew 3;let e4:=degW ew 4
   let cntS:=b2n s0+b2n s1+b2n s2+b2n s3+b2n s4
   let freeInS :=
     b2n (s0&&s1&&!bit forb 0)+b2n (s0&&s2&&!bit forb 1) +
     b2n (s0&&s3&&!bit forb 2)+b2n (s0&&s4&&!bit forb 3) +
     b2n (s1&&s2&&!bit forb 4)+b2n (s1&&s3&&!bit forb 5) +
     b2n (s1&&s4&&!bit forb 6)+b2n (s2&&s4&&!bit forb 8) +
     b2n (s3&&s4&&!bit forb 9)
   10*cntS - 2*freeInS <=
     (if s0 then 10 - e0 else e0)+(if s1 then 10 - e1 else e1) +
     (if s2 then 10 - e2 else e2)+(if s3 then 10 - e3 else e3)+(if s4 then 10 - e4 else e4):=by
 rw [d10_iff] at hd
 have he (k: Nat) (hk: k<10): b2n (bit ew k)<=b2n (!bit forb k):=by
   have:=hd k hk;cases h1: bit ew k <;> cases h2: bit forb k <;> simp_all [b2n]
 have h0:=he 0 (by omega);have h1:=he 1 (by omega);have h2:=he 2 (by omega)
 have h3:=he 3 (by omega);have h4:=he 4 (by omega);have h5:=he 5 (by omega)
 have h6:=he 6 (by omega);have h8:=he 8 (by omega);have h9:=he 9 (by omega)
 have hb (x: Bool): b2n x<=1:=by cases x <;> decide
 have ha0:=hb (bit ew 0);have ha1:=hb (bit ew 1);have ha2:=hb (bit ew 2);have ha3:=hb (bit ew 3)
 have ha4:=hb (bit ew 4);have ha5:=hb (bit ew 5);have ha6:=hb (bit ew 6)
 have ha8:=hb (bit ew 8);have ha9:=hb (bit ew 9)
 have hd0: degW ew 0=b2n (bit ew 0)+b2n (bit ew 1)+b2n (bit ew 2)+b2n (bit ew 3):=rfl
 have hd1: degW ew 1=b2n (bit ew 0)+b2n (bit ew 4)+b2n (bit ew 5)+b2n (bit ew 6):=rfl
 have hd2: degW ew 2=b2n (bit ew 1)+b2n (bit ew 4)+b2n (bit ew 7)+b2n (bit ew 8):=rfl
 have hd3: degW ew 3=b2n (bit ew 2)+b2n (bit ew 5)+b2n (bit ew 7)+b2n (bit ew 9):=rfl
 have hd4: degW ew 4=b2n (bit ew 3)+b2n (bit ew 6)+b2n (bit ew 8)+b2n (bit ew 9):=rfl
 dsimp only
 rw [hd0,hd1,hd2,hd3,hd4,h7]
 have hbf: b2n false=0:=rfl
 rw [hbf]
 have hite (b c: Bool): b2n (b&&c)=if b then b2n c else 0:=by cases b <;> simp [b2n]
 rw [hite (s0&&s1),hite (s0&&s2),hite (s0&&s3),hite (s0&&s4),hite (s1&&s2),
     hite (s1&&s3),hite (s1&&s4),hite (s2&&s4),hite (s3&&s4)]
 have hedge (su sv: Bool) (a f: Nat) (haf: a<=f) :
     (if su then a else 0)+(if sv then a else 0) <=
     (if su then 0 else a)+(if sv then 0 else a)+2*(if su&&sv then f else 0):=by
   cases su <;> cases sv <;> simp <;> omega
 have hv (s: Bool) (x0 x1 x2 x3: Nat) (hx: x0+x1+x2+x3<=10) :
     10*b2n s+(if s then 0 else x0)+(if s then 0 else x1)+(if s then 0 else x2)+(if s then 0 else x3) =
     (if s then 10 - (x0+x1+x2+x3) else x0+x1+x2+x3) +
     (if s then x0 else 0)+(if s then x1 else 0)+(if s then x2 else 0)+(if s then x3 else 0):=by
   cases s <;> simp [b2n] <;> omega
 have e01:=hedge s0 s1 _ _ h0;have e02:=hedge s0 s2 _ _ h1;have e03:=hedge s0 s3 _ _ h2
 have e04:=hedge s0 s4 _ _ h3;have e12:=hedge s1 s2 _ _ h4;have e13:=hedge s1 s3 _ _ h5
 have e14:=hedge s1 s4 _ _ h6;have e24:=hedge s2 s4 _ _ h8;have e34:=hedge s3 s4 _ _ h9
 have v0:=hv s0 (b2n (bit ew 0)) (b2n (bit ew 1)) (b2n (bit ew 2)) (b2n (bit ew 3)) (by omega)
 have v1:=hv s1 (b2n (bit ew 0)) (b2n (bit ew 4)) (b2n (bit ew 5)) (b2n (bit ew 6)) (by omega)
 have v2:=hv s2 (b2n (bit ew 1)) (b2n (bit ew 4)) 0 (b2n (bit ew 8)) (by omega)
 have v3:=hv s3 (b2n (bit ew 2)) (b2n (bit ew 5)) 0 (b2n (bit ew 9)) (by omega)
 have v4:=hv s4 (b2n (bit ew 3)) (b2n (bit ew 6)) (b2n (bit ew 8)) (b2n (bit ew 9)) (by omega)
 have hsum: ∀ (a b c: Nat),a<=b+c->a - c<=b:=fun _ _ _ h=>by omega
 apply hsum
 simp only [ite_self] at v2 v3
 omega
private lemma a_hcomb (f a b c e01 s234 t01 t234: Nat)
   (hA: 10*(1+1+a+b+c) - 2*f<=e01+s234)
   (hB: e01 - 4<=t01) (hC: s234<=t234) :
   16+(10*a+10*b+10*c) - 2*f<=t01+t234:=by omega
private lemma a_hru (sLo r0' nw0 r1' nw1 r2' nw2 r3' nw3 r4' nw4 b0 b1 b2 b3 b4 p2 p3 p4 tM: Nat)
   (h1: sLo<=(r0'+nw0)+(r1'+nw1)+(r2'+nw2)+(r3'+nw3)+(r4'+nw4))
   (h2: 39+tM+((r0'+b0+4+nw0)+(r1'+b1+4+nw1) +
     (r2'+b2+p2+nw2)+(r3'+b3+p3+nw3)+(r4'+b4+p4+nw4))<=100) :
   39+tM+(sLo+(b0+4)+(b1+4)+b2+b3+b4+(p2+p3+p4))<=100:=by omega
private lemma a_huHi (tdw p r: Nat) (hr: (if 0<p then 5 else 0)<=r) :
   min 7 ((11 - r+(min (if r==6||0<p then 8 else 9) (11 - 2*tdw) - r)) / 2) <=
   min 7 ((11 - (if decide (0<p) then 5 else 0) +
     (min (if decide (0<p) then 8 else 9) (11 - 2*tdw) - (if decide (0<p) then 5 else 0))) / 2):=by
 by_cases hp: 0<p
 · simp only [hp,↓reduceIte,decide_true,Bool.or_true] at hr ⊢;omega
 · simp only [hp,↓reduceIte,decide_false,Bool.false_eq_true,Bool.or_false] at hr ⊢
   cases h6: (r==6)
   · simp only [Bool.false_eq_true,↓reduceIte];omega
   · simp only [↓reduceIte];omega
private lemma a_min_le (a b c: Nat) (h: b<=c): min a b<=min a c:=by omega
private lemma a_hrm (p r e: Nat) (hr: (if 0<p then 5 else e)<=r): (if 0<p then 5 else 0)<=r:=by
 by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hrmd (p r e: Nat) (hr: (if 0<p then 5 else e)<=r): (if decide (0<p) then 5 else 0)<=r:=by
 by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hry (p u1 u2 w: Nat) (hu: u1<=u2) :
   (if 3+p<=u1 then min 2 w else 0)<=(if 3+p<=u2 then 2 else 0):=by
 split_ifs <;> omega
private lemma a_hsp (P pdLo pdHi ryLo ryHi: Nat) (hpd: pdLo<=pdHi) (hry: ryLo<=ryHi) (hry8: ryHi<=8) :
   14+pdLo+2*(8 - ryHi)+(max (P+2) (4+4*((8 - ryHi+1) / 2)+(8 - ryHi)) - P) <=
   14+pdHi+2*(8 - ryLo)+(max (P+2) (4+4*((8 - ryLo+1) / 2)+(8 - ryLo)) - P):=by omega
private lemma a_hna (a r1 r2: Nat) (h: r1<=r2): max 1 (a+r1 - 11)<=max 1 (a+r2 - 11):=by omega
private lemma a_hpd (s1 a1 a2 b1 b2 q2 q3 q4 r2' r3' r4' nw2 nw3 nw4 r0' r1' nw0 nw1: Nat)
   (hs: s1<=(r0'+nw0)+(r1'+nw1)+(r2'+nw2)+(r3'+nw3)+(r4'+nw4))
   (ha: a1<=a2) (hb: b1<=b2) :
   s1+a1+b1+2*(q2+q3+q4) <=
   (r0'+a2+nw0)+(r1'+b2+nw1)+(r2'+q2+nw2+q2)+(r3'+q3+nw3+q3)+(r4'+q4+nw4+q4):=by omega
private lemma a_hhb2 (a1 a2 b1 b2 c: Nat) (h1: a1<=a2) (h2: b1<=b2) :
   a1+2*b1+c<=a2+2*b2+c:=by omega
private lemma a_hR (P spLo spHi m0 m1 m2 m3 m4 mtHi: Nat) (hsp: spLo<=spHi) (hmt: m0+m1+m2+m3+m4<=mtHi) :
   min (min 13 ((126 - spHi) / 6) - 3) (min ((22 - P+m0+m1+m2+m3+m4) / 3) 12) <=
   min (min 13 ((126 - spLo) / 6) - 3) (min ((22 - P+mtHi) / 3) 12):=by omega
private lemma a_hfin (c n1 n2 t1 t2: Nat) (h1: n1<=n2) (h2: t1<=t2) (h3: c+n2+1+t2<=15) :
   c+n1+1+t1<=15:=by omega
private lemma a_hst0 (e fd: Nat) (h: e<=fd): 4+(4 - fd)<=max 4 e+(max 4 e - e):=by omega
private lemma a_hst0b (e fd: Nat) (h: e<=fd): 4 - fd<=max 4 e - e:=by omega
private lemma a_hst (p r e fd: Nat) (h: e<=fd) (hr: (if 0<p then 5 else e)<=r) :
   (if decide (0<p) then 5 else 0)+(if decide (0<p) then 5 - fd else 0)<=r+(r - e):=by
 by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hstb (p r e fd: Nat) (h: e<=fd) (hr: (if 0<p then 5 else e)<=r) :
   (if decide (0<p) then 5 - fd else 0)<=r - e:=by
 by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
private lemma a_hlin5 (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4: Nat)
   (h0: x0+y0<=z0) (h1: x1+y1<=z1) (h2: x2+y2<=z2) (h3: x3+y3<=z3) (h4: x4+y4<=z4) :
   (x0+x1)+x2+x3+x4+(y0+y1+y2+y3+y4)<=z0+z1+z2+z3+z4:=by omega
private lemma a_ite2 (P: Prop) [Decidable P]: (if P then 2 else 0)<=2:=by split_ifs <;> omega
private lemma cny2s (hDp : DpB13Ok) {m0 m1 ew p2 p3 p4 r2 r3 r4: Nat}
   (hm0: m0<=31) (hm1: m1<=31) (hm1b1: bit m1 1=false) (_h152: pop5 (and5 m1 12)<=1)
   (hm1p: pop5 m1<=4) (hord: pop5 m0<=pop5 m1) (hov: pop5 (and5 m0 m1)<=1)
   (h7: bit ew 7=false)
   (hdisj: d10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))=true)
   (hp2: p2<=mp0 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (degW ew 2) 0)
   (hp3: p3<=mp0 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (degW ew 3) 0)
   (hp4: p4<=mp0 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (degW ew 4) 0)
   (hr2: (if 0<p2 then 5 else degW ew 2)<=r2)
   (hr3: (if 0<p3 then 5 else degW ew 3)<=r3)
   (hr4: (if 0<p4 then 5 else degW ew 4)<=r4)
   (hleaf: cln2 m0 m1 ew p2 p3 p4 (max 4 (degW ew 0)) (max 4 (degW ew 1)) r2 r3 r4=true) :
   cny2 m0=true:=by
 have hfd:=degW_le_fD hdisj
 have hP16: p2+p3+p4<=16:=by
   have hle4 (a b c d: Nat): mp0 a b c d<=4:=by unfold mp0;dsimp only;split_ifs <;> omega
   have h2:=hle4 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (degW ew 2) 0
   have h3:=hle4 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (degW ew 3) 0
   have h4:=hle4 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (degW ew 4) 0
   exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_trans hp2 h2) (Nat.le_trans hp3 h3)) (Nat.le_trans hp4 h4)) (by decide)
 have hc2B6: c2 (3 - pop5 m0)+c2 (3 - pop5 m1)<=6:=by
   have hc (n: Nat) (hn: n<=3): c2 n<=3:=by unfold c2;match n with | 0|1|2|3=>decide | n+4=>omega
   exact Nat.add_le_add (hc (3 - pop5 m0) (Nat.sub_le _ _)) (hc (3 - pop5 m1) (Nat.sub_le _ _))
 have hhs:=hss h7 hdisj true true (decide (0<p2)) (decide (0<p3)) (decide (0<p4))
 dsimp only at hhs
 have _h111 :
     (if decide (0<p2) then 10 - degW ew 2 else degW ew 2) +
     (if decide (0<p3) then 10 - degW ew 3 else degW ew 3) +
     (if decide (0<p4) then 10 - degW ew 4 else degW ew 4) <=
     (r2+(r2 - degW ew 2))+(r3+(r3 - degW ew 3))+(r4+(r4 - degW ew 4)):=by
   have hstep (p r e: Nat) (hr: (if 0<p then 5 else e)<=r) :
       (if decide (0<p) then 10 - e else e)<=r+(r - e):=by
     by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
   exact Nat.add_le_add (Nat.add_le_add (hstep p2 r2 _ hr2) (hstep p3 r3 _ hr3)) (hstep p4 r4 _ hr4)
 have hsr01 :
     (10 - degW ew 0)+(10 - degW ew 1) - 4 <=
     (max 4 (degW ew 0)+(max 4 (degW ew 0) - degW ew 0)) +
     (max 4 (degW ew 1)+(max 4 (degW ew 1) - degW ew 1)):=by
   have h1 (e0 e1: Nat): (10 - e0)+(10 - e1) - 4<=(max 4 e0+(max 4 e0 - e0))+(max 4 e1+(max 4 e1 - e1)):=by omega
   exact h1 _ _
 have _h174 :
     max (16+2*((if decide (0<p2) then 5 else 0)+(if decide (0<p3) then 5 else 0)+(if decide (0<p4) then 5 else 0)) -
          2*(b2n (!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
               b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
               b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 2) +
               b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 3) +
               b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 4) +
               b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 5) +
               b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 6) +
                b2n (decide (0<p2)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 8) +
                b2n (decide (0<p3)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 9)))
         (8+(if decide (0<p2) then 5 else 0)+(if decide (0<p3) then 5 else 0)+(if decide (0<p4) then 5 else 0) +
          ((4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
           (4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
           (if decide (0<p2) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 2 else 0) +
           (if decide (0<p3) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 3 else 0) +
           (if decide (0<p4) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 4 else 0))) <=
     (max 4 (degW ew 0)+(max 4 (degW ew 0) - degW ew 0)) +
     (max 4 (degW ew 1)+(max 4 (degW ew 1) - degW ew 1)) +
     (r2+(r2 - degW ew 2))+(r3+(r3 - degW ew 3))+(r4+(r4 - degW ew 4)):=by
   have h1 :
       16+2*((if decide (0<p2) then 5 else 0)+(if decide (0<p3) then 5 else 0)+(if decide (0<p4) then 5 else 0)) -
       2*(b2n (!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
            b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
            b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 2) +
            b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 3) +
            b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 4) +
            b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 5) +
            b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 6) +
             b2n (decide (0<p2)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 8) +
             b2n (decide (0<p3)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 9)) <=
       (max 4 (degW ew 0)+(max 4 (degW ew 0) - degW ew 0)) +
       (max 4 (degW ew 1)+(max 4 (degW ew 1) - degW ew 1)) +
       (r2+(r2 - degW ew 2))+(r3+(r3 - degW ew 3))+(r4+(r4 - degW ew 4)):=by
     have hbt: b2n true=1:=rfl
     have h5 (b: Bool): (if b then 5 else 0)=5*b2n b:=by cases b <;> decide
     simp only [Bool.true_and,↓reduceIte,hbt] at hhs
     rw [h5 (decide (0<p2)),h5 (decide (0<p3)),h5 (decide (0<p4))]
     have hmul (x y z: Nat): 16+2*(5*x+5*y+5*z)=16+(10*x+10*y+10*z):=by omega
     rw [hmul]
     have hhs': 10*(1+1+b2n (decide (0<p2))+b2n (decide (0<p3))+b2n (decide (0<p4))) -
         2*(b2n (!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
              b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
              b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 2) +
              b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 3) +
              b2n (decide (0<p2)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 4) +
              b2n (decide (0<p3)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 5) +
              b2n (decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 6) +
             b2n (decide (0<p2)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 8) +
             b2n (decide (0<p3)&&decide (0<p4)&&!bit (or10 (mF 12) (or10 (mF m0) (mF m1))) 9)) <=
         ((10 - degW ew 0)+(10 - degW ew 1)) +
         ((if decide (0<p2) then 10 - degW ew 2 else degW ew 2)+(if decide (0<p3) then 10 - degW ew 3 else degW ew 3)+(if decide (0<p4) then 10 - degW ew 4 else degW ew 4)):=by
       simpa only [Nat.add_assoc] using hhs
     have hres:=a_hcomb _ (b2n (decide (0<p2))) (b2n (decide (0<p3))) (b2n (decide (0<p4)))
       ((10 - degW ew 0)+(10 - degW ew 1))
       ((if decide (0<p2) then 10 - degW ew 2 else degW ew 2)+(if decide (0<p3) then 10 - degW ew 3 else degW ew 3)+(if decide (0<p4) then 10 - degW ew 4 else degW ew 4))
       ((max 4 (degW ew 0)+(max 4 (degW ew 0) - degW ew 0))+(max 4 (degW ew 1)+(max 4 (degW ew 1) - degW ew 1)))
       ((r2+(r2 - degW ew 2))+(r3+(r3 - degW ew 3))+(r4+(r4 - degW ew 4)))
       hhs' hsr01 _h111
     simpa only [Nat.add_assoc] using hres
   have h2 :
       8+(if decide (0<p2) then 5 else 0)+(if decide (0<p3) then 5 else 0)+(if decide (0<p4) then 5 else 0) +
       ((4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
        (4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
        (if decide (0<p2) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 2 else 0) +
        (if decide (0<p3) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 3 else 0) +
        (if decide (0<p4) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 4 else 0)) <=
       (max 4 (degW ew 0)+(max 4 (degW ew 0) - degW ew 0)) +
       (max 4 (degW ew 1)+(max 4 (degW ew 1) - degW ew 1)) +
       (r2+(r2 - degW ew 2))+(r3+(r3 - degW ew 3))+(r4+(r4 - degW ew 4)) :=
     a_hlin5 4 4 _ _ _ _ _ _ _ _ _ _ _ _ _
       (a_hst0 _ _ hfd.1) (a_hst0 _ _ hfd.2.1)
       (a_hst p2 r2 _ _ hfd.2.2.1 hr2) (a_hst p3 r3 _ _ hfd.2.2.2.1 hr3) (a_hst p4 r4 _ _ hfd.2.2.2.2 hr4)
   exact Nat.max_le.mpr ⟨h1,h2⟩
 clear hhs _h111 hsr01
 unfold cln2 at hleaf
 dsimp only at hleaf
 rw [if_neg (by simp only [Nat.not_lt];exact hc2B6)] at hleaf
 have _h176: 39+(3 - pop5 m0+(3 - pop5 m1)) +
     ((max 4 (degW ew 0)+(1+b2n (bit m1 0))+4+(max 4 (degW ew 0) - degW ew 0)) +
      (max 4 (degW ew 1)+(1+b2n (bit m0 1))+4+(max 4 (degW ew 1) - degW ew 1)) +
      (r2+(1+b2n (bit m0 2)+b2n (bit m1 2))+p2+(r2 - degW ew 2)) +
      (r3+(1+b2n (bit m0 3)+b2n (bit m1 3))+p3+(r3 - degW ew 3)) +
      (r4+(b2n (bit m0 4)+b2n (bit m1 4))+p4+(r4 - degW ew 4)))<=100:=by
   by_contra hgt
   rw [if_pos (Nat.lt_of_not_ge hgt)] at hleaf;exact Bool.false_ne_true hleaf
 rw [if_neg (by simp only [Nat.not_lt];exact _h176)] at hleaf
 have _h100 :
     (14 +
     ((max 4 (degW ew 0)+max 1 (2*(1+b2n (bit m1 0)+4)+max 4 (degW ew 0) - 11)+(max 4 (degW ew 0) - degW ew 0)) +
      (max 4 (degW ew 1)+max 1 (2*(1+b2n (bit m0 1)+4)+max 4 (degW ew 1) - 11)+(max 4 (degW ew 1) - degW ew 1)) +
      (r2+p2+(r2 - degW ew 2)+p2)+(r3+p3+(r3 - degW ew 3)+p3)+(r4+p4+(r4 - degW ew 4)+p4)) +
     2*(8 - ((if 3+p2<=min 7 ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
               (if 3+p3<=min 7 ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
               (if 3+p4<=min 7 ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0))) +
     (max (p2+p3+p4+2) (4+4*((8 - ((if 3+p2<=min 7 ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
               (if 3+p3<=min 7 ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
               (if 3+p4<=min 7 ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0))+1) / 2) +
       (8 - ((if 3+p2<=min 7 ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
             (if 3+p3<=min 7 ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
             (if 3+p4<=min 7 ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0)))) - (p2+p3+p4))<=72) /\
     (((max 4 (degW ew 0) - degW ew 0)+(max 4 (degW ew 1) - degW ew 1)+(r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4)) +
       2*(8 - ((if 3+p2<=min 7 ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2) then min 2 (r2 - degW ew 2) else 0) +
                 (if 3+p3<=min 7 ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2) then min 2 (r3 - degW ew 3) else 0) +
                 (if 3+p4<=min 7 ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2) then min 2 (r4 - degW ew 4) else 0))) +
       2*(3 - pop5 m0+(3 - pop5 m1))<=14+(p2+p3+p4)):=by
   have hnot: ¬((_||_)=true):=fun hpos=>by rw [if_pos hpos] at hleaf;exact Bool.false_ne_true hleaf
   exact ⟨Nat.le_of_not_lt fun h=>hnot (Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h))),
          Nat.le_of_not_lt fun h=>hnot (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))⟩
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h1 | h2
   · exact Nat.not_lt.mpr _h100.1 (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr _h100.2 (of_decide_eq_true h2))] at hleaf
 have hleaf':=(Bool.and_eq_true _ _).mp (of_decide_eq_true hleaf)
 have hleaf1: 4<=_:=of_decide_eq_true hleaf'.1
 have hleaf2: _<=15:=of_decide_eq_true hleaf'.2
 unfold cny2
 refine aR_eq_true (Nat.zero_le _) hm1 ?_
 have hc1: (bit m1 1||1<pop5 (and5 m1 12)||4<pop5 m1||pop5 m1<pop5 m0||1<pop5 (and5 m0 m1))=false:=by
   simp [hm1b1];exact ⟨⟨⟨_h152,hm1p⟩,hord⟩,hov⟩
 rw [if_neg (by simp [hc1]),if_neg (by simp only [Nat.not_lt];exact hc2B6)]
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp2 (mp0_le_mpr _ _ _ _ _ hfd.2.2.1)) ?_
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp3 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.1)) ?_
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp4 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.2)) ?_
 rw [if_neg (by simp only [Nat.not_lt];exact hP16)]
 have _h25 :
     (4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 0) +
     (4 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 1) +
     (if decide (0<p2) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 2 else 0) +
     (if decide (0<p3) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 3 else 0) +
     (if decide (0<p4) then 5 - fD (or10 (mF 12) (or10 (mF m0) (mF m1))) 4 else 0) <=
     (max 4 (degW ew 0) - degW ew 0)+(max 4 (degW ew 1) - degW ew 1) +
     (r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4) :=
   Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
     (a_hst0b _ _ hfd.1) (a_hst0b _ _ hfd.2.1)) (a_hstb p2 r2 _ _ hfd.2.2.1 hr2))
     (a_hstb p3 r3 _ _ hfd.2.2.2.1 hr3)) (a_hstb p4 r4 _ _ hfd.2.2.2.2 hr4)
 rw [if_neg (by simp only [Nat.not_lt];exact a_hru _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _h174 _h176)]
 have hu2:=a_huHi (1+b2n (bit m0 2)+b2n (bit m1 2)) p2 r2 (a_hrm p2 r2 _ hr2)
 have hu3:=a_huHi (1+b2n (bit m0 3)+b2n (bit m1 3)) p3 r3 (a_hrm p3 r3 _ hr3)
 have hu4:=a_huHi (b2n (bit m0 4)+b2n (bit m1 4)) p4 r4 (a_hrm p4 r4 _ hr4)
 have hmaxRY:=Nat.add_le_add (Nat.add_le_add (a_hry p2 _ _ (r2 - degW ew 2) hu2) (a_hry p3 _ _ (r3 - degW ew 3) hu3)) (a_hry p4 _ _ (r4 - degW ew 4) hu4)
 have hna0:=a_hna (2*(1+b2n (bit m1 0)+4)) 4 (max 4 (degW ew 0)) (Nat.le_max_left _ _)
 have hna1:=a_hna (2*(1+b2n (bit m0 1)+4)) 4 (max 4 (degW ew 1)) (Nat.le_max_left _ _)
 have hpd_le:=a_hpd _ _ _ _ _ p2 p3 p4 r2 r3 r4 (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
   (max 4 (degW ew 0)) (max 4 (degW ew 1)) (max 4 (degW ew 0) - degW ew 0) (max 4 (degW ew 1) - degW ew 1)
   _h174 hna0 hna1
 have hryHi8 :
     (if 3+p2<=min 7 ((11 - (if decide (0<p2) then 5 else 0)+(min (if decide (0<p2) then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - (if decide (0<p2) then 5 else 0))) / 2) then 2 else 0) +
     (if 3+p3<=min 7 ((11 - (if decide (0<p3) then 5 else 0)+(min (if decide (0<p3) then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - (if decide (0<p3) then 5 else 0))) / 2) then 2 else 0) +
     (if 3+p4<=min 7 ((11 - (if decide (0<p4) then 5 else 0)+(min (if decide (0<p4) then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - (if decide (0<p4) then 5 else 0))) / 2) then 2 else 0)<=8 :=
   Nat.le_trans (Nat.add_le_add (Nat.add_le_add (a_ite2 _) (a_ite2 _)) (a_ite2 _)) (by decide)
 have hsp_ok:=a_hsp (p2+p3+p4) _ _ _ _ hpd_le hmaxRY hryHi8
 have _h149:=Nat.sub_le_sub_left hmaxRY 8
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h1 | h2
   · exact Nat.not_lt.mpr (Nat.le_trans hsp_ok _h100.1) (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr (Nat.le_trans (a_hhb2 _ _ _ _ _ _h25 _h149) _h100.2) (of_decide_eq_true h2))]
 have hd_sub (a b c d e: Nat) (h: a<=b): (c - b - d - e) / 2<=(c - a - d - e) / 2 :=
   Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h c) d) e)
 have _h135 (a b c d e f: Nat) (h: a<=b): (c - b - d - e - f) / 2<=(c - a - d - e - f) / 2 :=
   Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left h c) d) e) f)
 have hmt_le:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
   (a_min_le 4 _ _ (hd_sub 4 (max 4 (degW ew 0)) 11 (1+b2n (bit m1 0)) (b2n (bit m1 0)) (Nat.le_max_left _ _)))
   (a_min_le 4 _ _ (hd_sub 4 (max 4 (degW ew 1)) 11 (1+b2n (bit m0 1)) (b2n (bit m0 1)) (Nat.le_max_left _ _))))
   (a_min_le (4 - p2) _ _ (_h135 _ r2 11 (1+b2n (bit m0 2)+b2n (bit m1 2)) (1+b2n (bit m0 2)+b2n (bit m1 2)) p2 (a_hrmd p2 r2 _ hr2))))
   (a_min_le (4 - p3) _ _ (_h135 _ r3 11 (1+b2n (bit m0 3)+b2n (bit m1 3)) (1+b2n (bit m0 3)+b2n (bit m1 3)) p3 (a_hrmd p3 r3 _ hr3))))
   (a_min_le (4 - p4) _ _ (_h135 _ r4 11 (b2n (bit m0 4)+b2n (bit m1 4)) (b2n (bit m0 4)+b2n (bit m1 4)) p4 (a_hrmd p4 r4 _ hr4)))
 have hR_ok:=a_hR (p2+p3+p4) _ _ _ _ _ _ _ _ hsp_ok hmt_le
 have htbl:=tea hDp hP16 hR_ok (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))
 dsimp only
 exact decide_eq_true ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (Nat.le_trans hleaf1 hR_ok),
   decide_eq_true (a_hfin _ _ _ _ _ _h149 htbl hleaf2)⟩)
private lemma bool_not_false {b: Bool} (h: (!b)=false): b=true:=by cases b <;> simp_all
private lemma sub3_pop3 {a b: Nat} (h: sub3 a b=true): pop3 a<=pop3 b:=by
 unfold sub3 at h;unfold pop3
 have aux (x y: Bool) (hxy: (!x||y)=true): b2n x<=b2n y:=by
   cases x <;> cases y <;> simp_all [b2n]
 simp only [Bool.and_eq_true] at h
 have h0:=aux _ _ h.1.1;have h1:=aux _ _ h.1.2;have h2:=aux _ _ h.2
 omega
private lemma pop3_le_3 (a: Nat): pop3 a<=3:=by
 unfold pop3
 have h (x: Bool): b2n x<=1:=by cases x <;> decide
 have h0:=h (bit a 0);have h1:=h (bit a 1);have h2:=h (bit a 2);omega
private lemma degW_le_4 (ew k: Nat): degW ew k<=4:=by
 have hb (b: Bool): b2n b<=1:=by cases b <;> decide
 have h0:=hb (bit ew 0);have h1:=hb (bit ew 1);have h2:=hb (bit ew 2);have h3:=hb (bit ew 3)
 have h4:=hb (bit ew 4);have h5:=hb (bit ew 5);have h6:=hb (bit ew 6);have h7:=hb (bit ew 7)
 have h8:=hb (bit ew 8);have h9:=hb (bit ew 9)
 unfold degW
 split <;> omega
private lemma c2_mono {a b: Nat} (h: a<=b): c2 a<=c2 b:=by
 unfold c2
 exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
private lemma e_bm_le (b: Bool) (tMin t r e: Nat)
   (ht: tMin<=t) (hi: (if b then 6 else 0)<=r) :
   (if b then 6 else tMin)<=max r (t+e):=by
 cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at hi ⊢
 · exact Nat.le_trans (Nat.le_trans ht (Nat.le_add_right _ _)) (Nat.le_max_right _ _)
 · exact Nat.le_trans hi (Nat.le_max_left _ _)
private lemma e_dpv_ge (hDp : DpB13Ok) (mc2: Bool) (P R: Nat) (hP: P<=16) (hR: R<=12) :
   tbl4_3 P R <= if mc2=true then tbl4_2 P (min R 8) else tbl4_3 P R:=by
 cases mc2
 · simp
 · simp only [↓reduceIte]
   exact t3l2 hDp hP (Nat.min_le_right _ _) (Nat.min_le_left _ _) hR
private lemma e_hhb (bm0 bm1: Bool) (eRYW P t0 t1 tM0 tM1 e0 e1 e2 req0 req1 c2': Nat)
   (he: eRYW<=12+P) (ht0: tM0<=t0) (ht1: tM1<=t1)
   (hr0: (if bm0 then 6 else 0)<=req0) (hr1: (if bm1 then 6 else 0)<=req1)
   (h: t0+t1+e0+e1+e2+(max req0 (t0+e0)+max req1 (t1+e1)+c2')<=12+P - eRYW) :
   eRYW+(tM0+tM1)+((if bm0 then 6 else tM0)+(if bm1 then 6 else tM1))<=12+P:=by
 cases bm0 <;> cases bm1 <;> simp at hr0 hr1 ⊢ <;> omega
private lemma e_h15 (hDp : DpB13Ok) (mc2: Bool) (a0 a1 b0 b1 ex P R: Nat)
   (h0: a0<=b0) (h1: a1<=b1) (hP: P<=16) (hR: R<=12)
   (hs: b0+b1+ex+(if mc2=true then tbl4_2 P (min R 8) else tbl4_3 P R)<=15) :
   a0+a1+tbl4_3 P R<=15:=by
 have hd: tbl4_3 P R <= if mc2=true then tbl4_2 P (min R 8) else tbl4_3 P R:=by
   cases mc2
   · simp
   · simp only [↓reduceIte]
     exact t3l2 hDp hP (Nat.min_le_right _ _) (Nat.min_le_left _ _) hR
 omega
private lemma e_hsp_gen (spV exV rMV: Nat) (h1: spV<=72)
   (h2: 3+exV<=min 13 ((126 - spV) / 6))
   (h3: rMV<=min 13 ((126 - spV) / 6) - 3 - exV) :
   3+exV+rMV<=13/\spV<=min 72 (126 - 6*(3+exV+rMV)):=by omega
private lemma e_req_init (u0 u1 u2 u3 u4 c init a0 a1 a2 a3 a4: Nat) :
   init<=(let r:=if !bit u0 c then max init a0 else init
           let r:=if !bit u1 c then max r a1 else r
           let r:=if !bit u2 c then max r a2 else r
           let r:=if !bit u3 c then max r a3 else r
           if !bit u4 c then max r a4 else r):=by
 have hstep (b: Bool) (x y: Nat): x <= if b then max x y else x:=by cases b <;> simp
 exact Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (Nat.le_trans (hstep _ _ _) (hstep _ _ _))))
private lemma e_sub_le (e P t c: Nat) (h: e+t+c<=12+P): t+c<=12+P - e:=by omega
private lemma e_ru_chain (tM r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 b0 b1 b2 b3 b4 u0 u1 u2 u3 u4: Nat)
   (h0: b0<=u0) (h1: b1<=u1) (h2: b2<=u2) (h3: b3<=u3) (h4: b4<=u4)
   (h100: 39+tM+(r0+u0+p0+nw0)+(r1+u1+p1+nw1)+(r2+u2+p2+nw2) +
           (r3+u3+p3+nw3)+(r4+u4+p4+nw4)<=100) :
   let ruBase:=39+tM+(r0+b0+p0+nw0)+(r1+b1+p1+nw1) +
                 (r2+b2+p2+nw2)+(r3+b3+p3+nw3)+(r4+b4+p4+nw4)
   let ru0:=ruBase+(u0 - b0)
   let ru1:=ru0+(u1 - b1)
   let ru2:=ru1+(u2 - b2)
   let ru3:=ru2+(u3 - b3)
   let ru4:=ru3+(u4 - b4)
   ruBase<=100/\ru0<=100/\ru1<=100/\ru2<=100/\ru3<=100/\ru4<=100:=by
 dsimp only;omega
private lemma e_sp_chain (r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 nw0 nw1 nw2 nw3 nw4 na0b na1b na0 na1 na2 na3 na4: Nat)
   (h0a: 1+p0<=na0b) (h0b: na0b<=na0) (h1a: 1+p1<=na1b) (h1b: na1b<=na1)
   (h2: p2<=na2) (h3: p3<=na3) (h4: p4<=na4) :
   let pdA:=(r0+1+p0+nw0+p0)+(r1+1+p1+nw1+p1) +
              (r2+p2+nw2+p2)+(r3+p3+nw3+p3)+(r4+p4+nw4+p4)
   let spBm:=14+pdA+(na0b - (1+p0))+(na1b - (1+p1))
   let pdU0:=14+pdA+(na0 - (1+p0))
   let pdU1:=pdU0+(na1 - (1+p1))
   let pdU2:=pdU1+(na2 - p2)
   let pdU3:=pdU2+(na3 - p3)
   let sp:=14+(r0+na0+nw0+p0)+(r1+na1+nw1+p1) +
             (r2+na2+nw2+p2)+(r3+na3+nw3+p3)+(r4+na4+nw4+p4)
   14+pdA<=spBm/\spBm<=pdU1/\pdU0<=sp/\pdU1<=sp/\pdU2<=sp/\pdU3<=sp/\pdU3+(na4 - p4)=sp:=by
 dsimp only;omega
private lemma e_maxSp_mono (a b rMin: Nat) (h: a<=b) :
   min 72 (126 - 6*(3+b+rMin))<=min 72 (126 - 6*(3+a+rMin)):=by omega
private lemma e_uh_le_uHi (a b: Nat): min 7 (min a b)<=min 7 b:=by omega
private lemma e_u_le_mx (u mf uh uHi: Nat) (hu3: u<=3) (h1: u+mf<=uh) (h2: uh<=uHi) :
   u<=min 3 (uHi - mf):=by omega
private lemma e_edge_uHi (ewB: Bool) (o a uh1 uh2 uHi1 uHi2: Nat)
   (h1: uh1<=uHi1) (h2: uh2<=uHi2)
   (h: (!ewB||(o==7&&7+a<=uh1+uh2))=true) :
   (ewB&&uHi1+uHi2<7)=false/\(ewB&&o != 7)=false/\(ewB&&uh1+uh2<7+a)=false:=by
 cases ewB
 · simp
 · simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
   simp only [Bool.true_and,bne_iff_ne,decide_eq_false_iff_not,not_lt,ne_eq]
   refine ⟨by omega,?_,by omega⟩
   rw [h.1];decide
private lemma e_na_mono (a r1 r2 u1 u2: Nat) (hr: r1<=r2) (hu: u1<=u2) :
   max a (2*u1+r1 - 11)<=max a (2*u2+r2 - 11):=by omega
private lemma e_na_mono_f (a f r u1 u2: Nat) (hu: u1<=u2) :
   max a (2*u1+r - 11)<=max (a+f) (2*u2+r - 11):=by omega
private lemma e_mt_mono (P rMin p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 td0 td1 td2 td3 td4 b0 b1 b2 b3 b4 u0 u1 u2 u3 u4: Nat)
   (h0: b0<=u0) (h1: b1<=u1) (h2: b2<=u2) (h3: b3<=u3) (h4: b4<=u4)
   (hr: rMin<=(24 - P+(min (4 - p0) ((11 - r0 - u0 - td0 - p0) / 2) +
     min (4 - p1) ((11 - r1 - u1 - td1 - p1) / 2) +
     min (4 - p2) ((11 - r2 - u2 - td2 - p2) / 2) +
     min (4 - p3) ((11 - r3 - u3 - td3 - p3) / 2) +
     min (4 - p4) ((11 - r4 - u4 - td4 - p4) / 2))) / 3) :
   rMin<=(24 - P+(min (4 - p0) ((11 - r0 - b0 - td0 - p0) / 2) +
     min (4 - p1) ((11 - r1 - b1 - td1 - p1) / 2) +
     min (4 - p2) ((11 - r2 - b2 - td2 - p2) / 2) +
     min (4 - p3) ((11 - r3 - b3 - td3 - p3) / 2) +
     min (4 - p4) ((11 - r4 - b4 - td4 - p4) / 2))) / 3:=by
 have hd (c x y z w: Nat) (hxy: x<=y): (c - y - z - w) / 2<=(c - x - z - w) / 2 :=
   Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hxy c) z) w)
 have m0:=a_min_le (4 - p0) _ _ (hd (11 - r0) b0 u0 td0 p0 h0)
 have m1:=a_min_le (4 - p1) _ _ (hd (11 - r1) b1 u1 td1 p1 h1)
 have m2:=a_min_le (4 - p2) _ _ (hd (11 - r2) b2 u2 td2 p2 h2)
 have m3:=a_min_le (4 - p3) _ _ (hd (11 - r3) b3 u3 td3 p3 h3)
 have m4:=a_min_le (4 - p4) _ _ (hd (11 - r4) b4 u4 td4 p4 h4)
 exact Nat.le_trans hr (Nat.div_le_div_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3) m4) _))
private lemma e_mt_mono_r (P rMin p0 p1 p2 p3 p4 r0m r1m r2m r3m r4m r0 r1 r2 r3 r4 td0 td1 td2 td3 td4 b0 b1 b2 b3 b4: Nat)
   (h0: r0m<=r0) (h1: r1m<=r1) (h2: r2m<=r2) (h3: r3m<=r3) (h4: r4m<=r4)
   (hr: rMin<=(24 - P+(min (4 - p0) ((11 - r0 - b0 - td0 - p0) / 2) +
     min (4 - p1) ((11 - r1 - b1 - td1 - p1) / 2) +
     min (4 - p2) ((11 - r2 - b2 - td2 - p2) / 2) +
     min (4 - p3) ((11 - r3 - b3 - td3 - p3) / 2) +
     min (4 - p4) ((11 - r4 - b4 - td4 - p4) / 2))) / 3) :
   rMin<=(24 - P+(min (4 - p0) ((11 - r0m - b0 - td0 - p0) / 2) +
     min (4 - p1) ((11 - r1m - b1 - td1 - p1) / 2) +
     min (4 - p2) ((11 - r2m - b2 - td2 - p2) / 2) +
     min (4 - p3) ((11 - r3m - b3 - td3 - p3) / 2) +
     min (4 - p4) ((11 - r4m - b4 - td4 - p4) / 2))) / 3:=by
 have hd (c x y b t p: Nat) (hxy: x<=y): (c - y - b - t - p) / 2<=(c - x - b - t - p) / 2 :=
   Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left hxy c) b) t) p)
 have m0:=a_min_le (4 - p0) _ _ (hd 11 r0m r0 b0 td0 p0 h0)
 have m1:=a_min_le (4 - p1) _ _ (hd 11 r1m r1 b1 td1 p1 h1)
 have m2:=a_min_le (4 - p2) _ _ (hd 11 r2m r2 b2 td2 p2 h2)
 have m3:=a_min_le (4 - p3) _ _ (hd 11 r3m r3 b3 td3 p3 h3)
 have m4:=a_min_le (4 - p4) _ _ (hd 11 r4m r4 b4 td4 p4 h4)
 exact Nat.le_trans hr (Nat.div_le_div_right (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m0 m1) m2) m3) m4) _))
private lemma e_minExT_le (m0 m1 csz2: Nat)
   (hbadC: (!bit csz2 2&&((!bit csz2 0&&pop5 (and5 m0 12)==0)||(!bit csz2 1&&pop5 (and5 m1 12)==0)))=false) :
   (if pop5 (and5 m0 12)==0&&pop5 (and5 m1 12)==0 then 1
    else if pop5 (and5 m0 12)==0||pop5 (and5 m1 12)==0 then 1 else 0)<=pop3 csz2:=by
 unfold pop3
 cases hb0: bit csz2 0 <;> cases hb1: bit csz2 1 <;> cases hb2: bit csz2 2 <;>
   cases hm0: (pop5 (and5 m0 12)==0) <;> cases hm1: (pop5 (and5 m1 12)==0) <;>
   simp [hb0,hb1,hb2,hm0,hm1,b2n] at hbadC ⊢
private lemma e_vrW_of_vW (tdw qdw buPop e fd ba p r: Nat)
   (he: e<=fd) (hr: (if 0<p then 5 else e)<=r) (hv: vW tdw qdw buPop e ba p r=true) :
   vrW tdw qdw buPop fd ba p=true:=by
 unfold vW at hv;unfold vrW
 by_cases hp: 0<p
 · simp only [hp,↓reduceIte,decide_true,Bool.or_true,Bool.and_eq_true,decide_eq_true_eq] at hr hv ⊢
   obtain ⟨⟨⟨⟨he_r,hcap⟩,hnw⟩,hbu⟩,h11⟩:=hv
   have hc_le: min (min 9 (11 - 2*tdw - qdw)) 8<=min 8 (11 - 2*tdw - qdw):=by omega
   have hsub: 11 - r - qdw+(min 8 (min 9 (11 - 2*tdw - qdw)) - r) <=
       11 - 5 - qdw+(min 8 (11 - 2*tdw - qdw) - 5):=by omega
   have hdiv:=Nat.div_le_div_right (c:=2) hsub
   refine ⟨⟨⟨by omega,?_⟩,by omega⟩,by omega⟩
   rw [Bool.or_eq_true];exact Or.inr (decide_eq_true (by omega))
 · have hp0: p=0:=by omega
   subst hp0
   simp only [Nat.lt_irrefl,↓reduceIte,decide_false,Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at hr hv ⊢
   obtain ⟨⟨⟨⟨he_r,hcap⟩,hnw⟩,hbu⟩,h11⟩:=hv
   cases h6: (r==6) <;> simp only [h6,Bool.false_eq_true,↓reduceIte] at hcap hbu
   · have hsub: 11 - r - qdw+(min 9 (min 9 (11 - 2*tdw - qdw)) - r) <=
         11 - 0 - qdw+(min 9 (11 - 2*tdw - qdw) - 0):=by omega
     have hdiv:=Nat.div_le_div_right (c:=2) hsub
     exact ⟨⟨⟨by omega,by simp⟩,by omega⟩,by omega⟩
   · have hsub: 11 - r - qdw+(min 8 (min 9 (11 - 2*tdw - qdw)) - r) <=
         11 - 0 - qdw+(min 9 (11 - 2*tdw - qdw) - 0):=by omega
     have hdiv:=Nat.div_le_div_right (c:=2) hsub
     exact ⟨⟨⟨by omega,by simp⟩,by omega⟩,by omega⟩
private lemma e_sr_step (p r e: Nat) (hr: (if 0<p then 5 else e)<=r) :
   (if decide (0<p) then 10 - e else e)<=r+(r - e) /\
   (if decide (0<p) then 5 - e else 0)<=r - e:=by
 by_cases hp: 0<p <;> simp [hp] at hr ⊢ <;> omega
private lemma e_sr_lo_step (p e fd: Nat) (he: e<=fd) (he4: e<=4) :
   5*b2n (decide (0<p))+(if decide (0<p) then 5 - fd else 0) <=
   (if decide (0<p) then 10 - e else e) /\
   (if decide (0<p) then 5 - fd else 0)<=(if decide (0<p) then 5 - e else 0):=by
 by_cases hp: 0<p <;> simp [hp,b2n] <;> omega
private lemma e_uHi_rel (tdw qdw p r: Nat) (hr: (if 0<p then 5 else 0)<=r) :
   min (if r==6||0<p then 8 else 9) (11 - qdw - 2*tdw) - r <=
   min (if decide (0<p) then 8 else 9) (11 - qdw - 2*tdw) - (if decide (0<p) then 5 else 0) /\
   min 7 ((11 - qdw - r+(min (if r==6||0<p then 8 else 9) (11 - qdw - 2*tdw) - r)) / 2) <=
   min 7 ((11 - qdw - (if decide (0<p) then 5 else 0) +
     (min (if decide (0<p) then 8 else 9) (11 - qdw - 2*tdw) - (if decide (0<p) then 5 else 0))) / 2):=by
 by_cases hp: 0<p
 · simp only [hp,↓reduceIte,decide_true,Bool.or_true] at hr ⊢
   constructor;· omega
   have h1: 11 - qdw - r+(min 8 (11 - qdw - 2*tdw) - r) <=
       11 - qdw - 5+(min 8 (11 - qdw - 2*tdw) - 5):=by omega
   have h2:=Nat.div_le_div_right (c:=2) h1;omega
 · simp only [hp,↓reduceIte,decide_false,Bool.false_eq_true,Bool.or_false] at hr ⊢
   cases h6: (r==6) <;> simp only [h6,Bool.false_eq_true,↓reduceIte]
   · constructor;· omega
     have h1: 11 - qdw - r+(min 9 (11 - qdw - 2*tdw) - r) <=
         11 - qdw - 0+(min 9 (11 - qdw - 2*tdw) - 0):=by omega
     have h2:=Nat.div_le_div_right (c:=2) h1;omega
   · constructor;· omega
     have h1: 11 - qdw - r+(min 8 (11 - qdw - 2*tdw) - r) <=
         11 - qdw - 0+(min 9 (11 - qdw - 2*tdw) - 0):=by omega
     have h2:=Nat.div_le_div_right (c:=2) h1;omega
private lemma e_sp_ew (sr r0 nw0 r1 nw1 r2 nw2 r3 nw3 r4 nw4 p0 p1 p2 p3 p4 na0r na1r na0l na1l: Nat)
   (hsr: sr<=(r0+nw0)+(r1+nw1)+(r2+nw2)+(r3+nw3)+(r4+nw4))
   (h0: na0r<=na0l) (h1: na1r<=na1l) :
   14+sr+2+2*(p0+p1+p2+p3+p4)+((na0r - (1+p0))+(na1r - (1+p1))) <=
   14+((r0+1+p0+nw0+p0)+(r1+1+p1+nw1+p1)+(r2+p2+nw2+p2) +
         (r3+p3+nw3+p3)+(r4+p4+nw4+p4))+(na0l - (1+p0))+(na1l - (1+p1)):=by omega
private lemma e_ru_ew (tM sr r0 nw0 r1 nw1 r2 nw2 r3 nw3 r4 nw4 p0 p1 p2 p3 p4 b0 b1 b2 b3 b4: Nat)
   (hsr: sr<=(r0+nw0)+(r1+nw1)+(r2+nw2)+(r3+nw3)+(r4+nw4)) :
   39+tM+sr+(b0+b1+b2+b3+b4)+(p0+p1+p2+p3+p4) <=
   39+tM+(r0+b0+p0+nw0)+(r1+b1+p1+nw1) +
   (r2+b2+p2+nw2)+(r3+b3+p3+nw3)+(r4+b4+p4+nw4):=by omega
private lemma e_tt_le_cov (bm0 bm1: Bool) (t0 t1: Nat) (h0: t0<=6) (h1: t1<=6) :
   t0+t1<=(if bm0 then 6 else t0)+(if bm1 then 6 else t1):=by
 cases bm0 <;> cases bm1 <;> simp <;> omega
private lemma e_sum5_mul5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c0 c1 c2 c3 c4: Nat)
   (h0: 5*a0+b0<=c0) (h1: 5*a1+b1<=c1) (h2: 5*a2+b2<=c2) (h3: 5*a3+b3<=c3) (h4: 5*a4+b4<=c4) :
   5*(a0+a1+a2+a3+a4)+(b0+b1+b2+b3+b4)<=c0+c1+c2+c3+c4:=by omega
private lemma e_m0_sp_ru (sumRNw sr P tM buPopSum e1 e2 e3 e4 maxSpAll: Nat)
   (hsr: sumRNw<=sr) (he: e1<=e2)
   (hsp: 14+sr+2+2*P+(e3+e4)<=maxSpAll)
   (hru: 39+tM+sr+buPopSum+P<=100)
   (hhb: e2+tM+tM<=12+P) :
   14+(sumRNw+2+2*P)<=maxSpAll /\
   39+tM+(sumRNw+buPopSum+P)<=100 /\
   e1+2*tM<=12+P /\
   14+(sumRNw+2+2*P)+e3+e4<=maxSpAll:=by omega
private lemma cue (hDp : DpB13Ok) {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4: Nat}
   (hP16: p0+p1+p2+p3+p4<=16)
   (_h25: (r0 - degW ew 0)+(r1 - degW ew 1)+(r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4) <=
     12+(p0+p1+p2+p3+p4))
   (hu0: u0<=7) (hu1: u1<=7) (hu2: u2<=7) (hu3: u3<=7) (hu4: u4<=7)
   (hUm: cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4=true) :
   let td0:=b2n (bit m1 0);let td1:=b2n (bit m0 1)
   let td2:=1+b2n (bit m0 2)+b2n (bit m1 2)
   let td3:=1+b2n (bit m0 3)+b2n (bit m1 3)
   let td4:=b2n (bit m0 4)+b2n (bit m1 4)
   let bu0:=1+b2n (bit m1 0)*2
   let bu1:=2+b2n (bit m0 1)
   let bu2:=4+b2n (bit m0 2)+b2n (bit m1 2)*2
   let bu3:=4+b2n (bit m0 3)+b2n (bit m1 3)*2
   let bu4:=b2n (bit m0 4)+b2n (bit m1 4)*2
   let mf0:=if !bit bm 0 then 4 else p0
   let mf1:=if !bit bm 1 then 4 else p1
   let cap0:=min (if r0==6||0<p0 then 8 else 9) (11 - 2*td0)
   let cap1:=min (if r1==6||0<p1 then 8 else 9) (11 - 2*td1)
   let cap2:=min (if r2==6||0<p2 then 8 else 9) (11 - 2*td2)
   let cap3:=min (if r3==6||0<p3 then 8 else 9) (11 - 2*td3)
   let cap4:=min (if r4==6||0<p4 then 8 else 9) (11 - 2*td4)
   let ma0:=cap0 - r0;let ma1:=cap1 - r1;let ma2:=cap2 - r2;let ma3:=cap3 - r3;let ma4:=cap4 - r4
   let na0:=max (1+p0+pop3 (diff3 (diff3 u0 bu0) csz2)) (2*(pop3 u0+mf0)+r0 - 11)
   let na1:=max (1+p1+pop3 (diff3 (diff3 u1 bu1) csz2)) (2*(pop3 u1+mf1)+r1 - 11)
   let na2:=max (p2+pop3 (diff3 (diff3 u2 bu2) csz2)) (2*(pop3 u2+p2)+r2 - 11)
   let na3:=max (p3+pop3 (diff3 (diff3 u3 bu3) csz2)) (2*(pop3 u3+p3)+r3 - 11)
   let na4:=max (p4+pop3 (diff3 (diff3 u4 bu4) csz2)) (2*(pop3 u4+p4)+r4 - 11)
   let uh0:=min 7 (min (4+pop3 u0) ((11 - r0+ma0) / 2))
   let uh1:=min 7 (min (4+pop3 u1) ((11 - r1+ma1) / 2))
   let uh2:=min 7 (min (4+pop3 u2) ((11 - r2+ma2) / 2))
   let uh3:=min 7 (min (4+pop3 u3) ((11 - r3+ma3) / 2))
   let uh4:=min 7 (min (4+pop3 u4) ((11 - r4+ma4) / 2))
   let e0:=degW ew 0;let e1:=degW ew 1;let e2:=degW ew 2;let e3:=degW ew 3;let e4:=degW ew 4
   let nw0:=r0 - e0;let nw1:=r1 - e1;let nw2:=r2 - e2;let nw3:=r3 - e3;let nw4:=r4 - e4
   let eRYW:=nw0+nw1+nw2+nw3+nw4
   let P:=p0+p1+p2+p3+p4
   let sp:=14+(r0+na0+nw0+p0)+(r1+na1+nw1+p1)+(r2+na2+nw2+p2) +
                  (r3+na3+nw3+p3)+(r4+na4+nw4+p4)
   let tMin0:=3 - pop5 m0;let tMin1:=3 - pop5 m1
   let c2B:=c2 tMin0+c2 tMin1
   let rMin:=minR3 c2B P
   let exT:=pop3 csz2
   let uHi0:=min 7 ((11 - r0+ma0) / 2);let uHi1:=min 7 ((11 - r1+ma1) / 2)
   let uHi2:=min 7 ((11 - r2+ma2) / 2);let uHi3:=min 7 ((11 - r3+ma3) / 2);let uHi4:=min 7 ((11 - r4+ma4) / 2)
   let mx0:=min 3 (uHi0 - mf0);let mx1:=min 3 (uHi1 - mf1)
   let mx2:=min 3 (uHi2 - p2);let mx3:=min 3 (uHi3 - p3);let mx4:=min 3 (uHi4 - p4)
   let wmM:=fun c excl =>
     b2n (!bit excl 0&&(let mp:=if bit bu0 c then pop3 bu0 else pop3 bu0+1;mp<=mx0&&r0+mp+td0+p0<=10)) +
     b2n (!bit excl 1&&(let mp:=if bit bu1 c then pop3 bu1 else pop3 bu1+1;mp<=mx1&&r1+mp+td1+p1<=10))*2 +
     b2n (!bit excl 2&&(let mp:=if bit bu2 c then pop3 bu2 else pop3 bu2+1;mp<=mx2&&r2+mp+td2+p2<=10))*4 +
     b2n (!bit excl 3&&(let mp:=if bit bu3 c then pop3 bu3 else pop3 bu3+1;mp<=mx3&&r3+mp+td3+p3<=10))*8 +
     b2n (!bit excl 4&&(let mp:=if bit bu4 c then pop3 bu4 else pop3 bu4+1;mp<=mx4&&r4+mp+td4+p4<=10))*16
   let t20L:=bT2 (wmM 0 (m0+(if bit m0 0 then 0 else 1))) badE
   let t21L:=bT2 (wmM 1 (m1+(if bit m1 1 then 0 else 2))) badE
   let t22L:=bT2 (wmM 2 12) badE
   let c2ExL:=(if bit csz2 0 then c2 t20L else 0)+(if bit csz2 1 then c2 t21L else 0)+(if bit csz2 2 then c2 t22L else 0)
   let rMinN:=if !bit csz2 2 then minR2 (c2B+c2ExL) P else minR3 (c2B+c2ExL) P
   let covBm:=(if bit bm 0 then 6 else tMin0)+(if bit bm 1 then 6 else tMin1)
   let rem0:=11 - r0 - pop3 u0 - td0 - p0
   let rem1:=11 - r1 - pop3 u1 - td1 - p1
   let rem2:=11 - r2 - pop3 u2 - td2 - p2
   let rem3:=11 - r3 - pop3 u3 - td3 - p3
   let rem4:=11 - r4 - pop3 u4 - td4 - p4
   let sumMt:=min (4 - p0) (rem0 / 2)+min (4 - p1) (rem1 / 2) +
     min (4 - p2) (rem2 / 2)+min (4 - p3) (rem3 / 2)+min (4 - p4) (rem4 / 2)
   (sub3 bu0 u0=true/\sub3 bu1 u1=true/\sub3 bu2 u2=true/\sub3 bu3 u3=true/\sub3 bu4 u4=true /\
    na0<=ma0/\na1<=ma1/\na2<=ma2/\na3<=ma3/\na4<=ma4 /\
    pop3 u0+mf0<=uh0/\pop3 u1+mf1<=uh1/\pop3 u2+p2<=uh2/\pop3 u3+p3<=uh3/\pop3 u4+p4<=uh4 /\
    r0+pop3 u0+td0+p0<=11/\r1+pop3 u1+td1+p1<=11 /\
    r2+pop3 u2+td2+p2<=11/\r3+pop3 u3+td3+p3<=11/\r4+pop3 u4+td4+p4<=11) /\
   ((!bit ew 0||(or3 u0 u1==7&&7+pop3 (and3 u0 u1)<=uh0+uh1))=true /\
    (!bit ew 1||(or3 u0 u2==7&&7+pop3 (and3 u0 u2)<=uh0+uh2))=true /\
    (!bit ew 2||(or3 u0 u3==7&&7+pop3 (and3 u0 u3)<=uh0+uh3))=true /\
    (!bit ew 3||(or3 u0 u4==7&&7+pop3 (and3 u0 u4)<=uh0+uh4))=true /\
    (!bit ew 4||(or3 u1 u2==7&&7+pop3 (and3 u1 u2)<=uh1+uh2))=true /\
    (!bit ew 5||(or3 u1 u3==7&&7+pop3 (and3 u1 u3)<=uh1+uh3))=true /\
    (!bit ew 6||(or3 u1 u4==7&&7+pop3 (and3 u1 u4)<=uh1+uh4))=true /\
    (!bit ew 8||(or3 u2 u4==7&&7+pop3 (and3 u2 u4)<=uh2+uh4))=true /\
    (!bit ew 9||(or3 u3 u4==7&&7+pop3 (and3 u3 u4)<=uh3+uh4))=true) /\
   (3+exT+rMinN<=13/\sp<=min 72 (126 - 6*(3+exT+rMinN)) /\
    rMinN<=min ((24 - P+sumMt) / 3) 12/\eRYW+(tMin0+tMin1)+covBm<=12+P/\rMin<=rMinN) /\
   cuF m0 m1 bm csz2 exT P tMin0 tMin1 (12+P - eRYW)
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 nw0 nw1 nw2 nw3 nw4 td0 td1 td2 td3 td4
     ma0 ma1 ma2 ma3 ma4 bu0 bu1 bu2 bu3 bu4 u0 u1 u2 u3 u4 sp
     (!bit badE 0) (!bit badE 1) (!bit badE 2) (!bit badE 3) (!bit badE 4) (!bit badE 5) (!bit badE 6)=true:=by
 unfold cU at hUm
 dsimp only at hUm ⊢
 obtain ⟨hif1,hUm⟩:=if_false_eq_true hUm
 obtain ⟨hif2,hUm⟩:=if_false_eq_true hUm
 obtain ⟨hif3,hUm⟩:=if_false_eq_true hUm
 obtain ⟨hif4,hUm⟩:=if_false_eq_true hUm
 have _h146:=Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hif1)
 have hokU_raw:=bool_not_false _h146.1
 have hokE_raw:=bool_not_false _h146.2
 have hsp72:=Nat.le_of_not_lt hif2
 have hif3':=Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hif3)
 have hmaxT_lo:=Nat.le_of_not_lt (decide_eq_false_iff_not.mp hif3'.2)
 have hmaxR_4:=Nat.le_of_not_lt hif4
 have hokU :
     sub3 (1+b2n (bit m1 0)*2) u0=true/\sub3 (2+b2n (bit m0 1)) u1=true /\
     sub3 (4+b2n (bit m0 2)+b2n (bit m1 2)*2) u2=true /\
     sub3 (4+b2n (bit m0 3)+b2n (bit m1 3)*2) u3=true /\
     sub3 (b2n (bit m0 4)+b2n (bit m1 4)*2) u4=true /\
     max (1+p0+pop3 (diff3 (diff3 u0 (1+b2n (bit m1 0)*2)) csz2)) (2*(pop3 u0+(if !bit bm 0 then 4 else p0))+r0 - 11) <=
       min (if r0==6||0<p0 then 8 else 9) (11 - 2*b2n (bit m1 0)) - r0 /\
     max (1+p1+pop3 (diff3 (diff3 u1 (2+b2n (bit m0 1))) csz2)) (2*(pop3 u1+(if !bit bm 1 then 4 else p1))+r1 - 11) <=
       min (if r1==6||0<p1 then 8 else 9) (11 - 2*b2n (bit m0 1)) - r1 /\
     max (p2+pop3 (diff3 (diff3 u2 (4+b2n (bit m0 2)+b2n (bit m1 2)*2)) csz2)) (2*(pop3 u2+p2)+r2 - 11) <=
       min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2 /\
     max (p3+pop3 (diff3 (diff3 u3 (4+b2n (bit m0 3)+b2n (bit m1 3)*2)) csz2)) (2*(pop3 u3+p3)+r3 - 11) <=
       min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3 /\
     max (p4+pop3 (diff3 (diff3 u4 (b2n (bit m0 4)+b2n (bit m1 4)*2)) csz2)) (2*(pop3 u4+p4)+r4 - 11) <=
       min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4 /\
     pop3 u0+(if !bit bm 0 then 4 else p0)<=min 7 (min (4+pop3 u0) ((11 - r0+(min (if r0==6||0<p0 then 8 else 9) (11 - 2*b2n (bit m1 0)) - r0)) / 2)) /\
     pop3 u1+(if !bit bm 1 then 4 else p1)<=min 7 (min (4+pop3 u1) ((11 - r1+(min (if r1==6||0<p1 then 8 else 9) (11 - 2*b2n (bit m0 1)) - r1)) / 2)) /\
     pop3 u2+p2<=min 7 (min (4+pop3 u2) ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2)) /\
     pop3 u3+p3<=min 7 (min (4+pop3 u3) ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2)) /\
     pop3 u4+p4<=min 7 (min (4+pop3 u4) ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2)) /\
     r0+pop3 u0+b2n (bit m1 0)+p0<=11 /\
     r1+pop3 u1+b2n (bit m0 1)+p1<=11 /\
     r2+pop3 u2+(1+b2n (bit m0 2)+b2n (bit m1 2))+p2<=11 /\
     r3+pop3 u3+(1+b2n (bit m0 3)+b2n (bit m1 3))+p3<=11 /\
     r4+pop3 u4+(b2n (bit m0 4)+b2n (bit m1 4))+p4<=11:=by
   have h1:=hokU_raw
   repeat (rw [Bool.and_eq_true] at h1)
   exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.1.1.2,
     of_decide_eq_true h1.1.1.1.1.2,of_decide_eq_true h1.1.1.1.2,
     of_decide_eq_true h1.1.1.2,of_decide_eq_true h1.1.2,of_decide_eq_true h1.2⟩
 have hokE:=hokE_raw
 simp only [Bool.and_eq_true] at hokE
 obtain ⟨t0,ht0_lo,ht0_hi,hUm1⟩:=aR_exists hUm
 obtain ⟨t1,ht1_lo,ht1_hi,hUm2⟩:=aR_exists hUm1
 have hUm2':=of_decide_eq_true hUm2
 repeat (rw [Bool.and_eq_true] at hUm2')
 have _h94: _<=15:=of_decide_eq_true hUm2'.1.1.1.1.1.1
 have hu_c0: _<=6:=of_decide_eq_true hUm2'.1.1.1.1.1.2
 have hu_c1: _<=6:=of_decide_eq_true hUm2'.1.1.1.1.2
 have hu_c2: _<=6:=of_decide_eq_true hUm2'.1.1.1.2
 have hu_hb: _<=_:=of_decide_eq_true hUm2'.1.1.2
 have hu_sa: _<=_:=of_decide_eq_true hUm2'.1.2
 have hu_qn: _<=_:=of_decide_eq_true hUm2'.2
 have hi0:=e_req_init u0 u1 u2 u3 u4 0 (if bit bm 0 then 6 else 0)
   (r0 - degW ew 0+if r0==5 then p0 else 0) (r1 - degW ew 1+if r1==5 then p1 else 0)
   (r2 - degW ew 2+if r2==5 then p2 else 0) (r3 - degW ew 3+if r3==5 then p3 else 0)
   (r4 - degW ew 4+if r4==5 then p4 else 0)
 have hi1:=e_req_init u0 u1 u2 u3 u4 1 (if bit bm 1 then 6 else 0)
   (r0 - degW ew 0+if r0==5 then p0 else 0) (r1 - degW ew 1+if r1==5 then p1 else 0)
   (r2 - degW ew 2+if r2==5 then p2 else 0) (r3 - degW ew 3+if r3==5 then p3 else 0)
   (r4 - degW ew 4+if r4==5 then p4 else 0)
 have _h121:=e_hhb (bit bm 0) (bit bm 1) _ _ t0 t1 (3 - pop5 m0) (3 - pop5 m1) _ _ _ _ _ _ _h25 ht0_lo ht1_lo hi0 hi1 hu_hb
 have hmx0:=e_u_le_mx _ _ _ _ (pop3_le_3 u0) hokU.2.2.2.2.2.2.2.2.2.2.1 (e_uh_le_uHi _ _)
 have hmx1:=e_u_le_mx _ _ _ _ (pop3_le_3 u1) hokU.2.2.2.2.2.2.2.2.2.2.2.1 (e_uh_le_uHi _ _)
 have hmx2:=e_u_le_mx _ _ _ _ (pop3_le_3 u2) hokU.2.2.2.2.2.2.2.2.2.2.2.2.1 (e_uh_le_uHi _ _)
 have hmx3:=e_u_le_mx _ _ _ _ (pop3_le_3 u3) hokU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e_uh_le_uHi _ _)
 have hmx4:=e_u_le_mx _ _ _ _ (pop3_le_3 u4) hokU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (e_uh_le_uHi _ _)
 have ht20_le:=bT2_wm_le (r0:=r0) (r1:=r1) (r2:=r2) (r3:=r3) (r4:=r4) (td0:=b2n (bit m1 0)) (td1:=b2n (bit m0 1)) (td2:=1+b2n (bit m0 2)+b2n (bit m1 2)) (td3:=1+b2n (bit m0 3)+b2n (bit m1 3)) (td4:=b2n (bit m0 4)+b2n (bit m1 4)) (p0:=p0) (p1:=p1) (p2:=p2) (p3:=p3) (p4:=p4) (excl:=m0+(if bit m0 0 then 0 else 1)) (badE:=badE) (e_bu1 _) (e_bu2 _) (e_bu3 _ _) (e_bu3 _ _) (e_bu4 _ _) hu0 hu1 hu2 hu3 hu4 (by decide: 0<3) hokU.1 hokU.2.1 hokU.2.2.1 hokU.2.2.2.1 hokU.2.2.2.2.1 hmx0 hmx1 hmx2 hmx3 hmx4
 have ht21_le:=bT2_wm_le (r0:=r0) (r1:=r1) (r2:=r2) (r3:=r3) (r4:=r4) (td0:=b2n (bit m1 0)) (td1:=b2n (bit m0 1)) (td2:=1+b2n (bit m0 2)+b2n (bit m1 2)) (td3:=1+b2n (bit m0 3)+b2n (bit m1 3)) (td4:=b2n (bit m0 4)+b2n (bit m1 4)) (p0:=p0) (p1:=p1) (p2:=p2) (p3:=p3) (p4:=p4) (excl:=m1+(if bit m1 1 then 0 else 2)) (badE:=badE) (e_bu1 _) (e_bu2 _) (e_bu3 _ _) (e_bu3 _ _) (e_bu4 _ _) hu0 hu1 hu2 hu3 hu4 (by decide: 1<3) hokU.1 hokU.2.1 hokU.2.2.1 hokU.2.2.2.1 hokU.2.2.2.2.1 hmx0 hmx1 hmx2 hmx3 hmx4
 have ht22_le:=bT2_wm_le (r0:=r0) (r1:=r1) (r2:=r2) (r3:=r3) (r4:=r4) (td0:=b2n (bit m1 0)) (td1:=b2n (bit m0 1)) (td2:=1+b2n (bit m0 2)+b2n (bit m1 2)) (td3:=1+b2n (bit m0 3)+b2n (bit m1 3)) (td4:=b2n (bit m0 4)+b2n (bit m1 4)) (p0:=p0) (p1:=p1) (p2:=p2) (p3:=p3) (p4:=p4) (excl:=12) (badE:=badE) (e_bu1 _) (e_bu2 _) (e_bu3 _ _) (e_bu3 _ _) (e_bu4 _ _) hu0 hu1 hu2 hu3 hu4 (by decide: 2<3) hokU.1 hokU.2.1 hokU.2.2.1 hokU.2.2.2.1 hokU.2.2.2.2.1 hmx0 hmx1 hmx2 hmx3 hmx4
 have hc2Ex_le:=e_c2Ex_le (bit csz2 0) (bit csz2 1) (bit csz2 2) ht20_le ht21_le ht22_le
 have hrMinN_le:=e_rMinN_le hDp (csz2:=csz2) hP16 hmaxR_4 ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _)) ht0_lo ht1_lo rfl hc2Ex_le (fun h=>by simp [h]) _h94
 have hm1:=Nat.le_trans hrMinN_le (Nat.min_le_left _ _)
 have hm2:=Nat.le_trans hrMinN_le (Nat.min_le_right _ _)
 have hg:=e_hsp_gen _ _ _ hsp72 hmaxT_lo hm1
 refine ⟨hokU,⟨hokE.1.1.1.1.1.1.1.1.1,hokE.1.1.1.1.1.1.1.1.2,hokE.1.1.1.1.1.1.1.2,
   hokE.1.1.1.1.1.1.2,hokE.1.1.1.1.1.2,hokE.1.1.1.1.2,hokE.1.1.1.2,hokE.1.2,hokE.2⟩,
   ⟨hg.1,hg.2,hm2,_h121,minR3_le_rMinN csz2 hP16⟩,?_⟩
 unfold cuF
 dsimp only
 rw [pop3F_eq hu0,pop3F_eq hu1,pop3F_eq hu2,pop3F_eq hu3,pop3F_eq hu4]
 rw [if_neg hif3,if_neg hif4]
 rw [evalN3_if_bT2b,evalN3_if_bT2b,evalN3_if_bT2b,bT2b_eq,bT2b_eq,bT2b_eq]
 have hm0s:=bit_m0_set0 m0;have hm1s:=bit_m1_set1 m1
 have hb12: bit 12 0=false /\ bit 12 1=false /\ bit 12 2=true /\ bit 12 3=true /\ bit 12 4=false:=by decide
 simp only [hm0s.1,hm0s.2.1,hm0s.2.2.1,hm0s.2.2.2.1,hm0s.2.2.2.2,hm1s.1,hm1s.2.1,hm1s.2.2.1,hm1s.2.2.2.1,hm1s.2.2.2.2,hb12.1,hb12.2.1,hb12.2.2.1,hb12.2.2.2.1,hb12.2.2.2.2,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and] at _h94 hu_c0 hu_c1 hu_c2 hu_hb hu_sa hu_qn ⊢
 have hreq0: _<=6:=Nat.le_trans (Nat.le_max_left _ _) hu_c0
 have hreq1: _<=6:=Nat.le_trans (Nat.le_max_left _ _) hu_c1
 have hreq2: _<=6:=Nat.le_trans (Nat.le_max_left _ _) hu_c2
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h12 | h3
   · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
     · exact Nat.not_lt.mpr hreq0 (of_decide_eq_true h1)
     · exact Nat.not_lt.mpr hreq1 (of_decide_eq_true h2)
   · exact Nat.not_lt.mpr hreq2 (of_decide_eq_true h3))]
 refine aR_eq_true ht0_lo ht0_hi ?_
 refine aR_eq_true ht1_lo ht1_hi ?_
 have hnf {a b: Nat} (h: a<=b): (!(decide (b<a)))=true:=by rw [decide_eq_false (Nat.not_lt.mpr h)];rfl
 exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hnf _h94,hnf hu_c0⟩,hnf hu_c1⟩,hnf hu_c2⟩,hnf hu_hb⟩,hnf hu_sa⟩,hnf hu_qn⟩
private lemma cutl (hDp : DpB13Ok)
   {m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4: Nat}
   (hP16: p0+p1+p2+p3+p4<=16)
   (_h25: (r0 - degW ew 0)+(r1 - degW ew 1)+(r2 - degW ew 2)+(r3 - degW ew 3)+(r4 - degW ew 4) <=
     12+(p0+p1+p2+p3+p4))
   (_h92: 39+(3 - pop5 m0+(3 - pop5 m1)) +
     (r0+pop3 u0+p0+(r0 - degW ew 0))+(r1+pop3 u1+p1+(r1 - degW ew 1)) +
     (r2+pop3 u2+p2+(r2 - degW ew 2))+(r3+pop3 u3+p3+(r3 - degW ew 3)) +
     (r4+pop3 u4+p4+(r4 - degW ew 4))<=100)
   (hcsz2: csz2<=7)
   (hbadC: (!bit csz2 2&&((!bit csz2 0&&pop5 (and5 m0 12)==0)||(!bit csz2 1&&pop5 (and5 m1 12)==0)))=false)
   (hu0: u0<=7) (hu1: u1<=7) (hu2: u2<=7) (hu3: u3<=7) (hu4: u4<=7)
   (hUm: cU m0 m1 ew badE bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4=true) :
   let t0:=3 - pop5 m0;let t1:=3 - pop5 m1
   let P:=p0+p1+p2+p3+p4
   let c2B:=c2 t0+c2 t1
   let rMin:=minR3 c2B P
   let covBm:=(if bit bm 0 then 6 else t0)+(if bit bm 1 then 6 else t1)
   clF m0 m1 bm P t0 t1 (t0+t1) c2B covBm rMin
     (b2n (bit m1 0)) (b2n (bit m0 1)) (1+b2n (bit m0 2)+b2n (bit m1 2))
     (1+b2n (bit m0 3)+b2n (bit m1 3)) (b2n (bit m0 4)+b2n (bit m1 4))
     (1+b2n (bit m1 0)*2) (2+b2n (bit m0 1))
     (4+b2n (bit m0 2)+b2n (bit m1 2)*2) (4+b2n (bit m0 3)+b2n (bit m1 3)*2)
     (b2n (bit m0 4)+b2n (bit m1 4)*2)
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 (degW ew 0) (degW ew 1) (degW ew 2) (degW ew 3) (degW ew 4)
     (bit ew 0) (bit ew 1) (bit ew 2) (bit ew 3) (bit ew 4) (bit ew 5) (bit ew 6) (bit ew 8) (bit ew 9)
     (!bit badE 0) (!bit badE 1) (!bit badE 2) (!bit badE 3) (!bit badE 4) (!bit badE 5) (!bit badE 6)=true:=by
 have ⟨hokU,hokE,hrb,hfast⟩:=cue hDp hP16 _h25 hu0 hu1 hu2 hu3 hu4 hUm
 obtain ⟨hsb0,hsb1,hsb2,hsb3,hsb4,hna0,hna1,hna2,hna3,hna4,
         huh0,huh1,huh2,huh3,huh4,h11_0,h11_1,h11_2,h11_3,h11_4⟩:=hokU
 obtain ⟨he01,he02,he03,he04,he12,he13,he14,he24,he34⟩:=hokE
 obtain ⟨h13,_h37,hrMin_mt,_h121,hrMin_le_N⟩:=hrb
 have hb0:=sub3_pop3 hsb0;have hb1:=sub3_pop3 hsb1;have hb2:=sub3_pop3 hsb2
 have hb3:=sub3_pop3 hsb3;have hb4:=sub3_pop3 hsb4
 have hru:=e_ru_chain _ r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 _h92
 have _h57:=e_na_mono_f (1+p0) (pop3 (diff3 (diff3 u0 (1+b2n (bit m1 0)*2)) csz2)) r0 _ _
   (Nat.add_le_add_right hb0 (if !bit bm 0 then 4 else p0))
 have _h56:=e_na_mono_f (1+p1) (pop3 (diff3 (diff3 u1 (2+b2n (bit m0 1))) csz2)) r1 _ _
   (Nat.add_le_add_right hb1 (if !bit bm 1 then 4 else p1))
 have _h26:=e_sp_chain r0 r1 r2 r3 r4 p0 p1 p2 p3 p4
   (r0 - degW ew 0) (r1 - degW ew 1) (r2 - degW ew 2) (r3 - degW ew 3) (r4 - degW ew 4)
   _ _ _ _
   (max (p2+pop3 (diff3 (diff3 u2 (4+b2n (bit m0 2)+b2n (bit m1 2)*2)) csz2)) (2*(pop3 u2+p2)+r2 - 11))
   (max (p3+pop3 (diff3 (diff3 u3 (4+b2n (bit m0 3)+b2n (bit m1 3)*2)) csz2)) (2*(pop3 u3+p3)+r3 - 11))
   (max (p4+pop3 (diff3 (diff3 u4 (b2n (bit m0 4)+b2n (bit m1 4)*2)) csz2)) (2*(pop3 u4+p4)+r4 - 11))
   (Nat.le_max_left _ _) _h57 (Nat.le_max_left _ _) _h56
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
 have _h93:=e_maxSp_rMinN (exT:=pop3 csz2) hrMin_le_N
 have huHi0:=e_uh_le_uHi (4+pop3 u0) ((11 - r0+(min (if r0==6||0<p0 then 8 else 9) (11 - 2*b2n (bit m1 0)) - r0)) / 2)
 have huHi1:=e_uh_le_uHi (4+pop3 u1) ((11 - r1+(min (if r1==6||0<p1 then 8 else 9) (11 - 2*b2n (bit m0 1)) - r1)) / 2)
 have huHi2:=e_uh_le_uHi (4+pop3 u2) ((11 - r2+(min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2)
 have huHi3:=e_uh_le_uHi (4+pop3 u3) ((11 - r3+(min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2)
 have huHi4:=e_uh_le_uHi (4+pop3 u4) ((11 - r4+(min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2)
 have he01':=e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi1 he01
 have he02':=e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi2 he02
 have he03':=e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi3 he03
 have he04':=e_edge_uHi _ _ _ _ _ _ _ huHi0 huHi4 he04
 have he12':=e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi2 he12
 have he13':=e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi3 he13
 have he14':=e_edge_uHi _ _ _ _ _ _ _ huHi1 huHi4 he14
 have he24':=e_edge_uHi _ _ _ _ _ _ _ huHi2 huHi4 he24
 have he34':=e_edge_uHi _ _ _ _ _ _ _ huHi3 huHi4 he34
 have hmt0_N: _ <= (24 - (p0+p1+p2+p3+p4)+_) / 3 :=
   e_mt_mono _ _ p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 (hrMin_mt.trans (Nat.min_le_left _ _))
 have hmt0:=hrMin_le_N.trans hmt0_N
 have hmaxRsm: _ <= min ((24 - (p0+p1+p2+p3+p4)+_) / 3) 12 :=
   Nat.le_min.mpr ⟨hmt0_N,hrMin_mt.trans (Nat.min_le_right _ _)⟩
 have hbu0: 1+b2n (bit m1 0)*2<=7:=e_bu1 _
 have hbu1: 2+b2n (bit m0 1)<=7:=e_bu2 _
 have hbu2: 4+b2n (bit m0 2)+b2n (bit m1 2)*2<=7:=e_bu3 _ _
 have hbu3: 4+b2n (bit m0 3)+b2n (bit m1 3)*2<=7:=e_bu3 _ _
 have hbu4: b2n (bit m0 4)+b2n (bit m1 4)*2<=7:=e_bu4 _ _
 unfold clF
 dsimp only
 rw [pop3F_eq hbu0,pop3F_eq hbu1,pop3F_eq hbu2,pop3F_eq hbu3,pop3F_eq hbu4]
 rw [if_neg (Nat.not_lt.mpr (e_sub_le _ _ _ _ _h121))]
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h1 | h2
   · exact Nat.not_lt.mpr (Nat.le_trans _h26.1 (Nat.le_trans _h26.2.1 (Nat.le_trans _h26.2.2.2.1 (Nat.le_trans _h37 _h93)))) (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr hru.1 (of_decide_eq_true h2))]
 rw [if_neg (fun h=>by
   repeat (rw [Bool.or_eq_true] at h)
   rcases h with (((h0 | h1) | h2) | h3) | h4
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb0 _) (Nat.le_trans huh0 huHi0)) (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb1 _) (Nat.le_trans huh1 huHi1)) (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb2 _) (Nat.le_trans huh2 huHi2)) (of_decide_eq_true h2)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb3 _) (Nat.le_trans huh3 huHi3)) (of_decide_eq_true h3)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb4 _) (Nat.le_trans huh4 huHi4)) (of_decide_eq_true h4))]
 rw [if_neg (by simp only [he01'.1,he02'.1,he03'.1,he04'.1,he12'.1,he13'.1,he14'.1,he24'.1,he34'.1,Bool.or_false];exact Bool.false_ne_true)]
 rw [if_neg (fun h=>by
   repeat (rw [Bool.or_eq_true] at h)
   rcases h with (h0 | h1) | h2
   · exact Nat.not_lt.mpr (Nat.le_trans _h57 hna0) (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr (Nat.le_trans _h56 hna1) (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr (Nat.le_trans _h26.2.1 (Nat.le_trans _h26.2.2.2.1 (Nat.le_trans _h37 _h93))) (of_decide_eq_true h2))]
 rw [if_neg (Nat.not_lt.mpr hmt0)]
 rw [evalC2_3_bT2c2,evalC2_3_bT2c2,evalC2_3_bT2c2,bT2c2_eq,bT2c2_eq,bT2c2_eq]
 have hm0s:=bit_m0_set0 m0;have hm1s:=bit_m1_set1 m1
 have hb12: bit 12 0=false /\ bit 12 1=false /\ bit 12 2=true /\ bit 12 3=true /\ bit 12 4=false:=by decide
 simp only [hm0s.1,hm0s.2.1,hm0s.2.2.1,hm0s.2.2.2.1,hm0s.2.2.2.2,hm1s.1,hm1s.2.1,hm1s.2.2.1,hm1s.2.2.2.1,hm1s.2.2.2.2,hb12.1,hb12.2.1,hb12.2.2.1,hb12.2.2.2.1,hb12.2.2.2.2,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and] at h13 _h37 hmaxRsm ⊢
 refine aR_eq_true (Nat.zero_le _) hcsz2 ?_
 rw [pop3F_eq hcsz2]
 rw [if_neg (fun h=>by
   rw [Bool.or_eq_true,Bool.or_eq_true] at h
   rcases h with (h0 | h1) | h2
   · rw [hbadC] at h0;exact Bool.false_ne_true h0
   · exact Nat.not_lt.mpr h13 (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr hmaxRsm (of_decide_eq_true h2))]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans _h26.2.1 (Nat.le_trans _h26.2.2.2.1 _h37)))]
 have hmx0': pop3 u0 <= min (min 3 (min 7 ((11 - r0 + (min (if r0==6||0<p0 then 8 else 9) (11 - 2*b2n (bit m1 0)) - r0)) / 2) - (if !bit bm 0 then 4 else p0))) (11 - r0 - b2n (bit m1 0) - p0):=Nat.le_min.mpr ⟨e_u_le_mx _ _ _ _ (pop3_le_3 u0) huh0 huHi0,by omega⟩
 refine anySup3M_eq_true hbu0 hu0 hsb0 hmx0' ?_
 rw [pop3F_eq hu0,diff3F_eq hu0 hbu0,diff3F_eq (diff3_le_7 _ _) hcsz2,pop3F_eq (diff3_le_7 _ _),min_uh_eq]
 rw [if_neg (Nat.not_lt.mpr hru.2.1)]
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr hna0 (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr huh0 (of_decide_eq_true h1))]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans _h26.2.2.1 _h37))]
 have hrq1:=req_sub3 (bit ew 0) hbu1 hu1 hu0 hsb1 he01'.2.1
 have hmx1': pop3 u1 <= min (min 3 (min 7 ((11 - r1 + (min (if r1==6||0<p1 then 8 else 9) (11 - 2*b2n (bit m0 1)) - r1)) / 2) - (if !bit bm 1 then 4 else p1))) (11 - r1 - b2n (bit m0 1) - p1):=Nat.le_min.mpr ⟨e_u_le_mx _ _ _ _ (pop3_le_3 u1) huh1 huHi1,by omega⟩
 refine anySup3M_eq_true hrq1.1 hu1 hrq1.2 hmx1' ?_
 rw [pop3F_eq hu1,popAnd3_eq hu0 hu1,diff3F_eq hu1 hbu1,diff3F_eq (diff3_le_7 _ _) hcsz2,pop3F_eq (diff3_le_7 _ _),min_uh_eq]
 rw [if_neg (Nat.not_lt.mpr hru.2.2.1)]
 rw [if_neg (fun h=>by
   rw [he01'.2.2,Bool.or_false] at h
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr hna1 (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr huh1 (of_decide_eq_true h1))]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans _h26.2.2.2.1 _h37))]
 have hrq2a:=req_sub3 (bit ew 1) hbu2 hu2 hu0 hsb2 he02'.2.1
 have hrq2:=req_sub3 (bit ew 4) hrq2a.1 hu2 hu1 hrq2a.2 he12'.2.1
 have hmx2': pop3 u2 <= min (min 3 (min 7 ((11 - r2 + (min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))) - r2)) / 2) - p2)) (11 - r2 - (1+b2n (bit m0 2)+b2n (bit m1 2)) - p2):=Nat.le_min.mpr ⟨e_u_le_mx _ _ _ _ (pop3_le_3 u2) huh2 huHi2,by omega⟩
 refine anySup3M_eq_true hrq2.1 hu2 hrq2.2 hmx2' ?_
 rw [pop3F_eq hu2,popAnd3_eq hu0 hu2,popAnd3_eq hu1 hu2,diff3F_eq hu2 hbu2,diff3F_eq (diff3_le_7 _ _) hcsz2,pop3F_eq (diff3_le_7 _ _),min_uh_eq]
 rw [if_neg (Nat.not_lt.mpr hru.2.2.2.1)]
 rw [if_neg (fun h=>by
   rw [he02'.2.2,he12'.2.2,Bool.or_false,Bool.or_false] at h
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr hna2 (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr huh2 (of_decide_eq_true h1))]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans _h26.2.2.2.2.1 _h37))]
 have hrq3a:=req_sub3 (bit ew 2) hbu3 hu3 hu0 hsb3 he03'.2.1
 have hrq3:=req_sub3 (bit ew 5) hrq3a.1 hu3 hu1 hrq3a.2 he13'.2.1
 have hmx3': pop3 u3 <= min (min 3 (min 7 ((11 - r3 + (min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))) - r3)) / 2) - p3)) (11 - r3 - (1+b2n (bit m0 3)+b2n (bit m1 3)) - p3):=Nat.le_min.mpr ⟨e_u_le_mx _ _ _ _ (pop3_le_3 u3) huh3 huHi3,by omega⟩
 refine anySup3M_eq_true hrq3.1 hu3 hrq3.2 hmx3' ?_
 rw [pop3F_eq hu3,popAnd3_eq hu0 hu3,popAnd3_eq hu1 hu3,diff3F_eq hu3 hbu3,diff3F_eq (diff3_le_7 _ _) hcsz2,pop3F_eq (diff3_le_7 _ _),min_uh_eq]
 rw [if_neg (Nat.not_lt.mpr hru.2.2.2.2.1)]
 rw [if_neg (fun h=>by
   rw [he03'.2.2,he13'.2.2,Bool.or_false,Bool.or_false] at h
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr hna3 (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr huh3 (of_decide_eq_true h1))]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans _h26.2.2.2.2.2.1 _h37))]
 have hrq4a:=req_sub3 (bit ew 3) hbu4 hu4 hu0 hsb4 he04'.2.1
 have hrq4b:=req_sub3 (bit ew 6) hrq4a.1 hu4 hu1 hrq4a.2 he14'.2.1
 have hrq4c:=req_sub3 (bit ew 8) hrq4b.1 hu4 hu2 hrq4b.2 he24'.2.1
 have hrq4:=req_sub3 (bit ew 9) hrq4c.1 hu4 hu3 hrq4c.2 he34'.2.1
 have hmx4': pop3 u4 <= min (min 3 (min 7 ((11 - r4 + (min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))) - r4)) / 2) - p4)) (11 - r4 - (b2n (bit m0 4)+b2n (bit m1 4)) - p4):=Nat.le_min.mpr ⟨e_u_le_mx _ _ _ _ (pop3_le_3 u4) huh4 huHi4,by omega⟩
 refine anySup3M_eq_true hrq4.1 hu4 hrq4.2 hmx4' ?_
 rw [pop3F_eq hu4,popAnd3_eq hu0 hu4,popAnd3_eq hu1 hu4,popAnd3_eq hu2 hu4,popAnd3_eq hu3 hu4,diff3F_eq hu4 hbu4,diff3F_eq (diff3_le_7 _ _) hcsz2,pop3F_eq (diff3_le_7 _ _),min_uh_eq]
 rw [if_neg (Nat.not_lt.mpr hru.2.2.2.2.2)]
 rw [if_neg (fun h=>by
   rw [he04'.2.2,he14'.2.2,he24'.2.2,he34'.2.2,Bool.or_false,Bool.or_false,Bool.or_false,Bool.or_false] at h
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr hna4 (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr huh4 (of_decide_eq_true h1))]
 rw [_h26.2.2.2.2.2.2,if_neg (Nat.not_lt.mpr _h37)]
 exact hfast
private lemma cutm (hDp : DpB13Ok)
   {m0 m1 e9 bm csz2 p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4: Nat}
   (he9: e9<=511) (h7: bit (ewOf9 e9) 7=false)
   (hdisj: d10 (ewOf9 e9) (or10 (mF 12) (or10 (mF m0) (mF m1)))=true)
   (hP16: p0+p1+p2+p3+p4<=16)
   (hp0: p0<=mp0 (b2n (bit m1 0)) 0 (degW (ewOf9 e9) 0) 1)
   (hp1: p1<=mp0 (b2n (bit m0 1)) 0 (degW (ewOf9 e9) 1) 1)
   (hp2: p2<=mp0 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (degW (ewOf9 e9) 2) 0)
   (hp3: p3<=mp0 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (degW (ewOf9 e9) 3) 0)
   (hp4: p4<=mp0 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (degW (ewOf9 e9) 4) 0)
   (hr0: (if 0<p0 then 5 else degW (ewOf9 e9) 0)<=r0/\r0<=(if 0<p0 then 6 else degW (ewOf9 e9) 0))
   (hr1: (if 0<p1 then 5 else degW (ewOf9 e9) 1)<=r1/\r1<=(if 0<p1 then 6 else degW (ewOf9 e9) 1))
   (hr2: (if 0<p2 then 5 else degW (ewOf9 e9) 2)<=r2/\r2<=(if 0<p2 then 6 else degW (ewOf9 e9) 2))
   (hr3: (if 0<p3 then 5 else degW (ewOf9 e9) 3)<=r3/\r3<=(if 0<p3 then 6 else degW (ewOf9 e9) 3))
   (hr4: (if 0<p4 then 5 else degW (ewOf9 e9) 4)<=r4/\r4<=(if 0<p4 then 6 else degW (ewOf9 e9) 4))
   (hv0: vW (b2n (bit m1 0)) 0 (pop3 (1+b2n (bit m1 0)*2)) (degW (ewOf9 e9) 0) 1 p0 r0=true)
   (hv1: vW (b2n (bit m0 1)) 0 (pop3 (2+b2n (bit m0 1))) (degW (ewOf9 e9) 1) 1 p1 r1=true)
   (hv2: vW (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (pop3 (4+b2n (bit m0 2)+b2n (bit m1 2)*2)) (degW (ewOf9 e9) 2) 0 p2 r2=true)
   (hv3: vW (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (pop3 (4+b2n (bit m0 3)+b2n (bit m1 3)*2)) (degW (ewOf9 e9) 3) 0 p3 r3=true)
   (hv4: vW (b2n (bit m0 4)+b2n (bit m1 4)) 0 (pop3 (b2n (bit m0 4)+b2n (bit m1 4)*2)) (degW (ewOf9 e9) 4) 0 p4 r4=true)
   (_h25: (r0 - degW (ewOf9 e9) 0)+(r1 - degW (ewOf9 e9) 1)+(r2 - degW (ewOf9 e9) 2)+(r3 - degW (ewOf9 e9) 3)+(r4 - degW (ewOf9 e9) 4) <=
     12+(p0+p1+p2+p3+p4))
   (_h92: 39+(3 - pop5 m0+(3 - pop5 m1)) +
     (r0+pop3 u0+p0+(r0 - degW (ewOf9 e9) 0))+(r1+pop3 u1+p1+(r1 - degW (ewOf9 e9) 1)) +
     (r2+pop3 u2+p2+(r2 - degW (ewOf9 e9) 2))+(r3+pop3 u3+p3+(r3 - degW (ewOf9 e9) 3)) +
     (r4+pop3 u4+p4+(r4 - degW (ewOf9 e9) 4))<=100)
   (hbm: bm<=3) (hcsz2: csz2<=7)
   (hbadC: (!bit csz2 2&&((!bit csz2 0&&pop5 (and5 m0 12)==0)||(!bit csz2 1&&pop5 (and5 m1 12)==0)))=false)
   (hu0: u0<=7) (hu1: u1<=7) (hu2: u2<=7) (hu3: u3<=7) (hu4: u4<=7)
   (hUm: cU m0 m1 (ewOf9 e9) (or10 (ewOf9 e9) (or10 (mF 12) (or10 (mF m0) (mF m1)))) bm csz2
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4=true) :
   cm01 m0 m1 p0 p1=true:=by
 have hfd:=degW_le_fD hdisj
 have ⟨hokU,_,hrb,_⟩:=cue hDp hP16 _h25 hu0 hu1 hu2 hu3 hu4 hUm
 obtain ⟨hsb0,hsb1,hsb2,hsb3,hsb4,hna0,hna1,hna2,hna3,hna4,huh0,huh1,_,_,_,_,_,_,_,_⟩:=hokU
 obtain ⟨h13N,_h37N,hrMin_mtN,_h121,hrMin_le_N⟩:=hrb
 have h13: 3+pop3 csz2+minR3 (c2 (3 - pop5 m0)+c2 (3 - pop5 m1)) (p0+p1+p2+p3+p4)<=13 :=
   Nat.le_trans (Nat.add_le_add_left hrMin_le_N _) h13N
 have _h37:=_h37N.trans (e_maxSp_rMinK (exT:=pop3 csz2) hrMin_le_N)
 have hrMin_mt: minR3 (c2 (3 - pop5 m0)+c2 (3 - pop5 m1)) (p0+p1+p2+p3+p4) <= (24 - (p0+p1+p2+p3+p4)+_) / 3 :=
   hrMin_le_N.trans (hrMin_mtN.trans (Nat.min_le_left _ _))
 have hb0:=sub3_pop3 hsb0;have hb1:=sub3_pop3 hsb1;have hb2:=sub3_pop3 hsb2
 have hb3:=sub3_pop3 hsb3;have hb4:=sub3_pop3 hsb4
 have hru:=e_ru_chain _ r0 r1 r2 r3 r4 p0 p1 p2 p3 p4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 _h92
 have hminEx:=e_minExT_le m0 m1 csz2 hbadC
 have h13_all: 3+(if pop5 (and5 m0 12)==0&&pop5 (and5 m1 12)==0 then 1 else if pop5 (and5 m0 12)==0||pop5 (and5 m1 12)==0 then 1 else 0) +
     minR3 (c2 (3 - pop5 m0)+c2 (3 - pop5 m1)) (p0+p1+p2+p3+p4)<=13 :=
   Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hminEx 3) _) h13
 have _h119:=e_maxSp_mono _ (pop3 csz2) (minR3 (c2 (3 - pop5 m0)+c2 (3 - pop5 m1)) (p0+p1+p2+p3+p4)) hminEx
 have hleaf:=cutl hDp hP16 _h25 _h92 hcsz2 hbadC hu0 hu1 hu2 hu3 hu4 hUm
 have hvr0:=e_vrW_of_vW _ 0 _ _ _ 1 p0 r0 hfd.1 hr0.1 hv0
 have hvr1:=e_vrW_of_vW _ 0 _ _ _ 1 p1 r1 hfd.2.1 hr1.1 hv1
 have hvr2:=e_vrW_of_vW _ 0 _ _ _ 0 p2 r2 hfd.2.2.1 hr2.1 hv2
 have hvr3:=e_vrW_of_vW _ 0 _ _ _ 0 p3 r3 hfd.2.2.2.1 hr3.1 hv3
 have hvr4:=e_vrW_of_vW _ 0 _ _ _ 0 p4 r4 hfd.2.2.2.2 hr4.1 hv4
 have hsr0:=e_sr_step p0 r0 (degW (ewOf9 e9) 0) hr0.1
 have hsr1:=e_sr_step p1 r1 (degW (ewOf9 e9) 1) hr1.1
 have hsr2:=e_sr_step p2 r2 (degW (ewOf9 e9) 2) hr2.1
 have hsr3:=e_sr_step p3 r3 (degW (ewOf9 e9) 3) hr3.1
 have hsr4:=e_sr_step p4 r4 (degW (ewOf9 e9) 4) hr4.1
 have _h111:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsr0.1 hsr1.1) hsr2.1) hsr3.1) hsr4.1
 have heRYW_ew:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsr0.2 hsr1.2) hsr2.2) hsr3.2) hsr4.2
 have hlo0:=e_sr_lo_step p0 _ _ hfd.1 (degW_le_4 (ewOf9 e9) 0)
 have hlo1:=e_sr_lo_step p1 _ _ hfd.2.1 (degW_le_4 (ewOf9 e9) 1)
 have hlo2:=e_sr_lo_step p2 _ _ hfd.2.2.1 (degW_le_4 (ewOf9 e9) 2)
 have hlo3:=e_sr_lo_step p3 _ _ hfd.2.2.2.1 (degW_le_4 (ewOf9 e9) 3)
 have hlo4:=e_sr_lo_step p4 _ _ hfd.2.2.2.2 (degW_le_4 (ewOf9 e9) 4)
 have hhs:=hss h7 hdisj (decide (0<p0)) (decide (0<p1)) (decide (0<p2)) (decide (0<p3)) (decide (0<p4))
 have _h160: max _ _<=_:=Nat.max_le.mpr ⟨hhs,
   e_sum5_mul5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlo0.1 hlo1.1 hlo2.1 hlo3.1 hlo4.1⟩
 have _h84:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlo0.2 hlo1.2) hlo2.2) hlo3.2) hlo4.2
 have hrm0:=a_hrmd p0 r0 _ hr0.1;have hrm1:=a_hrmd p1 r1 _ hr1.1
 have hrm2:=a_hrmd p2 r2 _ hr2.1;have hrm3:=a_hrmd p3 r3 _ hr3.1;have hrm4:=a_hrmd p4 r4 _ hr4.1
 have _h151:=e_na_mono (1+p0) (if decide (0<p0) then 5 else 0) r0
   (pop3 (1+b2n (bit m1 0)*2)+(if !bit bm 0 then 4 else p0))
   (pop3 (1+b2n (bit m1 0)*2)+(if !bit bm 0 then 4 else p0)) hrm0 (Nat.le_refl _)
 have _h150:=e_na_mono (1+p1) (if decide (0<p1) then 5 else 0) r1
   (pop3 (2+b2n (bit m0 1))+(if !bit bm 1 then 4 else p1))
   (pop3 (2+b2n (bit m0 1))+(if !bit bm 1 then 4 else p1)) hrm1 (Nat.le_refl _)
 have _h57:=e_na_mono_f (1+p0) (pop3 (diff3 (diff3 u0 (1+b2n (bit m1 0)*2)) csz2)) r0 _ _
   (Nat.add_le_add_right hb0 (if !bit bm 0 then 4 else p0))
 have _h56:=e_na_mono_f (1+p1) (pop3 (diff3 (diff3 u1 (2+b2n (bit m0 1))) csz2)) r1 _ _
   (Nat.add_le_add_right hb1 (if !bit bm 1 then 4 else p1))
 have _h26:=e_sp_chain r0 r1 r2 r3 r4 p0 p1 p2 p3 p4
   (r0 - degW (ewOf9 e9) 0) (r1 - degW (ewOf9 e9) 1) (r2 - degW (ewOf9 e9) 2) (r3 - degW (ewOf9 e9) 3) (r4 - degW (ewOf9 e9) 4)
   _ _ _ _
   (max (p2+pop3 (diff3 (diff3 u2 (4+b2n (bit m0 2)+b2n (bit m1 2)*2)) csz2)) (2*(pop3 u2+p2)+r2 - 11))
   (max (p3+pop3 (diff3 (diff3 u3 (4+b2n (bit m0 3)+b2n (bit m1 3)*2)) csz2)) (2*(pop3 u3+p3)+r3 - 11))
   (max (p4+pop3 (diff3 (diff3 u4 (b2n (bit m0 4)+b2n (bit m1 4)*2)) csz2)) (2*(pop3 u4+p4)+r4 - 11))
   (Nat.le_max_left _ _) _h57 (Nat.le_max_left _ _) _h56
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
   (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_left _ _))
 have _h112:=Nat.le_trans (e_sp_ew _ r0 _ r1 _ r2 _ r3 _ r4 _ p0 p1 p2 p3 p4 _ _ _ _ _h111 _h151 _h150)
   (Nat.le_trans _h26.2.1 (Nat.le_trans _h26.2.2.2.1 (Nat.le_trans _h37 _h119)))
 have _h114:=Nat.le_trans (e_ru_ew _ _ r0 _ r1 _ r2 _ r3 _ r4 _ p0 p1 p2 p3 p4 _ _ _ _ _ _h111) hru.1
 have _h83:=Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right heRYW_ew _) _) _h121
 have _h191:=Nat.le_trans (Nat.add_le_add_left (e_tt_le_cov (bit bm 0) (bit bm 1) (3 - pop5 m0) (3 - pop5 m1) (Nat.le_trans (Nat.sub_le _ _) (by decide)) (Nat.le_trans (Nat.sub_le _ _) (by decide))) _) _h83
 have _h103:=e_m0_sp_ru _ _ (p0+p1+p2+p3+p4) (3 - pop5 m0+(3 - pop5 m1)) _ _ _ _ _ _
   _h160 _h84 _h112 _h114 _h191
 have hmt_rel:=e_mt_mono_r _ _ p0 p1 p2 p3 p4 _ _ _ _ _ r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _
   hrm0 hrm1 hrm2 hrm3 hrm4
   (e_mt_mono _ _ p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3 hb4 hrMin_mt)
 have _h167:=e_uHi_rel (b2n (bit m1 0)) 0 p0 r0 (a_hrm p0 r0 _ hr0.1)
 have _h166:=e_uHi_rel (b2n (bit m0 1)) 0 p1 r1 (a_hrm p1 r1 _ hr1.1)
 unfold cm01
 dsimp only
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hp0 (mp0_le_mpr _ _ _ _ _ hfd.1)))]
 rw [hvr0,Bool.not_true,if_neg Bool.false_ne_true]
 rw [if_neg (Nat.not_lt.mpr (Nat.le_trans hp1 (mp0_le_mpr _ _ _ _ _ hfd.2.1)))]
 rw [hvr1,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp2 (mp0_le_mpr _ _ _ _ _ hfd.2.2.1)) ?_
 rw [hvr2,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp3 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.1)) ?_
 rw [hvr3,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (Nat.zero_le _) (Nat.le_trans hp4 (mp0_le_mpr _ _ _ _ _ hfd.2.2.2.2)) ?_
 rw [hvr4,Bool.not_true,if_neg Bool.false_ne_true]
 rw [if_neg (Nat.not_lt.mpr hP16)]
 rw [if_neg (Nat.not_lt.mpr h13_all)]
 rw [if_neg (fun h=>by
   repeat (rw [Bool.or_eq_true] at h)
   rcases h with (h1 | h2) | h3
   · exact Nat.not_lt.mpr _h103.1 (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr _h103.2.1 (of_decide_eq_true h2)
   · exact Nat.not_lt.mpr _h103.2.2.1 (of_decide_eq_true h3))]
 rw [if_neg (Nat.not_lt.mpr hmt_rel)]
 refine aR_eq_true (Nat.zero_le _) hbm ?_
 rw [if_neg (fun h=>by
   rcases (Bool.or_eq_true _ _).mp h with h0 | h1
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb0 _) (Nat.le_trans huh0 (Nat.le_trans (e_uh_le_uHi _ _) _h167.2))) (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right hb1 _) (Nat.le_trans huh1 (Nat.le_trans (e_uh_le_uHi _ _) _h166.2))) (of_decide_eq_true h1))]
 rw [if_neg (fun h=>by
   repeat (rw [Bool.or_eq_true] at h)
   rcases h with ((h0 | h1) | h2) | h3
   · exact Nat.not_lt.mpr (Nat.le_trans _h151 (Nat.le_trans _h57 (Nat.le_trans hna0 _h167.1))) (of_decide_eq_true h0)
   · exact Nat.not_lt.mpr (Nat.le_trans _h150 (Nat.le_trans _h56 (Nat.le_trans hna1 _h166.1))) (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right _h84 _) _) _h83) (of_decide_eq_true h2)
   · exact Nat.not_lt.mpr _h103.2.2.2 (of_decide_eq_true h3))]
 unfold ceF
 have hdj: ∀ k,k < 10 -> (bit (ewOf9 e9) k&&bit (or10 (mF 12) (or10 (mF m0) (mF m1))) k) = false:=fun k hk=>bit_and_false_of_d10 hdisj hk
 refine anyF_eq_true (hdj 0 (by decide)) ?_
 refine anyF_eq_true (hdj 1 (by decide)) ?_
 unfold ceF2
 dsimp only
 rw [pop3F_eq (e_bu1 _),pop3F_eq (e_bu2 _),pop3F_eq (e_bu3 _ _),pop3F_eq (e_bu3 _ _),pop3F_eq (e_bu4 _ _)]
 refine anyF_eq_true (hdj 2 (by decide)) ?_
 refine anyF_eq_true (hdj 3 (by decide)) ?_
 refine anyF_eq_true (hdj 4 (by decide)) ?_
 refine anyF_eq_true (hdj 5 (by decide)) ?_
 refine anyF_eq_true (hdj 6 (by decide)) ?_
 refine anyF_eq_true (hdj 8 (by decide)) ?_
 refine anyF_eq_true (hdj 9 (by decide)) ?_
 have hew_le: ewOf9 e9 <= 1023:=by unfold ewOf9;omega
 have hfb_le: or10 (mF 12) (or10 (mF m0) (mF m1)) <= 1023:=or10_le _ _
 have hdeg0: b2n (bit (ewOf9 e9) 0)+b2n (bit (ewOf9 e9) 1)+b2n (bit (ewOf9 e9) 2)+b2n (bit (ewOf9 e9) 3) = degW (ewOf9 e9) 0:=rfl
 have hdeg1: b2n (bit (ewOf9 e9) 0)+b2n (bit (ewOf9 e9) 4)+b2n (bit (ewOf9 e9) 5)+b2n (bit (ewOf9 e9) 6) = degW (ewOf9 e9) 1:=rfl
 have hdeg2: b2n (bit (ewOf9 e9) 1)+b2n (bit (ewOf9 e9) 4)+b2n (bit (ewOf9 e9) 8) = degW (ewOf9 e9) 2:=by unfold degW;rw [h7];rfl
 have hdeg3: b2n (bit (ewOf9 e9) 2)+b2n (bit (ewOf9 e9) 5)+b2n (bit (ewOf9 e9) 9) = degW (ewOf9 e9) 3:=by unfold degW;rw [h7];rfl
 have hdeg4: b2n (bit (ewOf9 e9) 3)+b2n (bit (ewOf9 e9) 6)+b2n (bit (ewOf9 e9) 8)+b2n (bit (ewOf9 e9) 9) = degW (ewOf9 e9) 4:=rfl
 rw [hdeg0,hdeg1,hdeg2,hdeg3,hdeg4]
 rw [if_neg (fun h=>by
   repeat (rw [Bool.or_eq_true] at h)
   rcases h with (h1 | h2) | h3
   · exact Nat.not_lt.mpr _h112 (of_decide_eq_true h1)
   · exact Nat.not_lt.mpr _h114 (of_decide_eq_true h2)
   · exact Nat.not_lt.mpr _h83 (of_decide_eq_true h3))]
 have hifd (p a b: Nat): (if decide (0<p)=true then a else b)=(if 0<p then a else b):=by
   by_cases h: 0<p <;> simp [h]
 refine aR_eq_true (x:=r0) (by rw [hifd];exact hr0.1) (by rw [hifd];exact hr0.2) ?_
 rw [hv0,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (x:=r1) (by rw [hifd];exact hr1.1) (by rw [hifd];exact hr1.2) ?_
 rw [hv1,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (x:=r2) (by rw [hifd];exact hr2.1) (by rw [hifd];exact hr2.2) ?_
 rw [hv2,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (x:=r3) (by rw [hifd];exact hr3.1) (by rw [hifd];exact hr3.2) ?_
 rw [hv3,Bool.not_true,if_neg Bool.false_ne_true]
 refine aR_eq_true (x:=r4) (by rw [hifd];exact hr4.1) (by rw [hifd];exact hr4.2) ?_
 rw [hv4,Bool.not_true,if_neg Bool.false_ne_true]
 rw [← bit_or10_eq _ _ hew_le hfb_le 0 (by decide),← bit_or10_eq _ _ hew_le hfb_le 1 (by decide),
     ← bit_or10_eq _ _ hew_le hfb_le 2 (by decide),← bit_or10_eq _ _ hew_le hfb_le 3 (by decide),
     ← bit_or10_eq _ _ hew_le hfb_le 4 (by decide),← bit_or10_eq _ _ hew_le hfb_le 5 (by decide),
     ← bit_or10_eq _ _ hew_le hfb_le 6 (by decide)]
 exact hleaf
end B13Decide

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := ⟨B13Decide.cny2s, B13Decide.cutm⟩
