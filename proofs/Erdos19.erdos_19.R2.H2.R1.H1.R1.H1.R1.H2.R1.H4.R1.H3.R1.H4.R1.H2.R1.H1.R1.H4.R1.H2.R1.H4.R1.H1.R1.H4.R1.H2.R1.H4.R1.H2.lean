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
private lemma canon_pairs_43 {m0 m1: Nat}
   (hm0: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22)
   (hm1: m1<=31) (hb1: bit m1 1=false) (hb3: bit m0 2=false->bit m1 3=false)
   (h12: pop5 (and5 m1 12)<=1) (hm1p: pop5 m1<=4) (hord: pop5 m0<=pop5 m1)
   (htie: pop5 m0=pop5 m1->score5 m0<=score5 m1) (hov: pop5 (and5 m0 m1)<=1) :
   (m0=0/\(m1=0\/m1=1\/m1=4\/m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=2/\(m1=1\/m1=4\/m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=4/\(m1=4\/m1=5\/m1=8\/m1=9\/m1=16\/m1=17\/m1=20\/m1=21\/m1=24\/m1=25)) \/
   (m0=6/\(m1=5\/m1=9\/m1=17\/m1=20\/m1=21\/m1=24\/m1=25)) \/
   (m0=16/\(m1=5\/m1=16\/m1=17\/m1=20\/m1=21)) \/
   (m0=18/\(m1=17\/m1=20\/m1=21)) \/
   (m0=20/\(m1=24\/m1=25)) \/
   (m0=22/\(m1=25)):=by
 have hall: ((List.range 32).all fun k =>
     if !bit k 1&&pop5 (and5 k 12)<=1&&pop5 k<=4 then
       (!(!bit k 3&&pop5 (and5 0 k)<=1)||(k==0||k==1||k==4||k==5||k==16||k==17||k==20||k==21)) &&
       (!(!bit k 3&&1<=pop5 k&&(pop5 k != 1||1<=score5 k)&&pop5 (and5 2 k)<=1)||(k==1||k==4||k==5||k==16||k==17||k==20||k==21)) &&
       (!(1<=pop5 k&&(pop5 k != 1||2<=score5 k)&&pop5 (and5 4 k)<=1)||(k==4||k==5||k==8||k==9||k==16||k==17||k==20||k==21||k==24||k==25)) &&
       (!(2<=pop5 k&&(pop5 k != 2||3<=score5 k)&&pop5 (and5 6 k)<=1)||(k==5||k==9||k==17||k==20||k==21||k==24||k==25)) &&
       (!(!bit k 3&&1<=pop5 k&&(pop5 k != 1||4<=score5 k)&&pop5 (and5 16 k)<=1)||(k==5||k==16||k==17||k==20||k==21)) &&
       (!(!bit k 3&&2<=pop5 k&&(pop5 k != 2||5<=score5 k)&&pop5 (and5 18 k)<=1)||(k==17||k==20||k==21)) &&
       (!(2<=pop5 k&&(pop5 k != 2||6<=score5 k)&&pop5 (and5 20 k)<=1)||(k==24||k==25)) &&
       (!(3<=pop5 k&&(pop5 k != 3||7<=score5 k)&&pop5 (and5 22 k)<=1)||(k==25))
     else true)=true:=by decide
 rw [List.all_eq_true] at hall
 have hk:=hall m1 (List.mem_range.mpr (by omega))
 have hcond: (!bit m1 1&&pop5 (and5 m1 12)<=1&&pop5 m1<=4)=true:=by
   simp [hb1,h12,hm1p]
 rw [if_pos hcond] at hk
 simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at hk
 rcases hm0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   rcases hk.1.1.1.1.1.1.1 with h | h
   · simp [h3,hov] at h
   · simpa [or_assoc] using h
 · right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/1<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;left;refine ⟨rfl,?_⟩
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/2<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;left;refine ⟨rfl,?_⟩
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/3<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 1<=pop5 m1:=hord
   have ht: pop5 m1≠1\/4<=score5 m1:=if h: pop5 m1=1 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;left;refine ⟨rfl,?_⟩
   have h3:=hb3 rfl
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/5<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.1.2 with h | h
   · simp [h3,hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;right;left;refine ⟨rfl,?_⟩
   have hp1: 2<=pop5 m1:=hord
   have ht: pop5 m1≠2\/6<=score5 m1:=if h: pop5 m1=2 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.1.2 with h | h
   · simp [hp1,hov] at h;omega
   · simpa [or_assoc] using h
 · right;right;right;right;right;right;right;refine ⟨rfl,?_⟩
   have hp1: 3<=pop5 m1:=hord
   have ht: pop5 m1≠3\/7<=score5 m1:=if h: pop5 m1=3 then Or.inr (htie h.symm) else Or.inl h
   rcases hk.2 with h | h
   · simp [hp1,hov] at h;omega
   · exact h
private lemma mp0_ba1_le_2 (tdw e: Nat): mp0 tdw 0 e 1<=2:=by
 unfold mp0;dsimp only;split_ifs <;> omega
private lemma cmcf (hG1: G1) (hG2: G2) (hG3: G3) (hG4: G4) {m0 m1 p0 p1: Nat}
   (hm0: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22)
   (hm1: m1<=31) (hb1: bit m1 1=false) (hb3: bit m0 2=false->bit m1 3=false)
   (h12: pop5 (and5 m1 12)<=1) (hm1p: pop5 m1<=4) (hord: pop5 m0<=pop5 m1)
   (htie: pop5 m0=pop5 m1->score5 m0<=score5 m1) (hov: pop5 (and5 m0 m1)<=1)
   (hp0: p0<=2) (hp1: p1<=2) :
   cm01 m0 m1 p0 p1=false:=by
 rcases canon_pairs_43 hm0 hm1 hb1 hb3 h12 hm1p hord htie hov with
   ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,rfl⟩
 · exact hG4.1 m1 p0 p1 h hp0 hp1
 · exact hG1.2 m1 p0 p1 h hp0 hp1
 · exact hG2 m1 p0 p1 h hp0 hp1
 · exact hG3.1 m1 p0 p1 h hp0 hp1
 · exact hG4.2.1 m1 p0 p1 h hp0 hp1
 · exact hG4.2.2 m1 p0 p1 h hp0 hp1
 · exact hG3.2.1 m1 p0 p1 h hp0 hp1
 · exact hG3.2.2 p0 p1 hp0 hp1

end B13Decide
namespace B13C
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 B13Decide
open scoped Classical
private lemma _mf {α} {s: Finset α} {p: α -> Prop} [DecidablePred p] {a}: a ∈ s.filter p -> a ∈ s /\ p a:=Finset.mem_filter.mp
private lemma _mfr {α} {s: Finset α} {p: α -> Prop} [DecidablePred p] {a}: a ∈ s /\ p a -> a ∈ s.filter p:=Finset.mem_filter.mpr
private lemma _mi {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s ∩ t -> a ∈ s /\ a ∈ t:=Finset.mem_inter.mp
private lemma _mir {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s /\ a ∈ t -> a ∈ s ∩ t:=Finset.mem_inter.mpr
private lemma _ms {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s \ t -> a ∈ s /\ a ∉ t:=Finset.mem_sdiff.mp
private lemma _msr {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s /\ a ∉ t -> a ∈ s \ t:=Finset.mem_sdiff.mpr
private lemma _clc {α} {s t: Finset α}: s ⊆ t -> s.card <= t.card:=Finset.card_le_card
private lemma _dl {α} {s t: Finset α}: Disjoint s t -> ∀ {a},a ∈ s -> a ∉ t:=Finset.disjoint_left.mp
private lemma _mu {α} [DecidableEq α] {s t: Finset α} {a}: a ∈ s ∪ t -> a ∈ s \/ a ∈ t:=Finset.mem_union.mp
private lemma _mim {α β} [DecidableEq β] {s: Finset α} {f: α -> β} {b}: b ∈ s.image f -> ∃ a ∈ s,f a = b:=Finset.mem_image.mp
private lemma _cud {α} [DecidableEq α] {s t: Finset α}: Disjoint s t -> (s ∪ t).card = s.card + t.card:=Finset.card_union_of_disjoint
private lemma _cin {α} [DecidableEq α] {s: Finset α} {a}: a ∉ s -> (insert a s).card = s.card + 1:=Finset.card_insert_of_notMem
private lemma bna {M: S} {c: Paint M 7} {A: Assign} (hA: Valid c A)
   (hmin: ∀ D,Valid c D->phi M A<=phi M D) {x y: V} (he: ({x,y}: B)∈remaining M A)
   {col: I} (hx: col∉used c A x) (hy: col∉used c A y): False :=
 (_mu ((no_add hA hmin he).symm▸mem_univ col)).elim hx hy
private lemma c2_eq_choose (n: Nat): c2 n=n.choose 2:=by
 rw [c2,Nat.choose_two_right]
private lemma hc2_mono {a b: Nat} (h: a<=b): c2 a<=c2 b:=by
 rw [c2_eq_choose,c2_eq_choose];exact Nat.choose_le_choose 2 h
set_option maxHeartbeats 800000 in
private lemma b14_swap_le_eight {L M: S} (hM: QuadCore L M)
   {c: Paint M 7}
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y z: V} {f: I} (hrx: rdeg M A x=6)
   (hxy: ({x,y}: B)∈remaining M A)
   (hpyz: (({y,z}: B),f)∈A) (hfx: f∉used c A x) :
   5<=rdeg M A z/\pd M z<=8:=by
 have hge:=(swap_rdeg_ge hA hmin hxy hpyz hfx).2
 have hrz_ge5: 5<=rdeg M A z:=by omega
 have hrz_le6: rdeg M A z<=6:=hr6 A hA hmin z
 have hpd9: pd M z<=9:=pd_le_nine hM z
 have hsp:=residual_split hA z
 refine ⟨hrz_ge5,?_⟩
 by_cases hrz5: rdeg M A z=5
 · by_contra hgt
   have hacz: ac A z=4:=by omega
   let D: Assign:=insert (({x,y}: B),f) (A.erase (({y,z}: B),f))
   obtain ⟨hD,hphi,_,hDz,haczD,_,_,_⟩:=swap_tie_of_rdeg6_5 hA hrx hrz5 hxy hpyz hfx
   have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
   change ac D z + 1 = ac A z at haczD
   exact hno63 D hD hDmin z hDz (by omega)
 · have hrz6: rdeg M A z=6:=by omega
   by_contra hgt
   have hacz: ac A z=3:=by omega
   exact hno63 A hA hmin z hrz6 hacz
private lemma b14_swap_add_of_rdeg5 {M: S} {c: Paint M 7}
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y z: V} {f col: I} (hrx: rdeg M A x=6) (hrz: rdeg M A z=5)
   (hxy: ({x,y}: B)∈remaining M A)
   (hpyz: (({y,z}: B),f)∈A) (hfx: f∉used c A x)
   (hcz: col∉used c A z): col∈used c A y:=by
 by_contra hcy
 have hcolf: col≠f:=fun h=>hcy (h▸mem_union_right _ (mem_pc.mpr ⟨_,hpyz,by simp,rfl⟩))
 obtain ⟨hD,hphi,_,_,_,_,_,_⟩:=swap_tie_of_rdeg6_5 hA hrx hrz hxy hpyz hfx
 let D: Assign:=insert (({x,y}: B),f) (A.erase (({y,z}: B),f))
 have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
 have hyzD: ({y,z}: B)∈remaining M D:=by
   have hxy' : ({y,x}: B)∈remaining M A := by rwa [Finset.pair_comm]
   have hDeq : D = insert (({y,x}: B),f) (A.erase (({y,z}: B),f)) := by simp only [D, Finset.pair_comm]
   rw [hDeq, mem_remaining_swap hA hpyz hxy']
   exact mem_insert_self _ _
 have hczD: col∉used c D z:=by
   intro hmem
   rcases _mu hmem with ht | hp
   · exact hcz (mem_union_left _ ht)
   · obtain ⟨p,hpD,hzp,hpc⟩:=mem_pc.mp hp
     rcases mem_insert.mp hpD with rfl | hpE
     · exact hcolf hpc.symm
     · exact hcz (mem_union_right _ (mem_pc.mpr ⟨p,(mem_erase.mp hpE).2,hzp,hpc⟩))
 have hcyD: col∉used c D y:=by
   intro hmem
   rcases _mu hmem with ht | hp
   · exact hcy (mem_union_left _ ht)
   · obtain ⟨p,hpD,hyp,hpc⟩:=mem_pc.mp hp
     rcases mem_insert.mp hpD with rfl | hpE
     · exact hcolf hpc.symm
     · exact hcy (mem_union_right _ (mem_pc.mpr ⟨p,(mem_erase.mp hpE).2,hyp,hpc⟩))
 exact bna hD hDmin hyzD hcyD hczD
private lemma b14_y5_props {L M: S} (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x y1 y2: V} {f: I} (hrx: rdeg M A x=6)
   (hux3: (used c A x).card=3)
   (hy1: ({x,y1}: B)∈remaining M A) (hy2: ({x,y2}: B)∈remaining M A)
   (hp: (({y1,y2}: B),f)∈A) (hfx: f∉used c A x) :
   rdeg M A y2=5/\pd M y2<=8/\used c A y2=(univ: Finset I) \ used c A x /\
   2<=ac A y2/\7<=pd M y2:=by
 obtain ⟨hr5,hpd8⟩:=b14_swap_le_eight hM hr6 hno63 hA hmin hrx hy1 hp hfx
 have hsub: (univ: Finset I) \ used c A x⊆used c A y2:=by
   intro col hcol
   by_contra hcy
   exact bna hA hmin hy2 (_ms hcol).2 hcy
 have hF4: ((univ: Finset I) \ used c A x).card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
 have huc_ge4: 4<=(used c A y2).card:=(by rw [← hF4];exact _clc hsub)
 have huc:=used_card hc hA y2
 have hdb:=d_bound hM y2
 have hsp:=residual_split hA y2
 have hr_eq5: rdeg M A y2=5:=by omega
 have huc_eq4: (used c A y2).card=4:=by omega
 have hueq: used c A y2=(univ: Finset I) \ used c A x :=
   (eq_of_subset_of_card_le hsub (by omega)).symm
 exact ⟨hr_eq5,hpd8,hueq,by omega,by omega⟩
private lemma bw01 {L M: S} (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w y: V} {i: I}
   (hrx: rdeg M A x=6) (hux3: (used c A x).card=3)
   (hpw: (({x,w}: B),i)∈A)
   (hxy: ({x,y}: B)∈remaining M A)
   (hry: rdeg M A y=5)
   (huy: used c A y=(univ: Finset I) \ used c A x) :
   (univ: Finset I) \ used c A x⊆used c A w /\
   4<=rdeg M A w/\rdeg M A w<=5/\7<=pd M w /\
   ({w,y}: B)∉remaining M A:=by
 let F0:=(univ: Finset I) \ used c A x
 have hF0_4: F0.card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
 have _h184: i∈used c A x:=mem_union_right _ (mem_pc.mpr ⟨_,hpw,by simp,rfl⟩)
 have _h153: i∉used c A y:=by rw [huy];exact fun h=>(_ms h).2 _h184
 have hwy_ne: w≠y:=fun h=>by
   subst h
   exact (_ms hxy).2 (mem_image.mpr ⟨_,hpw,rfl⟩)
 have _h202: F0⊆used c A w:=by
   intro f hfF0
   by_contra hfw
   have hfx: f∉used c A x:=(_ms hfF0).2
   let D: Assign:=insert (({x,w}: B),f) (A.erase (({x,w}: B),i))
   obtain ⟨hD,hrem,_,hphi,hix,_h118⟩:=recolor_preserve_phi hA hpw hfx hfw
   have hDmin: ∀ F,Valid c F->phi M D<=phi M F:=fun F hF=>hphi.symm▸hmin F hF
   have hyx: y≠x:=(mem_pair_ne (_ms hxy).1).symm
   have hiyD: i∉used c D y:=by rw [_h118 y hyx hwy_ne.symm];exact _h153
   exact bna hD hDmin (hrem.symm▸hxy) hix hiyD
 have hr4: 4<=rdeg M A w:=by
   have hxy': ({y,x}: B)∈remaining M A:=by rw [Finset.pair_comm];exact hxy
   have hge:=(swap_rdeg_ge hA hmin hxy' hpw _h153).2
   omega
 have hi_in_w: i∈used c A w:=mem_union_right _ (mem_pc.mpr ⟨_,hpw,by simp,rfl⟩)
 have _h183: i∉F0:=fun h=>(_ms h).2 _h184
 have huw_ge5: 5<=(used c A w).card:=by
   have hs:=_clc (insert_subset hi_in_w _h202)
   rw [_cin _h183,hF0_4] at hs;exact hs
 have huc:=used_card hc hA w
 have hdb:=d_bound hM w
 have hsp:=residual_split hA w
 have hpd9:=pd_le_nine hM w
 have hr5: rdeg M A w<=5:=by omega
 have hpd7: 7<=pd M w:=by omega
 have hnowy: ({w,y}: B)∉remaining M A:=by
   intro hwyE
   have _h33: used c A w∪used c A y=univ:=by
     ext col;simp only [mem_union,mem_univ,iff_true]
     by_contra hne;push_neg at hne
     exact bna hA hmin hwyE hne.1 hne.2
   have hsub_u: used c A w∪used c A y=used c A w:=by
     rw [huy];exact union_eq_left.mpr _h202
   have hu7: (used c A w).card=7:=by
     rw [← hsub_u,_h33,card_univ,Fintype.card_fin]
   omega
 exact ⟨_h202,hr4,hr5,hpd7,hnowy⟩
private lemma bny3 {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w0 w1 w2 w3 w4: V} {i0 i1: I}
   (hrx: rdeg M A x=6) (hacx: ac A x=2) (hux3: (used c A x).card=3)
   (hw01: w0≠w1) (hw02: w0≠w2) (hw03: w0≠w3) (hw04: w0≠w4)
   (hw12: w1≠w2) (hw13: w1≠w3) (hw14: w1≠w4)
   (hw23: w2≠w3) (hw24: w2≠w4) (hw34: w3≠w4)
   (hw0x: w0≠x) (hw1x: w1≠x) (hw2x: w2≠x) (hw3x: w3≠x) (hw4x: w4≠x)
   (hWeq: (univ: Finset V) \ insert x (nb (remaining M A) x)={w0,w1,w2,w3,w4})
   (hp0: (({x,w0}: B),i0)∈A) (hp1: (({x,w1}: B),i1)∈A)
   (hY5_ge3: 3<=((nb (remaining M A) x).filter fun y =>
     ∃ f∈(univ: Finset I) \ used c A x,∃ y'∈nb (remaining M A) x,(({y,y'}: B),f)∈A).card) :
   False:=by
 let E:=remaining M A
 let Y:=nb E x
 let W: B:={w0,w1,w2,w3,w4}
 let F0: Finset I:=(univ: Finset I) \ used c A x
 let Y5: B:=Y.filter fun y=>∃ f∈F0,∃ y'∈Y,(({y,y'}: B),f)∈A
 have hY6: Y.card=6:=(nb_card (fun e he=>pair2 (_ms he).1) x).trans hrx
 have hxY: x∉Y:=fun hx=>mem_pair_ne (_ms (mem_nb.mp hx)).1 rfl
 have hxW: x∉W:=by simp [W,hw0x.symm,hw1x.symm,hw2x.symm,hw3x.symm,hw4x.symm]
 have _h5: Disjoint Y W:=by
   rw [disjoint_left];intro v hvY hvW
   exact (_ms ((by rw [hWeq];exact hvW))).2 (mem_insert_of_mem hvY)
 have hpart: insert x (Y∪W)=univ:=by
   ext v;simp only [mem_insert,mem_union,mem_univ,iff_true]
   by_cases hvx: v=x
   · exact Or.inl hvx
   · by_cases hvY: v∈Y
     · exact Or.inr (Or.inl hvY)
     · exact Or.inr (Or.inr (by change v∈({w0,w1,w2,w3,w4}: B);rw [← hWeq];exact _msr ⟨mem_univ v,by simp only [mem_insert,not_or];exact ⟨hvx,hvY⟩⟩))
 have hF0_4: F0.card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hux3]
 have _h8: Y5⊆Y:=filter_subset _ _
 have hY5_p: ∀ y∈Y5,rdeg M A y=5/\pd M y<=8/\used c A y=F0/\2<=ac A y/\7<=pd M y:=by
   intro y hy
   obtain ⟨hyY,f,hfF0,y',hy'Y,hp⟩:=_mf hy
   have hp': (({y',y}: B),f)∈A:=by rw [Finset.pair_comm];exact hp
   exact b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY) hp' (_ms hfF0).2
 have hY5_3: 3<=Y5.card:=hY5_ge3
 obtain ⟨y0,hy0⟩:=card_pos.mp (by omega: 0<Y5.card)
 have hy0p:=hY5_p y0 hy0
 have hw0p:=bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (_h8 hy0)) hy0p.1 hy0p.2.2.1
 have hw1p:=bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (_h8 hy0)) hy0p.1 hy0p.2.2.1
 have _h148: ∀ y∈Y5,({w0,y}: B)∉E:=fun y hy =>
   (bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (_h8 hy)) (hY5_p y hy).1 (hY5_p y hy).2.2.1).2.2.2.2
 have _h147: ∀ y∈Y5,({w1,y}: B)∉E:=fun y hy =>
   (bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (_h8 hy)) (hY5_p y hy).1 (hY5_p y hy).2.2.1).2.2.2.2
 have hnoY5_Y5: ∀ y1∈Y5,∀ y2∈Y5,({y1,y2}: B)∉E:=by
   intro y1 hy1 y2 hy2 hE
   have hu: used c A y1∪used c A y2=univ:=by
     ext col;simp only [mem_union,mem_univ,iff_true]
     by_contra h;push_neg at h;exact bna hA hmin hE h.1 h.2
   rw [(hY5_p y1 hy1).2.2.1,(hY5_p y2 hy2).2.2.1,union_self] at hu
   have:=congrArg Finset.card hu
   rw [hF0_4,card_univ,Fintype.card_fin] at this;omega
 let W234: B:={w2,w3,w4}
 let Yr: B:=Y \ Y5
 let Sset: B:=Yr∪W234
 have hW234_3: W234.card=3:=by simp [W234,hw23,hw24,hw34]
 have _h106: Disjoint Yr W234:=_h5.mono sdiff_subset (by intro v hv;simp only [W234,W,mem_insert,mem_singleton] at hv ⊢;rcases hv with rfl|rfl|rfl <;> simp)
 have _h14: ∀ v: V,(nb E v).card=rdeg M A v:=fun v=>nb_card (fun e he=>pair2 (_ms he).1) v
 have _h157: ∀ y∈Y5,(nb E y∩Sset).card=4:=by
   intro y hy
   have hx_in: x∈nb E y:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp (_h8 hy)
   have hsub: nb E y⊆insert x Sset:=by
     intro u hu
     have huE: ({y,u}: B)∈E:=mem_nb.mp hu
     have huAll: u∈insert x (Y∪W):=(by rw [hpart];exact mem_univ u)
     rcases mem_insert.mp huAll with rfl | hYW
     · exact mem_insert_self _ _
     · rcases _mu hYW with huY | huW
       · by_cases hu5: u∈Y5
         · exact (hnoY5_Y5 y hy u hu5 huE).elim
         · exact mem_insert_of_mem (mem_union_left _ (_msr ⟨huY,hu5⟩))
       · rcases (show u=w0\/u=w1\/u=w2\/u=w3\/u=w4 by simpa [W] using huW) with
           rfl | rfl | rfl | rfl | rfl
         · exact (_h148 y hy (by rw [Finset.pair_comm];exact huE)).elim
         · exact (_h147 y hy (by rw [Finset.pair_comm];exact huE)).elim
         · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
         · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
         · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
   have hxS: x∉Sset:=by
     intro hx;rcases _mu hx with h1 | h2
     · exact hxY (_ms h1).1
     · rcases (show x=w2\/x=w3\/x=w4 by simpa only [W234,mem_insert,mem_singleton] using h2) with rfl|rfl|rfl <;> exact hxW (by simp [W])
   have heq: nb E y=insert x (nb E y∩Sset):=by
     ext u;simp only [mem_insert,mem_inter]
     constructor
     · intro hu;rcases mem_insert.mp (hsub hu) with rfl | hS
       · exact Or.inl rfl
       · exact Or.inr ⟨hu,hS⟩
     · rintro (rfl | ⟨hu,_⟩);exact hx_in;exact hu
   have hc:=congrArg Finset.card heq
   rw [_h14 y,(hY5_p y hy).1,_cin (fun h=>hxS (_mi h).2)] at hc
   omega
 have _h110: ∀ w∈({w0,w1}: B),(nb E w∩Sset).card≥3:=by
   intro w hw
   have _h182: nb E w⊆insert w0 (insert w1 Sset):=by
     intro u hu
     have huE: ({w,u}: B)∈E:=mem_nb.mp hu
     have huAll: u∈insert x (Y∪W):=(by rw [hpart];exact mem_univ u)
     rcases mem_insert.mp huAll with rfl | hYW
     · exfalso
       have hwW: w∈W:=by rcases (show w=w0\/w=w1 by simpa using hw) with rfl | rfl <;> simp [W]
       exact _dl _h5 (mem_nb.mpr (by rw [Finset.pair_comm];exact huE)) hwW
     · rcases _mu hYW with huY | huW
       · by_cases hu5: u∈Y5
         · rcases (show w=w0\/w=w1 by simpa using hw) with rfl | rfl
           · exact (_h148 u hu5 huE).elim
           · exact (_h147 u hu5 huE).elim
         · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (_msr ⟨huY,hu5⟩)))
       · rcases (show u=w0\/u=w1\/u=w2\/u=w3\/u=w4 by simpa [W] using huW) with
           rfl | rfl | rfl | rfl | rfl
         · exact mem_insert_self _ _
         · exact mem_insert_of_mem (mem_insert_self _ _)
         · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
         · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
         · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [W234])))
   have hself: w∉nb E w:=fun h=>mem_pair_ne (_ms (mem_nb.mp h)).1 rfl
   have hr4: 4<=(nb E w).card:=by
     rw [_h14 w]
     rcases (show w=w0\/w=w1 by simpa using hw) with rfl | rfl
     · exact hw0p.2.1
     · exact hw1p.2.1
   have _h118: ∃ o: V,nb E w⊆insert o (nb E w∩Sset):=by
     rcases (show w=w0\/w=w1 by simpa using hw) with rfl | rfl
     · refine ⟨w1,fun u hu=>?_⟩
       rcases mem_insert.mp (_h182 hu) with rfl | h1
       · exact (hself hu).elim
       · rcases mem_insert.mp h1 with rfl | hS
         · exact mem_insert_self _ _
         · exact mem_insert_of_mem (_mir ⟨hu,hS⟩)
     · refine ⟨w0,fun u hu=>?_⟩
       rcases mem_insert.mp (_h182 hu) with rfl | h1
       · exact mem_insert_self _ _
       · rcases mem_insert.mp h1 with rfl | hS
         · exact (hself hu).elim
         · exact mem_insert_of_mem (_mir ⟨hu,hS⟩)
   obtain ⟨o,ho⟩:=_h118
   have hle:=(_clc ho).trans (card_insert_le _ _)
   omega
 let Aset: B:=insert x ({w0,w1}∪Y5)
 have hdisj_AS: Disjoint Aset Sset:=by
   rw [disjoint_left];intro v hvA hvS
   rcases mem_insert.mp hvA with rfl | hv2
   · rcases _mu hvS with hYr | hW2
     · exact hxY (_ms hYr).1
     · exact hxW (by simp only [W234,W,mem_insert,mem_singleton] at hW2 ⊢;rcases hW2 with rfl|rfl|rfl <;> simp)
   · rcases _mu hv2 with hw01m | hy5m
     · rcases _mu hvS with hYr | hW2
       · have hwW: v∈W:=by rcases (show v=w0\/v=w1 by simpa using hw01m) with rfl | rfl <;> simp [W]
         exact _dl _h5 (_ms hYr).1 hwW
       · rcases (show v=w0\/v=w1 by simpa using hw01m) with rfl | rfl <;>
           simp [W234,hw02,hw03,hw04,hw12,hw13,hw14] at hW2
     · rcases _mu hvS with hYr | hW2
       · exact (_ms hYr).2 hy5m
       · exact _dl _h5 (_h8 hy5m) (by simp only [W234,W,mem_insert,mem_singleton] at hW2 ⊢;rcases hW2 with rfl|rfl|rfl <;> simp)
 have hsum_AS: ∑ a∈Aset,(nb E a∩Sset).card = ∑ v∈Sset,(nb E v∩Aset).card:=by
   calc ∑ a∈Aset,(nb E a∩Sset).card
       = ∑ a∈Aset,∑ v∈Sset,if ({a,v}: B)∈E then 1 else 0:=by
         refine sum_congr rfl fun a _=>?_
         have: (Sset.filter fun v=>({a,v}: B)∈E)=nb E a∩Sset:=by
           ext v;simp [mem_nb,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
     _ = ∑ v∈Sset,∑ a∈Aset,if ({a,v}: B)∈E then 1 else 0:=sum_comm
     _ = ∑ v∈Sset,(nb E v∩Aset).card:=by
         refine sum_congr rfl fun v _=>?_
         have: (Aset.filter fun a=>({a,v}: B)∈E)=nb E v∩Aset:=by
           ext a;simp [mem_nb,Finset.pair_comm,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
 have _h204: 3*Y5.card+12 <= ∑ a∈Aset,(nb E a∩Sset).card:=by
   have _h51: x∉({w0,w1}∪Y5: B):=by
     have hxY5: x∉Y5:=fun h=>hxY (_h8 h);simp [hw0x.symm,hw1x.symm,hxY5]
   have _h85: Disjoint ({w0,w1}: B) Y5 :=
     _h5.symm.mono (by intro v hv;rcases (show v=w0\/v=w1 by simpa using hv) with rfl | rfl <;> simp [W]) _h8
   rw [show Aset=insert x ({w0,w1}∪Y5) from rfl,sum_insert _h51,sum_union _h85,sum_pair hw01]
   have hx_Yr: Yr⊆nb E x∩Sset:=fun v hv=>_mir ⟨(_ms hv).1,mem_union_left _ hv⟩
   have hx_ge: 6 - Y5.card<=(nb E x∩Sset).card:=by
     have hYr_c: Yr.card=6 - Y5.card:=by rw [card_sdiff_of_subset _h8,hY6]
     exact (by rw [← hYr_c];exact _clc hx_Yr)
   have hw0_ge:=_h110 w0 (by simp)
   have hw1_ge:=_h110 w1 (by simp)
   have _h23: ∑ y∈Y5,(nb E y∩Sset).card=4*Y5.card:=by
     calc ∑ y∈Y5,(nb E y∩Sset).card = ∑ _y∈Y5,4:=sum_congr rfl _h157
       _=4*Y5.card:=by rw [sum_const,smul_eq_mul,mul_comm]
   omega
 have hS_rdeg: 3*Y5.card+12 <= ∑ v∈Sset,rdeg M A v:=by
   calc 3*Y5.card+12 <= ∑ a∈Aset,(nb E a∩Sset).card:=_h204
     _ = ∑ v∈Sset,(nb E v∩Aset).card:=hsum_AS
     _ <= ∑ v∈Sset,rdeg M A v:=sum_le_sum fun v _=>(_clc inter_subset_left).trans (le_of_eq (_h14 v))
 have hY5_S_dc: 4*Y5.card=(∑ z∈Yr,(nb E z∩Y5).card)+(∑ w∈W234,(nb E w∩Y5).card):=by
   have h1: ∑ y∈Y5,(nb E y∩Sset).card = ∑ v∈Sset,(nb E v∩Y5).card:=by
     calc ∑ y∈Y5,(nb E y∩Sset).card
         = ∑ y∈Y5,∑ v∈Sset,if ({y,v}: B)∈E then 1 else 0:=by
           refine sum_congr rfl fun y _=>?_
           have: (Sset.filter fun v=>({y,v}: B)∈E)=nb E y∩Sset:=by ext v;simp [mem_nb,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
       _ = ∑ v∈Sset,∑ y∈Y5,if ({y,v}: B)∈E then 1 else 0:=sum_comm
       _ = ∑ v∈Sset,(nb E v∩Y5).card:=by
           refine sum_congr rfl fun v _=>?_
           have: (Y5.filter fun y=>({y,v}: B)∈E)=nb E v∩Y5:=by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
   have _h23: ∑ y∈Y5,(nb E y∩Sset).card=4*Y5.card:=by
     calc ∑ y∈Y5,(nb E y∩Sset).card = ∑ _y∈Y5,4:=sum_congr rfl _h157
       _=4*Y5.card:=by rw [sum_const,smul_eq_mul,mul_comm]
   rw [← _h23,h1,sum_union _h106]
 have hW234_le: ∑ w∈W234,(nb E w∩Y5).card<=3*Y5.card:=by
   calc ∑ w∈W234,(nb E w∩Y5).card <= ∑ _w∈W234,Y5.card :=
         sum_le_sum fun w _=>_clc inter_subset_right
     _=3*Y5.card:=by rw [sum_const,smul_eq_mul,hW234_3]
 have _h197: Y5.card <= ∑ z∈Yr,(nb E z∩Y5).card:=by omega
 let Z: B:=Yr.filter fun z=>0<(nb E z∩Y5).card
 have _h60: ∀ z∈Z,(nb E z∩Y5).card<=2/\4+(nb E z∩Y5).card<=ac A z:=by
   intro z hz
   obtain ⟨hzYr,hpos⟩:=_mf hz
   obtain ⟨y,hy⟩:=card_pos.mp hpos
   obtain ⟨hzyE,hy5⟩:=_mi hy
   have hzY: z∈Y:=(_ms hzYr).1
   have hF0z: F0⊆used c A z:=fun f hf=>by
     by_contra hfz;exact bna hA hmin (mem_nb.mp hzY) (_ms hf).2 hfz
   have _h33: used c A z∪used c A y=univ:=by
     ext col;simp only [mem_union,mem_univ,iff_true]
     by_contra h;push_neg at h;exact bna hA hmin (mem_nb.mp hzyE) h.1 h.2
   have huz7: (used c A z).card=7:=by
     rw [(hY5_p y hy5).2.2.1,union_eq_left.mpr hF0z] at _h33
     rw [_h33,card_univ,Fintype.card_fin]
   have hx_in: x∈nb E z:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hzY
   have _h51: x∉nb E z∩Y5:=fun h=>hxY (_h8 (_mi h).2)
   have hr_ge: 1+(nb E z∩Y5).card<=rdeg M A z:=by
     rw [← _h14 z]
     have hle:=_clc (insert_subset hx_in inter_subset_left: insert x (nb E z∩Y5)⊆nb E z)
     rw [_cin _h51] at hle;omega
   have huc:=used_card hc hA z
   have hdb:=d_bound hM z
   have hsp:=residual_split hA z
   have hpd9:=pd_le_nine hM z
   omega
 have _h88: ∑ z∈Yr,(nb E z∩Y5).card = ∑ z∈Z,(nb E z∩Y5).card:=by
   rw [← sum_filter_add_sum_filter_not Yr (fun z=>0<(nb E z∩Y5).card)]
   have h0: ∑ z∈Yr.filter (fun z=>¬ 0<(nb E z∩Y5).card),(nb E z∩Y5).card=0 :=
     sum_eq_zero fun z hz=>by have:=(_mf hz).2;omega
   rw [h0,add_zero]
 have h2Z: Y5.card<=2*Z.card:=by
   calc Y5.card <= ∑ z∈Z,(nb E z∩Y5).card:=(by rw [← _h88];exact _h197)
     _ <= ∑ _z∈Z,2:=sum_le_sum fun z hz=>(_h60 z hz).1
     _=2*Z.card:=by rw [sum_const,smul_eq_mul,mul_comm]
 have hZ_ac: 4*Z.card+Y5.card <= ∑ z∈Z,ac A z:=by
   calc 4*Z.card+Y5.card<=(∑ _z∈Z,4) + ∑ z∈Z,(nb E z∩Y5).card:=by
         rw [sum_const,smul_eq_mul,mul_comm];omega
     _ = ∑ z∈Z,(4+(nb E z∩Y5).card):=(sum_add_distrib).symm
     _ <= ∑ z∈Z,ac A z:=sum_le_sum fun z hz=>(_h60 z hz).2
 have hS_ac: 11 <= ∑ v∈Sset,ac A v:=by
   have hZsub: Z⊆Sset:=(filter_subset _ _).trans subset_union_left
   have hle : ∑ v∈Z, ac A v <= ∑ v∈Sset, ac A v := sum_le_sum_of_subset_of_nonneg hZsub (fun _ _ _=>Nat.zero_le _)
   omega
 have huniv: Aset∪Sset=univ:=by
   ext v;simp only [mem_union,mem_univ,iff_true]
   have hvAll: v∈insert x (Y∪W):=(by rw [hpart];exact mem_univ v)
   rcases mem_insert.mp hvAll with rfl | hYW
   · exact Or.inl (mem_insert_self _ _)
   · rcases _mu hYW with hvY | hvW
     · by_cases hv5: v∈Y5
       · exact Or.inl (mem_insert_of_mem (mem_union_right _ hv5))
       · exact Or.inr (mem_union_left _ (_msr ⟨hvY,hv5⟩))
     · rcases (show v=w0\/v=w1\/v=w2\/v=w3\/v=w4 by simpa [W] using hvW) with
         rfl | rfl | rfl | rfl | rfl
       · exact Or.inl (mem_insert_of_mem (mem_union_left _ (by simp)))
       · exact Or.inl (mem_insert_of_mem (mem_union_left _ (by simp)))
       · exact Or.inr (mem_union_right _ (by simp [W234]))
       · exact Or.inr (mem_union_right _ (by simp [W234]))
       · exact Or.inr (mem_union_right _ (by simp [W234]))
 have _h175:=sum_pd_le_72 hL hM
 rw [← huniv,sum_union hdisj_AS] at _h175
 have _h51: x∉({w0,w1}∪Y5: B):=by
   have hxY5: x∉Y5:=fun h=>hxY (_h8 h);simp [hw0x.symm,hw1x.symm,hxY5]
 have _h85: Disjoint ({w0,w1}: B) Y5 :=
   _h5.symm.mono (by intro v hv;rcases (show v=w0\/v=w1 by simpa using hv) with rfl | rfl <;> simp [W]) _h8
 have hA_pd: 22+7*Y5.card <= ∑ v∈Aset,pd M v:=by
   rw [show Aset=insert x ({w0,w1}∪Y5) from rfl,sum_insert _h51,sum_union _h85,sum_pair hw01]
   have hpdx: pd M x=8:=by rw [← residual_split hA x,hrx,hacx]
   have hY5_pd: 7*Y5.card <= ∑ y∈Y5,pd M y:=by
     calc 7*Y5.card = ∑ _y∈Y5,7:=by rw [sum_const,smul_eq_mul,mul_comm]
       _ <= ∑ y∈Y5,pd M y:=sum_le_sum fun y hy=>(hY5_p y hy).2.2.2.2
   omega
 have hS_pd: 3*Y5.card+23 <= ∑ v∈Sset,pd M v:=by
   have hsp: ∑ v∈Sset,pd M v=(∑ v∈Sset,rdeg M A v)+(∑ v∈Sset,ac A v):=by
     rw [← sum_add_distrib];exact sum_congr rfl fun v _=>(residual_split hA v).symm
   omega
 omega
private lemma minC2_le_sum {α: Type*} [DecidableEq α] (K: Finset α) (f: α->Nat)
   (hk1: 1<=K.card) (hk3: K.card<=3) (hf: ∀ a∈K,f a<=4) :
   minC2 K.card (∑ a∈K,f a) <= ∑ a∈K,c2 (f a):=by
 have hk_cases: K.card=1\/K.card=2\/K.card=3:=by omega
 rcases hk_cases with h1 | h2 | h3
 · obtain ⟨a,rfl⟩:=card_eq_one.mp h1
   have ha:=hf a (mem_singleton_self a)
   simp only [card_singleton,sum_singleton,minC2,c2]
   interval_cases (f a) <;> decide
 · obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp h2
   have ha:=hf a (by simp);have hb:=hf b (by simp)
   rw [card_pair hab,sum_pair hab,sum_pair hab]
   unfold minC2 c2
   interval_cases (f a) <;> interval_cases (f b) <;> decide
 · obtain ⟨a,b,d,hab,had,hbd,rfl⟩:=card_eq_three.mp h3
   have ha:=hf a (by simp);have hb:=hf b (by simp);have hd:=hf d (by simp)
   have hcard: ({a,b,d}: Finset α).card=3:=by
     rw [_cin (by simp [hab,had]),card_pair hbd]
   have hsum1: ∑ u∈({a,b,d}: Finset α),f u=f a+f b+f d:=by
     rw [sum_insert (by simp [hab,had]),sum_pair hbd];omega
   have hsum2: ∑ u∈({a,b,d}: Finset α),c2 (f u)=c2 (f a)+c2 (f b)+c2 (f d):=by
     rw [sum_insert (by simp [hab,had]),sum_pair hbd];omega
   rw [hcard,hsum1,hsum2]
   unfold minC2 c2
   interval_cases (f a) <;> interval_cases (f b) <;> interval_cases (f d) <;> decide
private lemma cclg {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   {c: Paint M 7} (hc: Proper c) {A: Assign} (hA: Valid c A)
   {x: V} {Y W: B}
   (hY6: Y.card=6) (_h5: Disjoint Y W) (hxY: x∉Y)
   (hpart: insert x (Y∪W)=univ)
   {f: I} (hfx: f∉used c A x) (hpos: 1<=csz c f)
   {mc: Nat} (hmc: csz c f<=mc) (hmc3: mc<=3)
   (_h30: ∀ y∈Y,f∈used c A y)
   (hq1: (A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card<=1) :
   let pf:=(A.filter fun p=>p.2=f/\(p.1∩Y).card=1).card
   let qf:=(A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card
   let kf:=csz c f
   pf<=5/\pf+2*qf<=6/\1<=kf/\kf<=mc /\
   2*pf+2*qf+3*kf<=11/\6 - pf - 2*qf<=4*kf /\
   colCost mc pf qf kf <= ∑ T∈cblk c f,c2 (T.1∩Y).card:=by
 intro pf qf kf
 let Af1:=A.filter fun p=>p.2=f/\(p.1∩Y).card=1
 let Af2:=A.filter fun p=>p.2=f/\(p.1∩Y).card=2
 let Af:=Af1∪Af2
 have _h194: Disjoint Af1 Af2:=by
   rw [disjoint_left];intro p h1 h2
   have c1:=(_mf h1).2.2;have c2':=(_mf h2).2.2;omega
 have _h75: (Af: Set Entry).PairwiseDisjoint (fun p=>p.1):=by
   intro p hp q hq hpq
   have hp': p∈A/\p.2=f:=by
     rcases _mu hp with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   have hq': q∈A/\q.2=f:=by
     rcases _mu hq with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   exact (hA.2 p hp'.1 q hq'.1 hpq).2 (hp'.2.trans hq'.2.symm)
 have _h31: (cblk c f: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1):=by
   intro T hT U hU hTU
   by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v,hvT,hvU⟩:=hnd
   exact hc T U hTU ⟨v,_mir ⟨hvT,hvU⟩⟩ ((_mf hT).2.trans (_mf hU).2.symm)
 have _h156: Disjoint (Af.biUnion fun p=>p.1) ((cblk c f).biUnion fun T=>T.1):=by
   rw [disjoint_left];intro v hv1 hv2
   obtain ⟨p,hp,hvp⟩:=mem_biUnion.mp hv1
   obtain ⟨T,hT,hvT⟩:=mem_biUnion.mp hv2
   have hp': p∈A/\p.2=f:=by
     rcases _mu hp with h | h <;> exact ⟨(_mf h).1,(_mf h).2.1⟩
   exact _dl ((hA.1 p hp'.1).2 T ((_mf hT).2.trans hp'.2.symm)) hvT hvp
 have hAf_card_u: (Af.biUnion fun p=>p.1).card=2*pf+2*qf:=by
   rw [card_biUnion _h75]
   calc ∑ p∈Af,p.1.card = ∑ _p∈Af,2:=sum_congr rfl fun p hp=>by
           rcases _mu hp with h | h <;> exact pair2 (hA.1 p (_mf h).1).1
     _=2*Af.card:=by rw [sum_const,smul_eq_mul,mul_comm]
     _=2*pf+2*qf:=by change 2*(Af1∪Af2).card=2*Af1.card+2*Af2.card;rw [_cud _h194];omega
 have hTf_card_u: 3*kf<=((cblk c f).biUnion fun T=>T.1).card:=by
   rw [card_biUnion _h31]
   calc 3*kf = ∑ _T∈cblk c f,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
     _ <= ∑ T∈cblk c f,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
 have hnotx_u: x∉(Af.biUnion fun p=>p.1)∪((cblk c f).biUnion fun T=>T.1):=by
   intro hx;rcases _mu hx with h1 | h2
   · obtain ⟨p,hp,hxp⟩:=mem_biUnion.mp h1
     rcases _mu hp with h | h <;>
       exact hfx (mem_union_right _ (mem_pc.mpr ⟨p,(_mf h).1,hxp,(_mf h).2.1⟩))
   · obtain ⟨T,hT,hxT⟩:=mem_biUnion.mp h2
     exact hfx (mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
 have h2p2q3k: 2*pf+2*qf+3*kf<=11:=by
   have hsub: (Af.biUnion fun p=>p.1)∪((cblk c f).biUnion fun T=>T.1)⊆(univ: Finset V).erase x :=
     fun v hv=>mem_erase.mpr ⟨fun h=>hnotx_u (h▸hv),mem_univ v⟩
   have hc11:=_clc hsub
   rw [_cud _h156,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hc11
   omega
 have hY_cov: Y⊆(Af.biUnion fun p=>p.1∩Y)∪((cblk c f).biUnion fun T=>T.1∩Y):=by
   intro y hyY
   rcases _mu (_h30 y hyY) with ht | hp
   · obtain ⟨T,hyT,hTf⟩:=mem_tc.mp ht
     exact mem_union_right _ (mem_biUnion.mpr ⟨T,_mfr ⟨mem_attach _ _,hTf⟩,_mir ⟨hyT,hyY⟩⟩)
   · obtain ⟨p,hpA,hyp,hpf⟩:=mem_pc.mp hp
     have hp2:=pair2 (hA.1 p hpA).1
     have hge1: 1<=(p.1∩Y).card:=Finset.one_le_card.mpr ⟨y,_mir ⟨hyp,hyY⟩⟩
     have hle2: (p.1∩Y).card<=2:=(_clc inter_subset_left).trans (le_of_eq hp2)
     rcases (show (p.1∩Y).card=1\/(p.1∩Y).card=2 by omega) with hc1 | hc2
     · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_union_left _ (_mfr ⟨hpA,hpf,hc1⟩),_mir ⟨hyp,hyY⟩⟩)
     · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_union_right _ (_mfr ⟨hpA,hpf,hc2⟩),_mir ⟨hyp,hyY⟩⟩)
 have hdisj_AY: Disjoint (Af.biUnion fun p=>p.1∩Y) ((cblk c f).biUnion fun T=>T.1∩Y):=by
   rw [disjoint_left];intro v hv1 hv2
   obtain ⟨p,hp,hvp⟩:=mem_biUnion.mp hv1
   obtain ⟨T,hT,hvT⟩:=mem_biUnion.mp hv2
   exact _dl _h156
     (mem_biUnion.mpr ⟨p,hp,(_mi hvp).1⟩)
     (mem_biUnion.mpr ⟨T,hT,(_mi hvT).1⟩)
 have _h205: (Af.biUnion fun p=>p.1∩Y).card=pf+2*qf:=by
   rw [card_biUnion (fun p hp q hq hpq=>(_h75 hp hq hpq).mono inter_subset_left inter_subset_left),
       sum_union _h194]
   have h1: ∑ p∈Af1,(p.1∩Y).card=pf:=by
     rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
   have h2: ∑ p∈Af2,(p.1∩Y).card=2*qf:=by
     rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm]
   omega
 have _h199: ((cblk c f).biUnion fun T=>T.1∩Y).card = ∑ T∈cblk c f,(T.1∩Y).card :=
   card_biUnion (fun T hT U hU hTU=>(_h31 hT hU hTU).mono inter_subset_left inter_subset_left)
 have hYeq: (Af.biUnion fun p=>p.1∩Y)∪((cblk c f).biUnion fun T=>T.1∩Y)=Y:=by
   refine Subset.antisymm (union_subset (biUnion_subset.mpr fun _ _=>inter_subset_right)
     (biUnion_subset.mpr fun _ _=>inter_subset_right)) hY_cov
 have _h128: ∑ T∈cblk c f,(T.1∩Y).card=6 - pf - 2*qf/\pf+2*qf<=6:=by
   have hc':=congrArg Finset.card hYeq
   rw [_cud hdisj_AY,_h205,_h199,hY6] at hc'
   omega
 have hTle4: ∀ T∈cblk c f,(T.1∩Y).card<=4:=fun T _ =>
   (_clc inter_subset_left).trans (QuadFrame.maxSize hL T.1 (QuadCore.subset hM (_mf T.2).1))
 have hs4k: 6 - pf - 2*qf<=4*kf:=by
   rw [← _h128.1]
   calc ∑ T∈cblk c f,(T.1∩Y).card <= ∑ _T∈cblk c f,4:=sum_le_sum hTle4
     _=4*kf:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
 have hmc_le: minC2 kf (6 - pf - 2*qf) <= ∑ T∈cblk c f,c2 (T.1∩Y).card:=by
   rw [← _h128.1]
   exact minC2_le_sum (cblk c f) (fun T=>(T.1∩Y).card) hpos (hmc.trans hmc3) hTle4
 have hcol: colCost mc pf qf kf=minC2 kf (6 - pf - 2*qf):=by
   unfold colCost
   have h1: (5<pf||1<qf||6<pf+2*qf||kf==0||mc<kf||11<2*pf+2*qf+3*kf)=false:=by
     simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not,beq_eq_false_iff_ne]
     refine ⟨⟨⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩,by omega⟩,by omega⟩
   rw [if_neg (by simp [h1])]
 exact ⟨by omega,_h128.2,hpos,hmc,h2p2q3k,hs4k,(by rw [hcol];exact hmc_le)⟩
private lemma bal_mc2_of_hit_le2 {M: S} {c: Paint M 7} (hc: Proper c)
   (hbal: ∀ c': Paint M 7,Proper c'->balScore c<=balScore c')
   {j f: I} {U: ↑(Triples M)} (hcsz1: csz c j=1) (hUc: c U=j)
   (hbad: ∀ (S: Finset V),S=U.1.filter (fun v=>∃ T∈cblk c f,v∈T.1)->S.card<=2) :
   csz c f<=2:=by
 by_contra hgt
 have hge3: 3<=csz c f:=by omega
 have hUonly: ∀ U'∈cblk c j,U'=U:=by
   intro U' hU'
   have hUin: U∈cblk c j:=_mfr ⟨mem_attach _ _,hUc⟩
   obtain ⟨Z,hZ⟩:=card_eq_one.mp hcsz1
   have h1: U∈({Z}: Finset ↑(Triples M)):=hZ▸hUin
   have h2: U'∈({Z}: Finset ↑(Triples M)):=hZ▸hU'
   simp only [mem_singleton] at h1 h2;rw [h2,h1]
 let S: Finset V:=U.1.filter (fun v=>∃ T∈cblk c f,v∈T.1)
 have hcard: csz c f<=S.card:=by
   have hhit: ∀ T∈cblk c f,∃ v∈U.1,v∈T.1:=by
     intro T hT
     have hTf: c T=f:=(_mf hT).2
     obtain ⟨U',hU',v,hv⟩:=rebalance_one hc hbal (T:=T) (j:=j) (by rw [hTf];omega)
     rw [hUonly U' hU'] at hv
     exact ⟨v,(_mi hv).2,(_mi hv).1⟩
   choose g hgU hgT using hhit
   have hinj: ∀ T (hT: T∈cblk c f) T' (hT': T'∈cblk c f),g T hT=g T' hT'->T=T':=by
     intro T hT T' hT' heq
     by_contra hne
     exact hc T T' hne ⟨g T hT,_mir ⟨hgT T hT,heq▸hgT T' hT'⟩⟩
       ((_mf hT).2.trans (_mf hT').2.symm)
   have hbij: (cblk c f).attach.card<=S.card:=by
     refine card_le_card_of_injOn (fun x=>g x.1 x.2) ?_ ?_
     · intro x _;exact _mfr ⟨hgU x.1 x.2,x.1,x.2,hgT x.1 x.2⟩
     · intro x _ y _ h;exact Subtype.ext (hinj x.1 x.2 y.1 y.2 h)
   rw [card_attach] at hbij;exact hbij
 have:=hbad S rfl
 omega
private lemma hpd_w01_aux {r a u t p r0 u0: Nat}
    (h1: r + a = p) (h2: u = t + a) (h3: p + 2 * t ≤ 11)
    (h4: u0 ≤ u) (h5: r0 ≤ r) (h6: 1 ≤ a) :
    r0 + max 1 (2 * u0 + r0 - 11) ≤ p:=by omega
private lemma rf0_ny2_le {R T sp2 P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4: Nat}
  (h1: R + 3 <= T) (h2: T <= 13) (h3: sp2 + 6 * T <= 126) (h4: yS = 22 - P) (h5: 3 * R <= yS + wS)
  (h6: wS = t0 + t1 + t2 + t3 + t4) (a0: t0 <= m0) (a1: t1 <= m1) (a2: t2 <= m2) (a3: t3 <= m3) (a4: t4 <= m4) :
  R <= min (min 13 ((126 - sp2) / 6) - 3) (min ((22 - P + m0 + m1 + m2 + m3 + m4) / 3) 12):=by omega
private lemma rf0_e0_le {R T mT exT P yS wS t0 t1 t2 t3 t4 m0 m1 m2 m3 m4: Nat}
  (h1: R + 3 + exT <= T) (h2: T <= mT) (h2b: mT <= 13) (h4: yS = 24 - P) (h5: 3 * R <= yS + wS)
  (h6: wS = t0 + t1 + t2 + t3 + t4) (a0: t0 <= m0) (a1: t1 <= m1) (a2: t2 <= m2) (a3: t3 <= m3) (a4: t4 <= m4) :
  R <= min (mT - 3 - exT) (min ((24 - P + (m0 + m1 + m2 + m3 + m4)) / 3) 12):=by omega
private lemma b13_m0_canon (b1 b2 b4 : Bool) :
    let m := b2n false + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n false + 16 * b2n b4
    m = 0 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 22 := by
  cases b1 <;> cases b2 <;> cases b4 <;> decide

private lemma b13_ite_dec (P : Prop) [Decidable P] :
    (if P then (1 : Nat) else 0) = if decide P = true then 1 else 0 := by
  by_cases h : P <;> simp [h]

private lemma b13_one_add_ge2 (n : Nat) (h1 : 1 ≤ n) :
    1 + b2n (decide (2 ≤ n)) ≤ n := by
  by_cases h : 2 ≤ n <;> simp [b2n, h] <;> omega

private lemma b13_inter_card_eq_sum {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∩ t).card = ∑ x ∈ t, if x ∈ s then 1 else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, inter_comm, card_eq_sum_ones]

private lemma b13_filter_card_eq_sum {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← sum_filter, card_eq_sum_ones]


private lemma if_neg_bool {p : Prop} [Decidable p] {b : Bool} (hp : ¬p) (hb : b = true) :
    (if p then false else b) = true := by rw [if_neg hp]; exact hb

private lemma cln2_eq_true_fast (m0 m1 ew p2 p3 p4 r0 r1 r2 r3 r4 : Nat)
    (nw0 nw1 nw2 nw3 nw4 eRYW P na0 na1 cap2 cap3 cap4 uHi2 uHi3 uHi4 maxRY5W need2 minZ2 sumAcY2 pdA sp2 tMin0 tMin1 ruA maxR2 : Nat)
    (hnw0 : nw0 = r0 - degW ew 0) (hnw1 : nw1 = r1 - degW ew 1)
    (hnw2 : nw2 = r2 - degW ew 2) (hnw3 : nw3 = r3 - degW ew 3) (hnw4 : nw4 = r4 - degW ew 4)
    (heRYW : eRYW = nw0 + nw1 + nw2 + nw3 + nw4)
    (hP : P = p2 + p3 + p4)
    (hna0 : na0 = max 1 (2*((1+b2n (bit m1 0))+4)+r0 - 11))
    (hna1 : na1 = max 1 (2*((1+b2n (bit m0 1))+4)+r1 - 11))
    (hcap2 : cap2 = min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2))))
    (hcap3 : cap3 = min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3))))
    (hcap4 : cap4 = min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4))))
    (huHi2 : uHi2 = min 7 ((11 - r2+(cap2 - r2)) / 2))
    (huHi3 : uHi3 = min 7 ((11 - r3+(cap3 - r3)) / 2))
    (huHi4 : uHi4 = min 7 ((11 - r4+(cap4 - r4)) / 2))
    (hmaxRY5W : maxRY5W = (if 3+p2<=uHi2 then min 2 nw2 else 0) + (if 3+p3<=uHi3 then min 2 nw3 else 0) + (if 3+p4<=uHi4 then min 2 nw4 else 0))
    (hneed2 : need2 = 8 - maxRY5W)
    (hminZ2 : minZ2 = (need2+1) / 2)
    (hsumAcY2 : sumAcY2 = max (P+2) (4+4*minZ2+need2))
    (hpdA : pdA = (r0+na0+nw0)+(r1+na1+nw1)+(r2+p2+nw2+p2)+(r3+p3+nw3+p3)+(r4+p4+nw4+p4))
    (hsp2 : sp2 = 14+pdA+2*need2+(sumAcY2 - P))
    (htMin0 : tMin0 = 3 - pop5 m0) (htMin1 : tMin1 = 3 - pop5 m1)
    (hruA : ruA = (r0+(1+b2n (bit m1 0))+4+nw0)+(r1+(1+b2n (bit m0 1))+4+nw1) +
               (r2+(1+b2n (bit m0 2)+b2n (bit m1 2))+p2+nw2)+(r3+(1+b2n (bit m0 3)+b2n (bit m1 3))+p3+nw3)+
               (r4+(b2n (bit m0 4)+b2n (bit m1 4))+p4+nw4))
    (hmaxR2 : maxR2 = min (min 13 ((126 - sp2) / 6) - 3)
      (min ((22 - P +
        min 4 ((11 - r0 - (1+b2n (bit m1 0)) - b2n (bit m1 0)) / 2) +
        min 4 ((11 - r1 - (1+b2n (bit m0 1)) - b2n (bit m0 1)) / 2) +
        min (4 - p2) ((11 - r2 - (1+b2n (bit m0 2)+b2n (bit m1 2)) - (1+b2n (bit m0 2)+b2n (bit m1 2)) - p2) / 2) +
        min (4 - p3) ((11 - r3 - (1+b2n (bit m0 3)+b2n (bit m1 3)) - (1+b2n (bit m0 3)+b2n (bit m1 3)) - p3) / 2) +
        min (4 - p4) ((11 - r4 - (b2n (bit m0 4)+b2n (bit m1 4)) - (b2n (bit m0 4)+b2n (bit m1 4)) - p4) / 2)) / 3) 12))
    (hru : 39+(tMin0+tMin1)+ruA <= 100)
    (hsp : sp2 <= 72)
    (hhb : eRYW+2*need2+2*(tMin0+tMin1) <= 14+P)
    (hR : 4 <= maxR2)
    (htbl : c2 tMin0+c2 tMin1+need2+1+tbl4_e1 P maxR2 <= 15) :
    cln2 m0 m1 ew p2 p3 p4 r0 r1 r2 r3 r4 = true := by
  unfold cln2
  refine if_neg_bool ?_ ?_
  · clear * -
    have hc2_3 : ∀ a ≤ 3, c2 a <= 3 := fun a ha => by
      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    exact Nat.not_lt.mpr (Nat.add_le_add (hc2_3 _ (Nat.sub_le _ _)) (hc2_3 _ (Nat.sub_le _ _)))
  extract_lets e0 e1 e2 e3 e4 _nw0 _nw1 _nw2 _nw3 _nw4 _eRYW _P bu0 bu1 bu2 bu3 bu4 td0 td1 _na0 _na1 _pdA _ruA _cap2 _cap3 _cap4 _uHi2 _uHi3 _uHi4 _maxRY5W _need2 _minZ2 _sumAcY2 _sp2 mt0 mt1 mt2 mt3 mt4 maxT2 _maxR2
  have e_nw0 : _nw0 = nw0 := hnw0.symm
  have e_nw1 : _nw1 = nw1 := hnw1.symm
  have e_nw2 : _nw2 = nw2 := hnw2.symm
  have e_nw3 : _nw3 = nw3 := hnw3.symm
  have e_nw4 : _nw4 = nw4 := hnw4.symm
  have e_eRYW : _eRYW = eRYW := by
    have h : _eRYW = _nw0 + _nw1 + _nw2 + _nw3 + _nw4 := rfl
    rw [h, e_nw0, e_nw1, e_nw2, e_nw3, e_nw4, heRYW]
  have e_P : _P = P := hP.symm
  have e_na0 : _na0 = na0 := hna0.symm
  have e_na1 : _na1 = na1 := hna1.symm
  have e_pdA : _pdA = pdA := by
    have h : _pdA = (r0 + _na0 + _nw0) + (r1 + _na1 + _nw1) + (r2 + p2 + _nw2 + p2) + (r3 + p3 + _nw3 + p3) + (r4 + p4 + _nw4 + p4) := rfl
    rw [h, e_na0, e_na1, e_nw0, e_nw1, e_nw2, e_nw3, e_nw4, hpdA]
  have e_ruA : _ruA = ruA := by
    have h : _ruA = (r0 + bu0 + 4 + _nw0) + (r1 + bu1 + 4 + _nw1) + (r2 + bu2 + p2 + _nw2) + (r3 + bu3 + p3 + _nw3) + (r4 + bu4 + p4 + _nw4) := rfl
    rw [h, e_nw0, e_nw1, e_nw2, e_nw3, e_nw4, hruA]
  have e_cap2 : _cap2 = cap2 := hcap2.symm
  have e_cap3 : _cap3 = cap3 := hcap3.symm
  have e_cap4 : _cap4 = cap4 := hcap4.symm
  have e_uHi2 : _uHi2 = uHi2 := by have h : _uHi2 = min 7 ((11 - r2 + (_cap2 - r2)) / 2) := rfl; rw [h, e_cap2, huHi2]
  have e_uHi3 : _uHi3 = uHi3 := by have h : _uHi3 = min 7 ((11 - r3 + (_cap3 - r3)) / 2) := rfl; rw [h, e_cap3, huHi3]
  have e_uHi4 : _uHi4 = uHi4 := by have h : _uHi4 = min 7 ((11 - r4 + (_cap4 - r4)) / 2) := rfl; rw [h, e_cap4, huHi4]
  have e_maxRY5W : _maxRY5W = maxRY5W := by
    have h : _maxRY5W = (if 3+p2<=_uHi2 then min 2 _nw2 else 0) + (if 3+p3<=_uHi3 then min 2 _nw3 else 0) + (if 3+p4<=_uHi4 then min 2 _nw4 else 0) := rfl
    rw [h, e_uHi2, e_uHi3, e_uHi4, e_nw2, e_nw3, e_nw4, hmaxRY5W]
  have e_need2 : _need2 = need2 := by have h : _need2 = 8 - _maxRY5W := rfl; rw [h, e_maxRY5W, hneed2]
  have e_minZ2 : _minZ2 = minZ2 := by have h : _minZ2 = (_need2 + 1) / 2 := rfl; rw [h, e_need2, hminZ2]
  have e_sumAcY2 : _sumAcY2 = sumAcY2 := by have h : _sumAcY2 = max (_P + 2) (4 + 4 * _minZ2 + _need2) := rfl; rw [h, e_P, e_minZ2, e_need2, hsumAcY2]
  have e_sp2 : _sp2 = sp2 := by have h : _sp2 = 14 + _pdA + 2 * _need2 + (_sumAcY2 - _P) := rfl; rw [h, e_pdA, e_need2, e_sumAcY2, e_P, hsp2]
  have e_maxR2 : _maxR2 = maxR2 := by
    have h : _maxR2 = min (min 13 ((126 - _sp2) / 6) - 3) (min ((22 - _P + mt0 + mt1 + mt2 + mt3 + mt4) / 3) 12) := rfl
    rw [h, e_sp2, e_P, hmaxR2]
  clear_value _maxR2 maxT2 mt4 mt3 mt2 mt1 mt0 _sp2 _sumAcY2 _minZ2 _need2 _maxRY5W _uHi4 _uHi3 _uHi2 _cap4 _cap3 _cap2 _ruA _pdA _na1 _na0 td1 td0 bu4 bu3 bu2 bu1 bu0 _P _eRYW _nw4 _nw3 _nw2 _nw1 _nw0 e4 e3 e2 e1 e0
  refine if_neg_bool (by rw [e_ruA, ← htMin0, ← htMin1]; exact Nat.not_lt.mpr hru) ?_
  refine if_neg_bool (by rw [e_sp2, e_P, e_eRYW, e_need2, ← htMin0, ← htMin1]; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; exact ⟨hsp, hhb⟩) ?_
  rw [e_maxR2, e_need2, e_P, ← htMin0, ← htMin1]
  simp only [decide_eq_true_eq, Bool.and_eq_true]; exact ⟨hR, htbl⟩

set_option maxHeartbeats 8000000 in
private lemma b13_core (hDp : DpB13Ok) (hCny2s : B13Decide.Cny2sProp) (hG1: G1) (hG2: G2) (hG3: G3) (hG4: G4) {L M: S} (hL: QuadFrame L) (hM: QuadCore L M)
   (hno6: ¬ ∃ c6: Paint M 6,Proper c6)
   {c: Paint M 7} (hc: Proper c)
   (hbal: ∀ c': Paint M 7,Proper c'->balScore c<=balScore c')
   (hpos: ∀ i: I,1<=csz c i)
   (hr6: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F)->∀ v,rdeg M D v<=6)
   (hno63: ∀ D,Valid c D->(∀ F,Valid c F->phi M D<=phi M F) ->
     ∀ v,rdeg M D v=6->ac D v=3->False)
   {A: Assign} (hA: Valid c A) (hmin: ∀ D,Valid c D->phi M A<=phi M D)
   {x w0 w1 w2 w3 w4: V} {i0 i1 i2: I} {B0 B1 Tx: ↑(Triples M)}
   (hrx: rdeg M A x=6) (hacx: ac A x=2) (htdx: td M x=1)
   (hw01: w0≠w1) (hw02: w0≠w2) (hw03: w0≠w3) (hw04: w0≠w4)
   (hw12: w1≠w2) (hw13: w1≠w3) (hw14: w1≠w4)
   (hw23: w2≠w3) (hw24: w2≠w4) (hw34: w3≠w4)
   (hw0x: w0≠x) (hw1x: w1≠x) (hw2x: w2≠x) (hw3x: w3≠x) (hw4x: w4≠x)
   (hWeq: (univ: Finset V) \ insert x (nb (remaining M A) x)={w0,w1,w2,w3,w4})
   (hi01: i0≠i1) (hi02: i0≠i2) (hi12: i1≠i2)
   (hp0: (({x,w0}: B),i0)∈A) (hp1: (({x,w1}: B),i1)∈A)
   (_h6: Tx.1={x,w2,w3}) (hTxc: c Tx=i2)
   (hB0c: c B0=i0) (hB1c: c B1=i1)
   (hord: (B0.1∩{w0,w1,w2,w3,w4}).card<=(B1.1∩{w0,w1,w2,w3,w4}).card)
   (hw3B0: w3∉B0.1)
   (hw3B1: w2∉B0.1->w3∉B1.1)
   (htie: (B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card ->
     4*b2n (decide (w4∈B0.1))+2*b2n (decide (w2∈B0.1)||decide (w3∈B0.1))+b2n (decide (w0∈B0.1)||decide (w1∈B0.1)) <=
     4*b2n (decide (w4∈B1.1))+2*b2n (decide (w2∈B1.1)||decide (w3∈B1.1))+b2n (decide (w0∈B1.1)||decide (w1∈B1.1)))
   (hAY_ex : ∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) :
   False:=by
 let E:=remaining M A
 let Y:=nb E x
 let W: B:={w0,w1,w2,w3,w4}
 let U0: Finset I:={i0,i1,i2}
 let F0: Finset I:=(univ: Finset I) \ U0
 have hY6: Y.card=6:=(nb_card (fun e he=>pair2 (_ms he).1) x).trans hrx
 have hxY: x∉Y:=fun hx=>mem_pair_ne (_ms (mem_nb.mp hx)).1 rfl
 have hxW: x∉W:=by simp [W,hw0x.symm,hw1x.symm,hw2x.symm,hw3x.symm,hw4x.symm]
 have hW5: W.card=5:=by simp [W,hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
 have _h5: Disjoint Y W:=by
   rw [disjoint_left];intro v hvY hvW
   exact (_ms ((by rw [hWeq];exact hvW))).2 (mem_insert_of_mem hvY)
 have hpart: insert x (Y∪W)=univ:=by as_aux_lemma =>
   ext v;simp only [mem_insert,mem_union,mem_univ,iff_true]
   by_cases hvx: v=x
   · exact Or.inl hvx
   · by_cases hvY: v∈Y
     · exact Or.inr (Or.inl hvY)
     · exact Or.inr (Or.inr (by change v∈{w0,w1,w2,w3,w4};rw [← hWeq];exact _msr ⟨mem_univ v,by simp only [mem_insert,not_or];exact ⟨hvx,hvY⟩⟩))
 have hU0_3: U0.card=3:=by simp [U0,hi01,hi02,hi12]
 have _h16: used c A x=U0:=by as_aux_lemma =>
   have hsub: U0⊆used c A x:=by as_aux_lemma =>
     intro i hi;rcases (show i=i0\/i=i1\/i=i2 by simpa [U0] using hi) with rfl | rfl | rfl
     · exact mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩)
     · exact mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩)
     · exact mem_union_left _ (mem_tc.mpr ⟨Tx,by rw [_h6];simp,hTxc⟩)
   have hcard: (used c A x).card=3:=by rw [used_card hc hA x,htdx,hacx]
   exact (eq_of_subset_of_card_le hsub (by rw [hU0_3,hcard])).symm
 have hux3: (used c A x).card=3:=by rw [_h16,hU0_3]
 have _h71: F0=(univ: Finset I) \ used c A x:=by rw [_h16]
 have hF0_4: F0.card=4:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hU0_3]
 have _h30: ∀ y∈Y,∀ f∈F0,f∈used c A y:=fun y hyY f hfF0=>by
   by_contra hfy;exact bna hA hmin (mem_nb.mp hyY) (by rw [_h16];exact (_ms hfF0).2) hfy
 have hw0B0: w0∉B0.1:=fun h=>_dl ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
 have hw1B1: w1∉B1.1:=fun h=>_dl ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
 have hxB0: x∉B0.1:=fun h=>_dl ((hA.1 _ hp0).2 B0 hB0c) h (by simp)
 have hxB1: x∉B1.1:=fun h=>_dl ((hA.1 _ hp1).2 B1 hB1c) h (by simp)
 let m0:=b2n (decide (w0∈B0.1))+2*b2n (decide (w1∈B0.1)) +
           4*b2n (decide (w2∈B0.1))+8*b2n (decide (w3∈B0.1))+16*b2n (decide (w4∈B0.1))
 let m1:=b2n (decide (w0∈B1.1))+2*b2n (decide (w1∈B1.1)) +
           4*b2n (decide (w2∈B1.1))+8*b2n (decide (w3∈B1.1))+16*b2n (decide (w4∈B1.1))
 have _h1:=bit_mask5 (decide (w0∈B0.1)) (decide (w1∈B0.1)) (decide (w2∈B0.1)) (decide (w3∈B0.1)) (decide (w4∈B0.1))
 have _h0:=bit_mask5 (decide (w0∈B1.1)) (decide (w1∈B1.1)) (decide (w2∈B1.1)) (decide (w3∈B1.1)) (decide (w4∈B1.1))
 have _h120: m0=0\/m0=2\/m0=4\/m0=6\/m0=16\/m0=18\/m0=20\/m0=22:=by
   dsimp only [m0]; rw [decide_eq_false hw0B0, decide_eq_false hw3B0]
   exact b13_m0_canon (decide (w1∈B0.1)) (decide (w2∈B0.1)) (decide (w4∈B0.1))
 have _h63: ∀ (T: B),
     (T∩W).card=b2n (decide (w0∈T))+b2n (decide (w1∈T))+b2n (decide (w2∈T)) +
                    b2n (decide (w3∈T))+b2n (decide (w4∈T)):=by
   intro T
   have h1: (T∩W).card = ∑ w∈W,if w∈T then 1 else 0:=by
     exact b13_inter_card_eq_sum _ _
   rw [h1]
   have hb (p: Prop) [Decidable p]: (if p then 1 else 0)=b2n (decide p):=by by_cases h: p <;> simp [b2n,h]
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton,hb];ac_rfl
 have hpop0: pop5 m0=(B0.1∩W).card:=by
   rw [pop5,_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2,_h63 B0.1]
 have hpop1: pop5 m1=(B1.1∩W).card:=by
   rw [pop5,_h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2,_h63 B1.1]
 have hB0_le4: B0.1.card<=4:=QuadFrame.maxSize hL B0.1 (QuadCore.subset hM (_mf B0.2).1)
 have hB1_le4: B1.1.card<=4:=QuadFrame.maxSize hL B1.1 (QuadCore.subset hM (_mf B1.2).1)
 have _h117: pop5 m1<=4:=by rw [hpop1];exact (_clc inter_subset_left).trans hB1_le4
 have _h145: pop5 m0<=pop5 m1:=by rw [hpop0,hpop1];exact hord
 have _h12: B0.1≠B1.1:=fun h=>hi01 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hB1c))
 have _h62: B0.1≠Tx.1:=fun h=>hi02 (hB0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
 have _h42: B1.1≠Tx.1:=fun h=>hi12 (hB1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
 have _h179: pop5 (and5 m0 m1)<=1:=by as_aux_lemma =>
   rw [pop5_and5,_h1.2.1,_h1.2.2.1,_h1.2.2.2.1,_h1.2.2.2.2.1,_h1.2.2.2.2.2,
       _h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2]
   have hlin:=QuadFrame.linear hL B0.1 (QuadCore.subset hM (_mf B0.2).1)
     B1.1 (QuadCore.subset hM (_mf B1.2).1) _h12
   have hsub:=_clc (inter_subset_left (s₁:=B0.1∩B1.1) (s₂:=W))
   have heq:=_h63 (B0.1∩B1.1)
   have hconv: ∀ w,b2n (decide (w∈B0.1)&&decide (w∈B1.1))=b2n (decide (w∈B0.1∩B1.1)):=by
     intro w;by_cases h1: w∈B0.1 <;> by_cases h2: w∈B1.1 <;> simp [h1,h2,b2n]
   simp only [hconv];omega
 have _h152: pop5 (and5 m1 12)<=1:=by as_aux_lemma =>
   rw [pop5_and5,_h0.2.1,_h0.2.2.1,_h0.2.2.2.1,_h0.2.2.2.2.1,_h0.2.2.2.2.2]
   have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
   rw [h12.1,h12.2.1,h12.2.2.1,h12.2.2.2.1,h12.2.2.2.2]
   simp only [Bool.and_false,Bool.and_true,b2n,zero_add,add_zero]
   have hlin:=QuadFrame.linear hL B1.1 (QuadCore.subset hM (_mf B1.2).1)
     Tx.1 (QuadCore.subset hM (_mf Tx.2).1) _h42
   have hsub:=_clc (inter_subset_left (s₁:=B1.1∩Tx.1) (s₂:=W))
   have heq:=_h63 (B1.1∩Tx.1)
   have hw0T: w0∉Tx.1:=by rw [_h6];simp [hw0x,hw02,hw03]
   have hw1T: w1∉Tx.1:=by rw [_h6];simp [hw1x,hw12,hw13]
   have hw2T: w2∈Tx.1:=by rw [_h6];simp
   have hw3T: w3∈Tx.1:=by rw [_h6];simp
   have hw4T: w4∉Tx.1:=by rw [_h6];simp [hw4x,hw24.symm,hw34.symm]
   simp only [mem_inter,hw0T,hw1T,hw2T,hw3T,hw4T,and_false,and_true,decide_false,b2n] at heq
   omega
 have _h13: ∀ (T: ↑(Triples M)) {u v: V},u≠v->u∈T.1->v∈T.1->({u,v}: B)∉E :=
   fun T _ _ huv hu hv he=>E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM huv hu hv (_ms he).1
 have hno23: ({w2,w3}: B)∉E:=_h13 Tx hw23 (by rw [_h6];simp) (by rw [_h6];simp)
 let e9lo :=
   b2n (decide (({w0,w1}: B)∈E))+2*b2n (decide (({w0,w2}: B)∈E)) +
   4*b2n (decide (({w0,w3}: B)∈E))+8*b2n (decide (({w0,w4}: B)∈E)) +
   16*b2n (decide (({w1,w2}: B)∈E))+32*b2n (decide (({w1,w3}: B)∈E)) +
   64*b2n (decide (({w1,w4}: B)∈E))
 let e9hi:=b2n (decide (({w2,w4}: B)∈E))+2*b2n (decide (({w3,w4}: B)∈E))
 let e9idx:=e9lo+128*e9hi
 let ew:=ewOf9 e9idx
 have _h4:=bit_ewOf9_props
   (decide (({w0,w1}: B)∈E)) (decide (({w0,w2}: B)∈E))
   (decide (({w0,w3}: B)∈E)) (decide (({w0,w4}: B)∈E))
   (decide (({w1,w2}: B)∈E)) (decide (({w1,w3}: B)∈E))
   (decide (({w1,w4}: B)∈E)) (decide (({w2,w4}: B)∈E))
   (decide (({w3,w4}: B)∈E))
 have _h1: m0<=31/\bit m0 0=decide (w0∈B0.1)/\bit m0 1=decide (w1∈B0.1)/\bit m0 2=decide (w2∈B0.1)/\bit m0 3=decide (w3∈B0.1)/\bit m0 4=decide (w4∈B0.1):=_h1
 have _h0: m1<=31/\bit m1 0=decide (w0∈B1.1)/\bit m1 1=decide (w1∈B1.1)/\bit m1 2=decide (w2∈B1.1)/\bit m1 3=decide (w3∈B1.1)/\bit m1 4=decide (w4∈B1.1):=_h0
 have _h4: e9idx<=511/\ew<=1023/\degW ew 0=b2n (decide (({w0,w1}: B)∈E))+b2n (decide (({w0,w2}: B)∈E))+b2n (decide (({w0,w3}: B)∈E))+b2n (decide (({w0,w4}: B)∈E))/\degW ew 1=b2n (decide (({w0,w1}: B)∈E))+b2n (decide (({w1,w2}: B)∈E))+b2n (decide (({w1,w3}: B)∈E))+b2n (decide (({w1,w4}: B)∈E))/\degW ew 2=b2n (decide (({w0,w2}: B)∈E))+b2n (decide (({w1,w2}: B)∈E))+b2n (decide (({w2,w4}: B)∈E))/\degW ew 3=b2n (decide (({w0,w3}: B)∈E))+b2n (decide (({w1,w3}: B)∈E))+b2n (decide (({w3,w4}: B)∈E))/\degW ew 4=b2n (decide (({w0,w4}: B)∈E))+b2n (decide (({w1,w4}: B)∈E))+b2n (decide (({w2,w4}: B)∈E))+b2n (decide (({w3,w4}: B)∈E))/\bit ew 0=decide (({w0,w1}: B)∈E)/\bit ew 1=decide (({w0,w2}: B)∈E)/\bit ew 2=decide (({w0,w3}: B)∈E)/\bit ew 3=decide (({w0,w4}: B)∈E)/\bit ew 4=decide (({w1,w2}: B)∈E)/\bit ew 5=decide (({w1,w3}: B)∈E)/\bit ew 6=decide (({w1,w4}: B)∈E)/\bit ew 7=false/\bit ew 8=decide (({w2,w4}: B)∈E)/\bit ew 9=decide (({w3,w4}: B)∈E):=_h4
 clear_value e9lo e9hi e9idx ew m0 m1
 have _h45: ∀ (T: ↑(Triples M)) (m: Nat),
     m<=31->bit m 0=decide (w0∈T.1)->bit m 1=decide (w1∈T.1) ->
     bit m 2=decide (w2∈T.1)->bit m 3=decide (w3∈T.1)->bit m 4=decide (w4∈T.1) ->
     d10 ew (mF m)=true:=by
   intro T m hm hb0 hb1 hb2 hb3 hb4
   rw [d10_iff];intro e he10;rw [bit_mF m hm e he10]
   have hchk {u v : V} (huv : u ≠ v) (h1 : bit ew e = decide (({u, v} : B) ∈ E))
       (h2 : bit m (eA e) = decide (u ∈ T.1)) (h3 : bit m (eB e) = decide (v ∈ T.1)) :
       (!(bit ew e && (bit m (eA e) && bit m (eB e)))) = true := by as_aux_lemma =>
     rw [h1, h2, h3, Bool.not_eq_true']; by_contra h
     have h' := Bool.eq_true_of_not_eq_false h
     simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
     exact _h13 T huv h'.2.1 h'.2.2 h'.1
   interval_cases e
   · exact hchk hw01 _h4.2.2.2.2.2.2.2.1 hb0 hb1
   · exact hchk hw02 _h4.2.2.2.2.2.2.2.2.1 hb0 hb2
   · exact hchk hw03 _h4.2.2.2.2.2.2.2.2.2.1 hb0 hb3
   · exact hchk hw04 _h4.2.2.2.2.2.2.2.2.2.2.1 hb0 hb4
   · exact hchk hw12 _h4.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb2
   · exact hchk hw13 _h4.2.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb3
   · exact hchk hw14 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb1 hb4
   · rw [_h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
   · exact hchk hw24 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb2 hb4
   · exact hchk hw34 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hb3 hb4
 have hd12: d10 ew (mF 12)=true:=by as_aux_lemma =>
   have h12: bit 12 0=false/\bit 12 1=false/\bit 12 2=true/\bit 12 3=true/\bit 12 4=false:=by decide
   have hw0T: w0∉Tx.1:=by rw [_h6];simp [hw0x,hw02,hw03]
   have hw1T: w1∉Tx.1:=by rw [_h6];simp [hw1x,hw12,hw13]
   have hw4T: w4∉Tx.1:=by rw [_h6];simp [hw4x,hw24.symm,hw34.symm]
   exact _h45 Tx 12 (by omega)
     (by rw [h12.1,decide_eq_false hw0T]) (by rw [h12.2.1,decide_eq_false hw1T])
     (by rw [h12.2.2.1,decide_eq_true (by rw [_h6];simp)])
     (by rw [h12.2.2.2.1,decide_eq_true (by rw [_h6];simp)])
     (by rw [h12.2.2.2.2,decide_eq_false hw4T])
 have hd0:=_h45 B0 m0 _h1.1 _h1.2.1 _h1.2.2.1 _h1.2.2.2.1 _h1.2.2.2.2.1 _h1.2.2.2.2.2
 have hd1:=_h45 B1 m1 _h0.1 _h0.2.1 _h0.2.2.1 _h0.2.2.2.1 _h0.2.2.2.2.1 _h0.2.2.2.2.2
 have _h155: d10 ew (or10 (mF 12) (or10 (mF m0) (mF m1)))=true :=
   d10_or10_right (mF_le 12) (or10_le _ _) hd12
     (d10_or10_right (mF_le m0) (mF_le m1) hd0 hd1)
 have _h14: ∀ w: V,(nb E w).card=rdeg M A w:=fun w=>nb_card (fun e he=>pair2 (_ms he).1) w
 have _h2: ∀ w∈W,rdeg M A w=(nb E w∩W).card+(nb E w∩Y).card:=by as_aux_lemma =>
   intro w hwW
   rw [← _h14 w]
   have hsub: nb E w⊆W∪Y:=by as_aux_lemma =>
     intro u hu
     have hux: u≠x:=fun h=>by
       subst h;exact _dl _h5 (mem_nb.mpr (by rw [Finset.pair_comm];exact mem_nb.mp hu)) hwW
     rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
     · exact (hux rfl).elim
     · rcases _mu hYW with hY | hW
       · exact mem_union_right _ hY
       · exact mem_union_left _ hW
   have heq: nb E w=(nb E w∩W)∪(nb E w∩Y):=by as_aux_lemma =>
     ext u;simp only [mem_union,mem_inter]
     constructor
     · intro hu;rcases _mu (hsub hu) with hW | hY
       · exact Or.inl ⟨hu,hW⟩
       · exact Or.inr ⟨hu,hY⟩
     · rintro (⟨hu,_⟩ | ⟨hu,_⟩) <;> exact hu
   conv_lhs=>rw [heq]
   exact _cud (_h5.symm.mono inter_subset_right inter_subset_right)
 have _h38: ∀ w∈W,(nb E w∩W).card =
     (if ({w,w0}: B)∈E then 1 else 0)+(if ({w,w1}: B)∈E then 1 else 0) +
     (if ({w,w2}: B)∈E then 1 else 0)+(if ({w,w3}: B)∈E then 1 else 0) +
     (if ({w,w4}: B)∈E then 1 else 0):=by
   intro w _
   have h1: (nb E w∩W).card = ∑ u∈W,if u∈nb E w then 1 else 0:=by
     exact b13_inter_card_eq_sum _ _
   rw [h1]
   simp only [W,mem_nb,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton]
   clear * -; omega
 have _h113: ∀ w: V,({w,w}: B)∉E:=fun w h=>mem_pair_ne (_ms h).1 rfl
 have _h47: degW ew 0=(nb E w0∩W).card:=by
   rw [_h4.2.2.1,_h38 w0 (by simp [W]),if_neg (_h113 w0)];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h46: degW ew 1=(nb E w1∩W).card:=by
   rw [_h4.2.2.2.1,_h38 w1 (by simp [W]),if_neg (_h113 w1),Finset.pair_comm w1 w0];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h36: degW ew 2=(nb E w2∩W).card:=by
   rw [_h4.2.2.2.2.1,_h38 w2 (by simp [W]),if_neg (_h113 w2),Finset.pair_comm w2 w0,Finset.pair_comm w2 w1,
       if_neg hno23];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h35: degW ew 3=(nb E w3∩W).card:=by
   rw [_h4.2.2.2.2.2.1,_h38 w3 (by simp [W]),if_neg (_h113 w3),Finset.pair_comm w3 w0,Finset.pair_comm w3 w1,
       Finset.pair_comm w3 w2,if_neg hno23];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 have _h34: degW ew 4=(nb E w4∩W).card:=by
   rw [_h4.2.2.2.2.2.2.1,_h38 w4 (by simp [W]),if_neg (_h113 w4),Finset.pair_comm w4 w0,Finset.pair_comm w4 w1,
       Finset.pair_comm w4 w2,Finset.pair_comm w4 w3];simp only [b2n,decide_eq_true_eq]; clear * -; omega
 let pzA (w: V): Assign:=A.filter fun p=>p.2∈F0/\w∈p.1/\(p.1∩Y).card=1
 let p0:=(pzA w0).card;let p1:=(pzA w1).card;let p2:=(pzA w2).card;let p3:=(pzA w3).card;let p4:=(pzA w4).card
 have _h3: ∀ w∈W,
     (0<(pzA w).card->5<=rdeg M A w/\pd M w<=8) /\
     (nb E w∩Y).card+(pzA w).card<=6 /\
     (w=w0->1+(pzA w).card<=ac A w) /\
     (w=w1->1+(pzA w).card<=ac A w) /\
     (pzA w).card<=ac A w /\
     (rdeg M A w=5->∀ col: I,col∉used c A w ->
       (nb E w∩Y).card+(pzA w).card<=(Y.filter fun y=>col∈used c A y).card):=by
   intro w hwW
   have _h48: pzA w⊆ai A w:=fun p hp=>_mfr ⟨(_mf hp).1,(_mf hp).2.2.1⟩
   have hle_ac: (pzA w).card<=ac A w:=_clc _h48
   have hba0: w=w0->1+(pzA w).card<=ac A w:=by as_aux_lemma =>
     rintro rfl
     have hmem: ((({x,w}: B),i0): Entry)∈ai A w:=_mfr ⟨hp0,by simp⟩
     have hnot: ((({x,w}: B),i0): Entry)∉pzA w:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
     have:=_clc (insert_subset hmem _h48);rw [_cin hnot] at this;change (pzA w).card+1<=ac A w at this;omega
   have hba1: w=w1->1+(pzA w).card<=ac A w:=by as_aux_lemma =>
     rintro rfl
     have hmem: ((({x,w}: B),i1): Entry)∈ai A w:=_mfr ⟨hp1,by simp⟩
     have hnot: ((({x,w}: B),i1): Entry)∉pzA w:=fun h=>(_ms (_mf h).2.1).2 (by simp [U0])
     have:=_clc (insert_subset hmem _h48);rw [_cin hnot] at this;change (pzA w).card+1<=ac A w at this;omega
   have _h81: ∀ p∈pzA w,∃ y∈Y,p.1={y,w}:=by as_aux_lemma =>
     intro p hp
     obtain ⟨hpA,_,hwp,_h195⟩:=_mf hp
     obtain ⟨y,hy⟩:=card_eq_one.mp _h195
     obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
     have hyw: y≠w:=fun h=>_dl _h5 (h▸hyY) hwW
     obtain ⟨z,_,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
     have hwz: w=z:=by
       rcases (show w=y\/w=z by simpa [hpz] using hwp) with rfl | rfl
       · exact (hyw rfl).elim
       · rfl
     exact ⟨y,hyY,hpz.trans (by rw [hwz])⟩
   have hpos_p: 0<(pzA w).card->5<=rdeg M A w/\pd M w<=8:=by as_aux_lemma =>
     intro hpos'
     obtain ⟨p,hp⟩:=card_pos.mp hpos'
     obtain ⟨y,hyY,hp_eq⟩:=_h81 p hp
     have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms (_mf hp).2.1).2
     have hpyw: (({y,w}: B),p.2)∈A:=by
       have: (({y,w}: B),p.2)=p:=Prod.ext hp_eq.symm rfl
       exact this▸(_mf hp).1
     exact b14_swap_le_eight hM hr6 hno63 hA hmin hrx (mem_nb.mp hyY) hpyw hfx
   let AYw: B:=(pzA w).biUnion fun p=>p.1∩Y
   have _h126: AYw.card=(pzA w).card:=by as_aux_lemma =>
     have hinj: (pzA w: Set Entry).PairwiseDisjoint (fun p=>p.1∩Y):=by as_aux_lemma =>
       intro p hp q hq hpq;change Disjoint _ _
       rw [disjoint_left];intro y hy1 hy2
       obtain ⟨yp,_,hpeq⟩:=_h81 p hp
       obtain ⟨yq,_,hqeq⟩:=_h81 q hq
       have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hy1).2) hwW
       have h1: y=yp:=by as_aux_lemma =>
         rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hy1).1) with h | h
         · exact h
         · exact (hyw h).elim
       have h2: y=yq:=by as_aux_lemma =>
         rcases (show y=yq\/y=w by simpa [hqeq] using (_mi hy2).1) with h | h
         · exact h
         · exact (hyw h).elim
       exact (hA.2 p (_mf hp).1 q (_mf hq).1 hpq).1 (by rw [hpeq,hqeq,← h1,← h2])
     rw [card_biUnion hinj]
     calc ∑ p∈pzA w,(p.1∩Y).card = ∑ _p∈pzA w,1:=sum_congr rfl fun p hp=>(_mf hp).2.2.2
       _=(pzA w).card:=by rw [sum_const,smul_eq_mul,mul_one]
   have _h86: Disjoint (nb E w∩Y) AYw:=by as_aux_lemma =>
     rw [disjoint_left];intro y hy1 hy2
     obtain ⟨p,hp,hyp⟩:=mem_biUnion.mp hy2
     obtain ⟨yp,_,hpeq⟩:=_h81 p hp
     have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hy1).2) hwW
     have h1: y=yp:=by
       rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hyp).1) with h | h
       · exact h
       · exact (hyw h).elim
     have hwyE: ({w,y}: B)∈E:=mem_nb.mp (_mi hy1).1
     exact (_ms hwyE).2 (mem_image.mpr ⟨p,(_mf hp).1,by rw [hpeq,← h1,Finset.pair_comm]⟩)
   have hsubY: (nb E w∩Y)∪AYw⊆Y:=union_subset inter_subset_right (biUnion_subset.mpr fun _ _=>inter_subset_right)
   have hle6: (nb E w∩Y).card+(pzA w).card<=6:=by
     rw [← _h126,← _cud _h86,← hY6];exact _clc hsubY
   have hr5_cov: rdeg M A w=5->∀ col: I,col∉used c A w ->
       (nb E w∩Y).card+(pzA w).card<=(Y.filter fun y=>col∈used c A y).card:=by as_aux_lemma =>
     intro hr5 col hcw
     rw [← _h126,← _cud _h86]
     refine _clc fun y hy=>?_
     rcases _mu hy with h1 | h2
     · obtain ⟨hwy,hyY⟩:=_mi h1
       refine _mfr ⟨hyY,?_⟩
       by_contra hcy;exact bna hA hmin (mem_nb.mp hwy) hcw hcy
     · obtain ⟨p,hp,hyp⟩:=mem_biUnion.mp h2
       obtain ⟨yp,hyY,hpeq⟩:=_h81 p hp
       have hyw: y≠w:=fun h=>_dl _h5 (h▸(_mi hyp).2) hwW
       have h1: y=yp:=by
         rcases (show y=yp\/y=w by simpa [hpeq] using (_mi hyp).1) with h | h
         · exact h
         · exact (hyw h).elim
       subst h1
       have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms (_mf hp).2.1).2
       have hpyw: (({y,w}: B),p.2)∈A:=by
         have: (({y,w}: B),p.2)=p:=Prod.ext hpeq.symm rfl
         exact this▸(_mf hp).1
       exact _mfr ⟨hyY,b14_swap_add_of_rdeg5 hA hmin hrx hr5 (mem_nb.mp hyY) hpyw hfx hcw⟩
   exact ⟨hpos_p,hle6,hba0,hba1,hle_ac,hr5_cov⟩
 have _h170: b2n (bit m1 0)<=td M w0:=by as_aux_lemma =>
   rw [_h0.2.1,← ti_card w0]
   by_cases h: w0∈B1.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,h⟩⟩
   · simp [b2n,h]
 have _h169: b2n (bit m0 1)<=td M w1:=by as_aux_lemma =>
   rw [_h1.2.2.1,← ti_card w1]
   by_cases h: w1∈B0.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,h⟩⟩
   · simp [b2n,h]
 have _h29: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))<=td M w:=by
   intro w hw
   rw [← ti_card w]
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
   have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
   · have hsub: ({Tx,B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [_cin (by simp [hT0,hT1]),card_pair h01] at this
     simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B0}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B0 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair hT0] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B1}: Finset ↑(Triples M))⊆ti (M:=M) w:=by
       intro T hT;rcases (show T=Tx\/T=B1 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair hT1] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨Tx,_mfr ⟨mem_attach _ _,hwTx⟩⟩
 have _h98: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))<=td M w4:=by as_aux_lemma =>
   rw [← ti_card w4]
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
   · have hsub: ({B0,B1}: Finset ↑(Triples M))⊆ti (M:=M) w4:=by
       intro T hT;rcases (show T=B0\/T=B1 by simpa using hT) with rfl | rfl <;>
         exact _mfr ⟨mem_attach _ _,by assumption⟩
     have:=_clc hsub;rw [card_pair h01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,h0⟩⟩
   · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,h1⟩⟩
   · simp [b2n,h0,h1]
 have _h69: ∀ (w: V) (tdw qdw buPop ew_w ba pw rw: Nat),
     w∈W->ba<=1->(ba=1->1+pw<=ac A w)->pw<=ac A w ->
     tdw<=td M w->qdw<=quadDegree L w->buPop+pw<=(used c A w).card ->
     ew_w=(nb E w∩W).card->pw=(pzA w).card ->
     ew_w<=rw->rw<=rdeg M A w->(0<pw->rw=rdeg M A w) ->
     pw<=mp0 tdw qdw ew_w ba/\vW tdw qdw buPop ew_w ba pw rw=true:=by
   intro w tdw qdw buPop ew_w ba pw rw hwW hba1 hba_ac hpw_ac htdw hqdw hbu hew_eq hpw_eq hrlo hrle hrpos
   have hdb:=QuadCore.vertexBudget hM w
   rw [← pd_eq_pairDegree] at hdb
   have htd_L:=td_le_largeDegree hM w
   have hpd9:=pd_le_nine hM w
   have hsp:=residual_split hA w
   have huc:=used_card hc hA w
   have hpartw:=_h2 w hwW
   have hp:=_h3 w hwW
   have hr6w:=hr6 A hA hmin w
   have hba_p: ba+pw<=ac A w:=by
     rcases (show ba=0\/ba=1 by omega) with rfl | rfl
     · omega
     · exact hba_ac rfl
   have hpdCap: pd M w <= if rw==6||0<pw then 8 else 9:=by as_aux_lemma =>
     by_cases hp0': 0<pw
     · have:=(hp.1 (hpw_eq▸hp0')).2;simp [hp0'];exact this
     · by_cases hr6': rw=6
       · have hrw6: rdeg M A w=6:=by omega
         have hac2: ac A w<=2:=by
           by_contra hgt
           have: ac A w=3:=by omega
           exact hno63 A hA hmin w hrw6 this
         simp [hr6'];omega
       · simp [hp0',hr6'];exact hpd9
   have hmpz: pw<=mp0 tdw qdw ew_w ba:=by as_aux_lemma =>
     by_cases hp0': pw=0
     · omega
     · have hpos': 0<(pzA w).card:=by omega
       obtain ⟨hr5,hpd8⟩:=hp.1 hpos'
       have hpw4: pw<=4:=by
         have: (pzA w).card<=(used c A w∩F0).card:=by
           have hsub: (pzA w).image Prod.snd⊆used c A w∩F0:=by
             intro col hcol;obtain ⟨p,hp',rfl⟩:=_mim hcol
             exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp').1,(_mf hp').2.2.1,rfl⟩),
               (_mf hp').2.1⟩
           have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp' q hq' heq=>by
             have hp1:=Finset.mem_coe.mp hp';have hq1:=Finset.mem_coe.mp hq'
             by_contra hne
             exact _dl ((hA.2 p (_mf hp1).1 q (_mf hq1).1 hne).2 heq)
               (_mf hp1).2.2.1 (_mf hq1).2.2.1
           rw [← card_image_of_injOn hinj];exact _clc hsub
         exact (hpw_eq ▸ this).trans ((_clc inter_subset_right).trans (le_of_eq hF0_4))
       have hnb6 := hp.2.1
       clear * - hdb htd_L hpd9 hsp hpartw hba_p htdw hqdw hew_eq hpw_eq hrlo hrle hr5 hpd8 hpw4 hnb6
       unfold mp0
       have h1: 2*tdw+qdw<=11:=by omega
       have h2: ew_w+ba<=min 9 (11 - 2*tdw - qdw):=by omega
       have h3: 5+ba<=min 8 (min 9 (11 - 2*tdw - qdw)):=by omega
       have h4: 5 - ew_w<=6:=by omega
       have hcond: (11<2*tdw+qdw||min 9 (11 - 2*tdw - qdw)<ew_w+ba ||
           min 8 (min 9 (11 - 2*tdw - qdw))<5+ba||6<5 - ew_w)=false:=by
         simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
         exact ⟨⟨⟨Nat.not_lt.mpr h1, Nat.not_lt.mpr h2⟩, Nat.not_lt.mpr h3⟩, Nat.not_lt.mpr h4⟩
       rw [if_neg (by rw [hcond];decide)]
       omega
   refine ⟨hmpz,?_⟩
   have hu7: (used c A w).card<=7:=(card_le_univ _).trans (by simp)
   have hnb6 := hp.2.1
   clear * - hdb htd_L hpd9 hsp huc hpartw hba_p hpdCap htdw hqdw hbu hew_eq hpw_eq hrlo hrle hu7 hnb6
   unfold vW
   simp only [Bool.and_eq_true,decide_eq_true_eq]
   set cap := min 9 (11 - 2*tdw - qdw)
   set pdCap := if rw==6||0<pw then 8 else 9
   have hpd_cap : pd M w <= cap := by omega
   have hpd_min : pd M w <= min cap pdCap := Nat.le_min.mpr ⟨hpd_cap, hpdCap⟩
   have h1 : rw+ba+pw <= min cap pdCap := by clear * - hsp hrle hba_p hpd_min; omega
   have h2 : rw - ew_w+pw <= 6 := by clear * - hpartw hew_eq hpw_eq hrle hnb6; omega
   have hma : ac A w <= min pdCap cap - rw := by clear * - hsp hrle hpd_cap hpdCap; omega
   have h3 : buPop+pw <= min 7 ((11 - rw - qdw+(min pdCap cap - rw)) / 2) := by
     clear * - hdb htd_L hsp huc htdw hqdw hbu hrle hu7 hma; omega
   have h4 : rw+qdw+buPop+tdw+pw <= 11 := by
     clear * - hdb htd_L hsp huc htdw hqdw hbu hrle; omega
   exact ⟨⟨⟨⟨hrlo, h1⟩, h2⟩, h3⟩, h4⟩
 let Y5: B:=Y.filter fun y=>∃ f∈F0,∃ y'∈Y,(({y,y'}: B),f)∈A
 have hY5_ne1: Y5.card≠1:=by as_aux_lemma =>
   intro h1
   obtain ⟨y,hy⟩:=card_eq_one.mp h1
   have hyin: y∈Y5:=(by rw [hy];exact mem_singleton_self y)
   obtain ⟨hyY,f,hfF0,y',hy'Y,hp⟩:=_mf hyin
   have hyy': y≠y':=mem_pair_ne (hA.1 _ hp).1
   have hy'in: y'∈Y5:=_mfr ⟨hy'Y,f,hfF0,y,hyY,by rw [Finset.pair_comm];exact hp⟩
   have: y'=y:=mem_singleton.mp (hy▸hy'in)
   exact hyy' this.symm
 by_cases hge3: 3<=Y5.card
 · exact bny3 hL hM hc hr6 hno63 hA hmin hrx hacx hux3
     hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw23 hw24 hw34 hw0x hw1x hw2x hw3x hw4x hWeq hp0 hp1
     (by simpa only [Y5,F0,_h16] using hge3)
 obtain ⟨f1,f2,f3,f4,hne12,hne13,hne14,hne23,hne24,hne34,hF0_vals⟩ :
     ∃ f1 f2 f3 f4: I,f1≠f2/\f1≠f3/\f1≠f4/\f2≠f3/\f2≠f4/\f3≠f4/\F0={f1,f2,f3,f4}:=by
   obtain ⟨f1,s1,hf1,hs1,hc1⟩:=card_eq_succ.mp hF0_4
   obtain ⟨f2,s2,hf2,hs2,hc2⟩:=card_eq_succ.mp hc1
   obtain ⟨f3,f4,hf34,hs3⟩:=card_eq_two.mp hc2
   rw [← hs2,hs3] at hf1 hs1;rw [hs3] at hf2
   refine ⟨f1,f2,f3,f4,?_,?_,?_,?_,?_,hf34,hs1.symm⟩
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf1 (by simp)
   · rintro rfl;exact hf2 (by simp)
   · rintro rfl;exact hf2 (by simp)
 have hmemF: ∀ f,f∈({f1,f2,f3,f4}: Finset I)->f∈F0:=fun f hf=>hF0_vals.symm▸hf
 have hbu_w0: 1+b2n (bit m1 0)+p0<=(used c A w0).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w0∩U0) (used c A w0∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w0∩U0)∪(used c A w0∩F0)⊆used c A w0:=union_subset inter_subset_left inter_subset_left
   have h1: 1+b2n (bit m1 0)<=(used c A w0∩U0).card:=by as_aux_lemma =>
     rw [_h0.2.1]
     have _h11: i0∈used c A w0∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩),by simp [U0]⟩
     by_cases h: w0∈B1.1
     · have _h10: i1∈used c A w0∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10))
       rw [card_pair hi01] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
   have h2: p0<=(used c A w0∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w0 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w0).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have hbu_w1: 1+b2n (bit m0 1)+p1<=(used c A w1).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w1∩U0) (used c A w1∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w1∩U0)∪(used c A w1∩F0)⊆used c A w1:=union_subset inter_subset_left inter_subset_left
   have h1: 1+b2n (bit m0 1)<=(used c A w1∩U0).card:=by as_aux_lemma =>
     rw [_h1.2.2.1]
     have _h10: i1∈used c A w1∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩),by simp [U0]⟩
     by_cases h: w1∈B0.1
     · have _h11: i0∈used c A w1∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h,hB0c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h11))
       rw [card_pair hi01.symm] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
   have h2: p1<=(used c A w1∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w1 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w1).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have _h68: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))+(pzA w).card<=(used c A w).card:=by
   intro w hw
   have hdisj: Disjoint (used c A w∩U0) (used c A w∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w∩U0)∪(used c A w∩F0)⊆used c A w:=union_subset inter_subset_left inter_subset_left
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have _h58: i2∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨Tx,hwTx,hTxc⟩),by simp [U0]⟩
   have h1: 1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))<=(used c A w∩U0).card:=by as_aux_lemma =>
     by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
     · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (insert_subset _h10 (singleton_subset_iff.mpr _h58)))
       rw [_cin (by simp [hi01,hi02]),card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h58))
       rw [card_pair hi02] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h58))
       rw [card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i2,_h58⟩
   have h2: (pzA w).card<=(used c A w∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 have _h196: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))+p4<=(used c A w4).card:=by as_aux_lemma =>
   have hdisj: Disjoint (used c A w4∩U0) (used c A w4∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hsub: (used c A w4∩U0)∪(used c A w4∩F0)⊆used c A w4:=union_subset inter_subset_left inter_subset_left
   have h1: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))<=(used c A w4∩U0).card:=by as_aux_lemma =>
     by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
     · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10))
       rw [card_pair hi01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
     · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
       simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
     · have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
       simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
     · simp [b2n,h0,h1]
   have h2: p4<=(used c A w4∩F0).card:=by as_aux_lemma =>
     have hinj: Set.InjOn Prod.snd (pzA w4 : Set Entry):=fun p hp q hq heq=>by
       have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
       by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
         (_mf hp').2.2.1 (_mf hq').2.2.1
     change (pzA w4).card<=_;rw [← card_image_of_injOn hinj]
     exact _clc fun col hcol=>by
       obtain ⟨p,hp,rfl⟩:=_mim hcol
       exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
         (_mf hp).2.1⟩
   have:=_clc hsub;rw [_cud hdisj] at this;omega
 let AF0Y: Assign:=A.filter fun p=>p.2∈F0/\(p.1∩Y).card=1
 have _h24: AF0Y.card=p0+p1+p2+p3+p4:=by as_aux_lemma =>
   have hdisjW: (W: Set V).PairwiseDisjoint pzA:=by as_aux_lemma =>
     intro u hu v hv huv;change Disjoint _ _;rw [disjoint_left];intro p hpu hpv
     obtain ⟨y,hy⟩:=card_eq_one.mp (_mf hpu).2.2.2
     obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
     have h2:=pair2 (hA.1 p (_mf hpu).1).1
     have huy: u≠y:=fun h=>_dl _h5 (h▸hyY) hu
     have hvy: v≠y:=fun h=>_dl _h5 (h▸hyY) hv
     have hsub: ({u,v,y}: B)⊆p.1:=fun z hz=>by
       rcases (show z=u\/z=v\/z=y by simpa using hz) with rfl | rfl | rfl
       · exact (_mf hpu).2.2.1
       · exact (_mf hpv).2.2.1
       · exact hyp
     have h3: ({u,v,y}: B).card=3:=by rw [_cin (by simp [huv,huy]),card_pair hvy]
     have:=_clc hsub;omega
   have hu: W.biUnion pzA=AF0Y:=by as_aux_lemma =>
     ext p;simp only [mem_biUnion,pzA,AF0Y,mem_filter]
     constructor
     · rintro ⟨w,_,hpA,hfF0,_,hc1⟩;exact ⟨hpA,hfF0,hc1⟩
     · rintro ⟨hpA,hfF0,hc1⟩
       obtain ⟨y,hy⟩:=card_eq_one.mp hc1
       obtain ⟨hyp,hyY⟩:=_mi ((by rw [hy];exact mem_singleton_self y))
       obtain ⟨z,hzy,hpz⟩:=ends (pair2 (hA.1 p hpA).1) hyp
       have hfx: p.2∉used c A x:=by rw [_h16];exact (_ms hfF0).2
       have hzx: z≠x:=fun h=>hfx (mem_union_right _ (mem_pc.mpr ⟨p,hpA,by simp [hpz,h],rfl⟩))
       have hzY: z∉Y:=fun hzY=>by
         have: z∈p.1∩Y:=_mir ⟨by simp [hpz],hzY⟩
         have: z=y:=mem_singleton.mp (hy▸this)
         exact hzy this
       have hzW: z∈W:=by
         rcases mem_insert.mp ((by rw [hpart];exact mem_univ z)) with rfl | hYW
         · exact (hzx rfl).elim
         · rcases _mu hYW with hY | hW
           · exact (hzY hY).elim
           · exact hW
       exact ⟨z,hzW,hpA,hfF0,by simp [hpz],hc1⟩
   rw [← hu,card_biUnion hdisjW]
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton]
   clear * -; omega
 have _h129: (A.filter fun p=>p.2=f1/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f2/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f3/\(p.1∩Y).card=1).card +
     (A.filter fun p=>p.2=f4/\(p.1∩Y).card=1).card=p0+p1+p2+p3+p4:=by
   rw [← _h24]
   have hgrp:=sum_group_colors AF0Y F0 Prod.snd (fun _=>1)
   simp only [sum_const,smul_eq_mul,mul_one] at hgrp
   rw [filter_true_of_mem (fun p hp=>(_mf hp).2.1)] at hgrp
   rw [← hgrp,hF0_vals]
   have hfeq: ∀ f∈F0,(AF0Y.filter fun p=>p.2=f)=A.filter fun p=>p.2=f/\(p.1∩Y).card=1:=by
     intro f hf;ext p;simp only [AF0Y,mem_filter];constructor
     · rintro ⟨⟨hpA,_,hc1⟩,rfl⟩;exact ⟨hpA,rfl,hc1⟩
     · rintro ⟨hpA,rfl,hc1⟩;exact ⟨⟨hpA,hf,hc1⟩,rfl⟩
   rw [sum_insert (by simp [hne12,hne13,hne14]),sum_insert (by simp [hne23,hne24]),sum_pair hne34,
       hfeq f1 (hmemF f1 (by simp)),hfeq f2 (hmemF f2 (by simp)),
       hfeq f3 (hmemF f3 (by simp)),hfeq f4 (hmemF f4 (by simp))]
   omega
 have hB_t: ∀ (T: ↑(Triples M)),x∉T.1->T.1.card - (T.1∩W).card=(T.1∩Y).card:=by as_aux_lemma =>
   intro T hxT
   have heq: T.1=(T.1∩Y)∪(T.1∩W):=by as_aux_lemma =>
     ext v;simp only [mem_union,mem_inter]
     constructor
     · intro hv
       rcases mem_insert.mp ((by rw [hpart];exact mem_univ v)) with rfl | hYW
       · exact (hxT hv).elim
       · rcases _mu hYW with hY | hW
         · exact Or.inl ⟨hv,hY⟩
         · exact Or.inr ⟨hv,hW⟩
     · rintro (⟨hv,_⟩ | ⟨hv,_⟩) <;> exact hv
   have hcT:=congrArg Finset.card heq
   rw [_cud (_h5.mono inter_subset_right inter_subset_right)] at hcT;omega
 have hsum_WY: ∑ w∈W,(nb E w∩Y).card = ∑ y∈Y,(nb E y∩W).card:=by as_aux_lemma =>
   calc ∑ w∈W,(nb E w∩Y).card
       = ∑ w∈W,∑ y∈Y,if ({w,y}: B)∈E then 1 else 0:=by
         refine sum_congr rfl fun w _=>?_
         have: (Y.filter fun y=>({w,y}: B)∈E)=nb E w∩Y:=by ext y;simp [mem_nb,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
     _ = ∑ y∈Y,∑ w∈W,if ({w,y}: B)∈E then 1 else 0:=sum_comm
     _ = ∑ y∈Y,(nb E y∩W).card:=by
         refine sum_congr rfl fun y _=>?_
         have: (W.filter fun w=>({w,y}: B)∈E)=nb E y∩W:=by ext w;simp [mem_nb,Finset.pair_comm,and_comm]
         rw [← sum_filter,this,card_eq_sum_ones]
 have hW_nw_sum: (nb E w0∩Y).card+(nb E w1∩Y).card+(nb E w2∩Y).card +
     (nb E w3∩Y).card+(nb E w4∩Y).card = ∑ w∈W,(nb E w∩Y).card:=by
   simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
     sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
     sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
     sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
 let RF0: Finset ↑(Triples M):=(Triples M).attach.filter fun T=>c T∈F0
 have _h90: RF0.card = ∑ f∈F0,csz c f:=by
   have h1:=sum_group_colors (Triples M).attach F0 c (fun _=>1)
   simp only [sum_const,smul_eq_mul,mul_one] at h1;exact h1.symm
 have hR_sum_F: csz c f1+csz c f2+csz c f3+csz c f4=RF0.card:=by
   rw [_h90,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
       sum_insert (by simp [hne23,hne24]),sum_pair hne34];omega
 have hR_lo: 4<=RF0.card:=by
   have:=hpos f1;have:=hpos f2;have:=hpos f3;have:=hpos f4;omega
 have htdF_sum: 3*RF0.card<=(∑ y∈Y,(RF0.filter fun T=>y∈T.1).card) +
     (∑ w∈W,(RF0.filter fun T=>w∈T.1).card):=by
   have h1: ∑ T∈RF0,T.1.card = ∑ v: V,(RF0.filter fun T=>v∈T.1).card:=by
     have hi := sum_inter_incidence RF0 Subtype.val (univ : B)
     simpa only [inter_univ] using hi
   have hx0: (RF0.filter fun T=>x∈T.1).card=0:=by
     rw [card_eq_zero,filter_eq_empty_iff];intro T hT hxT
     exact (_ms (_mf hT).2).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,rfl⟩))
   have _h70: ∑ v: V,(RF0.filter fun T=>v∈T.1).card =
       (∑ y∈Y,(RF0.filter fun T=>y∈T.1).card)+(∑ w∈W,(RF0.filter fun T=>w∈T.1).card):=by
     rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5,hx0,zero_add]
   have h3: 3*RF0.card <= ∑ T∈RF0,T.1.card:=by
     calc 3*RF0.card = ∑ _T∈RF0,3:=by rw [sum_const,smul_eq_mul,mul_comm]
       _ <= ∑ T∈RF0,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
   omega
 have _h17: ∀ (w: V) (tdw qdw u0w pw rw: Nat),
     w∈W->tdw<=((Triples M).attach.filter fun T=>c T∈U0/\w∈T.1).card ->
     qdw<=quadDegree L w->u0w<=(used c A w∩U0).card ->
     pw=(pzA w).card->rw<=rdeg M A w ->
     (RF0.filter fun T=>w∈T.1).card<=min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2):=by
   intro w tdw qdw u0w pw rw hwW htdw hqdw hu0w hpw_eq hrw
   let tF:=(RF0.filter fun T=>w∈T.1).card
   have hdb:=QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
   have htd_L:=td_le_largeDegree hM w
   have hsp:=residual_split hA w
   have huc:=used_card hc hA w
   have htd_ge: tdw+tF<=td M w:=by as_aux_lemma =>
     let T_U:=(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1
     let T_F:=RF0.filter fun T=>w∈T.1
     have hdisj: Disjoint T_U T_F:=by
       rw [disjoint_left];intro T h1 h2
       exact (_ms (_mf (_mf h2).1).2).2 (_mf h1).2.1
     have hsub: T_U∪T_F⊆ti (M:=M) w:=by
       intro T hT;rcases _mu hT with h1 | h2
       · exact _mfr ⟨mem_attach _ _,(_mf h1).2.2⟩
       · exact _mfr ⟨mem_attach _ _,(_mf h2).2⟩
     have:=_clc hsub;rw [_cud hdisj,ti_card w] at this;exact le_trans (Nat.add_le_add_right htdw tF) this
   have hF0_ge: tF+pw<=(used c A w∩F0).card:=by as_aux_lemma =>
     let cTF: Finset I:=(RF0.filter fun T=>w∈T.1).image c
     let cAF: Finset I:=(pzA w).image Prod.snd
     have hcTF: cTF.card=tF:=card_image_of_injOn fun T hT U hU heq=>by
       by_contra hne
       exact hc T U hne ⟨w,_mir ⟨(_mf hT).2,(_mf hU).2⟩⟩ heq
     have hcAF: cAF.card=pw:=by
       rw [hpw_eq];exact card_image_of_injOn fun p hp q hq heq=>by
         by_contra hne;exact _dl ((hA.2 p (_mf hp).1 q (_mf hq).1 hne).2 heq)
           (_mf hp).2.2.1 (_mf hq).2.2.1
     have hdisj: Disjoint cTF cAF:=by as_aux_lemma =>
       rw [disjoint_left];intro col h1 h2
       obtain ⟨T,hT,rfl⟩:=_mim h1
       obtain ⟨p,hp,hpc⟩:=_mim h2
       exact _dl ((hA.1 p (_mf hp).1).2 T hpc.symm)
         (_mf hT).2 (_mf hp).2.2.1
     have hsub: cTF∪cAF⊆used c A w∩F0:=by as_aux_lemma =>
       intro col hcol;rcases _mu hcol with h1 | h2
       · obtain ⟨T,hT,rfl⟩:=_mim h1
         exact _mir ⟨mem_union_left _ (mem_tc.mpr ⟨T,(_mf hT).2,rfl⟩),
           (_mf (_mf hT).1).2⟩
       · obtain ⟨p,hp,rfl⟩:=_mim h2
         exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
           (_mf hp).2.1⟩
     have:=_clc hsub;rw [_cud hdisj,hcTF,hcAF] at this;omega
   have hF0_le4: (used c A w∩F0).card<=4:=(_clc inter_subset_right).trans (le_of_eq hF0_4)
   have _h134: Disjoint (used c A w∩U0) (used c A w∩F0):=by
     rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 (_mi h1).2
   have hu_ge: u0w+tF+pw<=(used c A w).card:=by
     have:=_clc (union_subset inter_subset_left inter_subset_left :
       (used c A w∩U0)∪(used c A w∩F0)⊆used c A w)
     rw [_cud _h134] at this;omega
   change tF ≤ min (4 - pw) ((11 - rw - qdw - u0w - tdw - pw) / 2)
   clear * - hdb htd_L hsp huc htd_ge hF0_ge hF0_le4 hu_ge hqdw hrw
   omega
 have htdU_0: b2n (bit m1 0)<=((Triples M).attach.filter fun T=>c T∈U0/\w0∈T.1).card:=by
   rw [_h0.2.1];by_cases h: w0∈B1.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h⟩⟩
   · simp [b2n,h]
 have htdU_1: b2n (bit m0 1)<=((Triples M).attach.filter fun T=>c T∈U0/\w1∈T.1).card:=by
   rw [_h1.2.2.1];by_cases h: w1∈B0.1
   · simp only [b2n,h,decide_true,↓reduceIte];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h⟩⟩
   · simp [b2n,h]
 have _h99: ∀ w∈({w2,w3}: B),
     1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1)) <=
       ((Triples M).attach.filter fun T=>c T∈U0/\w∈T.1).card:=by
   intro w hw
   have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
   have hT0: Tx≠B0:=fun h=>_h62 (congrArg Subtype.val h.symm)
   have hT1: Tx≠B1:=fun h=>_h42 (congrArg Subtype.val h.symm)
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
   · have hsub: ({Tx,B0,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B0\/T=B1 by simpa using hT) with rfl | rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [_cin (by simp [hT0,hT1]),card_pair h01] at this
     simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B0}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B0 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
     have:=_clc hsub;rw [card_pair hT0] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · have hsub: ({Tx,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w∈T.1:=by
       intro T hT;rcases (show T=Tx\/T=B1 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [card_pair hT1] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨Tx,_mfr ⟨mem_attach _ _,by rw [hTxc];simp [U0],hwTx⟩⟩
 have htdU_4: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1)) <=
     ((Triples M).attach.filter fun T=>c T∈U0/\w4∈T.1).card:=by
   have h01: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
   by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
   · have hsub: ({B0,B1}: Finset ↑(Triples M))⊆(Triples M).attach.filter fun T=>c T∈U0/\w4∈T.1:=by
       intro T hT;rcases (show T=B0\/T=B1 by simpa using hT) with rfl | rfl
       · exact _mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩
       · exact _mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩
     have:=_clc hsub;rw [card_pair h01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B0,_mfr ⟨mem_attach _ _,by rw [hB0c];simp [U0],h0⟩⟩
   · simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨B1,_mfr ⟨mem_attach _ _,by rw [hB1c];simp [U0],h1⟩⟩
   · simp [b2n,h0,h1]
 rcases (show Y5.card=2\/Y5.card=0 by omega) with hY5_2 | hY5_0
 ·
   obtain ⟨ya,yb,hyab,_h23⟩:=card_eq_two.mp hY5_2
   have hya5: ya∈Y5:=by rw [_h23];simp
   have hyb5: yb∈Y5:=by rw [_h23];simp
   have _h8: Y5⊆Y:=filter_subset _ _
   have hyap: rdeg M A ya=5/\pd M ya<=8/\used c A ya=F0/\2<=ac A ya/\7<=pd M ya:=by
     obtain ⟨hyY,f,hfF0,y',hy'Y,hp⟩:=_mf hya5
     simpa only [F0,_h16] using b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY)
       (by rw [Finset.pair_comm];exact hp) (by rw [_h16];exact (_ms hfF0).2)
   have hybp: rdeg M A yb=5/\pd M yb<=8/\used c A yb=F0/\2<=ac A yb/\7<=pd M yb:=by
     obtain ⟨hyY,f,hfF0,y',hy'Y,hp⟩:=_mf hyb5
     simpa only [F0,_h16] using b14_y5_props hM hc hr6 hno63 hA hmin hrx hux3 (mem_nb.mp hy'Y) (mem_nb.mp hyY)
       (by rw [Finset.pair_comm];exact hp) (by rw [_h16];exact (_ms hfF0).2)
   have hw0p:=bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (_h8 hya5)) hyap.1 (_h71▸hyap.2.2.1)
   have hw1p:=bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (_h8 hya5)) hyap.1 (_h71▸hyap.2.2.1)
   have hw0pb:=bw01 hM hc hA hmin hrx hux3 hp0 (mem_nb.mp (_h8 hyb5)) hybp.1 (_h71▸hybp.2.2.1)
   have hw1pb:=bw01 hM hc hA hmin hrx hux3 hp1 (mem_nb.mp (_h8 hyb5)) hybp.1 (_h71▸hybp.2.2.1)
   let AY2: Assign:=A.filter fun p=>p.2∈F0/\(p.1∩Y).card=2
   have _h43: AY2.card=1:=by as_aux_lemma =>
     obtain ⟨_,fab,hfab,y',hy'Y,hpab⟩:=_mf hya5
     have hy'5: y'∈Y5:=_mfr ⟨hy'Y,fab,hfab,ya,_h8 hya5,by rw [Finset.pair_comm];exact hpab⟩
     have hy'eq: y'=yb:=by
       rcases (show y'=ya\/y'=yb by simpa [_h23] using hy'5) with rfl | rfl
       · exact (mem_pair_ne (hA.1 _ hpab).1 rfl).elim
       · rfl
     subst y'
     have hmem: ((({ya,yb}: B),fab): Entry)∈AY2:=_mfr ⟨hpab,hfab,by
       have: ({ya,yb}: B)∩Y={ya,yb}:=inter_eq_left.mpr (insert_subset (_h8 hya5) (singleton_subset_iff.mpr (_h8 hyb5)))
       rw [this,card_pair hyab]⟩
     have hsub: AY2⊆{((({ya,yb}: B),fab): Entry)}:=by as_aux_lemma =>
       intro p hp
       obtain ⟨hpA,hfF0,hc2⟩:=_mf hp
       have hp2:=pair2 (hA.1 p hpA).1
       have hpY: p.1⊆Y:=eq_of_subset_of_card_le inter_subset_left (by rw [hp2,hc2])▸inter_subset_right
       obtain ⟨u,v,huv,hpuv⟩:=card_eq_two.mp hp2
       have huY: u∈Y:=hpY ((by rw [hpuv];simp))
       have hvY: v∈Y:=hpY ((by rw [hpuv];simp))
       have hu5: u∈Y5:=_mfr ⟨huY,p.2,hfF0,v,hvY,by
         have: (({u,v}: B),p.2)=p:=Prod.ext hpuv.symm rfl;exact this▸hpA⟩
       have hv5: v∈Y5:=_mfr ⟨hvY,p.2,hfF0,u,huY,by
         have: (({v,u}: B),p.2)=p:=Prod.ext (by rw [Finset.pair_comm,hpuv]) rfl;exact this▸hpA⟩
       have hp1_eq: p.1={ya,yb}:=by as_aux_lemma =>
         rw [hpuv];rcases (show u=ya\/u=yb by simpa [_h23] using hu5) with hu | hu <;>
           rcases (show v=ya\/v=yb by simpa [_h23] using hv5) with hv | hv
         · exact (huv (hu.trans hv.symm)).elim
         · rw [hu,hv]
         · rw [hu,hv,Finset.pair_comm]
         · exact (huv (hu.trans hv.symm)).elim
       have hpeq: p=(({ya,yb}: B),fab):=by
         by_contra hne
         exact (hA.2 p hpA _ hpab hne).1 hp1_eq
       exact mem_singleton.mpr hpeq
     exact le_antisymm ((_clc hsub).trans (by simp)) (Finset.one_le_card.mpr ⟨_,hmem⟩)
   have _h55: p0=0:=by as_aux_lemma =>
     by_contra hne
     obtain ⟨hr5,hpd8⟩:=(_h3 w0 (by simp [W])).1 (by omega)
     have huc:=used_card hc hA w0
     have hdb:=d_bound hM w0
     have hsp:=residual_split hA w0
     have _h11: i0∈used c A w0:=mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩)
     have _h190: i0∉F0:=fun h=>(_ms h).2 (by simp [U0])
     have hu5: 5<=(used c A w0).card:=by
       have:=_clc (insert_subset _h11 (_h71.symm▸hw0p.1))
       rw [_cin _h190,hF0_4] at this;exact this
     omega
   have _h54: p1=0:=by as_aux_lemma =>
     by_contra hne
     obtain ⟨hr5,hpd8⟩:=(_h3 w1 (by simp [W])).1 (by omega)
     have huc:=used_card hc hA w1
     have hdb:=d_bound hM w1
     have hsp:=residual_split hA w1
     have _h10: i1∈used c A w1:=mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩)
     have _h187: i1∉F0:=fun h=>(_ms h).2 (by simp [U0])
     have hu5: 5<=(used c A w1).card:=by
       have:=_clc (insert_subset _h10 (_h71.symm▸hw1p.1))
       rw [_cin _h187,hF0_4] at this;exact this
     omega
   let r0:=max 4 (degW ew 0)
   let r1:=max 4 (degW ew 1)
   let r2:=if 0<p2 then rdeg M A w2 else min (rdeg M A w2) (min 6 (degW ew 2+2))
   let r3:=if 0<p3 then rdeg M A w3 else min (rdeg M A w3) (min 6 (degW ew 3+2))
   let r4:=if 0<p4 then rdeg M A w4 else min (rdeg M A w4) (min 6 (degW ew 4+2))
   have hr0_le: r0<=rdeg M A w0:=by
     have:=_h2 w0 (by simp [W]);rw [← _h47] at this;have:=hw0p.2.1;omega
   have hr1_le: r1<=rdeg M A w1:=by
     have:=_h2 w1 (by simp [W]);rw [← _h46] at this;have:=hw1p.2.1;omega
   have hnw0_le4: (nb E w0∩Y).card<=4:=by as_aux_lemma =>
     have hsub: nb E w0∩Y⊆Y \ Y5:=fun y hy=>by
       refine _msr ⟨(_mi hy).2,fun hy5=>?_⟩
       rcases (show y=ya\/y=yb by simpa [_h23] using hy5) with rfl | rfl
       · exact hw0p.2.2.2.2 (mem_nb.mp (_mi hy).1)
       · exact hw0pb.2.2.2.2 (mem_nb.mp (_mi hy).1)
     have:=_clc hsub;rw [card_sdiff_of_subset _h8,hY6,hY5_2] at this;exact this
   have hnw1_le4: (nb E w1∩Y).card<=4:=by as_aux_lemma =>
     have hsub: nb E w1∩Y⊆Y \ Y5:=fun y hy=>by
       refine _msr ⟨(_mi hy).2,fun hy5=>?_⟩
       rcases (show y=ya\/y=yb by simpa [_h23] using hy5) with rfl | rfl
       · exact hw1p.2.2.2.2 (mem_nb.mp (_mi hy).1)
       · exact hw1pb.2.2.2.2 (mem_nb.mp (_mi hy).1)
     have:=_clc hsub;rw [card_sdiff_of_subset _h8,hY6,hY5_2] at this;exact this
   have huw0_ge: (1+b2n (bit m1 0))+4<=(used c A w0).card:=by as_aux_lemma =>
     have hdisj: Disjoint (used c A w0∩U0) F0:=by
       rw [disjoint_left];intro col h1 h2;exact (_ms h2).2 (_mi h1).2
     have hsub: (used c A w0∩U0)∪F0⊆used c A w0 :=
       union_subset inter_subset_left (_h71.symm▸hw0p.1)
     have h1: 1+b2n (bit m1 0)<=(used c A w0∩U0).card:=by as_aux_lemma =>
       rw [_h0.2.1]
       have _h11: i0∈used c A w0∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩),by simp [U0]⟩
       by_cases h: w0∈B1.1
       · have _h10: i1∈used c A w0∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h,hB1c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10))
         rw [card_pair hi01] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
     have:=_clc hsub;rw [_cud hdisj,hF0_4] at this;omega
   have huw1_ge: (1+b2n (bit m0 1))+4<=(used c A w1).card:=by as_aux_lemma =>
     have hdisj: Disjoint (used c A w1∩U0) F0:=by
       rw [disjoint_left];intro col h1 h2;exact (_ms h2).2 (_mi h1).2
     have hsub: (used c A w1∩U0)∪F0⊆used c A w1 :=
       union_subset inter_subset_left (_h71.symm▸hw1p.1)
     have h1: 1+b2n (bit m0 1)<=(used c A w1∩U0).card:=by as_aux_lemma =>
       rw [_h1.2.2.1]
       have _h10: i1∈used c A w1∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩),by simp [U0]⟩
       by_cases h: w1∈B0.1
       · have _h11: i0∈used c A w1∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h,hB0c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h11))
         rw [card_pair hi01.symm] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
     have:=_clc hsub;rw [_cud hdisj,hF0_4] at this;omega
   have hok0: r0<=5/\r0 - degW ew 0<=4 /\
       max 1 (2*((1+b2n (bit m1 0))+4)+r0 - 11)<=min (9 - r0) (11 - r0 - 2*b2n (bit m1 0)) /\
       r0+(1+b2n (bit m1 0))+b2n (bit m1 0)<=11:=by as_aux_lemma =>
     have huc:=used_card hc hA w0;have hdb:=d_bound hM w0;have hsp:=residual_split hA w0
     have hpd9:=pd_le_nine hM w0;have hp0_part:=_h2 w0 (by simp [W]);rw [← _h47] at hp0_part
     have hac1: 1<=ac A w0:=by have h:=(_h3 w0 (by simp [W])).2.2.1 rfl;clear * - h;omega
     have h1:=hw0p.2.2.1;have h2:=hw0p.2.1;have hb: b2n (bit m1 0)<=1:=by cases bit m1 0 <;> decide
     clear * - huc hdb hsp hpd9 hp0_part hac1 h1 h2 hb hr0_le hnw0_le4 huw0_ge _h55
     dsimp only [r0] at hr0_le ⊢;generalize degW ew 0 = _d0 at hr0_le hp0_part ⊢;generalize b2n (bit m1 0) = _b0 at hb huw0_ge ⊢;omega
   have hok1: r1<=5/\r1 - degW ew 1<=4 /\
       max 1 (2*((1+b2n (bit m0 1))+4)+r1 - 11)<=min (9 - r1) (11 - r1 - 2*b2n (bit m0 1)) /\
       r1+(1+b2n (bit m0 1))+b2n (bit m0 1)<=11:=by as_aux_lemma =>
     have huc:=used_card hc hA w1;have hdb:=d_bound hM w1;have hsp:=residual_split hA w1
     have hpd9:=pd_le_nine hM w1;have hp1_part:=_h2 w1 (by simp [W]);rw [← _h46] at hp1_part
     have hac1: 1<=ac A w1:=by have h:=(_h3 w1 (by simp [W])).2.2.2.1 rfl;clear * - h;omega
     have h1:=hw1p.2.2.1;have h2:=hw1p.2.1;have hb: b2n (bit m0 1)<=1:=by cases bit m0 1 <;> decide
     clear * - huc hdb hsp hpd9 hp1_part hac1 h1 h2 hb hr1_le hnw1_le4 huw1_ge _h54
     dsimp only [r1] at hr1_le ⊢;generalize degW ew 1 = _d1 at hr1_le hp1_part ⊢;generalize b2n (bit m0 1) = _b1 at hb huw1_ge ⊢;omega
   have hr0_def: r0=max 4 (degW ew 0):=rfl
   have hr1_def: r1=max 4 (degW ew 1):=rfl
   have hr2_def: r2=(if 0<p2 then rdeg M A w2 else min (rdeg M A w2) (min 6 (degW ew 2+2))):=rfl
   have hr3_def: r3=(if 0<p3 then rdeg M A w3 else min (rdeg M A w3) (min 6 (degW ew 3+2))):=rfl
   have hr4_def: r4=(if 0<p4 then rdeg M A w4 else min (rdeg M A w4) (min 6 (degW ew 4+2))):=rfl
   clear_value r0 r1 r2 r3 r4
   have hr2_le_0: r2<=rdeg M A w2:=by clear * - hr2_def;rw [hr2_def];split_ifs <;> omega
   have hr3_le_0: r3<=rdeg M A w3:=by clear * - hr3_def;rw [hr3_def];split_ifs <;> omega
   have hr4_le_0: r4<=rdeg M A w4:=by clear * - hr4_def;rw [hr4_def];split_ifs <;> omega
   have hr2_b: (if 0<p2 then 5 else degW ew 2)<=r2/\r2<=(if 0<p2 then 6 else min 6 (degW ew 2+2)):=by as_aux_lemma =>
     have hp:=_h2 w2 (by simp [W]);rw [← _h36] at hp;have hr6':=hr6 A hA hmin w2
     by_cases h: 0<p2
     · have h5:=((_h3 w2 (by simp [W])).1 h).1;clear * - hp hr6' hr2_def h h5;rw [hr2_def,if_pos h,if_pos h,if_pos h];omega
     · clear * - hp hr6' hr2_def h;rw [hr2_def,if_neg h,if_neg h,if_neg h];omega
   have hr3_b: (if 0<p3 then 5 else degW ew 3)<=r3/\r3<=(if 0<p3 then 6 else min 6 (degW ew 3+2)):=by as_aux_lemma =>
     have hp:=_h2 w3 (by simp [W]);rw [← _h35] at hp;have hr6':=hr6 A hA hmin w3
     by_cases h: 0<p3
     · have h5:=((_h3 w3 (by simp [W])).1 h).1;clear * - hp hr6' hr3_def h h5;rw [hr3_def,if_pos h,if_pos h,if_pos h];omega
     · clear * - hp hr6' hr3_def h;rw [hr3_def,if_neg h,if_neg h,if_neg h];omega
   have hr4_b: (if 0<p4 then 5 else degW ew 4)<=r4/\r4<=(if 0<p4 then 6 else min 6 (degW ew 4+2)):=by as_aux_lemma =>
     have hp:=_h2 w4 (by simp [W]);rw [← _h34] at hp;have hr6':=hr6 A hA hmin w4
     by_cases h: 0<p4
     · have h5:=((_h3 w4 (by simp [W])).1 h).1;clear * - hp hr6' hr4_def h h5;rw [hr4_def,if_pos h,if_pos h,if_pos h];omega
     · clear * - hp hr6' hr4_def h;rw [hr4_def,if_neg h,if_neg h,if_neg h];omega
   have hv2:=_h69 w2 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (1+b2n (bit m0 2)+b2n (bit m1 2))
     (degW ew 2) 0 p2 r2 (by simp [W]) (by clear * -;omega) (fun h=>by clear * - h;omega) (_h3 w2 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h29 w2 (by simp)) (Nat.zero_le _)
     (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h68 w2 (by simp)) _h36 rfl
     (by have hp:=_h2 w2 (by simp [W]);rw [← _h36] at hp;have hr6':=hr6 A hA hmin w2;clear * - hp hr6' hr2_def;rw [hr2_def];split_ifs <;> omega)
     hr2_le_0 (fun h=>by clear * - hr2_def h;rw [hr2_def,if_pos h])
   have hv3:=_h69 w3 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (1+b2n (bit m0 3)+b2n (bit m1 3))
     (degW ew 3) 0 p3 r3 (by simp [W]) (by clear * -;omega) (fun h=>by clear * - h;omega) (_h3 w3 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h29 w3 (by simp)) (Nat.zero_le _)
     (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h68 w3 (by simp)) _h35 rfl
     (by have hp:=_h2 w3 (by simp [W]);rw [← _h35] at hp;have hr6':=hr6 A hA hmin w3;clear * - hp hr6' hr3_def;rw [hr3_def];split_ifs <;> omega)
     hr3_le_0 (fun h=>by clear * - hr3_def h;rw [hr3_def,if_pos h])
   have hv4:=_h69 w4 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (b2n (bit m0 4)+b2n (bit m1 4))
     (degW ew 4) 0 p4 r4 (by simp [W]) (by clear * -;omega) (fun h=>by clear * - h;omega) (_h3 w4 (by simp [W])).2.2.2.2.1
     (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h98) (Nat.zero_le _)
     (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h196) _h34 rfl
     (by have hp:=_h2 w4 (by simp [W]);rw [← _h34] at hp;have hr6':=hr6 A hA hmin w4;clear * - hp hr6' hr4_def;rw [hr4_def];split_ifs <;> omega)
     hr4_le_0 (fun h=>by clear * - hr4_def h;rw [hr4_def,if_pos h])
   let nw0:=r0 - degW ew 0;let nw1:=r1 - degW ew 1
   let nw2:=r2 - degW ew 2;let nw3:=r3 - degW ew 3;let nw4:=r4 - degW ew 4
   let eRYW:=nw0+nw1+nw2+nw3+nw4
   let P:=p2+p3+p4
   let na0:=max 1 (2*((1+b2n (bit m1 0))+4)+r0 - 11)
   let na1:=max 1 (2*((1+b2n (bit m0 1))+4)+r1 - 11)
   have _h124: ({ya,yb}: B)∉E:=by as_aux_lemma =>
     intro hE
     have hu: used c A ya∪used c A yb=univ:=by
       ext col;simp only [mem_union,mem_univ,iff_true]
       by_contra h;push_neg at h;exact bna hA hmin hE h.1 h.2
     rw [hyap.2.2.1,hybp.2.2.1,union_self] at hu
     have:=congrArg Finset.card hu;rw [hF0_4,card_univ,Fintype.card_fin] at this;omega
   let Yr: B:=Y \ Y5
   let W234: B:={w2,w3,w4}
   have _h138: ∀ y∈Y5,(nb E y∩Yr).card+(nb E y∩W234).card=4:=by as_aux_lemma =>
     intro y hy
     have hx_in: x∈nb E y:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp (_h8 hy)
     have hsub: nb E y⊆insert x (Yr∪W234):=by as_aux_lemma =>
       intro u hu
       have huE: ({y,u}: B)∈E:=mem_nb.mp hu
       rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
       · exact mem_insert_self _ _
       · rcases _mu hYW with huY | huW
         · by_cases hu5: u∈Y5
           · rcases (show y=ya\/y=yb by simpa [_h23] using hy) with hy' | hy' <;>
             rcases (show u=ya\/u=yb by simpa [_h23] using hu5) with hu' | hu'
             · rw [hy',hu'] at huE;exact (mem_pair_ne (_ms huE).1 rfl).elim
             · rw [hy',hu'] at huE;exact (_h124 huE).elim
             · rw [hy',hu'] at huE;exact (_h124 (by rw [Finset.pair_comm];exact huE)).elim
             · rw [hy',hu'] at huE;exact (mem_pair_ne (_ms huE).1 rfl).elim
           · exact mem_insert_of_mem (mem_union_left _ (_msr ⟨huY,hu5⟩))
         · rcases (show u=w0\/u=w1\/u=w2\/u=w3\/u=w4 by simpa [W] using huW) with
             rfl | rfl | rfl | rfl | rfl
           · rcases (show y=ya\/y=yb by simpa [_h23] using hy) with rfl | rfl
             · exact (hw0p.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
             · exact (hw0pb.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
           · rcases (show y=ya\/y=yb by simpa [_h23] using hy) with rfl | rfl
             · exact (hw1p.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
             · exact (hw1pb.2.2.2.2 (by rw [Finset.pair_comm];exact huE)).elim
           · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
           · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
           · exact mem_insert_of_mem (mem_union_right _ (by simp [W234]))
     have _h51: x∉Yr∪W234:=by
       intro h;rcases _mu h with h1 | h2
       · exact hxY (_ms h1).1
       · exact hxW (by simp only [W234,W,mem_insert,mem_singleton] at h2 ⊢;rcases h2 with rfl|rfl|rfl <;> simp)
     have hdisj: Disjoint (nb E y∩Yr) (nb E y∩W234) :=
       (_h5.mono sdiff_subset (by intro v hv;simp only [W234,W,mem_insert,mem_singleton] at hv ⊢;rcases hv with rfl|rfl|rfl <;> simp)).mono
         inter_subset_right inter_subset_right
     have heq: nb E y=insert x ((nb E y∩Yr)∪(nb E y∩W234)):=by as_aux_lemma =>
       ext u;simp only [mem_insert,mem_union,mem_inter]
       constructor
       · intro hu;rcases mem_insert.mp (hsub hu) with rfl | h2
         · exact Or.inl rfl
         · rcases _mu h2 with hYr | hW2
           · exact Or.inr (Or.inl ⟨hu,hYr⟩)
           · exact Or.inr (Or.inr ⟨hu,hW2⟩)
       · rintro (rfl | ⟨hu,_⟩ | ⟨hu,_⟩)
         · exact hx_in
         · exact hu
         · exact hu
     have hc':=congrArg Finset.card heq
     rw [_h14 y,_cin (fun h=>_h51 ((_mu h).elim (fun h1=>mem_union_left _ (_mi h1).2) (fun h2=>mem_union_right _ (_mi h2).2))),
         _cud hdisj] at hc'
     have hry5: rdeg M A y=5:=by
       rcases (show y=ya\/y=yb by simpa [_h23] using hy) with rfl | rfl
       · exact hyap.1
       · exact hybp.1
     omega
   have hY5_W_dc: ∑ y∈Y5,(nb E y∩W234).card = ∑ w∈W234,(nb E w∩Y5).card:=by as_aux_lemma =>
     calc ∑ y∈Y5,(nb E y∩W234).card
         = ∑ y∈Y5,∑ w∈W234,if ({y,w}: B)∈E then 1 else 0:=by
           refine sum_congr rfl fun y _=>?_
           have: (W234.filter fun w=>({y,w}: B)∈E)=nb E y∩W234:=by ext w;simp [mem_nb,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
       _ = ∑ w∈W234,∑ y∈Y5,if ({y,w}: B)∈E then 1 else 0:=sum_comm
       _ = ∑ w∈W234,(nb E w∩Y5).card:=by
           refine sum_congr rfl fun w _=>?_
           have: (Y5.filter fun y=>({y,w}: B)∈E)=nb E w∩Y5:=by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
   have hY5_Yr_dc: ∑ y∈Y5,(nb E y∩Yr).card = ∑ z∈Yr,(nb E z∩Y5).card:=by as_aux_lemma =>
     calc ∑ y∈Y5,(nb E y∩Yr).card
         = ∑ y∈Y5,∑ z∈Yr,if ({y,z}: B)∈E then 1 else 0:=by
           refine sum_congr rfl fun y _=>?_
           have: (Yr.filter fun z=>({y,z}: B)∈E)=nb E y∩Yr:=by ext z;simp [mem_nb,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
       _ = ∑ z∈Yr,∑ y∈Y5,if ({y,z}: B)∈E then 1 else 0:=sum_comm
       _ = ∑ z∈Yr,(nb E z∩Y5).card:=by
           refine sum_congr rfl fun z _=>?_
           have: (Y5.filter fun y=>({y,z}: B)∈E)=nb E z∩Y5:=by ext y;simp [mem_nb,Finset.pair_comm,and_comm]
           rw [← sum_filter,this,card_eq_sum_ones]
   have _h50: ∀ (w: V) (tdw pw rw ew_w: Nat),
       w∈W234->tdw<=td M w->pw=(pzA w).card ->
       ew_w=(nb E w∩W).card->rw=(if 0<pw then rdeg M A w else min (rdeg M A w) (min 6 (ew_w+2))) ->
       (nb E w∩Y5).card <=
         if 3+pw<=min 7 ((11 - rw+(min (if rw==6||0<pw then 8 else 9) (11 - 2*tdw) - rw)) / 2)
         then min 2 (rw - ew_w) else 0:=by as_aux_lemma =>
     intro w tdw pw rw ew_w hwW htdw hpw_eq _h192 hrw_eq
     have hsub1: nb E w∩Y5⊆nb E w∩Y:=inter_subset_inter_left _h8
     have hle_nw: (nb E w∩Y5).card<=(nb E w∩Y).card:=_clc hsub1
     have hle2: (nb E w∩Y5).card<=2:=(_clc inter_subset_right).trans (le_of_eq hY5_2)
     have _h178:=_h2 w (by simp only [W234,W,mem_insert,mem_singleton] at hwW ⊢;rcases hwW with rfl|rfl|rfl <;> simp)
     have hrw_le: rw<=rdeg M A w:=by clear * - hrw_eq; rw [hrw_eq];split_ifs <;> omega
     have hmin_eq: min 2 (rw - ew_w)=min 2 (nb E w∩Y).card:=by
       have hr6':=hr6 A hA hmin w
       clear * - _h178 _h192 hrw_eq hr6'
       rw [hrw_eq];split_ifs <;> omega
     by_cases h0: (nb E w∩Y5).card=0
     · clear * - h0; rw [h0];omega
     · obtain ⟨y,hy⟩:=card_pos.mp (by omega: 0<(nb E w∩Y5).card)
       obtain ⟨hwyE,hy5⟩:=_mi hy
       have huyF0: used c A y=F0:=by
         rcases (show y=ya\/y=yb by simpa [_h23] using hy5) with rfl | rfl
         · exact hyap.2.2.1
         · exact hybp.2.2.1
       have hU0sub: U0⊆used c A w:=fun col hcol=>by
         by_contra hcw
         have hcy: col∉used c A y:=by rw [huyF0];exact fun h=>(_ms h).2 hcol
         exact bna hA hmin (mem_nb.mp hwyE) hcw hcy
       have hp_F0: pw<=(used c A w∩F0).card:=by
         rw [hpw_eq];have hinj: Set.InjOn Prod.snd (pzA w : Set Entry):=fun p hp q hq heq=>by
           have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
           by_contra hne;exact _dl ((hA.2 p (_mf hp').1 q (_mf hq').1 hne).2 heq)
             (_mf hp').2.2.1 (_mf hq').2.2.1
         rw [← card_image_of_injOn hinj]
         exact _clc fun col hcol=>by
           obtain ⟨p,hp,rfl⟩:=_mim hcol
           exact _mir ⟨mem_union_right _ (mem_pc.mpr ⟨p,(_mf hp).1,(_mf hp).2.2.1,rfl⟩),
             (_mf hp).2.1⟩
       have _h134: Disjoint U0 (used c A w∩F0):=by
         rw [disjoint_left];intro col h1 h2;exact (_ms (_mi h2).2).2 h1
       have hu3p: 3+pw<=(used c A w).card:=by
         have:=_clc (union_subset hU0sub inter_subset_left: U0∪(used c A w∩F0)⊆used c A w)
         rw [_cud _h134,hU0_3] at this;omega
       have hdb:=QuadCore.vertexBudget hM w;rw [← pd_eq_pairDegree] at hdb
       have htd_L:=td_le_largeDegree hM w
       have hsp:=residual_split hA w;have huc:=used_card hc hA w;have hpd9:=pd_le_nine hM w
       have hpdCap: pd M w <= if rw==6||0<pw then 8 else 9:=by
         by_cases hp0': 0<pw
         · have:=((_h3 w (by simp only [W234,W,mem_insert,mem_singleton] at hwW ⊢;rcases hwW with rfl|rfl|rfl <;> simp)).1
             (hpw_eq▸hp0')).2
           simp [hp0'];exact this
         · by_cases hr6': rw=6
           · have hrw6: rdeg M A w=6:=by have:=hr6 A hA hmin w;clear * - hrw_le hr6' this;omega
             have hac2: ac A w<=2:=by
               by_contra hgt;exact hno63 A hA hmin w hrw6 (by omega)
             simp [hr6'];omega
           · simp [hp0',hr6'];exact hpd9
       have huHi_ge3: 3+pw<=min 7 ((11 - rw+(min (if rw==6||0<pw then 8 else 9) (11 - 2*tdw) - rw)) / 2):=by
         have hu7: (used c A w).card<=7:=(card_le_univ _).trans (by simp)
         generalize (if rw==6||0<pw then 8 else 9) = pdCap at hpdCap ⊢
         clear * - hdb htd_L hsp huc hpdCap htdw hrw_le hu3p hu7; omega
       rw [if_pos huHi_ge3,hmin_eq]
       exact le_min ((_clc inter_subset_right).trans_eq hY5_2) (_clc (inter_subset_inter_left _h8))
   let cap2:=min (if r2==6||0<p2 then 8 else 9) (11 - 2*(1+b2n (bit m0 2)+b2n (bit m1 2)))
   let cap3:=min (if r3==6||0<p3 then 8 else 9) (11 - 2*(1+b2n (bit m0 3)+b2n (bit m1 3)))
   let cap4:=min (if r4==6||0<p4 then 8 else 9) (11 - 2*(b2n (bit m0 4)+b2n (bit m1 4)))
   let uHi2:=min 7 ((11 - r2+(cap2 - r2)) / 2)
   let uHi3:=min 7 ((11 - r3+(cap3 - r3)) / 2)
   let uHi4:=min 7 ((11 - r4+(cap4 - r4)) / 2)
   let maxRY5W:=(if 3+p2<=uHi2 then min 2 nw2 else 0) +
                  (if 3+p3<=uHi3 then min 2 nw3 else 0) +
                  (if 3+p4<=uHi4 then min 2 nw4 else 0)
   let need2:=8 - maxRY5W
   let minZ2:=(need2+1) / 2
   let sumAcY2:=max (P+2) (4+4*minZ2+need2)
   have _h181: need2 <= ∑ z∈Yr,(nb E z∩Y5).card:=by as_aux_lemma =>
     have htot: (∑ y∈Y5,(nb E y∩Yr).card)+(∑ y∈Y5,(nb E y∩W234).card)=8:=by
       rw [← sum_add_distrib,sum_congr rfl _h138,sum_const,smul_eq_mul,hY5_2]
     have _h158: ∑ w∈W234,(nb E w∩Y5).card<=maxRY5W:=by as_aux_lemma =>
       simp only [W234,sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_pair hw34]
       have h2:=_h50 w2 (1+b2n (bit m0 2)+b2n (bit m1 2)) p2 r2 (degW ew 2) (by simp [W234])
         (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h29 w2 (by simp)) rfl _h36 hr2_def
       have h3:=_h50 w3 (1+b2n (bit m0 3)+b2n (bit m1 3)) p3 r3 (degW ew 3) (by simp [W234])
         (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h29 w3 (by simp)) rfl _h35 hr3_def
       have h4:=_h50 w4 (b2n (bit m0 4)+b2n (bit m1 4)) p4 r4 (degW ew 4) (by simp [W234])
         (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact _h98) rfl _h34 hr4_def
       dsimp only [maxRY5W,uHi2,uHi3,uHi4,cap2,cap3,cap4,nw2,nw3,nw4]
       rw [← Nat.add_assoc]; exact Nat.add_le_add (Nat.add_le_add h2 h3) h4
     dsimp only [need2]
     clear * - htot _h158 hY5_W_dc hY5_Yr_dc
     generalize maxRY5W = _m at _h158 ⊢; omega
   let E_YY: S:=E.filter fun e=>e⊆Y
   have hEYY_ge: need2<=E_YY.card:=by as_aux_lemma =>
     have h1: ∑ z∈Yr,(nb E z∩Y5).card<=E_YY.card:=by as_aux_lemma =>
       have hsub: Yr.biUnion (fun z=>(nb E z∩Y5).image fun y=>({z,y}: B))⊆E_YY:=by as_aux_lemma =>
         intro e he
         obtain ⟨z,hz,hy⟩:=mem_biUnion.mp he
         obtain ⟨y,hy',rfl⟩:=_mim hy
         exact _mfr ⟨mem_nb.mp (_mi hy').1,
           insert_subset (_ms hz).1 (singleton_subset_iff.mpr (_h8 (_mi hy').2))⟩
       have hdisj: (Yr: Set V).PairwiseDisjoint (fun z=>(nb E z∩Y5).image fun y=>({z,y}: B)):=by as_aux_lemma =>
         intro z1 hz1 z2 hz2 hne;change Disjoint _ _;rw [disjoint_left];intro e h1 h2
         obtain ⟨y1,hy1,rfl⟩:=_mim h1
         obtain ⟨y2,hy2,heq⟩:=_mim h2
         have hz1_in: z1∈({z2,y2}: B):=heq▸mem_insert_self _ _
         rcases (show z1=z2\/z1=y2 by simpa using hz1_in) with rfl | rfl
         · exact hne rfl
         · exact (_ms hz1).2 (_mi hy2).2
       have hcard:=_clc hsub
       rw [card_biUnion hdisj] at hcard
       have hci: ∀ z∈Yr,((nb E z∩Y5).image fun y=>({z,y}: B)).card=(nb E z∩Y5).card:=by as_aux_lemma =>
         intro z hz
         refine card_image_of_injOn fun y1 hy1 y2 hy2 heq=>?_
         have h1: y1∈({z,y2}: B):=heq▸mem_insert_of_mem (mem_singleton_self y1)
         rcases (show y1=z\/y1=y2 by simpa using h1) with rfl | rfl
         · exact ((_ms hz).2 (_mi hy1).2).elim
         · rfl
       rw [sum_congr rfl hci] at hcard;exact hcard
     exact _h181.trans h1
   have hsum_rdegY: 6+eRYW+2*need2 <= ∑ y∈Y,rdeg M A y:=by as_aux_lemma =>
     have hpt: ∀ y∈Y,rdeg M A y=1+(nb E y∩W).card+(nb E y∩Y).card:=by as_aux_lemma =>
       intro y hyY
       rw [← _h14 y]
       have hx_in: x∈nb E y:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hyY
       have hsub: nb E y⊆insert x (W∪Y):=fun u hu=>by
         rcases mem_insert.mp ((by rw [hpart];exact mem_univ u)) with rfl | hYW
         · exact mem_insert_self _ _
         · rcases _mu hYW with hY | hW
           · exact mem_insert_of_mem (mem_union_right _ hY)
           · exact mem_insert_of_mem (mem_union_left _ hW)
       have heq: nb E y=insert x ((nb E y∩W)∪(nb E y∩Y)):=by as_aux_lemma =>
         ext u;simp only [mem_insert,mem_union,mem_inter]
         constructor
         · intro hu;rcases mem_insert.mp (hsub hu) with rfl | h2
           · exact Or.inl rfl
           · rcases _mu h2 with hW | hY
             · exact Or.inr (Or.inl ⟨hu,hW⟩)
             · exact Or.inr (Or.inr ⟨hu,hY⟩)
         · rintro (rfl | ⟨hu,_⟩ | ⟨hu,_⟩) <;> assumption
       have hdisj: Disjoint (nb E y∩W) (nb E y∩Y):=_h5.symm.mono inter_subset_right inter_subset_right
       have hc':=congrArg Finset.card heq
       rw [_cin (fun h=>(_mu h).elim (fun h1=>hxW (_mi h1).2) (fun h2=>hxY (_mi h2).2)),
           _cud hdisj] at hc'
       omega
     rw [show (∑ y∈Y,rdeg M A y) = ∑ y∈Y,(1+(nb E y∩W).card+(nb E y∩Y).card) from sum_congr rfl hpt,
       sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hY6,mul_one,← hsum_WY]
     have hEYY_2: 2*E_YY.card = ∑ y∈Y,(nb E y∩Y).card:=by as_aux_lemma =>
       calc 2*E_YY.card = ∑ e∈E_YY,e.card:=by as_aux_lemma =>
             rw [show (∑ e∈E_YY,e.card) = ∑ _e∈E_YY,2 from sum_congr rfl fun e he=>pair2 (_ms (_mf he).1).1,sum_const,smul_eq_mul,mul_comm]
         _ = ∑ e∈E_YY,∑ y∈Y,if y∈e then 1 else 0:=sum_congr rfl fun e he=>by
             rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (_mf he).2,card_eq_sum_ones]
         _ = ∑ y∈Y,∑ e∈E_YY,if y∈e then 1 else 0:=sum_comm
         _ = ∑ y∈Y,(nb E y∩Y).card:=sum_congr rfl fun y hyY=>by
             rw [← sum_filter,← card_eq_sum_ones]
             refine (card_bij (fun u _=>({y,u}: B)) ?_ ?_ ?_).symm
             · intro u hu;obtain ⟨hyu,huY⟩:=_mi hu
               exact _mfr ⟨_mfr ⟨mem_nb.mp hyu,insert_subset hyY (singleton_subset_iff.mpr huY)⟩,mem_insert_self _ _⟩
             · intro u1 hu1 u2 hu2 heq
               have hne1: y≠u1:=mem_pair_ne (_ms (mem_nb.mp (_mi hu1).1)).1
               have hm: u1∈({y,u2}: B):=heq▸mem_insert_of_mem (mem_singleton_self u1)
               rcases mem_insert.mp hm with h | h
               · exact (hne1 h.symm).elim
               · exact mem_singleton.mp h
             · intro e he;obtain ⟨heYY,hye⟩:=_mf he;obtain ⟨heE,heSub⟩:=_mf heYY
               obtain ⟨u,huy,rfl⟩:=ends (pair2 (_ms heE).1) hye
               exact ⟨u,_mir ⟨mem_nb.mpr heE,heSub (mem_insert_of_mem (mem_singleton_self u))⟩,rfl⟩
     have he0:=_h2 w0 (by simp [W]);rw [← _h47] at he0
     have he1:=_h2 w1 (by simp [W]);rw [← _h46] at he1
     have he2:=_h2 w2 (by simp [W]);rw [← _h36] at he2
     have he3:=_h2 w3 (by simp [W]);rw [← _h35] at he3
     have he4:=_h2 w4 (by simp [W]);rw [← _h34] at he4
     have hr2_le:=hr2_le_0
     have hr3_le:=hr3_le_0
     have hr4_le:=hr4_le_0
     have hW_nbY: ∑ w∈W,(nb E w∩Y).card = (nb E w0∩Y).card+(nb E w1∩Y).card+(nb E w2∩Y).card+(nb E w3∩Y).card+(nb E w4∩Y).card:=by as_aux_lemma =>
       simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
         sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
         sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
     rw [hW_nbY];dsimp only [eRYW,nw0,nw1,nw2,nw3,nw4]
     clear * - hEYY_ge hEYY_2 he0 he1 he2 he3 he4 hr0_le hr1_le hr2_le hr3_le hr4_le
     omega
   have hsum_acY: sumAcY2 <= ∑ y∈Y,ac A y:=by
     have hgeP2: P+2 <= ∑ y∈Y,ac A y:=by as_aux_lemma =>
       have hdisj: Disjoint AF0Y AY2:=by as_aux_lemma =>
         rw [disjoint_left];intro p h1 h2
         have c1:=(_mf h1).2.2;have c2':=(_mf h2).2.2;omega
       have h1: P+2 = ∑ p∈AF0Y∪AY2,(p.1∩Y).card:=by as_aux_lemma =>
         have hs1: ∑ p∈AF0Y,(p.1∩Y).card=AF0Y.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
         have hs2: ∑ p∈AY2,(p.1∩Y).card=2*AY2.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm]
         rw [sum_union hdisj,hs1,hs2,_h24,_h43,_h55,_h54];dsimp only [P];clear * -;omega
       rw [h1]
       calc ∑ p∈AF0Y∪AY2,(p.1∩Y).card
           = ∑ p∈AF0Y∪AY2,∑ y∈Y,if y∈p.1 then 1 else 0:=sum_congr rfl fun p _=>by
               exact b13_inter_card_eq_sum _ _
         _ = ∑ y∈Y,∑ p∈AF0Y∪AY2,if y∈p.1 then 1 else 0:=sum_comm
         _ <= ∑ y∈Y,ac A y:=sum_le_sum fun y _=>by
               rw [← sum_filter,← card_eq_sum_ones]
               exact _clc fun p hp=>_mfr ⟨by
                 rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).1,
                 (_mf hp).2⟩
     have hgeZ: 4+4*minZ2+need2 <= ∑ y∈Y,ac A y:=by as_aux_lemma =>
       let Z:=Yr.filter fun z=>0<(nb E z∩Y5).card
       have _h60: ∀ z∈Z,(nb E z∩Y5).card<=2/\4+(nb E z∩Y5).card<=ac A z:=by as_aux_lemma =>
         intro z hz
         obtain ⟨hzYr,hpos'⟩:=_mf hz
         obtain ⟨y,hy⟩:=card_pos.mp hpos'
         obtain ⟨hzyE,hy5⟩:=_mi hy
         have hzY: z∈Y:=(_ms hzYr).1
         have hF0z: F0⊆used c A z:=fun f hf=>_h30 z hzY f hf
         have huyF0: used c A y=F0:=by as_aux_lemma =>
           rcases (show y=ya\/y=yb by simpa [_h23] using hy5) with rfl | rfl
           · exact hyap.2.2.1
           · exact hybp.2.2.1
         have _h33: used c A z∪used c A y=univ:=by as_aux_lemma =>
           ext col;simp only [mem_union,mem_univ,iff_true]
           by_contra h;push_neg at h;exact bna hA hmin (mem_nb.mp hzyE) h.1 h.2
         have huz7: (used c A z).card=7:=by as_aux_lemma =>
           rw [huyF0,union_eq_left.mpr hF0z] at _h33;rw [_h33,card_univ,Fintype.card_fin]
         have hx_in: x∈nb E z:=by rw [mem_nb,Finset.pair_comm];exact mem_nb.mp hzY
         have _h51: x∉nb E z∩Y5:=fun h=>hxY (_h8 (_mi h).2)
         have hr_ge: 1+(nb E z∩Y5).card<=rdeg M A z:=by as_aux_lemma =>
           rw [← _h14 z]
           have hle:=_clc (insert_subset hx_in inter_subset_left: insert x (nb E z∩Y5)⊆nb E z)
           rw [_cin _h51] at hle;omega
         have huc:=used_card hc hA z;have hdb:=d_bound hM z
         have hsp:=residual_split hA z;have hpd9:=pd_le_nine hM z;omega
       have _h88: ∑ z∈Yr,(nb E z∩Y5).card = ∑ z∈Z,(nb E z∩Y5).card:=by as_aux_lemma =>
         rw [← sum_filter_add_sum_filter_not Yr (fun z=>0<(nb E z∩Y5).card)]
         have h0: ∑ z∈Yr.filter (fun z=>¬ 0<(nb E z∩Y5).card),(nb E z∩Y5).card=0 :=
           sum_eq_zero fun z hz=>by have:=(_mf hz).2;omega
         rw [h0,add_zero]
       have h2Z: need2<=2*Z.card:=by as_aux_lemma =>
         calc need2 <= ∑ z∈Z,(nb E z∩Y5).card:=(by rw [← _h88];exact _h181)
           _ <= ∑ _z∈Z,2:=sum_le_sum fun z hz=>(_h60 z hz).1
           _=2*Z.card:=by rw [sum_const,smul_eq_mul,mul_comm]
       have hminZ_le: minZ2<=Z.card:=by dsimp only [minZ2]; clear * - h2Z; generalize need2 = _n2 at h2Z ⊢; omega
       have hdisj: Disjoint Y5 Z:=disjoint_sdiff_self_right.mono_right (filter_subset _ _)
       have hsub: Y5∪Z⊆Y:=union_subset _h8 ((filter_subset _ _).trans sdiff_subset)
       have hle : ∑ y∈Y5∪Z, ac A y <= ∑ y∈Y, ac A y := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)
       rw [sum_union hdisj,_h23,sum_pair hyab] at hle
       have hZ_sum: 4*Z.card+need2 <= ∑ z∈Z,ac A z:=by as_aux_lemma =>
         calc 4*Z.card+need2<=(∑ _z∈Z,4) + ∑ z∈Z,(nb E z∩Y5).card:=by as_aux_lemma =>
               rw [sum_const,smul_eq_mul,mul_comm]
               clear * - _h181 _h88; generalize need2 = _n2 at _h181 ⊢; omega
           _ = ∑ z∈Z,(4+(nb E z∩Y5).card):=(sum_add_distrib).symm
           _ <= ∑ z∈Z,ac A z:=sum_le_sum fun z hz=>(_h60 z hz).2
       have h1:=hyap.2.2.2.1;have h2:=hybp.2.2.2.1
       clear * - hle hZ_sum h1 h2 hminZ_le
       generalize need2 = _n2 at hZ_sum ⊢; generalize minZ2 = _mz at hminZ_le ⊢; omega
     exact max_le hgeP2 hgeZ
   have hpdW_le: r0+na0<=pd M w0/\r1+na1<=pd M w1 /\
       r2+p2<=pd M w2/\r3+p3<=pd M w3/\r4+p4<=pd M w4:=by as_aux_lemma =>
     have hsp0:=residual_split hA w0;have huc0:=used_card hc hA w0;have hdb0:=d_bound hM w0
     have hsp1:=residual_split hA w1;have huc1:=used_card hc hA w1;have hdb1:=d_bound hM w1
     have hsp2:=residual_split hA w2;have hsp3:=residual_split hA w3;have hsp4:=residual_split hA w4
     have hac0: 1<=ac A w0:=by have:=(_h3 w0 (by simp [W])).2.2.1 rfl;omega
     have hac1: 1<=ac A w1:=by have:=(_h3 w1 (by simp [W])).2.2.2.1 rfl;omega
     have hac2:=(_h3 w2 (by simp [W])).2.2.2.2.1
     have hac3:=(_h3 w3 (by simp [W])).2.2.2.2.1
     have hac4:=(_h3 w4 (by simp [W])).2.2.2.2.1
     have hr2_le:=hr2_le_0
     have hr3_le:=hr3_le_0
     have hr4_le:=hr4_le_0
     exact ⟨hpd_w01_aux hsp0 huc0 hdb0 huw0_ge hr0_le hac0,
            hpd_w01_aux hsp1 huc1 hdb1 huw1_ge hr1_le hac1,
            by rw [← hsp2];exact Nat.add_le_add hr2_le hac2,by rw [← hsp3];exact Nat.add_le_add hr3_le hac3,by rw [← hsp4];exact Nat.add_le_add hr4_le hac4⟩
   let pdA:=(r0+na0+nw0)+(r1+na1+nw1)+(r2+p2+nw2+p2)+(r3+p3+nw3+p3)+(r4+p4+nw4+p4)
   let sp2:=14+pdA+2*need2+(sumAcY2 - P)
   have hsp2_le: sp2 <= ∑ v: V,pd M v:=by as_aux_lemma =>
     have _h139: ∑ v: V,pd M v=pd M x+(∑ y∈Y,pd M y)+(∑ w∈W,pd M w):=by
       rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5];omega
     have hpdx: pd M x=8:=by rw [← residual_split hA x,hrx,hacx]
     have hpdW: ∑ w∈W,pd M w=pd M w0+pd M w1+pd M w2+pd M w3+pd M w4:=by as_aux_lemma =>
       simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
         sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
         sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
     have hpdY: ∑ y∈Y,pd M y=(∑ y∈Y,rdeg M A y)+(∑ y∈Y,ac A y):=by
       rw [← sum_add_distrib];exact sum_congr rfl fun y _=>(residual_split hA y).symm
     have hP_le: P<=sumAcY2:=le_trans (Nat.le_add_right P 2) (le_max_left _ _)
     dsimp only [sp2, pdA, eRYW, P] at hsum_rdegY hP_le ⊢
     clear * - _h139 hpdx hpdW hpdY hP_le hsum_acY hsum_rdegY hpdW_le
     generalize need2 = _n2 at hsum_rdegY ⊢
     generalize sumAcY2 = _sa at hP_le hsum_acY ⊢
     generalize na0 = _na0 at hpdW_le ⊢; generalize na1 = _na1 at hpdW_le ⊢
     omega
   have _h175:=sum_pd_le_72 hL hM
   let tMin0:=3 - pop5 m0;let tMin1:=3 - pop5 m1
   let ruA:=(r0+(1+b2n (bit m1 0))+4+nw0)+(r1+(1+b2n (bit m0 1))+4+nw1) +
              (r2+(1+b2n (bit m0 2)+b2n (bit m1 2))+p2+nw2) +
              (r3+(1+b2n (bit m0 3)+b2n (bit m1 3))+p3+nw3) +
              (r4+(b2n (bit m0 4)+b2n (bit m1 4))+p4+nw4)
   have hru100: 39+(tMin0+tMin1)+ruA<=100:=by as_aux_lemma =>
     have h100:=sum_rdeg_add_used_le_100 hL hM hc hA
     have _h139: ∑ v: V,(rdeg M A v+(used c A v).card) =
         (rdeg M A x+(used c A x).card)+(∑ y∈Y,(rdeg M A y+(used c A y).card)) +
         (∑ w∈W,(rdeg M A w+(used c A w).card)):=by
       rw [← hpart,sum_insert (by simp [hxY,hxW]),sum_union _h5];omega
     have _h137: 24+(tMin0+tMin1) <= ∑ y∈Y,(used c A y).card:=by as_aux_lemma =>
       have hpt: ∀ y∈Y,4+(used c A y∩{i0,i1}).card<=(used c A y).card:=fun y hyY=>by
         have hdisj: Disjoint F0 (used c A y∩{i0,i1}):=by as_aux_lemma =>
           rw [disjoint_left];intro col h1 h2
           exact (_ms h1).2 (by rcases (show col=i0\/col=i1 by simpa using (_mi h2).2) with rfl | rfl <;> simp [U0])
         have hsub: F0∪(used c A y∩{i0,i1})⊆used c A y:=union_subset (_h30 y hyY) inter_subset_left
         have:=_clc hsub;rw [_cud hdisj,hF0_4] at this;exact this
       have _h143: tMin0+tMin1 <= ∑ y∈Y,(used c A y∩{i0,i1}).card:=by as_aux_lemma =>
         have _h70: ∑ y∈Y,(used c A y∩{i0,i1}).card =
             (Y.filter fun y=>i0∈used c A y).card+(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           calc ∑ y∈Y,(used c A y∩{i0,i1}).card
               = ∑ y∈Y,((if i0∈used c A y then 1 else 0)+(if i1∈used c A y then 1 else 0)) :=
                 sum_congr rfl fun y _=>by
                   by_cases h0: i0∈used c A y <;> by_cases h1: i1∈used c A y
                   · have: used c A y∩{i0,i1} = {i0,i1}:=by ext j;simp;rintro (rfl | rfl) <;> assumption
                     rw [this,card_pair hi01];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i0}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩;rfl;exact (h1 hj).elim
                       · rintro rfl;exact ⟨h0,Or.inl rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i1}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩;exact (h0 hj).elim;rfl
                       · rintro rfl;exact ⟨h1,Or.inr rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = ∅:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                       rintro ⟨hj,rfl | rfl⟩;exact h0 hj;exact h1 hj
                     rw [this,card_empty];simp [h0,h1]
             _=_:=by rw [sum_add_distrib,← sum_filter,← sum_filter,card_eq_sum_ones,card_eq_sum_ones]
         rw [_h70]
         have h0: tMin0<=(Y.filter fun y=>i0∈used c A y).card:=by as_aux_lemma =>
           have hsub: B0.1∩Y⊆Y.filter fun y=>i0∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B0,(_mi hy).1,hB0c⟩)⟩
           have h3: 3<=B0.1.card:=(_mf B0.2).2
           have ha:=hB_t B0 hxB0;rw [← hpop0] at ha;have hb:=_clc hsub;dsimp only [tMin0];clear * - ha hb h3;omega
         have h1: tMin1<=(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           have hsub: B1.1∩Y⊆Y.filter fun y=>i1∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B1,(_mi hy).1,hB1c⟩)⟩
           have h3: 3<=B1.1.card:=(_mf B1.2).2
           have ha:=hB_t B1 hxB1;rw [← hpop1] at ha;have hb:=_clc hsub;dsimp only [tMin1];clear * - ha hb h3;omega
         clear * - h0 h1;omega
       have hsum:=sum_le_sum hpt
       rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum;omega
     have _h158: ∑ w∈W,(rdeg M A w+(used c A w).card) =
         (rdeg M A w0+(used c A w0).card)+(rdeg M A w1+(used c A w1).card) +
         (rdeg M A w2+(used c A w2).card)+(rdeg M A w3+(used c A w3).card) +
         (rdeg M A w4+(used c A w4).card):=by as_aux_lemma =>
       simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
         sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
         sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
     have hr2_le:=hr2_le_0
     have hr3_le:=hr3_le_0
     have hr4_le:=hr4_le_0
     have hbu2:=_h68 w2 (by simp);rw [← _h1.2.2.2.1,← _h0.2.2.2.1] at hbu2
     have hbu3:=_h68 w3 (by simp);rw [← _h1.2.2.2.2.1,← _h0.2.2.2.2.1] at hbu3
     have hbu4:=_h196;rw [← _h1.2.2.2.2.2,← _h0.2.2.2.2.2] at hbu4
     have hY_tot: ∑ y∈Y,(rdeg M A y+(used c A y).card) =
         (∑ y∈Y,rdeg M A y)+(∑ y∈Y,(used c A y).card):=sum_add_distrib
     rw [sum_add_distrib] at _h139
     dsimp only [ruA, eRYW] at hsum_rdegY huw0_ge huw1_ge ⊢
     clear * - h100 _h139 hrx hux3 _h137 hY_tot hsum_rdegY _h158 hr0_le hr1_le hr2_le hr3_le hr4_le huw0_ge huw1_ge hbu2 hbu3 hbu4
     generalize need2 = _n2 at hsum_rdegY
     omega
   have hhb14: eRYW+2*need2+2*(tMin0+tMin1)<=14+P:=by
     clear_value ruA sp2 pdA sumAcY2 minZ2 need2 maxRY5W uHi4 uHi3 uHi2 cap4 cap3 cap2
     have _h89: ∑ y∈Y,(rdeg M A y+td M y+(used c A y).card)<=66:=by as_aux_lemma =>
       calc ∑ y∈Y,(rdeg M A y+td M y+(used c A y).card)
           <= ∑ _y∈Y,11:=sum_le_sum fun y _=>by
               have hdb:=d_bound hM y;have hsp:=residual_split hA y;have huc:=used_card hc hA y;clear * - hdb hsp huc;omega
         _=66:=by rw [sum_const,smul_eq_mul,hY6]
     have htd_Y_ge: (22 - P)+(tMin0+tMin1) <= ∑ y∈Y,td M y:=by as_aux_lemma =>
       have hF0_Y: 22 - P = ∑ y∈Y,(RF0.filter fun T=>y∈T.1).card:=by as_aux_lemma =>
         have h1: ∀ y∈Y,(RF0.filter fun T=>y∈T.1).card+((AF0Y∪AY2).filter fun p=>y∈p.1).card=4:=by as_aux_lemma =>
           intro y hyY
           let cT:=(RF0.filter fun T=>y∈T.1).image c
           let cA:=((AF0Y∪AY2).filter fun p=>y∈p.1).image Prod.snd
           have hcT: cT.card=(RF0.filter fun T=>y∈T.1).card:=card_image_of_injOn fun T hT U hU heq=>by
             by_contra hne;exact hc T U hne ⟨y,_mir ⟨(_mf hT).2,(_mf hU).2⟩⟩ heq
           have hcA: cA.card=((AF0Y∪AY2).filter fun p=>y∈p.1).card:=card_image_of_injOn fun p hp q hq heq=>by
             by_contra hne
             have hpA: p∈A:=by rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).1
             have hqA: q∈A:=by rcases _mu (_mf hq).1 with h | h <;> exact (_mf h).1
             exact _dl ((hA.2 p hpA q hqA hne).2 heq) (_mf hp).2 (_mf hq).2
           have hdisj: Disjoint cT cA:=by as_aux_lemma =>
             rw [disjoint_left];intro col h1 h2
             obtain ⟨T,hT,rfl⟩:=_mim h1;obtain ⟨p,hp,hpc⟩:=_mim h2
             have hpA: p∈A:=by rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).1
             exact _dl ((hA.1 p hpA).2 T hpc.symm) (_mf hT).2 (_mf hp).2
           have heq: cT∪cA=F0:=by as_aux_lemma =>
             ext col;constructor
             · intro hcol;rcases _mu hcol with h1 | h2
               · obtain ⟨T,hT,rfl⟩:=_mim h1;exact (_mf (_mf hT).1).2
               · obtain ⟨p,hp,rfl⟩:=_mim h2
                 rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).2.1
             · intro hf
               rcases _mu (_h30 y hyY col hf) with ht | hp
               · obtain ⟨T,hyT,hTc⟩:=mem_tc.mp ht
                 exact mem_union_left _ (mem_image.mpr ⟨T,_mfr ⟨_mfr ⟨mem_attach _ _,hTc▸hf⟩,hyT⟩,hTc⟩)
               · obtain ⟨p,hpA,hyp,hpc⟩:=mem_pc.mp hp
                 have hge1: 1<=(p.1∩Y).card:=Finset.one_le_card.mpr ⟨y,_mir ⟨hyp,hyY⟩⟩
                 have hle2: (p.1∩Y).card<=2:=(_clc inter_subset_left).trans (le_of_eq (pair2 (hA.1 p hpA).1))
                 rcases (show (p.1∩Y).card=1\/(p.1∩Y).card=2 by clear * - hge1 hle2;omega) with h1 | h2
                 · exact mem_union_right _ (mem_image.mpr ⟨p,_mfr ⟨mem_union_left _ (_mfr ⟨hpA,hpc▸hf,h1⟩),hyp⟩,hpc⟩)
                 · exact mem_union_right _ (mem_image.mpr ⟨p,_mfr ⟨mem_union_right _ (_mfr ⟨hpA,hpc▸hf,h2⟩),hyp⟩,hpc⟩)
           have:=congrArg Finset.card heq;rw [_cud hdisj,hcT,hcA,hF0_4] at this;exact this
         have hsum4: (∑ y∈Y,(RF0.filter fun T=>y∈T.1).card) +
             (∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card)=24:=by as_aux_lemma =>
           rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
         have hsumA: ∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card=P+2:=by as_aux_lemma =>
           have hdisj: Disjoint AF0Y AY2:=by as_aux_lemma =>
             rw [disjoint_left];intro p h1 h2;have c1:=(_mf h1).2.2;have c2':=(_mf h2).2.2;clear * - c1 c2';omega
           calc ∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card
               = ∑ y∈Y,∑ p∈AF0Y∪AY2,if y∈p.1 then 1 else 0:=sum_congr rfl fun y _=>b13_filter_card_eq_sum _ _
             _ = ∑ p∈AF0Y∪AY2,∑ y∈Y,if y∈p.1 then 1 else 0:=sum_comm
             _ = ∑ p∈AF0Y∪AY2,(p.1∩Y).card:=sum_congr rfl fun p _=>(b13_inter_card_eq_sum _ _).symm
             _=P+2:=by as_aux_lemma =>
                 have hs1: ∑ p∈AF0Y,(p.1∩Y).card=AF0Y.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
                 have hs2: ∑ p∈AY2,(p.1∩Y).card=2*AY2.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm]
                 rw [sum_union hdisj,hs1,hs2,_h24,_h43,_h55,_h54];dsimp only [P];clear * -;omega
         clear * - hsum4 hsumA;omega
       have hB01_Y: tMin0+tMin1 <= ∑ y∈Y,(({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1).card:=by as_aux_lemma =>
         have h1: ∑ y∈Y,(({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1).card =
             (B0.1∩Y).card+(B1.1∩Y).card:=by as_aux_lemma =>
           have hne: B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
           calc ∑ y∈Y,(({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1).card
               = ∑ y∈Y,∑ T∈({B0,B1}: Finset ↑(Triples M)),if y∈T.1 then 1 else 0 :=
                 sum_congr rfl fun y _=>b13_filter_card_eq_sum _ _
             _ = ∑ T∈({B0,B1}: Finset ↑(Triples M)),∑ y∈Y,if y∈T.1 then 1 else 0:=sum_comm
             _ = ∑ T∈({B0,B1}: Finset ↑(Triples M)),(T.1∩Y).card :=
                 sum_congr rfl fun T _=>(b13_inter_card_eq_sum _ _).symm
             _=(B0.1∩Y).card+(B1.1∩Y).card:=sum_pair hne
         rw [h1]
         have h0:=hB_t B0 hxB0;have h1':=hB_t B1 hxB1;rw [← hpop0] at h0;rw [← hpop1] at h1'
         have h30: 3<=B0.1.card:=(_mf B0.2).2;have h31: 3<=B1.1.card:=(_mf B1.2).2
         dsimp only [tMin0,tMin1];clear * - h0 h1' h30 h31;omega
       have _h177: ∀ y∈Y,(RF0.filter fun T=>y∈T.1).card +
           (({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1).card<=td M y:=by as_aux_lemma =>
         intro y _;rw [← ti_card y]
         have hdisj: Disjoint (RF0.filter fun T=>y∈T.1) (({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1):=by as_aux_lemma =>
           rw [disjoint_left];intro T h1 h2
           have hcF:=(_mf (_mf h1).1).2
           rcases (show T=B0\/T=B1 by simpa using (_mf h2).1) with rfl | rfl
           · exact (_ms hcF).2 (by rw [hB0c];simp [U0])
           · exact (_ms hcF).2 (by rw [hB1c];simp [U0])
         have hsub: (RF0.filter fun T=>y∈T.1)∪(({B0,B1}: Finset ↑(Triples M)).filter fun T=>y∈T.1)⊆ti (M:=M) y:=by as_aux_lemma =>
           intro T hT;rcases _mu hT with h | h <;> exact _mfr ⟨mem_attach _ _,(_mf h).2⟩
         have:=_clc hsub;rw [_cud hdisj] at this;exact this
       have hsum_td:=sum_le_sum _h177
       rw [sum_add_distrib] at hsum_td;clear * - hF0_Y hB01_Y hsum_td;omega
     have _h137: 24+(tMin0+tMin1) <= ∑ y∈Y,(used c A y).card:=by as_aux_lemma =>
       have hpt: ∀ y∈Y,4+(used c A y∩{i0,i1}).card<=(used c A y).card:=fun y hyY=>by
         have hdisj: Disjoint F0 (used c A y∩{i0,i1}):=by as_aux_lemma =>
           rw [disjoint_left];intro col h1 h2
           exact (_ms h1).2 (by rcases (show col=i0\/col=i1 by simpa using (_mi h2).2) with rfl | rfl <;> simp [U0])
         have:=_clc (union_subset (_h30 y hyY) inter_subset_left: F0∪(used c A y∩{i0,i1})⊆used c A y)
         rw [_cud hdisj,hF0_4] at this;exact this
       have _h143: tMin0+tMin1 <= ∑ y∈Y,(used c A y∩{i0,i1}).card:=by as_aux_lemma =>
         have _h70: ∑ y∈Y,(used c A y∩{i0,i1}).card =
             (Y.filter fun y=>i0∈used c A y).card+(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           calc ∑ y∈Y,(used c A y∩{i0,i1}).card
               = ∑ y∈Y,((if i0∈used c A y then 1 else 0)+(if i1∈used c A y then 1 else 0)) :=
                 sum_congr rfl fun y _=>by
                   by_cases h0: i0∈used c A y <;> by_cases h1: i1∈used c A y
                   · have: used c A y∩{i0,i1} = {i0,i1}:=by ext j;simp;rintro (rfl | rfl) <;> assumption
                     rw [this,card_pair hi01];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i0}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩;rfl;exact (h1 hj).elim
                       · rintro rfl;exact ⟨h0,Or.inl rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = {i1}:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton];constructor
                       · rintro ⟨hj,rfl | rfl⟩;exact (h0 hj).elim;rfl
                       · rintro rfl;exact ⟨h1,Or.inr rfl⟩
                     rw [this,card_singleton];simp [h0,h1]
                   · have: used c A y∩{i0,i1} = ∅:=by as_aux_lemma =>
                       ext j;simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
                       rintro ⟨hj,rfl | rfl⟩;exact h0 hj;exact h1 hj
                     rw [this,card_empty];simp [h0,h1]
             _=_:=by rw [sum_add_distrib,← sum_filter,← sum_filter,card_eq_sum_ones,card_eq_sum_ones]
         rw [_h70]
         have h0: tMin0<=(Y.filter fun y=>i0∈used c A y).card:=by as_aux_lemma =>
           have hsub: B0.1∩Y⊆Y.filter fun y=>i0∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B0,(_mi hy).1,hB0c⟩)⟩
           have h3: 3<=B0.1.card:=(_mf B0.2).2
           have ha:=hB_t B0 hxB0;rw [← hpop0] at ha;have hb:=_clc hsub;dsimp only [tMin0];clear * - ha hb h3;omega
         have h1: tMin1<=(Y.filter fun y=>i1∈used c A y).card:=by as_aux_lemma =>
           have hsub: B1.1∩Y⊆Y.filter fun y=>i1∈used c A y:=fun y hy =>
             _mfr ⟨(_mi hy).2,mem_union_left _ (mem_tc.mpr ⟨B1,(_mi hy).1,hB1c⟩)⟩
           have h3: 3<=B1.1.card:=(_mf B1.2).2
           have ha:=hB_t B1 hxB1;rw [← hpop1] at ha;have hb:=_clc hsub;dsimp only [tMin1];clear * - ha hb h3;omega
         clear * - h0 h1;omega
       have hsum:=sum_le_sum hpt;rw [sum_add_distrib,sum_const,smul_eq_mul,hY6] at hsum;clear * - hsum _h143;omega
     rw [sum_add_distrib,sum_add_distrib] at _h89
     clear * - _h89 hsum_rdegY _h137 htd_Y_ge
     generalize eRYW = _eR at hsum_rdegY ⊢
     generalize tMin0 = _t0 at htd_Y_ge _h137 ⊢; generalize tMin1 = _t1 at htd_Y_ge _h137 ⊢
     omega
   have _h140: P<=16:=by as_aux_lemma =>
     have h2:=hv2.1;have h3:=hv3.1;have h4:=hv4.1
     have hle4: ∀ a b c d,mp0 a b c d<=4:=fun a b c d=>by clear * -;unfold mp0;dsimp only;split_ifs <;> omega
     have m2:=hle4 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (degW ew 2) 0
     have m3:=hle4 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (degW ew 3) 0
     have m4:=hle4 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (degW ew 4) 0
     dsimp only [P];clear * - h2 h3 h4 m2 m3 m4;omega
   have _h109: RF0.card<=min (min 13 ((126 - sp2) / 6) - 3)
       (min ((22 - P +
         min 4 ((11 - r0 - (1+b2n (bit m1 0)) - b2n (bit m1 0)) / 2) +
         min 4 ((11 - r1 - (1+b2n (bit m0 1)) - b2n (bit m0 1)) / 2) +
         min (4 - p2) ((11 - r2 - (1+b2n (bit m0 2)+b2n (bit m1 2)) - (1+b2n (bit m0 2)+b2n (bit m1 2)) - p2) / 2) +
         min (4 - p3) ((11 - r3 - (1+b2n (bit m0 3)+b2n (bit m1 3)) - (1+b2n (bit m0 3)+b2n (bit m1 3)) - p3) / 2) +
         min (4 - p4) ((11 - r4 - (b2n (bit m0 4)+b2n (bit m1 4)) - (b2n (bit m0 4)+b2n (bit m1 4)) - p4) / 2)) / 3) 12):=by as_aux_lemma =>
     clear_value ruA sp2 pdA sumAcY2 minZ2 need2 maxRY5W uHi4 uHi3 uHi2 cap4 cap3 cap2
     have hT_ge: RF0.card+3<=(Triples M).card:=by as_aux_lemma =>
       have hsum_all: ∑ i: I,csz c i=(Triples M).card:=by as_aux_lemma =>
         unfold csz cblk
         have h1:=sum_group_colors (Triples M).attach (univ: Finset I) c (fun _=>1)
         simp only [sum_const,smul_eq_mul,mul_one,mem_univ,filter_true,card_attach] at h1;exact h1
       have _h70: ∑ i: I,csz c i=(∑ f∈F0,csz c f)+(∑ i∈U0,csz c i):=by as_aux_lemma =>
         rw [← sum_union disjoint_sdiff_self_left,sdiff_union_of_subset (subset_univ _)]
       have hU0_ge3: 3 <= ∑ i∈U0,csz c i:=by
         simp only [U0,sum_insert (show i0∉({i1,i2}: Finset I) by simp [hi01,hi02]),sum_pair hi12]
         have hp0':=hpos i0;have hp1':=hpos i1;have hp2':=hpos i2;clear * - hp0' hp1' hp2';omega
       rw [_h90]; clear * - hsum_all _h70 hU0_ge3; omega
     have hT_13: (Triples M).card<=13:=by as_aux_lemma =>
       have hbud: 2*(large L).card+3*(L.filter fun b=>b.card=4).card<=30:=by convert QuadFrame.budget hL
       obtain ⟨Q,hQL,hQ4⟩:=QuadFrame.hasQuad hL
       have hq: 1<=(L.filter fun b=>b.card=4).card:=Finset.one_le_card.mpr ⟨Q,_mfr ⟨hQL,hQ4⟩⟩
       have hle:=triples_card_le_large hM;clear * - hbud hq hle;omega
     have hpd_6T: sp2+6*(Triples M).card<=126:=by as_aux_lemma =>
       have h1: (∑ v: V,pd M v)+6*(large L).card+6*(L.filter fun b=>b.card=4).card<=132:=by convert sum_pd_add_6m_6q_le_132 hL hM
       have h2:=triples_card_le_large hM
       obtain ⟨Q,hQL,hQ4⟩:=QuadFrame.hasQuad hL
       have hq: 1<=(L.filter fun b=>b.card=4).card:=Finset.one_le_card.mpr ⟨Q,_mfr ⟨hQL,hQ4⟩⟩
       clear * - h1 h2 hq hsp2_le; omega
     have hF0_Y: ∑ y∈Y,(RF0.filter fun T=>y∈T.1).card=22 - P:=by as_aux_lemma =>
       have h1: ∀ y∈Y,(RF0.filter fun T=>y∈T.1).card+((AF0Y∪AY2).filter fun p=>y∈p.1).card=4:=by as_aux_lemma =>
         intro y hyY
         let cT:=(RF0.filter fun T=>y∈T.1).image c
         let cA:=((AF0Y∪AY2).filter fun p=>y∈p.1).image Prod.snd
         have hcT: cT.card=(RF0.filter fun T=>y∈T.1).card:=card_image_of_injOn fun T hT U hU heq=>by
           by_contra hne;exact hc T U hne ⟨y,_mir ⟨(_mf hT).2,(_mf hU).2⟩⟩ heq
         have hcA: cA.card=((AF0Y∪AY2).filter fun p=>y∈p.1).card:=card_image_of_injOn fun p hp q hq heq=>by
           by_contra hne
           have hpA: p∈A:=by rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).1
           have hqA: q∈A:=by rcases _mu (_mf hq).1 with h | h <;> exact (_mf h).1
           exact _dl ((hA.2 p hpA q hqA hne).2 heq) (_mf hp).2 (_mf hq).2
         have hdisj: Disjoint cT cA:=by as_aux_lemma =>
           rw [disjoint_left];intro col h1 h2
           obtain ⟨T,hT,rfl⟩:=_mim h1;obtain ⟨p,hp,hpc⟩:=_mim h2
           have hpA: p∈A:=by rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).1
           exact _dl ((hA.1 p hpA).2 T hpc.symm) (_mf hT).2 (_mf hp).2
         have heq: cT∪cA=F0:=by as_aux_lemma =>
           ext col;constructor
           · intro hcol;rcases _mu hcol with h1 | h2
             · obtain ⟨T,hT,rfl⟩:=_mim h1;exact (_mf (_mf hT).1).2
             · obtain ⟨p,hp,rfl⟩:=_mim h2
               rcases _mu (_mf hp).1 with h | h <;> exact (_mf h).2.1
           · intro hf
             rcases _mu (_h30 y hyY col hf) with ht | hp
             · obtain ⟨T,hyT,hTc⟩:=mem_tc.mp ht
               exact mem_union_left _ (mem_image.mpr ⟨T,_mfr ⟨_mfr ⟨mem_attach _ _,hTc▸hf⟩,hyT⟩,hTc⟩)
             · obtain ⟨p,hpA,hyp,hpc⟩:=mem_pc.mp hp
               have hge1: 1<=(p.1∩Y).card:=Finset.one_le_card.mpr ⟨y,_mir ⟨hyp,hyY⟩⟩
               have hle2: (p.1∩Y).card<=2:=(_clc inter_subset_left).trans (le_of_eq (pair2 (hA.1 p hpA).1))
               rcases (show (p.1∩Y).card=1\/(p.1∩Y).card=2 by clear * - hge1 hle2;omega) with h1 | h2
               · exact mem_union_right _ (mem_image.mpr ⟨p,_mfr ⟨mem_union_left _ (_mfr ⟨hpA,hpc▸hf,h1⟩),hyp⟩,hpc⟩)
               · exact mem_union_right _ (mem_image.mpr ⟨p,_mfr ⟨mem_union_right _ (_mfr ⟨hpA,hpc▸hf,h2⟩),hyp⟩,hpc⟩)
         have:=congrArg Finset.card heq;rw [_cud hdisj,hcT,hcA,hF0_4] at this;exact this
       have hsum4: (∑ y∈Y,(RF0.filter fun T=>y∈T.1).card) +
           (∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card)=24:=by as_aux_lemma =>
         rw [← sum_add_distrib,sum_congr rfl h1,sum_const,smul_eq_mul,hY6]
       have hsumA: ∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card=P+2:=by as_aux_lemma =>
         have hdisj: Disjoint AF0Y AY2:=by as_aux_lemma =>
           rw [disjoint_left];intro p h1 h2;have c1:=(_mf h1).2.2;have c2':=(_mf h2).2.2;clear * - c1 c2';omega
         calc ∑ y∈Y,((AF0Y∪AY2).filter fun p=>y∈p.1).card
             = ∑ y∈Y,∑ p∈AF0Y∪AY2,if y∈p.1 then 1 else 0:=sum_congr rfl fun y _=>b13_filter_card_eq_sum _ _
           _ = ∑ p∈AF0Y∪AY2,∑ y∈Y,if y∈p.1 then 1 else 0:=sum_comm
           _ = ∑ p∈AF0Y∪AY2,(p.1∩Y).card:=sum_congr rfl fun p _=>(b13_inter_card_eq_sum _ _).symm
           _=P+2:=by as_aux_lemma =>
               have hs1: ∑ p∈AF0Y,(p.1∩Y).card=AF0Y.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_one]
               have hs2: ∑ p∈AY2,(p.1∩Y).card=2*AY2.card:=by rw [sum_congr rfl fun p hp=>(_mf hp).2.2,sum_const,smul_eq_mul,mul_comm]
               rw [sum_union hdisj,hs1,hs2,_h24,_h43,_h55,_h54];dsimp only [P];clear * -;omega
       clear * - hsum4 hsumA;omega
     have hu0_0: 1+b2n (bit m1 0)<=(used c A w0∩U0).card:=by as_aux_lemma =>
       rw [_h0.2.1]
       have _h11: i0∈used c A w0∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp0,by simp,rfl⟩),by simp [U0]⟩
       by_cases h: w0∈B1.1
       · have _h10: i1∈used c A w0∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h,hB1c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10));rw [card_pair hi01] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
     have hu0_1: 1+b2n (bit m0 1)<=(used c A w1∩U0).card:=by as_aux_lemma =>
       rw [_h1.2.2.1]
       have _h10: i1∈used c A w1∩U0:=_mir ⟨mem_union_right _ (mem_pc.mpr ⟨_,hp1,by simp,rfl⟩),by simp [U0]⟩
       by_cases h: w1∈B0.1
       · have _h11: i0∈used c A w1∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h,hB0c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h11));rw [card_pair hi01.symm] at this;simp only [b2n,h,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · simp only [b2n,h,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
     have hu0_23: ∀ w∈({w2,w3}: B),1+b2n (decide (w∈B0.1))+b2n (decide (w∈B1.1))<=(used c A w∩U0).card:=by as_aux_lemma =>
       intro w hw
       have hwTx: w∈Tx.1:=by rw [_h6];rcases (show w=w2\/w=w3 by simpa using hw) with rfl | rfl <;> simp
       have _h58: i2∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨Tx,hwTx,hTxc⟩),by simp [U0]⟩
       by_cases h0: w∈B0.1 <;> by_cases h1: w∈B1.1
       · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
         have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h11 (insert_subset _h10 (singleton_subset_iff.mpr _h58)))
         rw [_cin (by simp [hi01,hi02]),card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · have _h11: i0∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h58));rw [card_pair hi02] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · have _h10: i1∈used c A w∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h10 (singleton_subset_iff.mpr _h58));rw [card_pair hi12] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i2,_h58⟩
     have hu0_4: b2n (decide (w4∈B0.1))+b2n (decide (w4∈B1.1))<=(used c A w4∩U0).card:=by as_aux_lemma =>
       by_cases h0: w4∈B0.1 <;> by_cases h1: w4∈B1.1
       · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
         have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
         have:=_clc (insert_subset _h11 (singleton_subset_iff.mpr _h10));rw [card_pair hi01] at this;simp only [b2n,h0,h1,decide_true,decide_false,↓reduceIte,Nat.add_zero,Nat.zero_add];exact this
       · have _h11: i0∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B0,h0,hB0c⟩),by simp [U0]⟩
         simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i0,_h11⟩
       · have _h10: i1∈used c A w4∩U0:=_mir ⟨mem_union_left _ (mem_tc.mpr ⟨B1,h1,hB1c⟩),by simp [U0]⟩
         simp only [b2n,h0,h1,decide_false,decide_true,↓reduceIte,Nat.add_zero,Nat.zero_add];exact Finset.one_le_card.mpr ⟨i1,_h10⟩
       · simp [b2n,h0,h1]
     have hm0:=_h17 w0 (b2n (bit m1 0)) 0 (1+b2n (bit m1 0)) 0 r0 (by simp [W]) htdU_0 (Nat.zero_le _) hu0_0 _h55.symm hr0_le
     have hm1:=_h17 w1 (b2n (bit m0 1)) 0 (1+b2n (bit m0 1)) 0 r1 (by simp [W]) htdU_1 (Nat.zero_le _) hu0_1 _h54.symm hr1_le
     have hm2:=_h17 w2 (1+b2n (bit m0 2)+b2n (bit m1 2)) 0 (1+b2n (bit m0 2)+b2n (bit m1 2)) p2 r2
       (by simp [W]) (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact _h99 w2 (by simp)) (Nat.zero_le _)
       (by rw [_h1.2.2.2.1,_h0.2.2.2.1];exact hu0_23 w2 (by simp)) rfl hr2_le_0
     have hm3:=_h17 w3 (1+b2n (bit m0 3)+b2n (bit m1 3)) 0 (1+b2n (bit m0 3)+b2n (bit m1 3)) p3 r3
       (by simp [W]) (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact _h99 w3 (by simp)) (Nat.zero_le _)
       (by rw [_h1.2.2.2.2.1,_h0.2.2.2.2.1];exact hu0_23 w3 (by simp)) rfl hr3_le_0
     have hm4:=_h17 w4 (b2n (bit m0 4)+b2n (bit m1 4)) 0 (b2n (bit m0 4)+b2n (bit m1 4)) p4 r4
       (by simp [W]) (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact htdU_4) (Nat.zero_le _)
       (by rw [_h1.2.2.2.2.2,_h0.2.2.2.2.2];exact hu0_4) rfl hr4_le_0
     have hW_tdF: ∑ w∈W,(RF0.filter fun T=>w∈T.1).card =
         (RF0.filter fun T=>w0∈T.1).card+(RF0.filter fun T=>w1∈T.1).card +
         (RF0.filter fun T=>w2∈T.1).card+(RF0.filter fun T=>w3∈T.1).card +
         (RF0.filter fun T=>w4∈T.1).card:=by as_aux_lemma =>
       simp only [W,sum_insert (show w0∉({w1,w2,w3,w4}: B) by simp [hw01,hw02,hw03,hw04]),
         sum_insert (show w1∉({w2,w3,w4}: B) by simp [hw12,hw13,hw14]),
         sum_insert (show w2∉({w3,w4}: B) by simp [hw23,hw24]),
         sum_insert (show w3∉({w4}: B) by simp [hw34]),sum_singleton];ac_rfl
     exact rf0_ny2_le hT_ge hT_13 hpd_6T hF0_Y htdF_sum hW_tdF hm0 hm1 hm2 hm3 hm4
   let maxR2:=min (min 13 ((126 - sp2) / 6) - 3)
     (min ((22 - P +
       min 4 ((11 - r0 - (1+b2n (bit m1 0)) - b2n (bit m1 0)) / 2) +
       min 4 ((11 - r1 - (1+b2n (bit m0 1)) - b2n (bit m0 1)) / 2) +
       min (4 - p2) ((11 - r2 - (1+b2n (bit m0 2)+b2n (bit m1 2)) - (1+b2n (bit m0 2)+b2n (bit m1 2)) - p2) / 2) +
       min (4 - p3) ((11 - r3 - (1+b2n (bit m0 3)+b2n (bit m1 3)) - (1+b2n (bit m0 3)+b2n (bit m1 3)) - p3) / 2) +
       min (4 - p4) ((11 - r4 - (b2n (bit m0 4)+b2n (bit m1 4)) - (b2n (bit m0 4)+b2n (bit m1 4)) - p4) / 2)) / 3) 12)
   have _h131: c2 tMin0+c2 tMin1+need2+1+tbl4_e1 P maxR2<=15:=by
     have hmaxR2_le12: maxR2<=12:=(Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
     have hR_le: RF0.card<=maxR2:=_h109
     clear_value maxR2 ruA sp2 pdA sumAcY2 minZ2 need2 maxRY5W uHi4 uHi3 uHi2 cap4 cap3 cap2
     have hsumQ_F: (A.filter fun p=>p.2=f1/\(p.1∩Y).card=2).card +
         (A.filter fun p=>p.2=f2/\(p.1∩Y).card=2).card +
         (A.filter fun p=>p.2=f3/\(p.1∩Y).card=2).card +
         (A.filter fun p=>p.2=f4/\(p.1∩Y).card=2).card=1:=by as_aux_lemma =>
       rw [← _h43]
       have hgrp:=sum_group_colors AY2 F0 Prod.snd (fun _=>1)
       simp only [sum_const,smul_eq_mul,mul_one] at hgrp
       rw [filter_true_of_mem (fun p hp=>(_mf hp).2.1)] at hgrp
       rw [← hgrp,hF0_vals]
       have hfeq: ∀ f∈F0,(AY2.filter fun p=>p.2=f)=A.filter fun p=>p.2=f/\(p.1∩Y).card=2:=by as_aux_lemma =>
         intro f hf;ext p;simp only [AY2,mem_filter];constructor
         · rintro ⟨⟨hpA,_,hc2⟩,rfl⟩;exact ⟨hpA,rfl,hc2⟩
         · rintro ⟨hpA,rfl,hc2⟩;exact ⟨⟨hpA,hf,hc2⟩,rfl⟩
       rw [sum_insert (by simp [hne12,hne13,hne14]),sum_insert (by simp [hne23,hne24]),sum_pair hne34,
           hfeq f1 (hmemF f1 (by simp)),hfeq f2 (hmemF f2 (by simp)),
           hfeq f3 (hmemF f3 (by simp)),hfeq f4 (hmemF f4 (by simp))]
       clear * -;omega
     have hkf_le3: ∀ f∈F0,csz c f<=3:=fun f hf=>by
       have _h31: (cblk c f: Set ↑(Triples M)).PairwiseDisjoint (fun T=>T.1):=by as_aux_lemma =>
         intro T hT U hU hTU;by_contra hnd;rw [Finset.not_disjoint_iff] at hnd;obtain ⟨v,hvT,hvU⟩:=hnd
         exact hc T U hTU ⟨v,_mir ⟨hvT,hvU⟩⟩ ((_mf hT).2.trans (_mf hU).2.symm)
       have h3k: 3*csz c f<=((cblk c f).biUnion fun T=>T.1).card:=by as_aux_lemma =>
         rw [card_biUnion _h31]
         calc 3*csz c f = ∑ _T∈cblk c f,3:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
           _ <= ∑ T∈cblk c f,T.1.card:=sum_le_sum fun T _=>(_mf T.2).2
       have hxnot: x∉(cblk c f).biUnion fun T=>T.1:=fun hx=>by
         obtain ⟨T,hT,hxT⟩:=mem_biUnion.mp hx
         exact (_ms hf).2 (_h16▸mem_union_left _ (mem_tc.mpr ⟨T,hxT,(_mf hT).2⟩))
       have hle11: ((cblk c f).biUnion fun T=>T.1).card<=11:=by as_aux_lemma =>
         have:=_clc (fun v hv=>mem_erase.mpr ⟨fun h=>hxnot (h▸hv),mem_univ v⟩ :
           ((cblk c f).biUnion fun T=>T.1)⊆(univ: Finset V).erase x)
         rw [card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at this;exact this
       clear * - h3k hle11;omega
     have hcc_f:=fun f (hf: f∈F0) (hq1: (A.filter fun p=>p.2=f/\(p.1∩Y).card=2).card<=1) =>
       cclg hL hM hc hA hY6 _h5 hxY hpart
         (by rw [_h16];exact (_ms hf).2) (hpos f) (hkf_le3 f hf) (by clear * -; omega)
         (fun y hy=>_h30 y hy f hf) hq1
     have hc1:=hcc_f f1 (hmemF f1 (by simp)) (by clear * - hsumQ_F; omega)
     have hc2:=hcc_f f2 (hmemF f2 (by simp)) (by clear * - hsumQ_F; omega)
     have hc3:=hcc_f f3 (hmemF f3 (by simp)) (by clear * - hsumQ_F; omega)
     have hc4:=hcc_f f4 (hmemF f4 (by simp)) (by clear * - hsumQ_F; omega)
     have htbl:=te1s hDp (Rmax:=maxR2) hc1.1 hc2.1 hc3.1 hc4.1 hc1.2.1 hc2.2.1 hc3.2.1 hc4.2.1
       ⟨hc1.2.2.1,hc1.2.2.2.1⟩ ⟨hc2.2.2.1,hc2.2.2.2.1⟩ ⟨hc3.2.2.1,hc3.2.2.2.1⟩ ⟨hc4.2.2.1,hc4.2.2.2.1⟩
       hc1.2.2.2.2.1 hc2.2.2.2.2.1 hc3.2.2.2.2.1 hc4.2.2.2.2.1
       hc1.2.2.2.2.2.1 hc2.2.2.2.2.2.1 hc3.2.2.2.2.2.1 hc4.2.2.2.2.2.1
       (by rw [_h129,_h55,_h54,zero_add,zero_add];exact _h140) hsumQ_F (by rw [hR_sum_F];exact hR_le) hmaxR2_le12
     rw [_h129,_h55,_h54,zero_add,zero_add] at htbl
     let Hall: Finset B:=((insert B0 (insert B1 RF0)).image Subtype.val)∪E_YY∪(AY2.image Prod.fst)
     have hlinH: Linear Hall:=fun a ha b hb hab=>by
       have hmemM: ∀ e∈Hall,e∈M:=fun e he=>by
         rcases _mu he with h1 | hAY
         · rcases _mu h1 with hT | hE
           · obtain ⟨T,_,rfl⟩:=_mim hT;exact (_mf T.2).1
           · exact (_mf (_ms (_mf hE).1).1).1
         · obtain ⟨p,hp,rfl⟩:=_mim hAY;exact (_mf (hA.1 p (_mf hp).1).1).1
       exact QuadFrame.linear hL a (QuadCore.subset hM (hmemM a ha)) b (QuadCore.subset hM (hmemM b hb)) hab
     have _h79:=sum_choose_two_inter_le hlinH Y
     rw [hY6,show (6: Nat).choose 2=15 by decide] at _h79
     have hdisj_TE: Disjoint ((insert B0 (insert B1 RF0)).image Subtype.val) E_YY:=by as_aux_lemma =>
       rw [disjoint_left];intro b h1 h2
       obtain ⟨T,_,rfl⟩:=_mim h1
       have h3: 3<=T.1.card:=(_mf T.2).2
       have h2':=pair2 (_ms (_mf h2).1).1;clear * - h3 h2';omega
     have _h107: Disjoint (((insert B0 (insert B1 RF0)).image Subtype.val)∪E_YY) (AY2.image Prod.fst):=by as_aux_lemma =>
       rw [disjoint_left];intro b h1 h2
       obtain ⟨p,hp,rfl⟩:=_mim h2
       rcases _mu h1 with hT | hE
       · obtain ⟨T,_,hEq⟩:=_mim hT
         have h3: 3<=T.1.card:=(_mf T.2).2
         have h2':=pair2 (hA.1 p (_mf hp).1).1;rw [hEq] at h3;clear * - h3 h2';omega
       · exact (_ms (_mf hE).1).2 (mem_image.mpr ⟨p,(_mf hp).1,rfl⟩)
     rw [sum_union _h107,sum_union hdisj_TE] at _h79
     have hEYY_sum: ∑ e∈E_YY,(e∩Y).card.choose 2=E_YY.card:=by
       calc ∑ e∈E_YY,(e∩Y).card.choose 2 = ∑ _e∈E_YY,1:=sum_congr rfl fun e he=>by
             rw [inter_eq_left.mpr (_mf he).2,pair2 (_ms (_mf he).1).1];decide
         _=E_YY.card:=by rw [sum_const,smul_eq_mul,mul_one]
     have hAY2_sum: ∑ e∈AY2.image Prod.fst,(e∩Y).card.choose 2=1:=by as_aux_lemma =>
       have hinj: Set.InjOn Prod.fst (AY2 : Set Entry):=fun p hp q hq heq=>by
         have hp':=Finset.mem_coe.mp hp;have hq':=Finset.mem_coe.mp hq
         by_contra hne;exact (hA.2 p (_mf hp').1 q (_mf hq').1 hne).1 heq
       rw [sum_image hinj]
       calc ∑ p∈AY2,(p.1∩Y).card.choose 2 = ∑ _p∈AY2,1:=sum_congr rfl fun p hp=>by
             rw [(_mf hp).2.2];decide
         _=1:=by rw [sum_const,smul_eq_mul,_h43]
     have _h142: B0∉RF0:=fun h=>(_ms (_mf h).2).2 (by rw [hB0c];simp [U0])
     have _h141: B1∉RF0:=fun h=>(_ms (_mf h).2).2 (by rw [hB1c];simp [U0])
     have _h12': B0≠B1:=fun h=>_h12 (congrArg Subtype.val h)
     have hT_sum: ∑ b∈(insert B0 (insert B1 RF0)).image Subtype.val,(b∩Y).card.choose 2 =
         c2 (B0.1∩Y).card+c2 (B1.1∩Y).card +
         (∑ T∈cblk c f1,c2 (T.1∩Y).card)+(∑ T∈cblk c f2,c2 (T.1∩Y).card) +
         (∑ T∈cblk c f3,c2 (T.1∩Y).card)+(∑ T∈cblk c f4,c2 (T.1∩Y).card):=by as_aux_lemma =>
       rw [sum_image (fun _ _ _ _ h=>Subtype.ext h),sum_insert (by simp [_h12',_h142]),
           sum_insert _h141]
       simp only [c2_eq_choose]
       have hgrp:=sum_group_colors (Triples M).attach F0 c (fun T=>(T.1∩Y).card.choose 2)
       rw [← hgrp,hF0_vals,sum_insert (by simp [hne12,hne13,hne14]),
           sum_insert (by simp [hne23,hne24]),sum_pair hne34]
       unfold cblk;clear * -;omega
     have hB0_c2:=hc2_mono (show tMin0<=(B0.1∩Y).card by
       have ha:=hB_t B0 hxB0;rw [← hpop0] at ha;have hb: 3<=B0.1.card:=(_mf B0.2).2;dsimp only [tMin0];clear * - ha hb;omega)
     have hB1_c2:=hc2_mono (show tMin1<=(B1.1∩Y).card by
       have ha:=hB_t B1 hxB1;rw [← hpop1] at ha;have hb: 3<=B1.1.card:=(_mf B1.2).2;dsimp only [tMin1];clear * - ha hb;omega)
     have hc1':=hc1.2.2.2.2.2.2; have hc2':=hc2.2.2.2.2.2.2; have hc3':=hc3.2.2.2.2.2.2; have hc4':=hc4.2.2.2.2.2.2
     dsimp only [P]
     clear * - _h79 hEYY_sum hAY2_sum hT_sum htbl hB0_c2 hB1_c2 hEYY_ge hc1' hc2' hc3' hc4'; omega
   have hleaf: cln2 m0 m1 ew p2 p3 p4 r0 r1 r2 r3 r4=true:=
     cln2_eq_true_fast m0 m1 ew p2 p3 p4 r0 r1 r2 r3 r4
       nw0 nw1 nw2 nw3 nw4 eRYW P na0 na1 cap2 cap3 cap4 uHi2 uHi3 uHi4 maxRY5W need2 minZ2 sumAcY2 pdA sp2 tMin0 tMin1 ruA maxR2
       rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
       hru100 (hsp2_le.trans _h175) hhb14 (hR_lo.trans _h109) _h131
   rw [hr0_def, hr1_def] at hleaf
   have htrue:=hCny2s hDp _h1.1 _h0.1 (by rw [_h0.2.2.1];exact decide_eq_false hw1B1) _h152
     _h117 _h145 _h179 _h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _h155 hv2.1 hv3.1 hv4.1 hr2_b.1 hr3_b.1 hr4_b.1 hleaf
   rw [hG1.1 m0 _h120] at htrue
   exact Bool.false_ne_true htrue
 · obtain ⟨f, hf, y1, hy1, y2, hy2, hp⟩ := hAY_ex
   have hy1_5 : y1 ∈ Y5 := _mfr ⟨hy1, f, _msr ⟨mem_univ _, _h16 ▸ hf⟩, y2, hy2, hp⟩
   have hpos' := card_pos.mpr ⟨y1, hy1_5⟩; clear * - hpos' hY5_0; omega
end B13C
open Finset E19QuadTight E19H4Absorb7Pd9 E19H4Absorb7Pd9H1 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
 intro hSound hDp L M hL hM _h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 hAY_ex ⟨hG1, hG2, hG3, hG4⟩
 let Y:=nb (remaining M A) x
 have hY6 : Y.card=6:=(nb_card (fun e he=>pair2 (mem_sdiff.mp he).1) x).trans hrx
 have hxY : x∉Y:=fun hx=>mem_pair_ne (mem_sdiff.mp (mem_nb.mp hx)).1 rfl
 obtain ⟨q0,q1,hq01,hqeq⟩:=card_eq_two.mp hac
 have hq0_ai : q0∈ai A x:=by rw [hqeq];simp
 have hq1_ai : q1∈ai A x:=by rw [hqeq];simp
 have hq0A : q0∈A:=(mem_filter.mp hq0_ai).1
 have hq1A : q1∈A:=(mem_filter.mp hq1_ai).1
 have hxq0 : x∈q0.1:=(mem_filter.mp hq0_ai).2
 have hxq1 : x∈q1.1:=(mem_filter.mp hq1_ai).2
 obtain ⟨w0,hw0x,hq0_1⟩:=ends (pair2 (hA.1 q0 hq0A).1) hxq0
 obtain ⟨w1,hw1x,hq1_1⟩:=ends (pair2 (hA.1 q1 hq1A).1) hxq1
 let i0:=q0.2;let i1:=q1.2
 have hp0 : (({x,w0} : B),i0)∈A:=(Prod.ext hq0_1.symm rfl : ({x,w0},i0)=q0)▸hq0A
 have hp1 : (({x,w1} : B),i1)∈A:=(Prod.ext hq1_1.symm rfl : ({x,w1},i1)=q1)▸hq1A
 have hi01 : i0≠i1:=fun h=>disjoint_left.mp ((hA.2 q0 hq0A q1 hq1A hq01).2 h) hxq0 hxq1
 have hw01 : w0≠w1:=fun h=>(hA.2 q0 hq0A q1 hq1A hq01).1 (by rw [hq0_1,hq1_1,h])
 have hti1 : (ti (M:=M) x).card=1:=by rw [ti_card,htd]
 obtain ⟨Tx,hTx_uni⟩:=card_eq_one.mp hti1
 have hTx_mem : Tx∈ti (M:=M) x:=(by rw [hTx_uni];simp)
 have hxTx : x∈Tx.1:=(mem_filter.mp hTx_mem).2
 have hTx3 : Tx.1.card=3:=by
   have hge3 : 3<=Tx.1.card:=(mem_filter.mp Tx.2).2
   have hle4 : Tx.1.card<=4:=QuadFrame.maxSize hL Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1)
   by_contra hne
   have h4 : Tx.1.card=4:=by omega
   have hpos4 : 1<=(M.filter fun b=>b.card=4/\x∈b).card :=
      Finset.one_le_card.mpr ⟨Tx.1,mem_filter.mpr ⟨(mem_filter.mp Tx.2).1,h4,hxTx⟩⟩
   omega
 let i2:=c Tx
 have hTxc : c Tx=i2:=rfl
 have hi02 : i0≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp0).2 Tx h.symm) hxTx (by simp)
 have hi12 : i1≠i2:=fun h=>disjoint_left.mp ((hA.1 _ hp1).2 Tx h.symm) hxTx (by simp)
 let W:=(univ : Finset V) \ insert x Y
 have hW5 : W.card=5:=by
   rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_insert_of_notMem hxY,hY6]
 have hw0W : w0∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw0x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp0,rfl⟩)⟩
 have hw1W : w1∈W:=mem_sdiff.mpr ⟨mem_univ _,fun h=>by
   rcases mem_insert.mp h with rfl | hY
   · exact hw1x rfl
   · exact (mem_sdiff.mp (mem_nb.mp hY)).2 (mem_image.mpr ⟨_,hp1,rfl⟩)⟩
 have _h198 : (Tx.1.erase x).card=2:=by rw [card_erase_of_mem hxTx,hTx3]
 obtain ⟨w2,w3,hw23,hTx_er_eq⟩:=card_eq_two.mp _h198
 have _h6 : Tx.1={x,w2,w3}:=by rw [← insert_erase hxTx,hTx_er_eq]
 have _h61 : Tx.1.erase x⊆W:=fun v hv=>by
   obtain ⟨hvx,hvT⟩:=mem_erase.mp hv
   refine mem_sdiff.mpr ⟨mem_univ v,fun h=>?_⟩
   rcases mem_insert.mp h with rfl | hY
   · exact hvx rfl
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hvx.symm hxTx hvT (mem_sdiff.mp (mem_nb.mp hY)).1
 have _h32 : w0∉Tx.1/\w1∉Tx.1:=by
   refine ⟨fun h=>?_,fun h=>?_⟩
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw0x.symm hxTx h (hA.1 _ hp0).1
   · exact E19H4Absorb7Pd9H1.lin_disj_pair_triple hL hM hw1x.symm hxTx h (hA.1 _ hp1).1
 have hw2m : w2∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw3m : w3∈Tx.1.erase x:=(by rw [hTx_er_eq];simp)
 have hw2x : w2≠x:=(mem_erase.mp hw2m).1
 have hw3x : w3≠x:=(mem_erase.mp hw3m).1
 have hw02 : w0≠w2:=fun h=>_h32.1 (h▸(mem_erase.mp hw2m).2)
 have hw03 : w0≠w3:=fun h=>_h32.1 (h▸(mem_erase.mp hw3m).2)
 have hw12 : w1≠w2:=fun h=>_h32.2 (h▸(mem_erase.mp hw2m).2)
 have hw13 : w1≠w3:=fun h=>_h32.2 (h▸(mem_erase.mp hw3m).2)
 have h4sub : ({w0,w1,w2,w3} : B)⊆W:=fun v hv=>by
   rcases (show v=w0\/v=w1\/v=w2\/v=w3 by simpa using hv) with rfl | rfl | rfl | rfl
   · exact hw0W
   · exact hw1W
   · exact _h61 hw2m
   · exact _h61 hw3m
 have h4card : ({w0,w1,w2,w3} : B).card=4:=by simp [hw01,hw02,hw03,hw12,hw13,hw23]
 have hw4_card : (W \ {w0,w1,w2,w3}).card=1:=by rw [card_sdiff_of_subset h4sub,hW5,h4card]
 obtain ⟨w4,hw4_eq⟩:=card_eq_one.mp hw4_card
 have hw4_mem : w4∈W \ {w0,w1,w2,w3}:=(by rw [hw4_eq];simp)
 obtain ⟨hw4W,hw4not⟩:=mem_sdiff.mp hw4_mem
 have hw04 : w0≠w4:=fun h=>hw4not (by simp [h])
 have hw14 : w1≠w4:=fun h=>hw4not (by simp [h])
 have hw24 : w2≠w4:=fun h=>hw4not (by simp [h])
 have hw34 : w3≠w4:=fun h=>hw4not (by simp [h])
 have hw4x : w4≠x:=fun h=>(mem_sdiff.mp hw4W).2 (by simp [h])
 have hWeq : W={w0,w1,w2,w3,w4}:=by
   have hsub : ({w0,w1,w2,w3,w4} : B)⊆W:=fun v hv=>by
     rcases (show v=w0\/v=w1\/v=w2\/v=w3\/v=w4 by simpa using hv) with rfl | rfl | rfl | rfl | rfl
     · exact hw0W
     · exact hw1W
     · exact _h61 hw2m
     · exact _h61 hw3m
     · exact hw4W
   have hc5 : ({w0,w1,w2,w3,w4} : B).card=5:=by
     simp [hw01,hw02,hw03,hw04,hw12,hw13,hw14,hw23,hw24,hw34]
   exact (eq_of_subset_of_card_le hsub (by rw [hc5,hW5])).symm
 obtain ⟨B0,hB0⟩:=card_pos.mp (hpos i0)
 obtain ⟨B1,hB1⟩:=card_pos.mp (hpos i1)
 have hB0c : c B0=i0:=(mem_filter.mp hB0).2
 have hB1c : c B1=i1:=(mem_filter.mp hB1).2
 have _h127 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={b,a,c,d,e}:=fun a b c d e=>by
   rw [insert_comm a b]
 have _h78 : ∀ (a b c d e : V),({a,b,c,d,e} : B)={a,b,d,c,e}:=fun a b c d e=>by
   rw [insert_comm c d]
 have _h173 : ∀ (a b c : V),({a,b,c} : B)={a,c,b}:=fun a b c=>by
   rw [Finset.pair_comm b c]
 have hrun : ∀ (a0 a1 : V) (j0 j1 : I) (T0 T1 : ↑(Triples M)),
     a0≠a1->a0≠w2->a0≠w3->a0≠w4->a1≠w2->a1≠w3->a1≠w4 ->
     a0≠x->a1≠x->W={a0,a1,w2,w3,w4} ->
     j0≠j1->j0≠i2->j1≠i2 ->
     (({x,a0} : B),j0)∈A->(({x,a1} : B),j1)∈A ->
     c T0=j0->c T1=j1 ->
     (T0.1∩{a0,a1,w2,w3,w4}).card<=(T1.1∩{a0,a1,w2,w3,w4}).card ->
     ((T0.1∩{a0,a1,w2,w3,w4}).card=(T1.1∩{a0,a1,w2,w3,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w2∈T0.1)||decide (w3∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w2∈T1.1)||decide (w3∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1))) ->
     False:=by
   intro a0 a1 j0 j1 T0 T1 ha01 ha02 ha03 ha04 ha12 ha13 ha14 ha0x ha1x hWe hj01 hj02 hj12 hpa0 hpa1 hT0c hT1c hle htie
   have _h201 : T0.1≠Tx.1:=fun h=>hj02 (hT0c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin0:=QuadFrame.linear hL T0.1 (QuadCore.subset hM (mem_filter.mp T0.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h201
   have hno2_0 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T0.1->v∈T0.1->False:=fun huv huT hvT hu0 hv0=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu0,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h200 : T1.1≠Tx.1:=fun h=>hj12 (hT1c.symm.trans (congrArg c (Subtype.ext h) |>.trans hTxc))
   have hlin1:=QuadFrame.linear hL T1.1 (QuadCore.subset hM (mem_filter.mp T1.2).1)
     Tx.1 (QuadCore.subset hM (mem_filter.mp Tx.2).1) _h200
   have hno2_1 : ∀ {u v : V},u≠v->u∈Tx.1->v∈Tx.1->u∈T1.1->v∈T1.1->False:=fun huv huT hvT hu1 hv1=>by
     have:=card_le_card (insert_subset (mem_inter.mpr ⟨hu1,huT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1,hvT⟩)))
     rw [card_pair huv] at this;omega
   have _h168 : (T0.1∩{a0,a1,w3,w2,w4}).card=(T1.1∩{a0,a1,w3,w2,w4}).card ->
       4*b2n (decide (w4∈T0.1))+2*b2n (decide (w3∈T0.1)||decide (w2∈T0.1))+b2n (decide (a0∈T0.1)||decide (a1∈T0.1)) <=
       4*b2n (decide (w4∈T1.1))+2*b2n (decide (w3∈T1.1)||decide (w2∈T1.1))+b2n (decide (a0∈T1.1)||decide (a1∈T1.1)):=by
     intro heq
     rw [← _h78 a0 a1 w2 w3 w4] at heq
     rw [Bool.or_comm (decide (w3∈T0.1)),Bool.or_comm (decide (w3∈T1.1))]
     exact htie heq
   by_cases c3 : w3∈T0.1
   · have hc2 : w2∉T0.1:=fun h=>hno2_0 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h c3
     exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
       ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
       (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
       hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
       hc2 (fun h=>(h c3).elim) _h168 hAY_ex
   · by_cases c2 : w2∈T0.1
     · exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
         ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
         hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun h=>(h c2).elim) htie hAY_ex
     · by_cases d3 : w3∈T1.1
       · have hd2 : w2∉T1.1:=fun h=>hno2_1 hw23 (by rw [_h6];simp) (by rw [_h6];simp) h d3
         exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha03 ha02 ha04 ha13 ha12 ha14 hw23.symm hw34 hw24 ha0x ha1x hw3x hw2x hw4x
           (hWe.trans (_h78 a0 a1 w2 w3 w4)) hj01 hj02 hj12 hpa0 hpa1 (_h6.trans (_h173 x w2 w3))
           hTxc hT0c hT1c (by rw [← _h78 a0 a1 w2 w3 w4];exact hle)
           c2 (fun _=>hd2) _h168 hAY_ex
       · exact B13C.b13_core hDp (show B13Decide.Cny2sProp ∧ B13Decide.CutmProp from hSound).1 hG1 hG2 hG3 hG4 hL hM hno6 hc hbal hpos hr6 hno63 hA hmin hrx hac htd
           ha01 ha02 ha03 ha04 ha12 ha13 ha14 hw23 hw24 hw34 ha0x ha1x hw2x hw3x hw4x
           hWe hj01 hj02 hj12 hpa0 hpa1 _h6 hTxc hT0c hT1c hle c3 (fun _=>d3) htie hAY_ex
 let sc (T : ↑(Triples M)) : Nat :=
   4*b2n (decide (w4∈T.1))+2*b2n (decide (w2∈T.1)||decide (w3∈T.1))+b2n (decide (w0∈T.1)||decide (w1∈T.1))
 by_cases hord : (B0.1∩{w0,w1,w2,w3,w4}).card<(B1.1∩{w0,w1,w2,w3,w4}).card \/
     ((B0.1∩{w0,w1,w2,w3,w4}).card=(B1.1∩{w0,w1,w2,w3,w4}).card/\sc B0<=sc B1)
 · exact hrun w0 w1 i0 i1 B0 B1 hw01 hw02 hw03 hw04 hw12 hw13 hw14 hw0x hw1x hWeq hi01 hi02 hi12 hp0 hp1 hB0c hB1c
     (by rcases hord with h | ⟨h,_⟩ <;> omega)
     (fun heq=>hord.elim (fun h=>by omega) (fun ⟨_,hsc⟩=>hsc))
 · push_neg at hord
   exact hrun w1 w0 i1 i0 B1 B0 hw01.symm hw12 hw13 hw14 hw02 hw03 hw04 hw1x hw0x (hWeq.trans (_h127 w0 w1 w2 w3 w4))
     hi01.symm hi12 hi02 hp1 hp0 hB1c hB0c
     (by rw [← _h127 w0 w1 w2 w3 w4];omega)
     (fun heq=>by
       rw [← _h127 w0 w1 w2 w3 w4] at heq
       rw [Bool.or_comm (decide (w1∈B1.1)),Bool.or_comm (decide (w1∈B0.1))]
       have:=hord.2 heq.symm;dsimp only [sc] at this;omega)
