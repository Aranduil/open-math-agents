import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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


namespace B13Decide
private def Cny2sProp : Prop :=
  ∀ (hDp : DpB13Ok) {m0 m1 ew p2 p3 p4 r2 r3 r4: Nat}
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
   (hleaf: cln2 m0 m1 ew p2 p3 p4 (max 4 (degW ew 0)) (max 4 (degW ew 1)) r2 r3 r4=true),
   cny2 m0=true

private def CutmProp : Prop :=
  ∀ (hDp : DpB13Ok)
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
     p0 p1 p2 p3 p4 r0 r1 r2 r3 r4 u0 u1 u2 u3 u4=true),
   cm01 m0 m1 p0 p1=true
end B13Decide

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
open E19QuadTight E19H4Absorb7Pd9 B13Decide

private def B13Sound : Prop := Cny2sProp ∧ CutmProp

def H1 : Prop := B13Sound
def H2 : Prop := B13Sound → DpB13Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → False) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 2 → td M x = 1 → (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 → (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) → ¬ (G1 ∧ G2 ∧ G3 ∧ G4)
def H3 : Prop := B13Sound → DpB13Ok → ∀ (L M : S), QuadFrame L → QuadCore L M → (∃ x : V, pd M x = 9) → (¬ ∃ c6 : Paint M 6, Proper c6) → ∀ (c : Paint M 7), Proper c → (∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c') → (∀ i : I, 1 ≤ csz c i) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v ≤ 6) → (∀ (D : Assign), Valid c D → (∀ F, Valid c F → phi M D ≤ phi M F) → ∀ v, rdeg M D v = 6 → ac D v = 3 → False) → ∀ (A : Assign), Valid c A → (∀ D, Valid c D → phi M A ≤ phi M D) → ∀ x : V, rdeg M A x = 6 → ac A x = 2 → td M x = 1 → (M.filter fun b => b.card = 4 ∧ x ∈ b).card = 0 → ¬ (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A) → ¬ (G1 ∧ G2 ∧ G3 ∧ G4)

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro hS h2 h3 hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 hG
  by_cases h : (∃ f : I, f ∉ used c A x ∧ ∃ y1 ∈ nb (remaining M A) x, ∃ y2 ∈ nb (remaining M A) x, (({y1, y2} : B), f) ∈ A)
  · exact h2 hS hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 h hG
  · exact h3 hS hDp L M hL hM h9 hno6 c hc hbal hpos hr6 hno63 A hA hmin x hrx hac htd hq0 h hG

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
