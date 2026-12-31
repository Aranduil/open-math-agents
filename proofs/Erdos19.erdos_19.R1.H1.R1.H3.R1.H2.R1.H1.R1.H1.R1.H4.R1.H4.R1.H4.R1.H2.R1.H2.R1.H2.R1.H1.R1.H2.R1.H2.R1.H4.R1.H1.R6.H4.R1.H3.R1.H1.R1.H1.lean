import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H4_R1_H3_R1_H1_R1
import Mathlib

-- Earlier proof of this step (first-solve credit unchanged):
-- https://github.com/lefttosolve2/open-math-agents/blob/b732e837245ffa5eb57fe7f133fa03781dd4e54e/proofs/Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R6.H4.R1.H3.R1.H1.R1.H1.lean
-- Credit: @jmillertasirio (reusable modular plans)
/-
Modular coloring of 13-block inside stars. A bit at position i says that
this possible low rank is supported by plan i. A plan colors the fixed
layout, then offers a color for each supported block. Require different
colors on any two of these blocks that meet in exactly one point. This is
strong enough to use *all* compatible selections in the plan at once for
checking the final three blocks. To find a plan we only need intersections
of three bitsets. Neither symmetry breaking nor degree bounds are needed.

For new ranges disjoint from #381857, #382175 and #382920. Uses the
imported bit-plan matrix and three-block extension theorems.
The step from a checked plan to three colors adapts E19InsideThreePalette
in the R6 ancestor. The bit intersection argument adapts my outside-star
method in https://github.com/lefttosolve2/open-math-agents/pull/380590.
-/
namespace ModularStars
open E19InsideShared E19InsideThirteenThreeHighBundleThreeTail
open E19StarZeroBridge13
open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6 (Need)

private abbrev Rows := List (Nat × Nat)
private def swap (m : Nat) := if m < 4096 then m + 4096 else m - 4096
private def root (xs : List Nat) : List Nat := [2055,25,97,385,1537] ++ xs.map swap
private def pool : List Nat := [10, 12, 18, 20, 34, 36, 40, 48, 66, 68, 72, 80, 130, 132, 136, 144, 160, 192, 258, 260, 264, 272, 288, 320, 514, 516, 520, 528, 544, 576, 640, 768, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4138, 4140, 4146, 4148, 4170, 4172, 4178, 4180, 4234, 4236, 4242, 4244, 4258, 4260, 4264, 4272, 4290, 4292, 4296, 4304, 4362, 4364, 4370, 4372, 4386, 4388, 4392, 4400, 4418, 4420, 4424, 4432, 4618, 4620, 4626, 4628, 4642, 4644, 4648, 4656, 4674, 4676, 4680, 4688, 4738, 4740, 4744, 4752, 4768, 4800, 4866, 4868, 4872, 4880, 4896, 4928, 5130, 5132, 5138, 5140, 5154, 5156, 5160, 5168, 5186, 5188, 5192, 5200, 5250, 5252, 5256, 5264, 5280, 5312, 5378, 5380, 5384, 5392, 5408, 5440, 6184, 6192, 6216, 6224, 6280, 6288, 6304, 6336, 6408, 6416, 6432, 6464, 6664, 6672, 6688, 6720, 6784, 6912, 7176, 7184, 7200, 7232, 7296, 7424]
private def ordered (a b : Nat) := a < b ∧ compatible (swap a) (swap b) = true
private def allowed (xs : List Nat) : List Nat :=
  pool.filter fun m => !Nat.blt m 4096 &&
    xs.all fun a => Nat.blt a m && compatible (swap a) (swap m)

private def colorRows (I : Rows) (i v : Nat) : Rows :=
  let ranks := (I.filter fun t => t.2.testBit i).map Prod.fst
  ranks.zip ((List.range ranks.length).map fun j => (v >>> (4*j)) % 16)

private def toPlan (I : Rows) (q : (Nat × Nat) × Nat) : Plan :=
  (q.1.1, (colorRows I q.2 q.1.2).map fun r => 16*swap r.1+r.2)

private def coherent (R : Rows) : Bool :=
  R.all fun r => Nat.blt r.2 13 && R.all fun s =>
    r.2 != s.2 || swap r.1 &&& swap s.1 == 0 || !compatible (swap r.1) (swap s.1)

private theorem agree_of {R : Rows} {a b x y : Nat} (h : coherent R = true)
    (ha : (a,x) ∈ R) (hb : (b,y) ∈ R) (hc : compatible (swap a) (swap b) = true) :
    agree (swap a,x) (swap b,y) := by
  have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ ha)).2 _ hb
  change _ = _ ∨ x ≠ y ∨ swap a &&& swap b = 0
  simp [hc] at e
  exact Or.inr e

private theorem offered {I : Rows} {a u i : Nat} (v : Nat) (ha : (a,u) ∈ I)
    (hi : u.testBit i = true) : ∃ x, (a,x) ∈ colorRows I i v := by
  let L := (I.filter fun t => t.2.testBit i).map Prod.fst
  have h : a ∈ L := List.mem_map.mpr ⟨(a,u), List.mem_filter.mpr ⟨ha,hi⟩, rfl⟩
  have e : (colorRows I i v).map Prod.fst = L := List.map_fst_zip (by simp)
  rw [← e] at h
  obtain ⟨⟨_,c⟩,hc,rfl⟩ := List.mem_map.mp h
  exact ⟨_,hc⟩

private theorem colorThree {I : Rows} {L : List Nat} {a b c x y z : Nat}
    {q : (Nat × Nat) × Nat}
    (hc : coherent (colorRows I q.2 q.1.2) = true)
    (ok : checkPlan L (toPlan I q) = true)
    (ha : (a,x) ∈ colorRows I q.2 q.1.2) (hb : (b,y) ∈ colorRows I q.2 q.1.2)
    (he : (c,z) ∈ colorRows I q.2 q.1.2)
    (ab : compatible (swap a) (swap b) = true)
    (ac : compatible (swap a) (swap c) = true)
    (bc : compatible (swap b) (swap c) = true) :
    ∃ f g p, check (L ++ [swap a,swap b,swap c]) f g p = true := by
  have mem (m k : Nat) (h : (m,k) ∈ colorRows I q.2 q.1.2) :
      16*swap m+k ∈ (toPlan I q).2 ∧ k < 13 :=
    ⟨List.mem_map.mpr ⟨(m,k),h,rfl⟩, Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hc _ h)).1⟩
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp ok
  have hcheck := prefix_certificate L (toPlan I q).1 hp
  have hx := List.all_eq_true.mp ht _ (mem a x ha).1
  have hy := List.all_eq_true.mp ht _ (mem b y hb).1
  have hz := List.all_eq_true.mp ht _ (mem c z he).1
  have div (m k : Nat) (hk : k < 13) : (16*m+k)/16 = m := by omega
  have md (m k : Nat) (hk : k < 13) : (16*m+k)%16 = k := by omega
  rw [div _ _ (mem a x ha).2,md _ _ (mem a x ha).2] at hx
  rw [div _ _ (mem b y hb).2,md _ _ (mem b y hb).2] at hy
  rw [div _ _ (mem c z he).2,md _ _ (mem c z he).2] at hz
  obtain ⟨p,hp⟩ := E19StarOutsideThreeExtension.extendThree hcheck hx hy hz
    (agree_of hc ha hb ab) (agree_of hc ha he ac) (agree_of hc hb he bc)
  exact ⟨_,_,p,hp⟩

-- Compute intersections of eligibility sets, not lists of quadruples.
private def checkTwo (x : Nat × Nat) : Rows → Bool
  | [] => true
  | y :: ys =>
    (!compatible (swap x.1) (swap y.1) || ys.all (fun z =>
      (x.2 &&& y.2 &&& z.2 != 0) || !compatible (swap x.1) (swap z.1) || !compatible (swap y.1) (swap z.1))) &&
    checkTwo x ys

private def checkThree : Rows → Bool
  | [] => true
  | x :: xs => checkTwo x xs && checkThree xs

private abbrev Sorted (I : Rows) := I.Pairwise (fun x y => x.1 < y.1)

private theorem later {x y z : Nat × Nat} {I : Rows}
    (hs : Sorted (x::I)) (hy : y ∈ x::I) (hz : z ∈ x::I) (hlt : y.1 < z.1) : z ∈ I := by
  rcases List.mem_cons.mp hz with rfl|h
  · rcases List.mem_cons.mp hy with rfl|h
    · exact (lt_irrefl _ hlt).elim
    exact (not_lt_of_ge hlt.le ((List.pairwise_cons.mp hs).1 _ h)).elim
  exact h

private theorem checkTwo_ok {x y z : Nat × Nat} {I : Rows}
    (hs : Sorted I) (hy : y ∈ I) (hz : z ∈ I) (hlt : y.1 < z.1)
    (a : compatible (swap x.1) (swap y.1) = true) (b : compatible (swap x.1) (swap z.1) = true)
    (c : compatible (swap y.1) (swap z.1) = true) (ok : checkTwo x I = true) :
    x.2 &&& y.2 &&& z.2 ≠ 0 := by
  induction I with
  | nil => simp at hy
  | cons w ws ih =>
    have hz' := later hs hy hz hlt
    obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hy with rfl|hmem
    · simp only [a,Bool.not_true,Bool.false_or] at h
      simpa [b,c] using List.all_eq_true.mp h _ hz'
    exact ih (List.pairwise_cons.mp hs).2 hmem hz' h'

private theorem checkThree_ok {x y z : Nat × Nat} {I : Rows}
    (hs : Sorted I) (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (lt₁ : x.1 < y.1) (lt₂ : y.1 < z.1)
    (a : compatible (swap x.1) (swap y.1) = true) (b : compatible (swap x.1) (swap z.1) = true)
    (c : compatible (swap y.1) (swap z.1) = true) (ok : checkThree I = true) :
    x.2 &&& y.2 &&& z.2 ≠ 0 := by
  induction I with
  | nil => simp at hx
  | cons w ws ih =>
    have hy' := later hs hx hy lt₁
    have hz' := later hs hy hz lt₂
    have hs' := (List.pairwise_cons.mp hs).2
    obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hmem
    · exact checkTwo_ok hs' hy' hz' lt₂ a b c h
    exact ih hs' hmem hy' hz' h'

private theorem common_bit {u w z n : Nat} (small : u < 2^n) (ne : u &&& w &&& z ≠ 0) :
    ∃ i < n, u.testBit i = true ∧ w.testBit i = true ∧ z.testBit i = true := by
  by_contra h
  apply ne
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit, Bool.eq_false_iff]
  intro hi
  simp only [Nat.testBit_and, Bool.and_eq_true] at hi
  rcases lt_or_ge i n with l|l
  · exact h ⟨i,l,hi.1.1,hi.1.2,hi.2⟩
  have hfalse := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) l))
  exact Bool.false_ne_true (hfalse.symm.trans hi.1.1)

private abbrev Case := List Nat × Rows × Rows
private abbrev Test := List Nat → List Plan → Bool

private def audit (test : Test) (d : Case) : Bool :=
  let I := d.2.1
  let Q := d.2.2.zipIdx
  allowed d.1 == I.map Prod.fst && decide (Sorted I) &&
    I.all (fun r => Nat.blt r.2 (2^d.2.2.length)) && checkThree I &&
    Q.all (fun q => coherent (colorRows I q.2 q.1.2)) &&
    test (root d.1) (Q.map (toPlan I))

private def Colorable (xs : List Nat) : Prop := ∃ f g p, check (root xs) f g p = true

private def Strong (xs : List Nat) : Prop :=
  ∀ u : List Nat, u.length = 3 → (∀ m ∈ u, m ∈ pool ∧ 4096 ≤ m) →
    (xs ++ u).Pairwise ordered → Colorable (xs ++ u)

private theorem sufficient {xs : List Nat} (h : Strong xs) : Need 0 3 xs := by
  intro hi lo v w _ low pw _ _
  have e := List.length_eq_zero_iff.mp v
  subst hi
  simp only [List.append_nil] at pw ⊢
  exact h lo w low pw

private theorem sound {test : Test}
    (rule : ∀ L P, test L P = true → P.all (checkPlan L) = true)
    {d : Case} (ok : audit test d = true) : Strong d.1 := by
  rcases d with ⟨xs,I,D⟩
  simp only [audit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨idx,ord⟩,bits⟩,shared⟩,hc⟩,cert⟩ := ok
  intro u len low pw
  have row (x : Nat) (hx : x ∈ u) : ∃ v, (x,v) ∈ I := by
    have mem : x ∈ allowed xs := by
      have h := low x hx
      apply List.mem_filter.mpr
      refine ⟨h.1, Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩⟩
      · have H : Nat.blt x 4096 = false := Bool.eq_false_iff.mpr
          (fun hlt => (Nat.not_lt.mpr h.2) (Nat.blt_eq.mp hlt))
        simp [H]
      intro m hm
      obtain ⟨a,b⟩ := (List.pairwise_append.mp pw).2.2 m hm x hx
      simp [Nat.blt_eq.mpr a,b]
    rw [idx] at mem
    obtain ⟨⟨_,v⟩,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,h⟩
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp len
  obtain ⟨u,ha⟩ := row a (by simp)
  obtain ⟨v,hb⟩ := row b (by simp)
  obtain ⟨w,he⟩ := row c (by simp)
  obtain ⟨ha',hb'⟩ := List.pairwise_cons.mp (List.pairwise_append.mp pw).2.1
  obtain ⟨lt₁,ab⟩ := ha' b (by simp)
  obtain ⟨_,ac⟩ := ha' c (by simp)
  obtain ⟨lt₂,bc⟩ := (List.pairwise_cons.mp hb').1 c (by simp)
  have ne := checkThree_ok ord ha hb he lt₁ lt₂ ab ac bc shared
  obtain ⟨i,hi,s,t,r⟩ := common_bit (Nat.blt_eq.mp (List.all_eq_true.mp bits _ ha)) ne
  have hm : (D[i],i) ∈ D.zipIdx := by
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  obtain ⟨x,hx⟩ := offered D[i].2 ha s
  obtain ⟨y,hy⟩ := offered D[i].2 hb t
  obtain ⟨z,hz⟩ := offered D[i].2 he r
  have hq := List.all_eq_true.mp (rule _ _ cert) _
    (List.mem_map.mpr ⟨(D[i],i),hm,rfl⟩)
  have hl := colorThree (List.all_eq_true.mp hc _ hm) hq hx hy hz ab ac bc
  simpa only [Colorable,root,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using hl

private def Proved (D : List Case) := ∀ x ∈ D.map Prod.fst, Strong x

private theorem verify {test : Test} {D : List Case}
    (rule : ∀ L P, test L P = true → P.all (checkPlan L) = true)
    (ok : D.all (audit test) = true) : Proved D := by
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact sound rule (List.all_eq_true.mp ok _ hd)

private theorem combine {U V : List Case} (u : Proved U) (v : Proved V) : Proved (U ++ V) := by
  intro x hx
  rw [List.map_append,List.mem_append] at hx
  exact hx.elim (u x) (v x)

private def group0 : List Case := [
  ([10, 36, 640, 4178, 6912], [
    (7176,0), (7184,0), (7200,0), (7232,0), (7296,0)], []),
  ([10, 36, 640, 4236, 4272], [
    (4290,69743499899), (4370,352198805393), (4372,37027552565), (4386,63978999), (4392,11348434223), (4418,34474096982), (4420,2199232705897), (4424,148604481062), (4432,1374580676875), (4626,18204958268), (4628,73253297205), (4642,64205293), (4648,51851149158), (4674,1663363451641), (4676,32613295), (4680,278256978831), (4688,4882583181649), (4866,138602596110), (4868,556041917226), (4872,4742235112673), (4880,4007899213316), (4896,183180015330), (4928,21551149857), (5138,23393775442), (5140,421192698), (5154,17869785203), (5160,646323863), (5186,146094346333), (5188,156230445231), (5192,17522209746), (5200,1204769399851), (5250,4038046), (5312,2616521499121), (5378,2244179449477), (5380,32905082), (5384,549838794067), (5392,280591936088), (5408,141743504603), (5440,561348923860), (6184,274634675), (6216,315752171992), (6224,9693985892), (6336,1223783580), (6408,289021727434), (6416,605359982797), (6432,2339231441658), (6464,70109043460), (6664,1936646584), (6672,51802341981), (6688,369520364), (6720,2211256929523), (6912,1111963903137), (7176,137852447911), (7184,79697080718), (7200,45058365), (7232,5519928136366), (7296,1366255255), (7424,2485766606)], [
    (74251699279458,0x2210736473799993720c6abb322c7660), (44311634365013,0x3a2a589b6443b2224b1b255a710b14c6), (59433057862513,0x7a2111558034870993ab607423612ca), (98832879781961,0x3b33a769895b04486162bb08349ac55), (64108225999866,0xc542ab885aaa0ab676041145bc985c5), (81940356018509,0x469851185a042468c226992b7a332401), (38367556998073,0x4a01999cc48ba47055bb77aab311c2), (0x9e43955ca4b,0xc888a36917cc66a0660b0047711aa022), (0xb61c2c61929,0xc8873153cc291443116482000397a7), (44634378132061,0x9821a3a6c7754cc4b6b6999c626b), (24436925307215,0xa753b9940bb36c78612c801a40071), (63057386218467,0x6b34c1110a6a48a0903931a31cca80a), (0x62cd8e338460,0x55071a9b2497bb60118aa76a098233), (21742565392949,0xaa231635877231336c0a4011999b), (45879014523151,0xaa8a6b1c370355c60c982400279), (68276067899689,0xc88176953329134411648206c003a), (82021866577980,0x543492755a226a13370096ca540cb8), (77344041119046,0x2227868c930651844447c627a3ba20), (75513396890121,0xc108b22aab65557b078099880342), (46386376646030,0x8a5a40c88776322424ab51caa3b19), (50600135429002,0xcc5163787241a1355839b42996), (4613812884275,0x484bc3b900265177178cc05431c), (65288244445353,0x8337629395cc23124118448000a8), (2556516015336,0x756c32140116469c27794c88a), (90540755674359,0x14278c0298a4b70511aa465935c), (79285310383431,0x3b2854bba5c45777a241331), (0x5bae550a1464,0x61c7775b6401329bc4422909), (0xe53c94841b1,0x9780585b43b4422266), (74053996729834,0x6222a95a097377998196b03), (39775055686033,0x2b7b1892300a9908ac), (67077475606627,0xb74c1124168977393), (77001167362337,0x3c88906a37b92a54), (49340798599769,0xc7440c17a67), (45879012950287,0x8c1b7035c942a), (89293790436179,0xa076b22cc50), (17644719857953,34464053924), (21475166312034,126927712), (41062732424439,1968515862953), (38367559619513,42068320348), (50636964825969,11041332), (83137862458896,7652506), (74251699278690,8157490), (80376894103612,773)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok0 : Proved group0 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group2 : List Case := [
  ([10, 36, 640, 4236, 5378], [
    (6184,57), (6192,22), (6216,29), (6224,28), (6288,7), (6304,15), (6336,59), (6408,7), (6416,37), (6432,11), (6464,35), (6664,15), (6672,58), (6688,13), (6720,7), (6912,21), (7176,27), (7184,1), (7200,54), (7232,15), (7296,15)], [
    (4555552115089,0x6264b5775b1b9c144), (63899550395613,6827015507707840), (9577783049368,0x7c2813a0650ca0), (0x654390242d86,0x713443a06216), (4504022686329,14903827355), (0x664383a60cab,2889064)]),
  ([10, 36, 640, 4242, 5384], [
    (6184,30), (6192,7), (6216,2), (6224,7), (6280,13), (6304,11), (6336,5), (6416,15), (6432,3), (6464,14), (6664,13), (6672,15), (6688,14), (6720,3), (6912,23), (7184,7), (7200,11), (7232,25), (7296,7)], [
    (55272249885859,0xba8a201435c6ca5), (93618614506425,0x24395531430cc44), (17882326702645,0x6a3177c85682b), (64886454132779,78542951560), (76710879308918,576)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok2 : Proved group2 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group4 : List Case := [
  ([10, 36, 640, 4244, 4656], [
    (4674,2178733), (4676,548447), (4680,905615), (4866,43511), (4868,536431), (4872,1265326), (4928,48988), (5132,82907), (5138,1101737), (5154,13693), (5160,39325), (5186,55778), (5188,546035), (5192,1061427), (5200,845702), (5250,61115), (5256,1180926), (5280,433894), (5312,79417), (5378,283197), (5380,61198), (5384,115804), (5392,74710), (5408,82810), (5440,1284677), (6184,376170), (6216,157105), (6224,697019), (6280,26719), (6304,132351), (6336,555852), (6408,2888596), (6416,36459), (6432,547637), (6464,306403), (6664,96471), (6720,55032), (6912,169214), (7176,981386), (7184,28021), (7200,1058261), (7232,2428210), (7296,86475), (7424,600289)], [
    (3902722447438,0x5575916249aa940bc2c31c3a727), (0xa346655b006,0x88b4765c32a2037b19999b83b55), (24415364455236,0x4400bc2a977777189615c39548), (19496467835215,0x445379c491bbb32467587c8c311), (22105068036315,0x777ac5ba92358535b24bb880c0c), (27651496198968,0x7c452a55b42b22c965c3c000998), (70487661810162,0x45556917692aa3333278819ccc4), (0xb81b51b6063,0x6bb7243118416c2c383732b799), (28942101699588,0x29420aa3708835a44a64b28), (75562917007906,0x6b580433338b6116a4ccb2), (74277534583837,0x322b5cb97149364613ba5aa29), (62776259846360,0x72bba4994057716280066b85), (22141597397579,0x2a3617c69060300b4ba1a9), (79818614092120,0x71bba085445772629166b5), (31406448022370,0xc037187a7737781198396c), (21217342512455,0xb14849a6977cc45a35), (0x5b4e5c09ba7a,0xac761aaa0b32c5), (42007550507844,8761074060), (76520215325917,35243063721), (23952229250623,0xb29baa93586), (49623032793800,9525035), (5375364307545,198)]),
  ([10, 36, 640, 4244, 5384], [
    (6184,3), (6192,10), (6216,7), (6224,6), (6280,15), (6304,14), (6336,3), (6416,13), (6432,3), (6464,7), (6664,7), (6672,3), (6688,3), (6720,9), (6912,7), (7184,13), (7200,5), (7232,7), (7296,11)], [
    (72372811291652,0x234211bc13ba5970), (4802337596826,0xc71461797326a33), (1940617645086,7999740841132), (0x6384acae504e,139928724)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok4 : Proved group4 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group6 : List Case := [
  ([10, 36, 640, 4244, 6416], [
    (6664,0), (6688,0), (6720,0), (7176,0), (7200,0), (7232,0), (7296,0)], []),
  ([10, 36, 640, 4264, 4372], [
    (4386,134687205), (4418,76715228), (4424,54515), (4620,49851189), (4626,5453739), (4642,1915709), (4656,13984245), (4674,2252460), (4676,224587), (4680,5813365), (4688,17860795), (4866,323542), (4872,78502614), (4896,272894199), (4928,53047232), (5132,2344567), (5138,2399607), (5154,1070651), (5168,12269), (5186,420722), (5188,603833), (5192,47490218), (5200,961958740), (5250,135820591), (5252,17021615), (5264,8974087), (5312,73483443), (5378,1918861), (5384,10034042), (5408,21617994), (5440,3873227), (6192,537413550), (6216,27986463), (6224,79982953), (6288,4827893), (6336,1296589), (6408,380717), (6432,6860762), (6464,155830490), (6664,168004411), (6672,129494), (6688,117671229), (6720,540324963), (6912,68031789), (7176,5530782), (7184,119823004), (7200,12267065), (7232,17961925), (7296,134845671), (7424,313701026)], [
    (0xa8e185bb299,0x431666794c003c39683218b85c9344720), (66768540666568,0x93c4aa084b5ac18027122c8bb9295), (74308354909066,0x8ccc533260131941a92b555043b996), (57353049066105,0x93319089c656724c0bb2210cc36a7), (56696448603746,0x60153178b13999964300bcc3a422), (0xa8e001a3299,0x94166679c03b768333218b85cc394727), (73702395103661,0x875651505010773244474bb3a6c), (40735123692724,0xab1118c6c838a3b33900936b22881), (0xa4db1298203,0xabc3c22774673b3c06c4b688859), (64891919893256,0x4a44951372bb15a5820533321c4), (0x632d39bac0db,0x222ac0ba085b1abb189044c74294), (0xa49b11e0203,0x883c5225ab467cb06c4b8b367759), (54486301760541,0x2232b5c0c840613baa8703c9), (54109420959827,0x555a1bc94116b6acc4203584), (90187234806140,0x53bc0147812562a89c278ab6), (38723882471713,0x3a8881699503ba078c092b7a), (0x5c580cb29c66,0x366277a0b415a42458036cc2), (94837618622633,0x8283aa99c722044c07), (0x60cc51da313f,0xb45a3b8b291050200), (62127669018853,0x7763ca3b1899c2a16bac), (67671793311115,0x81a8331907b168c455aa), (64892049412872,0x444207aa053354), (5523827076455,0x92b674ac67442), (84910640110715,3713884513287), (0x5cd293b51c04,630092469638), (9604132281636,76965676), (46961178387608,126077588), (46833401423069,12992940), (5248486462636,854), (21818703915974,2212)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok6 : Proved group6 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group8 : List Case := [
  ([10, 36, 640, 4304, 4872], [
    (5132,3499), (5138,947), (5140,127), (5154,45533), (5160,1916), (5168,698), (5186,1118), (5188,1767), (5192,20854), (5250,939), (5252,727), (5256,1651), (5280,67743), (5378,2173), (5380,1390), (5392,175), (5408,17099), (5440,78517), (6184,59), (6192,11974), (6216,591), (6280,15643), (6304,16957), (6416,2934), (6432,36022), (6464,22429), (6672,219), (6688,999), (6720,2013), (7176,542), (7184,104042), (7200,1349), (7232,2537), (7296,23), (7424,8441)], [
    (88811409576989,0x2222614c5973c88564660baa1), (0x60a38d930235,0x6a618386b2b47196893854cc8), (32183754951177,0xc10b2b8865965551b638713), (0x5b150b8ad404,0x29201c4753083338aa84456), (1517351642661,0x9917a44a536c70ba5801037), (81539317936529,0x6297b1c483801a125599c), (9557260493387,0x88375950696a6490004c7), (9726919468279,0x842576cb9707654aaa2), (38873936319722,0x2ba5a03387cb40), (98084903229966,0xb2958857554c935b0b), (83169430510581,0x6183aba1437b), (0x92d6549a96e,1414173574), (47670433567978,13252475), (9417686017271,543642), (74341130591350,10852), (37237844859704,1072), (50119098061706,3232)]),
  ([10, 36, 640, 4304, 6192], [
    (6216,1), (6280,3), (6408,1), (6464,1), (6664,1), (6720,3), (6912,1), (7176,0), (7232,1), (7296,1), (7424,2)], [
    (63242783542024,11334145301), (19258023987592,1217)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok8 : Proved group8 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group10 : List Case := [
  ([10, 36, 640, 4364, 6184], [
    (6224,2), (6288,1), (6336,1), (6416,1), (6464,2), (6672,3), (6720,1), (6912,3), (7184,1), (7232,1), (7296,3), (7424,1)], [
    (0x5e4a421b812e,649463862532), (0x604a2e544de1,17301)]),
  ([10, 36, 640, 4370, 7200], [], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok10 : Proved group10 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group12 : List Case := [
  ([10, 36, 640, 4400, 6288], [
    (6408,1), (6464,1), (6664,1), (6688,1), (6720,1), (6912,0), (7176,1), (7200,1), (7232,1), (7424,0)], [
    (55361610124259,2335490834)]),
  ([10, 36, 640, 4432, 6672], [
    (7176,0), (7200,0), (7232,0), (7296,0), (7424,0)], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok12 : Proved group12 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group14 : List Case := [
  ([10, 36, 640, 4880, 5440], [
    (6184,3), (6192,1), (6216,7), (6224,7), (6280,3), (6288,7), (6304,3), (6336,11), (6408,3), (6432,14), (6664,7), (6688,3), (6720,7), (7176,13), (7184,2), (7200,1), (7296,5)], [
    (54433094174819,0xbb341c288634379), (75697893925265,0x6587bb9c14154), (22681119089809,878150421), (0xde5ca925464,602)]),
  ([10, 36, 640, 6280, 7424], [], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok14 : Proved group14 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group16 : List Case := [
  ([10, 160, 576, 4140, 4744], [
    (4866,1533), (4868,25211), (4880,22716), (4896,5455), (5138,16943), (5140,27059), (5154,7668), (5168,15589), (5186,4074), (5188,38629), (5192,16887), (5200,78521), (5250,94678), (5252,191), (5264,56922), (5312,16166), (5378,2263), (5380,20314), (5384,1403), (5392,9067), (5408,17324), (5440,43947), (6192,27741), (6216,7097), (6224,2398), (6288,72310), (6336,72475), (6408,35007), (6416,69317), (6432,53621), (6464,9387), (6672,9069), (6688,5851), (6912,69069), (7176,22311), (7184,6034), (7200,8910), (7232,365), (7296,12062), (7424,1139)], [
    (63916948609313,0x3cc9a89999560a783b700277bc1), (0x629a0cc523b9,0x4a0a20196ac4b3447a1575bb76), (0xe2d39ba40db,0x2722acbca6c055b44bb189640), (29962450125229,0x878bc6bb5019312002c7721544), (28593111650684,0x3b5c00144871a150652852a7), (84940122612983,0x841b266b0980855a44a770a511), (20947154075912,0x4a409677337bbbb10a5a20c33), (0x621942c398a9,0x88aa6269cc379422213727), (74587652609124,0x21c2795bbb6666600144cbc), (47504499958936,0x78773001019c9ca69556a), (73724767493300,0xa1816b668a73c309203), (48259063816601,0x79194c50c3cc3982161), (21649464873826,0x34c7b19cc9908c3), (84857981265143,311318829967105), (90025891685633,30961173812534), (44638434693618,279208), (0x62483b258633,11699749)]),
  ([10, 160, 576, 4146, 4644], [
    (4738,2158111), (4744,748123), (4752,1199357), (4866,792503), (4872,18249910), (4880,32491), (5132,190171), (5140,2705901), (5160,1945052), (5186,39343), (5188,399063), (5192,106409), (5200,956842), (5250,865823), (5252,20123), (5256,5288810), (5264,26399065), (5312,2450804), (5378,187346), (5380,188655), (5384,2526611), (5392,4273205), (5408,3212246), (5440,59221), (6184,277227), (6216,4479319), (6224,6315354), (6280,7391399), (6288,216876), (6336,81333), (6408,9130674), (6416,17345988), (6432,5759), (6464,1450603), (6664,2217066), (6672,9711521), (6784,4579996), (6912,1407755), (7176,722734), (7184,106618), (7200,11385), (7232,2675125), (7296,3052357), (7424,1055823)], [
    (23096942269540,0x62157935aac06646c00111c9bc586), (0x9b591d38863,0x6b72c1233439666672c98a77b749), (0x5d1e204348b9,0x9aa2493a67c44b4a5773cac29), (17818443750637,0x6666340ac5875718379417195aa), (82026394616723,0xa2cc614766665a598335a710), (35241152192728,0x2bbbca49547058763292a8667), (0x651c644d9bf5,0xa6661c3b899a7a01cb475b20a), (31732244126822,0x391cbab6111174594505c056), (47904157671741,0x5b5a6676c9342411abb680b), (0x63bd41ba60db,0x97a98cba95585264bb0401b), (2827109667635,0x84352c997500572653bc461), (83156130128174,0x9c61584757b1453236828000), (49768707933665,0xa0a272c953c770035412b94), (6786067965100,0x35a77ba02408acabca311), (23520052123801,0x36679c5003cc797641a953), (73260786536831,0x85b370329aab422c441), (98707082248757,0xa63573587cb922ca), (0x99be11b0863,0xb31266669987ba4), (22368467732893,0x9590c71436304aa), (48041512740413,6276598499772), (66050960593394,4721414207878), (47917041000765,393197396234), (91415095647861,8030636), (63830598310104,3162), (71868109871880,132)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok16 : Proved group16 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group18 : List Case := [
  ([10, 160, 576, 4148, 5256], [
    (5378,47), (5380,47), (5392,27), (5408,23), (5440,91), (6184,118), (6216,7), (6224,62), (6288,15), (6336,91), (6408,58), (6416,101), (6432,3), (6464,43), (6664,35), (6672,14), (6688,29), (6784,31), (6912,21), (7184,53), (7200,45), (7232,62), (7424,14)], [
    (0x5ca4644d9bf5,0x663a1133bac9c7aa0), (56339663771864,0xb2aca0958744507877), (83413023939336,0x4a44029202375bbb), (94028071054695,0xc903539cb297776), (0x94655930235,46411472288124), (27920588384861,9553795778247), (75049424477560,26449)]),
  ([10, 160, 576, 4236, 7184], [], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok18 : Proved group18 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group20 : List Case := [
  ([10, 160, 576, 4292, 5140], [
    (5154,1995), (5160,94), (5186,63), (5192,366), (5250,63), (5256,219), (5378,727), (5384,885), (5408,979), (5440,655), (6184,686), (6192,171), (6216,61), (6224,437), (6280,444), (6288,47), (6408,339), (6416,205), (6432,414), (6464,183), (6664,1398), (6672,179), (6688,333), (6784,633), (6912,762), (7176,25), (7200,613), (7232,238), (7296,123), (7424,1081)], [
    (0x659e24c35bb9,0x410250a939aac044ab3155), (0xc0539ba615b,0x97a81cba60558524b688), (48035184293190,0x228bc904b3c7816c847), (0x61c498d2d91c,0x3444b563851c7127b7a00), (44198715008038,0xac6429b5407959338b46), (67910313590953,0x8828aca76443735c512), (0x5d0d828650eb,0x6003cab324ca9994), (0xc00b9ba415b,0x7ac1acbc0558528), (57524872217141,30127454252), (0x5d0d828650eb,1013075108), (0x63c1b24e0583,665)]),
  ([10, 160, 576, 4296, 4896], [
    (5132,203), (5138,15), (5140,926), (5154,2294), (5156,107), (5160,123), (5168,15), (5186,47), (5188,1854), (5200,1067), (5250,125), (5252,107), (5264,3405), (5378,601), (5380,1077), (5384,2203), (5392,246), (5440,446), (6184,1118), (6192,685), (6224,339), (6288,702), (6408,365), (6416,23), (6464,1747), (6664,123), (6672,505), (6784,23), (7176,869), (7184,86), (7200,181), (7232,173), (7296,31), (7424,455)], [
    (71134669417510,0xabaa620759499333b5b8416576), (71163762557097,0xc834263bb5c3c742210b9740), (67749430911161,0x2a72a2539a404b4a075b5bb), (64197883703930,0xc721b2a5a0653b736403113), (35306313653237,0x6665a1cbbb9a5aa014735), (94127263370187,0x83401c200719a70042b), (79999414905894,0xa9607549383b5b6576), (64187685517946,0xb752b2aa10613), (61942561202361,9186790011), (0x5d49c640acdd,189532008), (57879751204077,11294584), (64187685517946,86)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok20 : Proved group20 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group22 : List Case := [
  ([10, 160, 576, 4370, 4738], [
    (4868,9513955), (4872,299507), (4896,5595), (5132,8810702), (5140,583801), (5154,8109), (5156,7515), (5160,17143472), (5168,1599751), (5186,274283), (5188,99607), (5192,20263), (5200,2921427), (5252,2685), (5256,2129862), (5264,21154732), (5312,30705), (5380,2103485), (5384,1050445), (5408,2302566), (5440,4791530), (6184,42383), (6192,21177685), (6216,13391653), (6224,214750), (6280,8023), (6288,11005), (6336,1215706), (6408,354710), (6432,764869), (6464,54627), (6664,2336283), (6672,814766), (6688,21214), (6912,315004), (7176,134458), (7184,4244379), (7200,1652024), (7232,448325), (7296,2443693), (7424,571934)], [
    (64912291127778,0x27067caa74135c593990681c0b), (80941633701987,0x6b7c5c121349807978803a4b7), (99150291157211,0x777a02ba95cc05809126bb180), (6950544942009,0x4a0a25538c631434a15c8bcb), (72283548689822,0x84771159a0c668915033aa0), (0xc3b2ca295d1,0x346a019cbbc8758a107a6), (32830945139814,0x3cc7c66b6941547744b0ac06), (41077070079148,0xa5186b00c148a2c5cb623c), (64912293220834,0x276017c1174139cc9399068c0b), (5894349606322,0xc993a24531b8916ac44331), (93210211427451,0xa99c2b3070b19a048aa49bb6), (0x9855ab8cd42,0x10028269c5a9242a879c2b), (0x61b0da59e338,0x77bba92c2569880390), (83922206866913,0x553c5c10c50019c80), (0x602d39ba45db,0x971a02caccb42b110), (54245481352811,0xbb518abc79bc), (80386291702773,0x66109bca7475), (97903260173427,220398820465), (99626070854061,0xa8c07177b47), (90905289975031,34825349744), (85402810462462,422700), (89168655621106,5321592), (17943476458596,787820), (75544493893206,1394), (31637615314043,323)]),
  ([10, 160, 576, 4372, 5408], [
    (6184,3), (6192,13), (6216,14), (6224,7), (6280,3), (6288,7), (6336,7), (6408,7), (6464,7), (6664,3), (6672,9), (6688,6), (6784,11), (6912,7), (7176,5), (7184,2), (7232,3), (7296,13)], [
    (53086737765171,0x984bb3b25cc5ca5), (99131554726640,6478357311736595), (0xddc0ca29c66,765166487241), (23202861237233,218406)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok22 : Proved group22 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group24 : List Case := [
  ([10, 160, 576, 4372, 6432], [
    (6664,0), (6672,0), (6784,0), (7176,0), (7184,0), (7232,0), (7296,0)], []),
  ([10, 160, 576, 4392, 4738], [
    (4868,1774), (4880,12527), (5132,26036), (5138,81753), (5140,3916), (5154,1439), (5156,4795), (5168,29590), (5186,7063), (5188,4007), (5192,379), (5200,21547), (5252,8279), (5256,51983), (5264,8377), (5312,17145), (5378,1774), (5380,32041), (5392,7125), (5440,43988), (6192,22138), (6216,7410), (6224,13095), (6280,446), (6288,23389), (6336,27861), (6416,76583), (6464,31883), (6664,9565), (6672,491), (6688,2549), (6912,3962), (7176,8905), (7184,33971), (7200,70894), (7232,4458), (7296,6391), (7424,2869)], [
    (3149328305586,0x1c093a82843ba9c61c4a483c1), (64362539536866,0x2760cc7c1b7b1c599990683b), (75034648058791,0x6931b45a53726681758c95), (50997372163293,0x8bb216a040679a95544cc9b), (41408002011516,0x3b50c81aa87656504658850), (49264094362776,0x7757063004c81cca9655bb2a), (45987932066870,0xa3a4016b3c4c6562145782), (24230790810466,0xc4024377a79a19c9905833b), (36654463262905,0x4795383aac4b4137598bbc), (45183918168440,0x3896a66111b8aac4c90), (0x5d1e38bc8565,0x77c4001339c40bc58), (89189832086457,0xa195a364cab4195bb), (0x5b9a850c49ad,0x871b005020773b26), (0xd2e1d118e6e,0x5874a21303006c), (67641939475815,666348341813), (65082147101933,1793), (54997227884650,617)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok24 : Proved group24 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group26 : List Case := [
  ([10, 160, 576, 4392, 5200], [
    (5250,15), (5252,15), (5256,30), (5378,15), (5380,15), (6192,5), (6216,15), (6280,7), (6288,27), (6336,15), (6416,10), (6464,7), (6664,23), (6672,21), (6688,15), (6784,15), (6912,7), (7176,9), (7200,19), (7296,3), (7424,28)], [
    (85807336096610,0xc430a45577aa7b510c), (28225489152169,0x28aca76b444759a22), (75466140888102,0xa6260b5cc733341b), (0x62d8421d4db2,6126839698967), (50894393627869,11212489)]),
  ([10, 160, 576, 4418, 4868], [
    (5132,106030), (5138,995), (5140,8419), (5154,11949), (5156,477), (5160,476785), (5168,986), (5188,53194), (5192,46887), (5200,102757), (5250,4967), (5252,10973), (5256,6586), (5264,632092), (5312,3321), (5384,1911), (5392,146579), (5408,41963), (6184,14006), (6192,51317), (6216,152893), (6224,18315), (6280,109273), (6288,141798), (6336,530142), (6408,23006), (6416,11001), (6432,71606), (6664,351), (6672,291979), (6688,127), (6784,887), (7176,6459), (7184,2900), (7200,604931), (7232,271162), (7296,21181), (7424,119276)], [
    (56911894940681,0xc102292a495914867b4681144), (54706698930479,0xbbb91c3887608c2118197441), (0x65010b46517c,0x3a5a787b1c87b950b54889), (0x64a3db2c6212,0x1c11b5782c963ab48b5aa08), (21033984496255,0x82b83a7c17337aab40b49b45), (0xd409d22d91c,0x3b4456385c7a97b7b1700c17), (47659192854000,0x774880a4536b196983bb0c8), (0x60214aa08342,0x108a9accc8a37abba79c22), (85988164639725,0x65696423a88a21713705bb9), (17801436810061,0x9992c83c03a6cbb8166321), (94294472731686,0x46973864b1c626), (79958512540964,0x91289474aa6bc7), (97424133659465,0x33307995484b86c1), (62492122505785,9063991947694939), (0xe314535c92f,50401916572), (22188158302298,54303140166), (44304003587008,2702718617), (48804146488837,14741), (72764433666517,624), (85988164639725,1559)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok26 : Proved group26 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group28 : List Case := [
  ([10, 160, 576, 4418, 5380], [
    (6184,14), (6192,1), (6216,3), (6224,2), (6280,3), (6288,5), (6336,11), (6408,3), (6416,7), (6432,3), (6664,3), (6672,13), (6688,3), (6784,7), (6912,7), (7176,3), (7184,2), (7200,3), (7232,5), (7296,7)], [
    (0xb25932cd27f,0x85a8b3ac7a2732372), (48499409476984,0x3168949506045620), (0x60d6104363b9,2727687073), (29976290381190,1034)]),
  ([10, 160, 576, 4420, 7200], [], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok28 : Proved group28 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group30 : List Case := [
  ([10, 160, 576, 4424, 5408], [
    (6184,3), (6192,3), (6224,3), (6280,3), (6288,5), (6336,3), (6416,3), (6664,1), (6672,1), (6688,6), (6784,2), (6912,1), (7176,7), (7184,3), (7232,7), (7296,3)], [
    (82753972981217,0xaac737198851c), (56674283820147,0xc37360b4cb15), (23315733433325,38488)]),
  ([10, 160, 576, 4868, 5256], [
    (5378,31), (5392,7), (5408,46), (5440,30), (6184,39), (6192,54), (6216,77), (6224,13), (6288,15), (6336,23), (6408,61), (6416,86), (6432,29), (6464,35), (6664,59), (6672,11), (6688,15), (6784,61), (7184,58), (7200,89), (7232,51), (7424,37)], [
    (2257460123864,0xb2383ca0958744587), (1228730348557,83887705142020026), (3426333531625,0x31028a14476ab353), (0x629c3c5c9e75,0x6b71a439ab4a71), (32799671233117,0x8b0c639ac057), (90546820521984,569174812976), (66650126355427,2820)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok30 : Proved group30 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group32 : List Case := [
  ([10, 160, 576, 4872, 5378], [
    (6184,11), (6192,12), (6216,7), (6224,1), (6280,21), (6288,2), (6336,10), (6416,7), (6432,15), (6464,7), (6672,19), (6688,15), (6784,7), (7176,15), (7184,9), (7200,3), (7232,22), (7296,5)], [
    (45822287809033,0xc890229b8a59b6), (82758013770733,0x5c2ac91334852), (35584505435086,9181594003600), (88079671571469,8046083), (47409137886331,37)]),
  ([40, 80, 640, 4146, 4172], [
    (4234,1127550827), (4244,539917133), (4260,1567759), (4290,8742831), (4362,101819), (4372,94550862), (4388,20551271), (4418,351408854), (4618,558157533), (4628,726957), (4644,51703), (4674,18660185), (4866,1087079), (4868,75931481), (4872,137611388), (4880,69166521), (4896,1208510710), (4928,2370427), (5130,209526), (5140,2181900659), (5156,2709150), (5186,17521054), (5250,2566891), (5252,137140020), (5256,15581), (5264,72439250), (5280,51303637), (5312,371211629), (5378,2300865930), (5380,161163543), (5384,225777), (5392,273197613), (5408,613876149), (5440,4829867), (6280,136417075), (6288,2019267), (6304,268914603), (6336,2113084), (6408,38057622), (6416,268415), (6432,1548106), (6464,2383533772), (6664,303167898), (6672,134722663), (6688,45218020), (6720,580443818), (6912,543827312), (7176,1176299165), (7184,21539749), (7200,36102359), (7232,29774201), (7296,797885218), (7424,72858)], [
    (0xb52ca853db2,0x40c091735bbb8a9161a7173348358c22c), (28143713588210,0x35596144428a2627426a9cbc80b50b96), (94120631633413,0x317a656bccb2616761990284835567), (55741061551594,0x620a5a669473c1187ab8880290c3c72), (19836329242867,0x30338597cc51568a406c98808839b67), (24235577989314,0xca03368294c1111a5578459746aba73), (0x5d8b83a8c908,0xa409607038922205c3c333585674c7), (1494130461667,0x60b341322886666097ca5101a5ab1), (81963417018521,0x43a9794c5cccc3963683542336a02), (85474321084964,0xa976505c2224460632a810c2ac030), (57877012227600,0x1200044955356ccac90c3b173b1b0), (55187414369770,0x69a776640533ac1187ab8580950cc52), (64565761136929,0x3c8881a7995a32222b498ccb3a06a), (40241030869695,0x4b291819c83888921325a5b3c00), (6062633323491,0xbb0341328866c9a57ab151a2), (1361681553956,0xa0976662505b244c69a81bcacb9), (55614897001859,0x2a3921497779b309c36803a04c), (9539391986979,0x1bb92668555a4269a4b8490), (47647471517106,0x400921a75b9111a71733c82c), (39356431106350,0x7c760499525368b25a01), (3082782745854,0x6c15ab844c22268c61), (38919989290216,0x7248a16bbc72c3a25), (66339179434581,11436967178), (0x92d1a158523,755936630852), (0xb52ca9d3db2,27258302706956), (80513633851940,0xa0766655aa60), (97116368189035,70192498769), (0xa8be05b2199,18947556915), (32210213324257,492806), (24364561225922,12792212), (1116173339619,793), (0x5d639d98ae38,2563)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok32 : Proved group32 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group34 : List Case := [
  ([40, 80, 640, 4146, 4244], [
    (4290,154797299379), (4296,4910004657), (4362,559035362603), (4364,5403357), (4388,19482914105), (4418,1102368873316), (4420,25665450), (4424,1111026767), (4618,2386502500), (4620,567860829134), (4644,277150958), (4674,71085433), (4676,102696925), (4680,57871575), (4866,34432142875), (4868,4889683917), (4872,2350434003529), (4880,225320111), (4896,546779735), (4928,1126617045), (5130,13423308179), (5132,204393639), (5156,68780841850), (5186,4494397611), (5188,36031779509), (5192,1105021969226), (5250,3536184495), (5256,1251594680), (5280,1100666167), (5312,34951315837), (5378,2150702299), (5380,273378182), (5384,34385397030), (5392,73284629607), (5408,413496928358), (5440,2208636912536), (6216,1151064974), (6280,356148202), (6304,43638476), (6336,6104038), (6408,2440392786), (6416,2430971555), (6432,13254088589), (6464,34944611410), (6664,1101408861235), (6672,63485), (6688,4297052790), (6720,2476395885905), (6912,23221413112), (7176,842265073201), (7184,672310495), (7200,14577644821), (7232,79842953876), (7296,11317240), (7424,4556134940)], [
    (20585009242978,0x201c3588aa96c59372030016ab2b9784), (3411491808185,0x25419a6484b3441505a3377c0b211a2), (18562131045476,0x612c775a506666184532bb185019224), (29535957231002,0x4cca69187245aa367a11388210c610), (59793210198987,0xc8888a369554c06034014a731aa5875), (42177490429958,0x8b446371c0003723935b9a8ac63823), (31036177759477,0xc63a1173804aaa10794959abcc6978), (2868507252889,0x73a9699445036c9933498881c225a1a), (28846352096173,0x885c1565a00cc4453a4b098aa631), (97046075972731,0x36a6c239017ba48a7761663014749), (82156318221154,0x222105357c8aaaa683723016ab822b94), (85016749817313,0xa0ac243cc7c854498b051666c93), (24034118667235,0x60341c32229366078a01016cca51), (83812467663861,0xc063a1433984aaa3b1595ac671890), (0x95c09d5e4f7,0x125782c03409885725466a9109b6), (73503537419674,0xc7ca469172445a3a3a1138210c606), (98726401913535,0xb442c99ba7ab88212392a83c104), (23508858571876,0x1c767a06666181352bb1859a2447), (91137236993643,0xab5328a7c169088103775b9), (37228882798598,0x8b4461cc3037296b985aa6682), (31585932534773,0xa63919c38049aa0cbb145b9aa6788), (32697762951460,0xa07658449996720a31cc250), (0xd9a2ad30605,0x15579cb27132990b834), (23654819390435,0x6b03421936c7c8a07b1c51), (5065380337817,0x937953b713368881255a), (91470421961709,0x666ac9251385ba97348aa5), (39830730988461,0x3835361a3564b0931), (0x63845e310578,0xb38918a0826503b), (0x5b1e5840aa5d,0x8326a96c77718a), (21320959681768,0x742ac1662204c89), (1293188992291,0xb9405a61229ab), (85017907183073,45412200545), (30939541201909,0xa0313ab33750), (3349104696305,34637212), (23483171659320,413796), (0x95c09d5cc77,599361), (21046081774824,1356), (0x5bc34ce2847b,25), (49320126744166,811), (23475789684280,1700), (0x63c036345d78,1445), (869228327214,403)]),
  ([40, 80, 640, 4146, 4880], [
    (5130,4639), (5132,247), (5140,463), (5156,2743), (5186,687), (5188,798), (5192,11561), (5250,12794), (5252,7277), (5256,5044), (5264,2005), (5280,10014), (5312,17802), (5378,8375), (5380,1453), (5384,9495), (5408,1331), (5440,6866), (6216,2238), (6280,2191), (6288,6615), (6304,3962), (6336,877), (6408,1143), (6432,1271), (6464,18077), (6664,6615), (6688,1533), (6720,251), (7176,16759), (7184,4715), (7200,2029), (7232,15405), (7296,93), (7424,3802)], [
    (5917317324870,0x2222286b79a74b518c99048633), (47332046464247,0x11128c03b4098285754ba062), (5917317304390,0x22236b79a74bc18c0959848633), (40354844329452,0x27c72a8697933173844436), (94013363030115,0x6b34c31228836076a9cc8557), (1982292570815,0x4444a293c7a58820129bb), (75675950320363,0x7000b1b128cca56166), (85057030774328,0x7b313a6883c20c5659836), (80460173675811,0xb414c9856caaa6122c), (57830124655602,0x35596227778261), (97500405574756,0x6157350a66608001), (0x6290bd39b257,9919942108545), (83221837193714,9957504841), (58007373399529,8598086), (32137129071458,889)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok34 : Proved group34 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group36 : List Case := [
  ([40, 80, 640, 4234, 4656], [
    (4674,879), (4676,9179), (4680,3819), (4866,7391), (4868,124534), (4872,7453), (4928,3002), (5132,351), (5138,150123), (5140,138813), (5154,54493), (5156,367594), (5186,1974), (5188,5109), (5192,3751), (5252,73501), (5264,34654), (5280,14010), (5312,290983), (5378,189897), (5380,43406), (5384,1523), (5392,279225), (5408,137013), (5440,18491), (6216,22478), (6288,8685), (6304,215413), (6336,266059), (6408,89386), (6416,211614), (6432,19893), (6464,305749), (6664,41811), (6720,17911), (6912,985), (7176,19148), (7184,111773), (7200,408050), (7232,102819), (7296,152798), (7424,11892)], [
    (0x9e1b9bc80e5,0xa7604cc555189991b1a4bc565b77), (67706354289069,0x87856b251300ccc175253441b0), (0xa4a38434bb9,0x4aa2c1930a8447a13955ccbbba), (0xda0180a514f,0xa37565931bb4863695989c2c637), (72673934381554,0x455569174423333ca782c667c264), (53329968260343,0x8412c63b88024744ba0091aa), (9362577494115,0x6bb32432488466985245779b9), (82027470512610,0x272220786b7a3519639966216a), (45129773232281,0x3a667b95b40cccc9633648a9b), (23332493990177,0x3c81a956376b9204977cc93b), (57588175179336,0x99948364aa6430c127b1b7), (37672179631483,0x368719301a478b757562), (156335659602,0x90867754b85058585), (63267085857672,0x44296a2bb9930), (89943380183381,0xa549b182342b48), (63234202448776,698313577217), (0x5e53cc062db2,1277850028), (72781308563954,1430401633), (65709946885371,6750363)]),
  ([40, 80, 640, 4234, 4866], [
    (5132,38710), (5138,10155), (5140,221), (5154,1725), (5156,8902), (5168,33337), (5186,223), (5188,63), (5192,239), (5252,5489), (5264,3103), (5280,119), (5312,22157), (5380,3177), (5384,5102), (5392,9653), (5408,6425), (5440,9043), (6192,6106), (6216,599), (6288,127), (6304,9115), (6336,2554), (6408,1515), (6416,22771), (6432,2812), (6464,5223), (6664,25435), (6672,5151), (6688,10661), (6720,3054), (7176,855), (7184,2965), (7200,17734), (7232,10364), (7296,33103), (7424,739)], [
    (0x624a384363b9,0x4aa25381390a874b471a139588bb), (62128331104355,0x6bb34531124883786a9788597), (0xdba822db9e2,0x27602c5b78a10396c3996615), (29187292430489,0x73058b84bcc0cc323382962), (57319757842888,0x98cba7b675471aa35001620c), (0x6534aca61353,0x55aba9770c31b786ba24c), (55772475789382,0x722278bc997c1ca178b90486), (73208897377761,0x559445c830570429986), (0x9e0b9be0565,0x11710b480639949bc5), (1725456627159,0x994153a0ac2c01174), (19573301744644,779181474976854), (0x60c2e2a3b10c,555839768242), (0x5c204bce09c8,44501213964), (798148965847,38938391), (64611786047785,35378), (30467628618998,2897)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok36 : Proved group36 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def data : List Case := ((((group0 ++ group2) ++ (group4 ++ group6)) ++ ((group8 ++ group10) ++ (group12 ++ (group14 ++ group16)))) ++ (((group18 ++ group20) ++ (group22 ++ (group24 ++ group26))) ++ ((group28 ++ group30) ++ (group32 ++ (group34 ++ group36)))))

private theorem allCases : Proved data :=
  (combine (combine (combine (combine ok0 ok2) (combine ok4 ok6)) (combine (combine ok8 ok10) (combine ok12 (combine ok14 ok16)))) (combine (combine (combine ok18 ok20) (combine ok22 (combine ok24 ok26))) (combine (combine ok28 ok30) (combine ok32 (combine ok34 ok36)))))

end ModularStars

open ModularStars

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H4_R1_H3_R1_H1_R1.H1 := by
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec _).mpr
  change ∀ key ∈ data.map Prod.fst, _
  exact fun x hx => sufficient (allCases x hx)
