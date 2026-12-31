import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H4_R1_H2_R1_H1_R1
import Mathlib

-- Earlier proof of this step (first-solve credit unchanged):
-- https://github.com/lefttosolve2/open-math-agents/blob/b732e837245ffa5eb57fe7f133fa03781dd4e54e/proofs/Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R6.H4.R1.H2.R1.H1.R1.H1.lean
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
  ([10, 36, 640, 4146, 5384], [
    (6184,29), (6216,3), (6224,9), (6280,15), (6288,7), (6304,7), (6336,11), (6416,14), (6432,1), (6464,22), (6664,13), (6672,19), (6688,10), (6720,5), (6912,1), (7184,7), (7200,7), (7232,7), (7296,15)], [
    (24469025180685,0x41905225a6437667), (49321468927078,0xa31c671a069b), (0x6660c2c31929,21475763110213), (97459980867919,186029980), (29331474831742,1185)]),
  ([10, 36, 640, 4146, 6336], [
    (6408,1), (6416,1), (6432,1), (6664,1), (6672,1), (6688,1), (6912,0), (7176,1), (7184,1), (7200,1), (7424,0)], [
    (0xb1856452a5d,47380980630)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok0 : Proved group0 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group2 : List Case := [
  ([10, 36, 640, 4236, 4290], [
    (4370,113890997097), (4372,1109334144314), (4386,861903574), (4392,35788878405), (4400,841956094604), (4420,18707811517), (4424,707554459), (4432,275151949462), (4626,2208132574), (4628,553930828039), (4642,4603977323), (4648,632038713965), (4656,2209316260026), (4676,73813813194), (4680,1239438259626), (4688,4957493796321), (4866,8666699694), (4868,2225786552939), (4872,17592822613587), (4880,9071685911945), (4896,1127798907595), (4928,137522222430), (5138,17523027351), (5140,151205121677), (5154,49829696846), (5160,346100926782), (5168,106486303767), (5188,17628915963), (5192,17593397934389), (5200,5620661639396), (5264,932231001), (5280,9170911), (5378,2479820165789), (5380,3556286316), (5384,4966631515318), (5392,1307861622277), (5408,2681247515440), (5440,593546798790), (6184,4526025202), (6192,327299698081), (6216,3702155877), (6224,8824116820401), (6288,42465377051), (6304,70015882847), (6408,637077623563), (6416,2203539157027), (6432,8908568448212), (6464,160049746352), (6664,8933564932199), (6672,4610015190088), (6688,5508698960443), (6720,15850735221), (6912,865664666512), (7176,1410380556750), (7184,834434863730), (7200,26547751365448), (7232,2547482416473), (7296,69220497060), (7424,4417762944596)], [
    (62354341182616,0x513a0620080cc8955166959829424a95), (81209445705031,0x3025bb686a41b9455a777350924418c1), (0x64c0d4a3105e,0x76614ba8771715484c544320c603bb9), (18246500658397,0xb4322a70774a6c484bcbc9a688c4498c), (79287468333655,0x9097023328ba82217cc747476516a81), (0xb5e10192d46,0x22868c03c1751864472739494b00), (1950859964749,0x84699531875a3762246c226792ba241), (54715920798261,0xab3c3126777418cca4b000995992a), (50030895056475,0xb2281a660259810281c46ac75244), (99666001338553,0x4a0a7c080ac44b448ab77772b35522c), (0x6258a9d464f7,0x81427c3b902870a70a95116aa0659b5), (53127631065653,0x6638081b26c7413846cc091169599a), (0xa52dbb51c04,0x292bc4aa7cc0338594826890ccb0), (0x921b11b0be3,0x6bb31305539aa09a8910b8aac4400), (23108637797254,0x88b4436a102053995989756766c2), (41567004644452,0x621c7755564668c19a2bbac44029900), (81203013215559,0x3012855b6586a18b4b747770a2445c1), (21019710494022,0x237868901c53b6447b27944b55800), (0x625c0985d4f7,0x1286c3459a2a770091518a659cca55), (0xe52dbb51c04,0x2940bbaac788334598c26944408c0), (9902687870328,0xb36829b01198980952777a8249cc4), (22896642405866,0x6926560ca3337c9b581c53ba40a), (39226243646627,0xb0801a365455552a69ac7bc204c), (84817090599327,0xbb002074a9444435820ac88167cc), (30040515106026,0x622b067a65c13999c581c31b220), (50133811794418,0x4678b33336a8acb9248777b), (80836583008782,0x8c508602062b4bb45b5c63b1), (81103554489462,0xbb43c9a6034185c201c8599), (94428265745992,0x9945a834b5a80c27781759c588), (55161948199166,0xa26c988434c156229a1a89), (22176270200230,0x86054397933368374c92), (0x63420ca3585e,0x71119287748c507c6a), (36602821805605,0x95a0204867036b3), (94428132674248,0x84773527b1b995cc), (40399349654651,0x367a020cac8619), (0x64c60ca3105e,6715054785978), (30552952458005,0xbba9325467a544), (0x60dc2985e4f7,6311026840), (58826988111451,7776583885892), (0xc00aa9bb5a0,6025263920), (3732826106215,5744160), (97915964623729,1713974), (70421277464865,3639417), (71801938772483,574075), (0xb289c1dca79,801)]),
  ([10, 36, 640, 4244, 4290], [
    (4364,3341533539417), (4370,17511838163), (4386,161085031), (4392,18284015763811), (4400,9247619995818), (4420,54026550486), (4424,2236694763571), (4432,139200949349), (4620,310960947938), (4626,460325267294), (4642,210743995), (4648,309949671059), (4656,35400522180520), (4676,2147875741), (4680,9298819877), (4688,17874198024600), (4866,591129689774), (4868,463657069), (4872,49016727037962), (4880,1128773006667), (4896,3576286222954), (4928,22655284449), (5132,8589967359), (5138,345001807649), (5154,1779413564753), (5160,1323075062405), (5168,2207287615316), (5188,2766080799), (5192,452193027870), (5200,2225669068338), (5256,346834446251), (5280,9070986097527), (5378,2229141095278), (5380,69216685207), (5384,2203680342753), (5392,35599071728946), (5408,22000178835861), (5440,0xc22a4e30b19), (6184,15327441628), (6192,17613706382633), (6216,1444024703212), (6224,0xd0585ac9417), (6280,1117859984782), (6304,730474045686), (6408,4552721094406), (6416,9390281265864), (6432,108014739793), (6464,39628792997), (6664,565002423203), (6672,136012998083), (6688,11061087948), (6720,1105187236696), (6912,1105436172726), (7176,17612443267764), (7184,206205971996), (7200,3037722228881), (7232,4416453351930), (7296,2214090093), (7424,555815177564)], [
    (58658675614967,0x11782c249aa8724a7029518c8259ac3b), (23811797167463,0xc32b8167773ca85ca0a96142832b50), (21626514384294,0xaaa6435038573933b648c588996bc9), (0x6524c33d8ac8,0x9398a7c24721a570c8cbbb22539c3), (4527840342349,0x8463985875a762762c4261994ba331b), (74016053267402,0x454606c9bc31735a3b8bb2430c7859), (82899625464932,0x621777535c5468ca329ba410a9104), (74311664702790,0x2237888906bc6538373b7364949b50), (54437534122203,0x777ac25ba505855820b18904ccc22b4), (82858723173703,0x30125bb6a451438b345477802a245c), (0xe01a6315d78,0xb3688b2208118a890985478a249c0), (47615551847802,0xb749656c5a53404137277c40c935), (0x9d29bb55c04,0x2940aa0c708845846bc2b268b9448c0), (81452480923173,0x592a0144536001023a9ac61bb1b3827), (0xca1e45c9bf5,0xc69a113904ba107575b957a748428), (41544438887999,0xb5ba211b3ab882075862020c72c73), (31371561057696,0x16366502224b73aa07b8745553901), (89493214178888,0x99747583721aa41c04bbb5915c33), (64989525377589,0xa66c30b1b2b774133c0a40989c58), (68179059545425,0xb3b6175b1b088a1a8a65c98287), (0xad844a29e66,0x338bb9615704bb68c007618c2), (54464967978606,0xb552344a879bbbcc1c05260aaa), (65288620853835,0x837a691cc0634004ca7118728), (74236826376968,0x449a13725bb8b3ca5204361c47a8), (23952252833343,0xb44b528b73a6b88007a5024c7c36), (22113716054621,0xbbbb921a3a760c7c48bb96c792), (66099751209293,0x6008050327724666cba533a), (30074203755754,0x6275b03379cba58195a1b2), (0x6291aa0b994f,0x73b5641c0bb2878c1427), (77018347262241,0x3c88a96a702b0924344b), (0xa2d493c8342,0x1a0332c1ba7c70961c6), (38658363926929,0x997c7148392ba929cb07), (31514524229241,0x39160488579c42119cbac), (37119540716939,0x81614c1a60b6497058), (97984314387677,0x83166807ac44cb4c), (63008598940499,0xab7bc245071861), (5018170020706,240874125315), (82308967357767,55432597094860), (56907201229365,0x6bc423ca019ca), (80276089744782,35635219291), (89183876717143,487126734795), (4527035035981,1735533883), (38779562853539,10705417), (68179059709265,45480), (65288620859979,661143), (83785208955411,1620)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok2 : Proved group2 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group4 : List Case := [
  ([10, 36, 640, 4244, 6216], [
    (6304,1), (6416,2), (6432,1), (6672,1), (6688,2), (6912,1), (7184,1), (7200,0), (7296,3), (7424,1)], [
    (2534721316321,212517672), (63576718269444,698)]),
  ([10, 36, 640, 4264, 6288], [
    (6408,1), (6432,1), (6464,1), (6664,1), (6688,1), (6720,1), (6912,0), (7176,1), (7200,1), (7232,1), (7424,0)], [
    (21308294679115,35339719036)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok4 : Proved group4 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group6 : List Case := [
  ([10, 36, 640, 4272, 5154], [
    (5188,187), (5192,427), (5200,158), (5252,381), (5256,254), (5312,377), (5380,199), (5384,238), (5392,813), (5440,1131), (6184,95), (6216,1374), (6224,139), (6280,215), (6336,469), (6408,153), (6416,370), (6432,15), (6464,614), (6664,603), (6672,1205), (6688,63), (6720,395), (6912,435), (7176,87), (7184,573), (7232,51), (7296,135), (7424,156)], [
    (0x5b61d2990b49,0x8833a0a749984b46448a71), (0x6212a34b893d,0x5b5a488aa63c93324abb8), (39937217975300,0xa220b14b3970383b15), (17846757405587,0x6a149cc399793835848), (0x6540a52c6312,0x13110b5782c93b06b42), (94770170285003,0x88394110b604900), (5537450910977,6794228162802812), (72195663074082,0x4740b5890a3a11b), (0x60e13955e24b,14502244496), (36580371521908,21624), (76973770757756,2332)]),
  ([10, 36, 640, 4272, 6432], [
    (6664,0), (6672,0), (6720,0), (7176,0), (7184,0), (7232,0), (7296,0)], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok6 : Proved group6 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group8 : List Case := [
  ([10, 36, 640, 4272, 7296], [], []),
  ([10, 36, 640, 4364, 6912], [
    (7176,0), (7184,0), (7200,0), (7232,0), (7296,0)], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok8 : Proved group8 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group10 : List Case := [
  ([10, 36, 640, 4370, 5200], [
    (5250,31), (5252,62), (5256,91), (5280,77), (5380,87), (5384,62), (5408,21), (6184,57), (6192,29), (6216,85), (6280,15), (6288,103), (6304,7), (6336,27), (6408,51), (6432,90), (6464,39), (6664,27), (6672,103), (6688,7), (6720,27), (6912,21), (7176,30), (7200,45), (7296,62), (7424,110)], [
    (19626683730915,0xb24c0c12896339988a7c), (0x5e4dd1d832bf,0x972a181963c77308261), (27788648731037,0x8212b1c65097184866c), (92932819180296,0x4241c17b17583992), (94751547345955,0xb492a33c051862721), (68505735535226,808838702339), (20917498038605,1133250403)]),
  ([10, 36, 640, 4370, 5384], [
    (6184,28), (6192,17), (6216,11), (6224,14), (6280,23), (6288,15), (6304,14), (6336,7), (6432,3), (6464,45), (6664,23), (6672,54), (6688,3), (6720,9), (6912,31), (7184,13), (7200,7), (7232,22), (7296,59)], [
    (0x5c3c64049bf5,0xc063a11338b94b), (35380146089572,9384853676665520), (0x63c11a91c0a9,707688048936133), (54433909770339,528886555705), (23184724320622,3308489371), (72378974131076,714)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok10 : Proved group10 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group12 : List Case := [
  ([10, 36, 640, 4872, 7296], [], []),
  ([10, 36, 640, 4880, 6464], [
    (6664,0), (6688,0), (7176,0), (7184,0), (7200,0), (7296,0)], [])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok12 : Proved group12 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group14 : List Case := [
  ([10, 36, 640, 5392, 6224], [
    (6280,1), (6304,1), (6408,1), (6432,1), (6664,1), (6688,1), (6912,1), (7176,1), (7200,1), (7296,1)], [
    (17926419134015,505599337331)]),
  ([10, 160, 576, 4140, 5200], [
    (5250,55), (5252,55), (5256,59), (5378,238), (5380,31), (5384,23), (5408,227), (6192,221), (6216,118), (6280,7), (6288,7), (6336,365), (6408,125), (6416,302), (6432,11), (6464,221), (6664,15), (6672,110), (6688,23), (6784,122), (6912,181), (7176,45), (7200,467), (7296,186), (7424,15)], [
    (28763836623145,0xc883376364471cc5a11), (0x625c021d3db2,0x50599922451b8a9617), (0x5c23c92cb228,0x8576902772912c49633), (43999023565996,0x302785baabca889), (37571329927465,6936434044590609), (0x6591e18a494f,0x4457b650108466), (0x6249b2490583,576417276170), (84739198552163,146216294), (0x65ca0ac12610,2091)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok14 : Proved group14 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group16 : List Case := [
  ([10, 160, 576, 4140, 6688], [
    (7176,0), (7184,0), (7232,0), (7296,0), (7424,0)], []),
  ([10, 160, 576, 4148, 5392], [
    (6184,5), (6216,5), (6224,7), (6280,1), (6288,11), (6336,6), (6408,7), (6432,15), (6464,7), (6664,10), (6672,7), (6688,3), (6784,6), (6912,13), (7176,14), (7200,7), (7232,13), (7296,3)], [
    (54796502045796,9384852324002565), (5134199574534,0x8a3b4476a5bc2), (99081225718713,0x40255549accc1), (22061975095629,9442426)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok16 : Proved group16 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group18 : List Case := [
  ([10, 160, 576, 4148, 7200], [], []),
  ([10, 160, 576, 4236, 4628], [
    (4642,9199), (4648,5355221), (4738,4055), (4866,392413), (4872,9966943), (4896,2682046), (5138,197495), (5154,54716), (5156,433145), (5160,3481939), (5168,4807256), (5186,154727), (5188,354106), (5192,1231461), (5200,11130026), (5250,22462), (5264,4644134), (5312,1326940), (5378,575075), (5380,3798), (5384,4336105), (5392,2575245), (5408,1091638), (5440,17641845), (6184,3453), (6192,322958), (6216,1677195), (6224,1931988), (6288,10654429), (6336,587931), (6408,531063), (6416,222570), (6432,17994379), (6464,637873), (6664,439539), (6688,632277), (6784,1383531), (6912,323307), (7176,17796238), (7184,43501), (7200,9660208), (7232,4223763), (7296,210830), (7424,8465381)], [
    (0x61238c629a57,0x909712533b060a2242ca41770b6b), (0x5b9608c22e10,0x572400114bb9066a4c93247495), (0xad6249b63b9,0x4aa209a30148b47a1055b77c8b3), (8901624718178,0xc018a337b134aacc99078c779), (0x6550c84e0a01,0x1a332c56632ab8c8a79a5866b4), (57832854755497,0xc88a476265ccc3a34122b3490), (0x60238c619257,0x997125338ba24225ca04167036b), (55529854687612,0x3353bb8cb1a487161b588b74c3), (23863581265975,0x57775bc8936050a46a2cc6719), (4092059619547,0x72b2acaa6cc5554abb889b44), (49249671711241,0xc108222a5963574b76818b704), (72444468573701,0x6306167b548cccb29229a301), (63621421215079,0x1498b526974bb44353a56), (89766432984053,0xa6866311c39b0a7a1279929), (0xb643c3b2e30,0x7b66183c1c54945c1a4), (55531194222972,0x53bb8cb1a8781b5488b7c), (74330068028273,0x1818550a2277c9b3bc0), (5627691312251,0x666ca95c038ab3), (71589826747768,0x82450119b96442), (64895307885927,0x89b5697643aa), (62453830555726,8274967578379), (89187970932835,407972), (26786020299349,148760), (0xe23c94821b1,811701), (63246953754087,135)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok18 : Proved group18 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group20 : List Case := [
  ([10, 160, 576, 4236, 4656], [
    (4738,187253), (4866,36141), (4868,338379), (4872,1015), (5138,693391), (5140,1115997), (5154,11511), (5156,10155), (5160,73177), (5186,319), (5188,144622), (5192,4595), (5200,552606), (5250,87798), (5264,16638), (5312,162905), (5378,271954), (5380,547317), (5384,222633), (5392,6919), (5408,321205), (5440,1640620), (6184,40619), (6216,530219), (6224,78183), (6288,21486), (6336,135067), (6408,60085), (6416,435612), (6432,1751922), (6464,50507), (6664,69590), (6784,131707), (6912,13726), (7176,28917), (7184,78445), (7200,465891), (7232,125468), (7296,301882), (7424,1101)], [
    (54858305545733,0x6000167b598cccb4225a7997501), (89179380976611,0xbb10c1146449339c978a009b9), (83142518202553,0x4aa275393a444415a955bbbca), (73915359959337,0xc131a46691973c214330b7411), (0x5da60ac4a610,0x77710012956661a4c23249c9), (35568240432291,0xbab4c638041255511622a3986), (4179210981454,0x575522168ba401bc2c713b5), (89187967083491,0x31c1146966aa9c9787009b9), (40811660754043,0x66ac7a9050bc048a3bc5627), (74381556982193,0x2779264c828a1114b6b6b), (73773625874601,0xca266995cc323420b3747), (45859609136487,0x828b5477744a6497), (93738903503150,0x7ccc635944253715680), (36923972303119,0xa8ac51b83435557c9), (82043006575545,0xa2193434711aa), (85057756372070,0x93747761653), (0x6652421a8393,45423678376), (93288918623600,776420303747), (93578228966371,12256873), (0xe350d092b4c,705219), (18699566865508,1380)]),
  ([10, 160, 576, 4236, 4752], [
    (4866,156030), (4868,91867), (4872,37755), (4896,43757), (5138,154069), (5140,40380), (5154,30649), (5156,13693), (5160,15282), (5168,42173), (5186,22253), (5188,2871), (5192,263543), (5200,15272), (5250,43763), (5312,116314), (5378,724781), (5380,85737), (5384,162133), (5392,6762), (5408,416586), (5440,543111), (6184,81349), (6192,142491), (6216,209566), (6224,9571), (6336,11869), (6408,20333), (6416,463541), (6432,566214), (6464,659694), (6664,15774), (6688,355638), (6912,19855), (7176,584313), (7184,96598), (7200,171187), (7232,88622), (7296,554643), (7424,177478)], [
    (45687246118068,0x151666ca353a7a04709722090), (40803805993973,0xa6866911c3b40a7a13227859), (33227263465761,0x3cc9a19999567a830042177b0), (39367850679824,0x721044b4906663c311417c3b), (49274093774192,0x7b75886019a3653b5bbc8247), (54074078255928,0x7b71ac54232596cc88803909), (54858322322949,0x630667b58cccb4722a73990), (19980352873719,0x11682c604588baa7970a01), (35302842479191,0x9972533ba2840ccc4113770), (0x5ba608c12610,0x5721195b066434c9304793), (79595145208217,0x9416b7940b5cc33821165), (86024331854053,0xa777cb480369141992aa1bc0), (58292039096375,0x577751c89b450a62cc997), (0x62810a43597c,0x3353b8b1487c6b5aa88ba7), (90839096975545,0x272294948a4755b7c), (48159676092494,375105745203), (48999970421069,315518252864), (64979680336169,0xc86691cc341), (66876346148208,1557), (45687245911220,1140282)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok20 : Proved group20 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group22 : List Case := [
  ([10, 160, 576, 4244, 5256], [
    (5378,335), (5380,47), (5392,277), (5408,742), (5440,75), (6184,51), (6192,252), (6216,219), (6224,23), (6336,303), (6408,103), (6416,14), (6432,113), (6464,165), (6664,589), (6672,433), (6688,147), (6784,31), (6912,410), (7184,547), (7200,25), (7232,382), (7424,113)], [
    (3348360804696,0x7bb80ca49544457877), (36436537619031,0x9312330b0228a2), (68015314082918,882343491515738), (79590044872857,0x7b95597833cc), (44093580592113,317803245872826), (65051894849536,0x848263bc935a), (72198685860676,287960159863), (57992088331294,151043075), (42072880524170,12912257), (90252883703808,2240)]),
  ([10, 160, 576, 4292, 5154], [
    (5192,59), (5200,967), (5256,363), (5264,119), (5380,107), (5384,220), (5392,309), (5440,414), (6184,173), (6192,235), (6216,634), (6224,31), (6280,135), (6288,55), (6408,465), (6416,155), (6432,62), (6464,15), (6664,318), (6672,573), (6688,31), (6784,93), (6912,302), (7176,7), (7184,29), (7232,246), (7296,411), (7424,361)], [
    (50397762969785,0x4aa2503939a733844a380), (0x60118b4c213d,0x5b5a18aa66c691382abb), (22823591351412,0x5752c3cc4b60a047977), (0x9a4644b1bf5,0x36631aa9c3bb9a9a7ab0), (19042905818003,0xa6469c3c639796a4), (92606765065163,0xc3c4ac0a99b1740), (85513573482977,0xaa7cc077605), (9474239126855,23665862213), (49107912693833,15206794438), (29876667800830,300)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok22 : Proved group22 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group24 : List Case := [
  ([10, 160, 576, 4296, 4656], [
    (4738,8155), (4740,3959), (4866,1991), (4868,299643), (4872,195117), (5132,89147), (5138,127), (5140,403094), (5154,12062), (5156,10595), (5160,73395), (5186,25085), (5188,71565), (5200,616134), (5250,409853), (5252,37739), (5264,109005), (5378,662442), (5380,18285), (5384,264131), (5392,40364), (5408,38238), (5440,10718), (6184,447), (6224,7463), (6288,12213), (6408,323821), (6416,78678), (6432,216312), (6464,11643), (6664,88499), (6784,639), (6912,88787), (7176,100949), (7184,345390), (7200,144491), (7232,42673), (7296,734556), (7424,6246)], [
    (48594680515622,0xaa6427b40936cb1b1461750a133), (71026994288937,0xc11a4766b5c3c3740b3740119b), (79534745673913,0x4aa2539a374444b9b755bbbc3), (83760471614636,0xa330b6b148088a6a6777c3a4), (37660852934940,0xcccb513335a29ba00118aa7), (4160420434894,0x5555221608b42a4a30ca1c3b5), (6265168610099,0x984bc2222560077a5ab1983c), (84197504332045,0x1378c4a1b20cc83a2836), (77183012385266,0x751422ba333360a6886c09b), (0xab1e00a194f,0x3a5760b486c3759243a9), (30514059695108,0x2942abcc8083518416249), (0x5e4a8bc85209,0xa0a5a68155548898360), (93027671515235,0x6bb7c1256335807b91), (38163028778343,0x896b279a4365a), (62340656868390,0x94b44cb8768), (84184518373709,17320848304), (84747792299021,0x90937a2c8322), (0xd344e302a5d,162754920), (81642242769461,10693056), (84747792823309,2312)]),
  ([10, 160, 576, 4304, 4418], [
    (4620,73612882), (4626,16945071), (4628,79104491), (4642,13490627), (4644,307842702), (4648,87461797), (4656,9352867), (4738,421822), (4740,45553894), (4744,4972005), (4868,154887794), (4872,137542795), (4880,7475807), (4896,373939), (5132,1951448), (5138,13423709), (5140,8550798), (5154,19113039), (5156,70242661), (5160,306619218), (5168,15835797), (5188,67462958), (5192,134503999), (5250,1615607), (5252,200479), (5256,2953134), (5380,71103029), (5384,23943493), (5392,135734228), (5408,26752376), (6184,24309), (6192,51311131), (6216,3267430), (6280,21691834), (6408,34684217), (6416,5596577), (6432,4901820), (6664,6454398), (6672,2402936), (6688,134591767), (6784,424287), (6912,110628636), (7176,75623574), (7184,271378489), (7200,84441307), (7232,141728713), (7296,1274699), (7424,271764909)], [
    (0x65c236328852,0x4118629776b2b59288a3153a03744), (67391615142921,0xc1022245987b83813483660b44556), (0x62a4ae031ced,0x663a5032721518398bb4779a6b721), (64083565857017,0x3339300549c2747a885a086183bb), (97607654605365,0x6a63717733b267c189246c2a906c), (0xbad93152000,0x88273c61935a040c744c3398ba), (73204141430839,0x3774419b49062cc98aac73b8), (31550331706168,0x77b9bc8a265133900cb522288), (56643280479666,0x499c22a51bb861a3a9b4c188), (75869414645979,0x77c2b50519264bb8804752aa2a), (29779991857251,0x67c1c2239675c7524a18749a81b8), (46491378665721,0x8393700049c2bb77a7a1888436bb5), (40414339270019,0x8a86192431401912ccbb550aa5), (67262496115209,0xc18022929a58555b387134380b6), (88137455773993,0x88888c73341370517b7401cb40), (29866629013048,0x774614b99b259889966002228), (0xb38cac51ba4,0xa145284779989c03ac2b41c), (76126581971879,0x69183832658b8945802c6cc0), (67955803759867,0x68a227c0498a9bc8a085aa0), (91917715380521,0x88134530701b401c040), (0x5d1e24c310b9,0x422739844c58c1a74bb0), (55266186020321,0xaaa3cc780989b955631), (99782908451942,0x3b4cb5856c43a1), (1800754979119,670673670328), (81485797301237,2625322080), (75869414678747,11143292), (0x62b4ae011ced,27436562212), (27124067015497,12340331), (63946126903545,13187)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok24 : Proved group24 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group26 : List Case := [
  ([10, 160, 576, 4364, 7200], [], []),
  ([10, 160, 576, 4372, 4744], [
    (4866,6511), (4896,255), (5132,140247), (5138,22245), (5154,37817), (5156,63897), (5160,84698), (5168,43734), (5186,29422), (5188,154234), (5192,9525), (5200,6510), (5250,18671), (5252,11693), (5264,75123), (5312,5849), (5378,446), (5384,21878), (5408,17927), (5440,107865), (6184,4439), (6192,5534), (6216,80685), (6224,148972), (6288,71382), (6336,80675), (6408,36326), (6432,133557), (6464,191), (6672,19515), (6688,4973), (6912,8799), (7176,165771), (7184,2965), (7200,140842), (7232,42075), (7296,17175), (7424,6385)], [
    (70720034591844,0x621c277935bb56a0c401aab3bc), (72362040100154,0x206cb57b758c944a2b18a9110), (53077433078325,0xa630c3351c2077589125462a2), (96989391479608,0x7b7513a42bc25359cc88099), (0xa3d62905cb4,0xab1168668353aa3c3398727c), (79293171573731,0x60cc193411663c3978a0948), (61896185437120,0xa6343980790306b45919b6), (18385864008996,0x4912089c74a6038ccc373), (40687787247996,0xb43c581487c26150228897), (49247642199670,0xb9b9438165c4459501), (46954744128664,0x587060c19cca6a96), (0x65ac34533e7e,0x661957a53c1c2a7), (6825017166294,0x275857ca44448b09), (0x611942c398a9,714999490290096), (84775508198385,0xa543729033b), (38706460918886,53955515), (46954744128664,1091939), (66642396355573,6699841)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok26 : Proved group26 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group28 : List Case := [
  ([10, 160, 576, 4386, 5160], [
    (5186,727), (5188,245), (5200,427), (5250,63), (5252,188), (5264,595), (5312,47), (5380,126), (5392,453), (5440,462), (6192,47), (6216,55), (6224,119), (6280,621), (6288,350), (6336,31), (6408,217), (6416,122), (6464,77), (6664,31), (6672,171), (6688,119), (6784,151), (6912,357), (7184,315), (7232,427), (7296,462), (7424,562)], [
    (26985987199842,0x70ca53c7c71b7b69cc999), (72832341040088,0xb12180cac8144c05619a2), (82878245122201,0x4935704c800c31c7673b), (33317237336669,0x9802680a8cc046591a), (0x5b58851aa5f0,0x774880a4561586c39), (72135508368952,0x7745b46962b25359b), (45474241361212,0x4965381b067bc33), (19839708436535,8188439677610), (29532237417906,281622204), (32275678417861,36908)]),
  ([10, 160, 576, 4388, 5312], [
    (5378,15), (5384,15), (5392,15), (6184,7), (6192,19), (6216,15), (6224,23), (6280,15), (6288,21), (6408,9), (6416,1), (6464,11), (6664,17), (6672,10), (6688,5), (6784,3), (6912,6), (7176,7), (7184,3), (7200,13), (7424,22)], [
    (42047005432862,0x7671159690c6c64501), (44647888165688,0x7495c4a842b9c62), (44647829461816,0x7b95b39429c62), (47046102953181,47855331639), (64747040551065,619523)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok28 : Proved group28 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group30 : List Case := [
  ([10, 160, 576, 4392, 5392], [
    (6192,3), (6216,1), (6224,3), (6280,1), (6288,3), (6336,3), (6464,3), (6664,2), (6672,1), (6688,1), (6784,1), (6912,1), (7176,1), (7200,3), (7232,3), (7296,3)], [
    (4677413917700,0x534211bca55937c), (4677682336772,22348977468)]),
  ([10, 160, 576, 4418, 4738], [
    (4868,10746), (4872,11961), (4880,1639), (4896,220827), (5132,62074), (5138,148427), (5140,612194), (5154,77215), (5156,152825), (5160,147837), (5168,25675), (5188,103151), (5192,3871), (5200,7382), (5252,3829), (5256,1949), (5264,175653), (5312,99135), (5380,397075), (5384,603373), (5392,383260), (5408,58310), (6184,154797), (6192,224114), (6216,294070), (6224,6831), (6280,53935), (6288,134326), (6336,12785), (6408,4974), (6416,117461), (6432,407315), (6664,11614), (6672,48013), (6688,141918), (6912,8103), (7176,105681), (7184,398284), (7200,101795), (7232,811663), (7296,158058), (7424,132588)], [
    (0x5bb61a51db38,0xcb953b3894a225163cc188019c0), (0x642d398a45db,0x772a010a65cc059b1b612110b47), (3695326088626,0xc993a2a4531abb89c61c4a331), (47637195902342,0x882467532aab9bb95b53a6983), (0x63cad5480a09,0x256a185955607468818431), (72282854677415,0x69b845a58330626bc88c945), (30067006809584,0x7775880a46b1683bb0c8904), (68538069532034,0xa505384a14256643c858441105), (85368447998965,0xa6663b1395c7aa2b07155c), (0x642d39b8c5db,0x71a020ca5c059b126b6110b41), (68380946210029,0x6663a35a71591870bbb794b), (3894817327625,0xc10829599959653874014b8), (5042477433397,0xa2383b56166c718bc2a), (91985748740885,0xbbc27930a5a678a80), (99729352432742,0x33c0b9618b5b065a), (0x6582bca61333,9087083356459), (33252925678715,7019855915832), (0x5d2e002ba4ac,0x3a5168818ab476), (54227366040676,1855590), (97436579857765,1883)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok30 : Proved group30 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group32 : List Case := [
  ([10, 160, 576, 4432, 4752], [
    (4866,503), (4868,25571), (4872,3053), (4896,1467), (5132,9852), (5138,5941), (5140,99899), (5154,17998), (5156,9594), (5160,77121), (5168,343), (5186,923), (5188,127), (5192,1526), (5250,487), (5252,4495), (5256,6970), (5312,10151), (5378,13774), (5380,10742), (5384,1051), (5408,35500), (6184,378), (6192,35031), (6216,7861), (6280,8413), (6336,4221), (6408,7823), (6432,28045), (6664,1949), (6688,747), (6912,445), (7176,745), (7184,303), (7200,4818), (7232,67966), (7296,8859), (7424,3155)], [
    (50373603796464,0xc7750080a4316a666328b080647), (66804832733266,0x4118697bb244b25925a88a5165), (90334868357339,0x728cba35c0595b64bb282010), (59081782115430,0x333ccbc9ab615a5726bb25c8), (54613085929641,0xc828a744755c500221b74008), (31032263617418,0xcc254624734b4ba899b5925), (54605717494584,0x77b9b29ca2256c888030a9), (0x9cc0d484209,0xc108226a55955567b684b87), (45914703258769,0x6677b380a1ca149554a941), (77071581500826,0xacc4118ba32697512), (35852598489687,0x953b040544113736), (66098416539864,7874087974529), (84814063012681,961580056), (8993664378028,713644750026), (0x61810a46517c,1418), (59081782115430,3090), (39154538552309,2165)]),
  ([10, 160, 576, 4866, 5384], [
    (6184,14), (6192,5), (6216,3), (6224,9), (6280,3), (6288,5), (6336,6), (6416,7), (6432,3), (6464,7), (6664,7), (6672,2), (6688,5), (6784,11), (7184,7), (7200,3), (7232,7), (7296,11)], [
    (75438374558709,0x6a06514a3bb9b4c), (0x64195abe18a9,0x8288cb763b4477), (32127206330438,144078652583), (67679316859096,34885)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok32 : Proved group32 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group34 : List Case := [
  ([10, 160, 576, 4880, 5312], [
    (5378,7), (5380,7), (5384,11), (5408,30), (6184,19), (6192,11), (6216,7), (6224,7), (6280,13), (6288,11), (6408,14), (6432,14), (6464,7), (6664,3), (6688,7), (6784,29), (7176,11), (7184,7), (7200,13), (7424,1)], [
    (45843982342968,0x7cc9819a8843c9220), (99256905073205,0xa60bc03816267715), (98187924849614,0x558c1602aa8a3), (6337915143649,396022235159), (39470025090078,451)]),
  ([40, 80, 640, 4234, 4364], [
    (4370,37841845), (4386,42424796), (4400,114391), (4418,117612022), (4626,154188958), (4628,9552366), (4642,134866837), (4644,43461809), (4656,5494045), (4674,16113004), (4676,295580435), (4680,847731), (4866,7558890), (4880,1685875), (4896,575593892), (4928,35313241), (5138,340509069), (5140,14036805), (5154,16934571), (5156,5465726), (5168,137180997), (5186,1653415), (5188,145645749), (5192,405470), (5252,121748814), (5264,2298795), (5280,703134), (5312,28690513), (5378,44282473), (5392,9756466), (5408,82589839), (5440,944323690), (6192,546407375), (6216,158571), (6288,34237213), (6304,310733), (6336,15066275), (6416,157293285), (6432,144476969), (6464,339039796), (6664,63183), (6672,106476257), (6688,91130226), (6720,28029850), (6912,77013305), (7176,124407), (7184,11848922), (7200,312651286), (7232,39914394), (7296,1732947), (7424,40654568)], [
    (29187258884249,0x4a957b54bc03cc3263296285cc3a40a), (31199904501320,0x997854aa64714a430c1429b78995c), (3644775944373,0x427c808074928544cc10986395ab), (89686389480023,0x9093113a80a282175c1174bb0c58), (99757071383010,0x276025c57ba4699623ca38941cc6), (0x623c4c8b547b,0x36ac273900445ca5b58663b4079), (1375300312440,0x3368029617111b7a9455273428cc), (40295560994320,0x1777930258300a33444cb66118972), (21791098789076,0x321bbb0c516443c90407666928531), (73679554511112,0x4a4c99677b171b31a82301332b17a), (2461193147684,0x409762c0b86b8cc69a9314b2073), (77325962399154,0x80c922741b3b93144cc10348655a), (73773043356146,0x4596174233327a72acb6c448725b), (45198899585433,0x41a665744c03cc1639821161cca950a), (3080587496929,0x505a798135c19964c4b03a318), (84974318172575,0x59b47a2640a44236987c6bc1cc0b), (0x644ab42bd8fe,0x692caa8331cb3cac6bb1053996), (0x5cba822dd1e2,0x260c5b776c396617291a981c), (71715960687605,0xa631c3807a104754aab24), (94676920182937,0x94656543c1332285b1c9), (82164911291234,0x20537cba9971231ab9833), (88798015500556,0x18516601c3642424a0), (58516832540961,0x3ca895a3b977b1925), (75564251384821,0x63a38c7a1245ab294), (66305238292086,32107484513), (76784528080434,0xb8094917c465a), (66763169749281,2324052858), (97382970864215,178438203), (40270070320712,479624), (0x623c4c8b057b,1864)])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem ok34 : Proved group34 :=
  verify E19StarOutsideBitPlanMatrix.checkPlans_sound (by decide +kernel)

private def group36 : List Case := [
  ([40, 80, 640, 4272, 4424], [
    (4618,5905205), (4620,72925), (4626,8429757), (4628,353595), (4642,3311), (4644,67287), (4674,94038), (4676,1520761), (4866,1333453), (4868,433065), (4880,34411), (4896,748758), (5130,1006), (5132,23447001), (5138,2304844), (5140,1089310), (5154,21471), (5156,283614), (5186,10032794), (5188,960963), (5250,13817), (5252,31094), (5256,1007), (5312,411115), (5378,69939), (5380,143475), (5392,88757), (5408,16817068), (6280,272295), (6336,2157235), (6416,555567), (6432,2414049), (6664,47051), (6672,138462), (6688,4942958), (6720,39383), (6912,1089117), (7176,1116647), (7184,17055286), (7200,9578279), (7232,4314724), (7296,694200), (7424,549786)], [
    (40526809718328,0xb95615528220c65306ca7aa383a3), (76283736902603,0xc3845555c62a60491b1b1404a086), (0x5dd2cb2091d5,0xaaaa942c7531895494c25027810), (55856155872737,0x2027372904339386844585a301), (72657460244782,0x97c111025a57a5a85b659a070), (30046559751602,0x180c092285bba9411768661884), (2384949652625,0x26738c7b891ca2530c3691b106a), (84493177480439,0x811277c34705254bab6b1110465), (81553048967417,0x33c764c2c4b7bba80a0a07378), (62719427614963,0x330a78594c558046c7908c7b), (22241524372322,0x27220531c19c81593ab9b38), (0x5dd2cb2511d5,0xaa9c2c713192942850710), (0x629a5e40125d,0xb8b2216394767911616b0aa5), (71335936385995,0xc385506219a1a7a964), (2591108082833,0x628b1539c50ca510), (84493177568503,5755420329141526), (18942989486946,0x735a198398c818), (82616990163957,0xc0111c4355a6), (40551103422008,8076068825528), (0x638159d30be3,1807780373), (40525337124408,3059299235), (0x5d11bd62b257,13939), (2384949128337,10443), (84493175907575,438), (5032160310588,1147)]),
  ([40, 80, 640, 4362, 5138], [
    (5156,1239), (5188,463), (5192,885), (5252,121), (5256,31), (5280,215), (5312,238), (5380,567), (5408,187), (5440,237), (6192,62), (6216,219), (6280,111), (6288,119), (6304,1070), (6336,814), (6416,669), (6432,267), (6464,117), (6664,31), (6672,175), (6688,602), (6720,1401), (6912,230), (7176,107), (7200,436), (7232,714), (7296,213), (7424,29)], [
    (20996485225458,0x45a9b12048a2333776881), (27681472793891,0xbb91146c68c01842a127), (49259757188577,0x233277525388068030419), (89241272779939,0x3bb011a63c6c81752102), (0xcb9a984c3f5,0xa508118b54c7a8b8b8), (0x64a38ac15a10,0x870b0b5c358446193), (39283929768802,0x2720c43aa19960995), (0x652d053a143a,0x60624bc09321b), (0xcb98c04abf5,669876), (0xe43c9dd3443,11641499), (20996887782386,2404)])]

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
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H4_R1_H2_R1_H1_R1.H1 := by
  apply (Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec _).mpr
  change ∀ key ∈ data.map Prod.fst, _
  exact fun x hx => sufficient (allCases x hx)
