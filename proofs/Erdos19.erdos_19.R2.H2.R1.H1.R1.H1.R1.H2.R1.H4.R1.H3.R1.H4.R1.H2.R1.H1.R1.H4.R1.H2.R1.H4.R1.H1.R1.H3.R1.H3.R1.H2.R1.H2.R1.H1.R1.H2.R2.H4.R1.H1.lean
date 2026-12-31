import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1

-- Step Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R2.H4.R1
-- Credit: @huurou
-- H1 := ∀ i : Fin 55, C00NineProof_NinePotentialEnumerate.checkWindow 3 0 i.val 1 = true

open private C00NineProof_NormalizedCertificate.Block C00NineProof_NormalizedCertificate.Block.vertices C00NineProof_NormalizedCertificate.Block.edges C00NineProof_NormalizedCertificate.block C00NineProof_NormalizedCertificate.disjoint C00NineProof_NormalizedCertificate.unionEdges
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NormalizedCertificate (Block block disjoint unionEdges)
open private C00NineProof_EightQuadFourCheck.pairs C00NineProof_EightQuadFourCheck.edgeMask C00NineProof_EightQuadFourCheck.incident C00NineProof_EightQuadFourCheck.pairDegree C00NineProof_EightQuadFourCheck.blockDegree C00NineProof_EightQuadFourCheck.prunePairs
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_EightQuadFourCheck (pairs edgeMask incident pairDegree blockDegree prunePairs)
open private C00NineProof_EightPairPruning.pairGraph
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_EightPairPruning (pairGraph)
open private C00NineProof_GmpAccel.p2 C00NineProof_GmpAccel.p16 C00NineProof_GmpAccel.maskAt C00NineProof_GmpAccel.mkEdgePre C00NineProof_GmpAccel.gmpGreedyPre C00NineProof_GmpAccel.gmpTryPre C00NineProof_GmpAccel.degOf C00NineProof_GmpAccel.degOf_add_p16 C00NineProof_GmpAccel.sqSumGmp C00NineProof_GmpAccel.sqSumGmp_eq
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_GmpAccel (p2 p16 maskAt mkEdgePre gmpGreedyPre gmpTryPre degOf degOf_add_p16 sqSumGmp sqSumGmp_eq)
open private C00NineProof_EightPotentialEnumerate.triplesWithX
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_EightPotentialEnumerate (triplesWithX)
open private C00NineProof_NineNormalizedCase.smallRows
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NineNormalizedCase (smallRows)
open private C00NineProof_NinePotentialEnumerate.checkGraph C00NineProof_NinePotentialEnumerate.checkLayout C00NineProof_NinePotentialEnumerate.checkWindow C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.disjMaskFast_eq C00NineProof_NinePotentialEnumerate.unionEdges_append_two
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkGraph checkLayout checkWindow allRawCores disjMaskFast_eq unionEdges_append_two)
open C00NineProof_GmpAccel (bit_zero_iff_testBit bit_add_p2 or_eq_add_of_disjoint pairGraphFast_eq)

-- 1ビットに1配置を対応させる。各ビットを取り出した結果と親の判定との一致を以下で示す。
namespace Cert19

private abbrev W := List Nat
private abbrev Mat := List W
private abbrev E := Nat × Nat
private abbrev Graph := List (E × Nat)

-- 各桁を、同じ桁が1になっている配置全体の集合として保持する。
private def inc : W → Nat → W
  | [], c => [c]
  | x :: xs, c => (x ^^^ c) :: inc xs (x &&& c)

private def plus : W → W → Nat → W
  | [], ys, c => inc ys c
  | x :: xs, [], c => inc (x :: xs) c
  | x :: xs, y :: ys, c =>
    let xy := x ^^^ y
    (xy ^^^ c) :: plus xs ys ((x &&& y) ||| (xy &&& c))

private def times (xs : W) : W → W
  | [] => []
  | y :: ys => plus (xs.map (· &&& y)) (0 :: times xs ys) 0

private def ge : W → Nat → Nat → Nat
  | [], k, c => if k == 0 then c else 0
  | x :: xs, k, c => ge xs (k / 2) (if k % 2 == 0 then x ||| c else x &&& c)

private def countMarks : List Nat → W
  | [] => []
  | m :: ms => (inc (countMarks ms) m).take 7

private def atV (v : W) (k : Nat) : Nat := v.getD k 0

private def marks (g : Graph) (u : Nat) : W :=
  (g.filter (fun e => incident u e.1)).map Prod.snd

private def stepV (one : Nat) (blocks : Mat) (g : Graph) : Graph :=
  let tot := (List.range 12).map fun u => countMarks ((blocks.map (fun v => atV v u)) ++ marks g u)
  g.map fun (e,a) => (e,a &&& ge (plus (tot.getD e.1 []) (tot.getD e.2 []) 0) 14 one)

private def pruneV (one : Nat) (blocks : Mat) : Nat → Graph → Graph
  | 0,g => g
  | n+1,g =>
    let p := stepV one blocks g
    if p == g then g else pruneV one blocks n p

-- 色を付けられる最初の行を、全配置で同時に選ぶ。
private def assignV (e : E) : Mat → Nat → Mat × Nat
  | [], a => ([], a)
  | m :: ms, a =>
    let u := atV m e.1
    let v := atV m e.2
    let chosen := a &&& u &&& v
    let r := assignV e ms (a ^^^ chosen)
    (((m.set e.1 (u ^^^ chosen)).set e.2 (v ^^^ chosen)) :: r.1, r.2)

private def greedyV : Graph → Mat → Graph
  | [], _ => []
  | (e,a) :: es, rows =>
    let after := assignV e rows a
    (e, after.2) :: greedyV es after.1

private def scoreV (one : Nat) (g : Graph) : Nat :=
  let ds := (List.range 12).map fun u => countMarks (marks g u)
  let overflow := ds.foldr (fun d b => ge d 16 one ||| b) 0
  let sq := ds.map fun d => times (d.take 4) (d.take 4)
  overflow ||| ge (sq.foldr (fun w acc => plus w acc 0) []) 90 one

private def ones (k : Nat) : Nat := 2^k - 1

private def tiled (width x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (tiled width x k <<< width) ||| x

private def stripe (width : Nat) (f : Block → Bool) : List Block → Nat
  | [] => 0
  | x :: xs => (stripe width f xs <<< width) ||| (if f x then ones width else 0)

private def txBits (ts es : List Block) (f : Block → Bool) : Nat := stripe es.length f ts

private def exBits (ts es : List Block) (f : Block → Bool) : Nat :=
  tiled es.length (stripe 1 f es) ts.length

private def wide (n x : Nat) : Nat := tiled (7*n) (tiled n (x % 2^n) 7) 7

private def chooseI (n i : Nat) : Nat := ones (7*n) <<< (i*(7*n))

private def chooseJ (n j : Nat) : Nat := tiled (7*n) (ones n <<< (j*n)) 7

private def staticMask (one : Nat) (m : Nat) : W :=
  (List.range 12).map fun i => if m.testBit i then one else 0

private def intersects (a b : W) : Nat :=
  (List.range 12).foldr (fun k m => (atV a k &&& atV b k) ||| m) 0

private def rowClash (n : Nat) (base : Mat) (tx ex : W) (k : Nat) : Nat :=
  let v := base.getD k []
  let a := chooseI n k
  let b := chooseJ n k
  (a &&& b) ||| (a &&& wide n (intersects v tx)) ||| (b &&& wide n (intersects v ex))

private def freeV (n : Nat) (base : Mat) (tx ex : W) (k : Nat) : W :=
  let v := base.getD k []
  let a := chooseI n k
  let b := chooseJ n k
  let full := ones (49*n)
  (List.range 12).map fun u =>
    full ^^^ (wide n (atV v u) ||| (a &&& wide n (atV tx u)) ||| (b &&& wide n (atV ex u)))

private def freeEdges (mask : Nat) (ts es : List Block) : Graph :=
  let n := ts.length * es.length
  pairs.map fun e =>
    let f := fun b : Block => !(disjoint (edgeMask e) (Block.edges b))
    (e, if disjoint (edgeMask e) mask then ones n ^^^ (txBits ts es f ||| exBits ts es f) else 0)

private def extraClash (ts es : List Block) : Nat :=
  pairs.foldr (fun e m =>
    let f := fun b : Block => !(disjoint (edgeMask e) (Block.edges b))
    (txBits ts es f &&& exBits ts es f) ||| m) 0

private def verifyCore (base : List Block) (mask : Nat) (ts es : List Block) : Bool :=
  let n := ts.length * es.length
  let one := ones n
  let full := ones (49*n)
  let tx := (List.range 12).map fun k => txBits ts es (fun b => (Block.vertices b).testBit k)
  let ex := (List.range 12).map fun k => exBits ts es (fun b => (Block.vertices b).testBit k)
  let bs := base.map (fun b => staticMask one (Block.vertices b))
  let ps := pruneV one (bs ++ [tx,ex]) 66 (freeEdges mask ts es)
  let sorted := (ps.filter (fun e => e.1.2 == 11) ++ ps.filter (fun e => e.1.2 != 11)).map (fun e => (e.1,wide n e.2))
  let valid := full ^^^ ((List.range 7).foldr (fun k m => rowClash n bs tx ex k ||| m) (wide n (extraClash ts es)))
  let rows := (List.range 7).map (freeV n bs tx ex)
  let bad := valid &&& scoreV full (greedyV sorted rows)
  bad == 0 || (bad &&& scoreV full (greedyV sorted (rows.drop 3 ++ rows.take 3))) == 0

private def verifyRows (bs : List (List Nat)) : Bool :=
  let base := bs.map block
  match unionEdges base with
  | none => true
  | some mask =>
    let keep := fun b : Block => disjoint mask (Block.edges b)
    verifyCore base mask ((triplesWithX.map block).filter keep) ((smallRows.map block).filter keep)

-- ある一つのビット位置を取り出すと、その配置に対する通常の自然数演算に戻る。
private def val (i : Nat) : W → Nat
  | [] => 0
  | x :: xs => (x.testBit i).toNat + 2 * val i xs

private def marked (i : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x.testBit i).toNat + marked i xs

private theorem inc_val (i : Nat) (xs : W) (c : Nat) :
    val i (inc xs c) = val i xs + (c.testBit i).toNat := by
  induction xs generalizing c with
  | nil => simp [inc,val]
  | cons x xs ih =>
    simp only [inc, val, ih, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit i <;> cases c.testBit i <;> simp <;> omega

private theorem plus_val (i : Nat) (xs ys : W) (c : Nat) :
    val i (plus xs ys c) = val i xs + val i ys + (c.testBit i).toNat := by
  induction xs generalizing ys c with
  | nil => simp [plus,val,inc_val]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,inc_val,val]
    | cons y ys =>
      simp only [plus, val, ih, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
      cases x.testBit i <;> cases y.testBit i <;> cases c.testBit i <;> simp <;> omega

private theorem val_and (i : Nat) (xs : W) (y : Nat) :
    val i (xs.map (· &&& y)) = val i xs * (y.testBit i).toNat := by
  induction xs with
  | nil => simp [val]
  | cons x xs ih =>
    rw [List.map_cons, val, val, Nat.testBit_and, ih]
    cases y.testBit i <;> simp

private theorem times_val (i : Nat) (xs ys : W) :
    val i (times xs ys) = val i xs * val i ys := by
  induction ys with
  | nil => simp [times,val]
  | cons y ys ih =>
    rw [times, plus_val, val_and, val, val, ih]
    simp [Nat.mul_add, Nat.mul_left_comm (val i xs) 2]

private theorem take_val (i : Nat) (xs : W) (n : Nat) (h : val i xs < 2^n) :
    val i (xs.take n) = val i xs := by
  induction n generalizing xs with
  | zero =>
    simp at h
    simp [val, h]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons, val, val]
      rw [val, Nat.pow_succ] at h
      rw [ih xs (by omega)]

private theorem marked_le (i : Nat) (xs : W) : marked i xs ≤ xs.length := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih => cases h : x.testBit i <;> simp [marked,h] <;> omega

private theorem count_val (i : Nat) (xs : W) (h : xs.length < 128) :
    val i (countMarks xs) = marked i xs := by
  induction xs with
  | nil => simp [countMarks, marked,val]
  | cons x xs ih =>
    have he := ih (by simp at h; omega)
    have hv : val i (inc (countMarks xs) x) = marked i (x :: xs) := by
      rw [inc_val, he, marked, Nat.add_comm]
    rw [countMarks, take_val, hv]
    rw [hv]
    exact Nat.lt_of_le_of_lt (marked_le _ _) h

private theorem ge_val (i : Nat) (xs : W) (k c : Nat) :
    (ge xs k c).testBit i = true ↔ k < val i xs ∨ k = val i xs ∧ c.testBit i = true := by
  induction xs generalizing k c with
  | nil =>
    by_cases h : k = 0 <;> simp [ge,val,h]
  | cons x xs ih =>
    rw [ge, ih, val]
    by_cases hk : k % 2 = 0
    · simp only [if_pos (beq_iff_eq.mpr hk), Nat.testBit_or]
      cases x.testBit i <;> cases c.testBit i <;> simp <;> omega
    · simp only [if_neg (mt beq_iff_eq.mp hk), Nat.testBit_and]
      cases x.testBit i <;> cases c.testBit i <;> simp <;> omega

private theorem ge_one (i one : Nat) (ho : one.testBit i = true) (xs : W) (k : Nat) :
    (ge xs k one).testBit i = true ↔ k ≤ val i xs := by
  simp [ge_val, ho]
  omega

private theorem valsum (i : Nat) (ws : List W) :
    val i (ws.foldr (fun w acc => plus w acc 0) []) = (ws.map (val i)).sum := by
  induction ws with
  | nil => simp [val]
  | cons x xs ih => simp [List.foldr, plus_val, ih]

-- 配置ごとに有効な辺だけを読み出し、次数とその平方和を検査する。
private def view (i : Nat) : Graph → List E
  | [] => []
  | (e,m) :: xs => if m.testBit i then e :: view i xs else view i xs

private theorem marks_val (i : Nat) (g : Graph) (u : Nat) :
    marked i (marks g u) = pairDegree (view i g) u := by
  induction g with
  | nil => simp [marks,marked,pairDegree,view]
  | cons em xs ih =>
    obtain ⟨e,m⟩ := em
    unfold marks pairDegree at *
    cases h : m.testBit i <;> cases he : incident u e <;>
      simp [view, h, he, marked, ih, Nat.add_comm]

private theorem marks_length (g : Graph) (u : Nat) :
    (marks g u).length ≤ g.length := by
  unfold marks
  simp only [List.length_map]
  exact List.length_filter_le _ _

private theorem score_low (i one : Nat) (ho : one.testBit i = true)
    (ds : List W) (h : (ds.foldr (fun d b => ge d 16 one ||| b) 0).testBit i = false) :
    ∀ d ∈ ds, val i d < 16 := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_false_iff] at h
    intro d hd
    rcases List.mem_cons.mp hd with he | hm
    · subst d
      have nh := (ge_one i one ho x 16)
      apply Nat.lt_of_not_ge
      intro hh
      exact Bool.false_ne_true (h.1.symm.trans (nh.mpr hh))
    · exact ih h.2 d hm

private theorem score_spec (i one : Nat) (ho : one.testBit i = true)
    (g : Graph) (hg : g.length < 128) (h : (scoreV one g).testBit i = false) :
    (∀ v < 12, pairDegree (view i g) v < 16) ∧
    ((List.range 12).map (fun v => pairDegree (view i g) v * pairDegree (view i g) v)).sum < 90 := by
  let ds := (List.range 12).map fun u => countMarks (marks g u)
  let sq := ds.map fun d => times (d.take 4) (d.take 4)
  change ((ds.foldr (fun d b => ge d 16 one ||| b) 0) |||
     ge (sq.foldr (fun w acc => plus w acc 0) []) 90 one).testBit i = false at h
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at h
  have low := score_low i one ho ds h.1
  have ev (v : Nat) : val i (countMarks (marks g v)) = pairDegree (view i g) v :=
    (count_val _ _ (Nat.lt_of_le_of_lt (marks_length g v) hg)).trans (marks_val i g v)
  have small : ∀ v < 12, pairDegree (view i g) v < 16 := by
    intro v hv
    rw [← ev]
    exact low _ (List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩)
  refine ⟨small,?_⟩
  have hlt : val i (sq.foldr (fun w acc => plus w acc 0) []) < 90 := by
    apply Nat.lt_of_not_ge
    intro hh
    exact Bool.false_ne_true (h.2.symm.trans ((ge_one i one ho _ _).mpr hh))
  rw [valsum] at hlt
  have hs : sq.map (val i) = (List.range 12).map
      (fun v => pairDegree (view i g) v * pairDegree (view i g) v) := by
    unfold sq ds
    simp only [List.map_map]
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply, times_val]
    rw [take_val, ev]
    rw [ev]
    exact small v (List.mem_range.mp hv)
  rwa [hs] at hlt

private def weight : List E → Nat
  | [] => 0
  | e :: es => (p16 e.1 + p16 e.2) + weight es

private def goodEnds (es : List E) : Prop :=
  ∀ e ∈ es, e.1 < 12 ∧ e.2 < 12 ∧ e.1 < e.2

private theorem weight_digit (es : List E) (h : goodEnds es) (small : ∀ v < 12, pairDegree es v < 16)
    (v : Nat) (hv : v < 12) : degOf (weight es) v = pairDegree es v := by
  induction es generalizing v with
  | nil => simp [weight,degOf,pairDegree]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,hab⟩ := h (a,b) (by simp)
    change a < 12 at ha
    change b < 12 at hb
    change a < b at hab
    have ne : b ≠ a := Nat.ne_of_gt hab
    have hd (w : Nat) :
        pairDegree ((a,b) :: es) w = pairDegree es w + (if w = a then 1 else 0) +
          (if w = b then 1 else 0) := by
      unfold pairDegree
      by_cases hw : w = a
      · subst w
        simp [incident,Ne.symm ne]
      by_cases hw' : w = b
      · subst w
        simp [incident,ne]
      simp [incident,hw,hw',Ne.symm hw,Ne.symm hw']
    have hs (w : Nat) (hw : w < 12) := small w hw
    simp only [hd] at hs
    have tl := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      (fun w hw => by have := hs w hw; omega)
    have da : degOf (weight es) a < 15 := by
      rw [tl a ha]
      have hsa := hs a ha
      simp only [if_true] at hsa
      omega
    have db : degOf (weight es + p16 a) b < 15 := by
      rw [degOf_add_p16 ha hb da, tl b hb, if_neg ne]
      have hsb := hs b hb
      simp only [if_true] at hsb
      omega
    rw [weight, Nat.add_comm, ← Nat.add_assoc, degOf_add_p16 hb hv db, degOf_add_p16 ha hv da,
      tl v hv,hd]

private theorem score_eq (es : List E) (h : goodEnds es)
    (small : ∀ v < 12, pairDegree es v < 16) :
    sqSumGmp (weight es) =
      ((List.range 12).map fun v => pairDegree es v * pairDegree es v).sum := by
  rw [sqSumGmp_eq]
  congr 1
  apply List.map_congr_left
  intro v hv
  simp only [weight_digit es h small v (List.mem_range.mp hv)]

private theorem score_ok (i one : Nat) (ho : one.testBit i = true)
    (g : Graph) (hg : g.length < 128) (he : goodEnds (view i g))
    (h : (scoreV one g).testBit i = false) :
    sqSumGmp (weight (view i g)) < 90 := by
  have hh := score_spec i one ho g hg h
  rw [score_eq _ he hh.1]
  exact hh.2

-- 12頂点の次数を計算し、親の判定と同じ条件で辺を除去する。
private theorem one_bit (n k : Nat) :
    (n &&& (1 <<< k) != 0) = n.testBit k := by
  suffices (n &&& (1 <<< k) = 0) ↔ n.testBit k = false by
    cases h : n.testBit k <;> simp [h] at this ⊢ <;> exact this
  rw [Nat.one_shiftLeft]
  constructor
  · intro h
    have hh := congrArg (fun m : Nat => m.testBit k) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro w
    by_cases hw : k = w
    · subst w
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,hw]

private theorem get_map_range {α : Type} (f : Nat → α) (x : α) {k n : Nat} (hk : k < n) :
    ((List.range n).map f).getD k x = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem at_map_range (f : Nat → Nat) {k : Nat} (hk : k < 12) :
    atV ((List.range 12).map f) k = f k :=
  get_map_range f _ hk

private theorem marked_app (i : Nat) (a b : W) :
    marked i (a ++ b) = marked i a + marked i b := by
  induction a with
  | nil => simp [marked]
  | cons x xs ih => simp [marked,ih,Nat.add_assoc]

private def matchBlocks (i : Nat) (bs : Mat) (core : List Block) : Prop :=
  bs.length = core.length ∧
  ∀ v < 12, marked i (bs.map (fun r => atV r v)) = blockDegree core v

private theorem block_cons (i : Nat) {bs : Mat} {core : List Block}
    {r : W} {b : Block} (h : ∀ v < 12, (atV r v).testBit i = (Block.vertices b).testBit v)
    (t : matchBlocks i bs core) : matchBlocks i (r :: bs) (b :: core) := by
  refine ⟨by simp [t.1], ?_⟩
  intro v hv
  rw [List.map_cons, marked, h v hv, t.2 v hv]
  unfold blockDegree
  rw [List.filter_cons,one_bit]
  cases (Block.vertices b).testBit v <;> simp [Nat.add_comm]

private theorem view_good (i : Nat) (g : Graph) (h : goodEnds (g.map Prod.fst)) :
    goodEnds (view i g) := by
  induction g with
  | nil => simp [goodEnds,view]
  | cons em es ih =>
    obtain ⟨e,m⟩ := em
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hm : m.testBit i
    · simpa [view,hm] using ht
    · simp only [view,hm,if_true]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h x (by simp)
      · exact ht x hx

private theorem view_step_filter (i : Nat) (g : Graph) (mask : E → Nat) (test : E → Bool)
    (h : ∀ e ∈ g.map Prod.fst, (mask e).testBit i = test e) :
    view i (g.map (fun (e,a) => (e, a &&& mask e))) = (view i g).filter test := by
  induction g with
  | nil => simp [view]
  | cons em es ih =>
    obtain ⟨e,m⟩ := em
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he := h e (by simp)
    rw [List.map_cons,view,view,Nat.testBit_and,he,ht]
    cases m.testBit i <;> cases he' : test e <;> simp [he']

private def retained (core : List Block) (ps : List E) : List E :=
  let degrees := (List.range 12).map (fun v => pairDegree ps v + blockDegree core v) |>.toArray
  ps.filter fun (u,v) => 14 ≤ degrees[u]! + degrees[v]!

private theorem get_degs (core : List Block) (ps : List E) (v : Nat) (hv : v < 12) :
    ((List.range 12).map (fun w => pairDegree ps w + blockDegree core w)).toArray[v]! =
    pairDegree ps v + blockDegree core v := by
  rw [getElem!_pos _ _ (by simp [hv])]
  simp

private theorem view_step (i one : Nat) (ho : one.testBit i = true)
    {bs : Mat} {core : List Block} (hc : matchBlocks i bs core) (hl : core.length = 9)
    (g : Graph) (hg : g.map Prod.fst = pairs) :
    view i (stepV one bs g) = retained core (view i g) := by
  have len : g.length = 66 := by
    rw [← List.length_map (f := Prod.fst),hg]
    decide
  have hev (v : Nat) : v < 12 →
      val i (countMarks (bs.map (fun r => atV r v) ++ marks g v)) =
        pairDegree (view i g) v + blockDegree core v := by
    intro hv
    rw [count_val, marked_app, hc.2 v hv, marks_val, Nat.add_comm]
    rw [List.length_append, List.length_map, hc.1, hl]
    have := marks_length g v
    omega
  let tot := (List.range 12).map fun v => countMarks (bs.map (fun r => atV r v) ++ marks g v)
  let ds := ((List.range 12).map fun v => pairDegree (view i g) v + blockDegree core v).toArray
  refine view_step_filter i g (fun e => ge (plus (tot.getD e.1 []) (tot.getD e.2 []) 0) 14 one)
    (fun e => decide (14 ≤ ds[e.1]! + ds[e.2]!)) ?_
  intro e he
  rw [hg] at he
  obtain ⟨ha,hb,_⟩ := (show goodEnds pairs from by
    unfold goodEnds
    decide +kernel) e he
  unfold tot ds
  rw [get_map_range _ _ ha, get_map_range _ _ hb,get_degs _ _ _ ha,get_degs _ _ _ hb]
  apply Bool.eq_iff_iff.mpr
  rw [ge_one i one ho, plus_val, hev e.1 ha, hev e.2 hb]
  simp

private theorem step_shape (one : Nat) (bs : Mat) (g : Graph) :
    (stepV one bs g).map Prod.fst = g.map Prod.fst := by
  simp [stepV, List.map_map,Function.comp_def]

private theorem prune_succ (core : List Block) (n : Nat) (ps : List E) :
    prunePairs core (n+1) ps = prunePairs core n (retained core ps) := by
  have stable (h : (retained core ps).length = ps.length) : retained core ps = ps :=
    List.Sublist.eq_of_length List.filter_sublist h
  change (if (retained core ps).length = ps.length then ps else
    prunePairs core n (retained core ps)) = _
  split
  · rename_i h
    rw [stable h]
    cases n with
    | zero => rfl
    | succ n =>
      change ps = if (retained core ps).length = ps.length then ps else _
      rw [if_pos h]
  · rfl

private theorem prune_shape (one : Nat) (bs : Mat) (n : Nat) (g : Graph) :
    (pruneV one bs n g).map Prod.fst = g.map Prod.fst := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [pruneV]
    split
    · rfl
    · rw [ih, step_shape]

private theorem view_prune (i one : Nat) (ho : one.testBit i = true)
    {bs : Mat} {core : List Block} (hc : matchBlocks i bs core) (hl : core.length = 9)
    (n : Nat) (g : Graph) (hg : g.map Prod.fst = pairs) :
    view i (pruneV one bs n g) = prunePairs core n (view i g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have hs := view_step i one ho hc hl g hg
    rw [prune_succ, ← hs, pruneV]
    split
    · rename_i h
      have he := beq_iff_eq.mp h
      rw [he]
      rw [he] at hs
      cases n with
      | zero => rfl
      | succ n =>
        change view i g = if (retained core (view i g)).length = (view i g).length then view i g else _
        rw [← hs,if_pos rfl]
    · exact ih _ ((step_shape one bs g).trans hg)

-- 行のビットが1なら、その配置では対象の頂点をこの行でまだ使っていない。
private def rowRep (i : Nat) (r : W) (m : Nat) : Prop :=
  r.length = 12 ∧ ∀ k < 12, (atV r k).testBit i = !(m.testBit k)

private def rowReps (i : Nat) : Mat → List Nat → Prop
  | [],[] => True
  | r :: rs,m :: ms => rowRep i r m ∧ rowReps i rs ms
  | _,_ => False

private def available (e : E) (m : Nat) : Bool :=
  m / p2 e.1 % 2 == 0 && m / p2 e.2 % 2 == 0

private def pick (e : E) (r : W) (a : Nat) : Nat := a &&& atV r e.1 &&& atV r e.2

private def rowSet (e : E) (r : W) (c : Nat) : W :=
  (r.set e.1 (atV r e.1 ^^^ c)).set e.2 (atV r e.2 ^^^ c)

private theorem pick_spec (e : E) (ha : e.1 < 12) (hb : e.2 < 12)
    (i a : Nat) {r : W} {m : Nat} (hr : rowRep i r m) :
    (pick e r a).testBit i = (a.testBit i && available e m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pick,Nat.testBit_and,hr.2 _ ha,hr.2 _ hb,available,Bool.and_eq_true,
    bit_zero_iff_testBit ha,bit_zero_iff_testBit hb,Bool.not_eq_true']
  exact and_assoc

private theorem get_set (r : W) (x u k : Nat) (hu : u < r.length) :
    atV (r.set u x) k = if u = k then x else atV r k := by
  by_cases he : u = k
  · subst k
    simp [atV,List.getD_eq_getElem?_getD,hu]
  · simp [atV,List.getD_eq_getElem?_getD,he]

private theorem rowSet_bit (e : E) (ha : e.1 < 12) (hb : e.2 < 12)
    (i c k : Nat) {r : W} {m : Nat} (hr : rowRep i r m) (hk : k < 12) :
    (atV (rowSet e r c) k).testBit i =
      (!(m.testBit k) ^^ ((decide (k = e.1) || decide (k = e.2)) && c.testBit i)) := by
  unfold rowSet
  rw [get_set _ _ _ _ (by simp [hr.1,hb]), get_set _ _ _ _ (by rw [hr.1]; exact ha)]
  by_cases h1 : e.2 = k
  · subst k
    simp [Nat.testBit_xor,hr.2 _ hk]
  by_cases h0 : e.1 = k
  · subst k
    simp [h1,Nat.testBit_xor,hr.2 _ hk]
  simp [h0,h1,Ne.symm h0,Ne.symm h1,hr.2 _ hk]

private theorem rowSet_skip (e : E) (ha : e.1 < 12) (hb : e.2 < 12)
    (i c : Nat) {r : W} {m : Nat} (hr : rowRep i r m) (hc : c.testBit i = false) :
    rowRep i (rowSet e r c) m := by
  refine ⟨by simp [rowSet,hr.1], ?_⟩
  intro k hk
  rw [rowSet_bit e ha hb i c k hr hk,hc]
  simp

private theorem rowSet_take (e : E) (ha : e.1 < 12) (hb : e.2 < 12) (hne : e.1 < e.2)
    (i c : Nat) {r : W} {m : Nat} (hr : rowRep i r m)
    (hc : c.testBit i = true) (ok : available e m = true) :
    rowRep i (rowSet e r c) (m + p2 e.1 + p2 e.2) := by
  simp only [available,Bool.and_eq_true,bit_zero_iff_testBit ha,bit_zero_iff_testBit hb] at ok
  have ne := Nat.ne_of_gt hne
  have h2 : (m + p2 e.1).testBit e.2 = false := by
    simp [bit_add_p2 ha ok.1,ok.2,ne]
  refine ⟨by simp [rowSet,hr.1], ?_⟩
  intro k hk
  rw [rowSet_bit e ha hb i c k hr hk,hc,bit_add_p2 hb h2,bit_add_p2 ha ok.1]
  by_cases h0 : k = e.1
  · subst k
    simp [ok.1]
  by_cases h1 : k = e.2
  · subst k
    simp [ok.2]
  simp [h0,h1]

private def assign (e : E) : List Nat → List Nat × Bool
  | [] => ([],true)
  | m :: ms =>
    if available e m then ((m + p2 e.1 + p2 e.2) :: ms,false)
    else (m :: (assign e ms).1,(assign e ms).2)

private theorem no_assign (e : E) (ha : e.1 < 12) (hb : e.2 < 12)
    (i : Nat) (rs : Mat) (ms : List Nat) (hr : rowReps i rs ms)
    (a : Nat) (hn : a.testBit i = false) :
    rowReps i (assignV e rs a).1 ms ∧ (assignV e rs a).2.testBit i = false := by
  induction rs generalizing ms a with
  | nil =>
    cases ms <;> simp_all [rowReps,assignV]
  | cons r rs ih =>
    cases ms with
    | nil => simp [rowReps] at hr
    | cons m ms =>
      rw [rowReps] at hr
      let c := pick e r a
      have hc : c.testBit i = false := by
        rw [show c = pick e r a from rfl,pick_spec e ha hb i a hr.1,hn]
        rfl
      have hs := ih ms hr.2 (a ^^^ c) (by simp [Nat.testBit_xor,hn,hc])
      exact ⟨And.intro (rowSet_skip e ha hb i c hr.1 hc) hs.1,hs.2⟩

private theorem assign_rep (e : E) (ha : e.1 < 12) (hb : e.2 < 12) (hne : e.1 < e.2)
    (i : Nat) (rs : Mat) (ms : List Nat) (hr : rowReps i rs ms)
    (a : Nat) (hn : a.testBit i = true) :
    rowReps i (assignV e rs a).1 (assign e ms).1 ∧
    (assignV e rs a).2.testBit i = (assign e ms).2 := by
  induction rs generalizing ms a with
  | nil =>
    cases ms <;> simp_all [rowReps,assignV,assign]
  | cons r rs ih =>
    cases ms with
    | nil => simp [rowReps] at hr
    | cons m ms =>
      rw [rowReps] at hr
      let c := pick e r a
      have hc : c.testBit i = available e m := by
        rw [show c = pick e r a from rfl,pick_spec e ha hb i a hr.1,hn,Bool.true_and]
      rw [assign]
      split
      · rename_i h
        have hs := no_assign e ha hb i rs ms hr.2 (a ^^^ c) (by simp [Nat.testBit_xor,hn,hc,h])
        exact ⟨And.intro (rowSet_take e ha hb hne i c hr.1 (hc.trans h) h) hs.1,hs.2⟩
      · rename_i h
        have hs := ih ms hr.2 (a ^^^ c) (by simp [Nat.testBit_xor,hn,hc,h])
        exact ⟨And.intro (rowSet_skip e ha hb i c hr.1 (by simp [hc,h])) hs.1,hs.2⟩

-- 一つの配置に注目すると、辺を先頭から割り当てる処理は親の貪欲法に一致する。
private def greedy : List E → List Nat → Nat → Nat
  | [], _, d => d
  | e :: es, ms, d =>
    greedy es (assign e ms).1 (if (assign e ms).2 then d + (p16 e.1 + p16 e.2) else d)

private theorem greedy_rep (i : Nat) (g : Graph) (hg : goodEnds (g.map Prod.fst))
    (rs : Mat) (ms : List Nat) (hr : rowReps i rs ms) (d : Nat) :
    d + weight (view i (greedyV g rs)) = greedy (view i g) ms d := by
  induction g generalizing rs ms d with
  | nil => simp [greedy,greedyV,view,weight]
  | cons em g ih =>
    obtain ⟨e,a⟩ := em
    obtain ⟨ha,hb,hne⟩ := hg e (by simp)
    have tl := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    cases hn : a.testBit i with
    | false =>
      have hs := no_assign e ha hb i rs ms hr a hn
      simpa only [greedyV,view,hs.2,hn,Bool.false_eq_true,if_false] using tl _ ms hs.1 d
    | true =>
      have hs := assign_rep e ha hb hne i rs ms hr a hn
      rw [greedyV,view,view,hn,if_pos rfl,greedy,hs.2]
      cases hm : (assign e ms).2
      · exact tl _ _ hs.1 d
      · simp only [if_true, weight, ← Nat.add_assoc]
        exact tl _ _ hs.1 _

private theorem greedy_scalar (es : List E) (m0 m1 m2 m3 m4 m5 m6 d : Nat) :
    greedy es [m0,m1,m2,m3,m4,m5,m6] d =
      gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 d (es.map mkEdgePre) := by
  induction es generalizing m0 m1 m2 m3 m4 m5 m6 d with
  | nil => rfl
  | cons e es ih =>
    rw [greedy, List.map_cons, mkEdgePre, gmpGreedyPre]
    simp only [← show ∀ m, available e m =
        (m / p2 e.1 % 2 == 0 && m / p2 e.2 % 2 == 0) from fun _ => rfl]
    simp only [assign]
    repeat' first | exact ih _ _ _ _ _ _ _ _ | split

private theorem greedy_shape (g : Graph) (rs : Mat) :
    (greedyV g rs).map Prod.fst = g.map Prod.fst := by
  induction g generalizing rs with
  | nil => rfl
  | cons em g ih =>
    obtain ⟨e,a⟩ := em
    simp only [greedyV,List.map_cons,ih]

private theorem greedy_ok (i one : Nat) (ho : one.testBit i = true) (g : Graph)
    (hg : goodEnds (g.map Prod.fst)) (hl : g.length < 128)
    (rs : Mat) (m0 m1 m2 m3 m4 m5 m6 : Nat) (hr : rowReps i rs [m0,m1,m2,m3,m4,m5,m6])
    (h : (scoreV one (greedyV g rs)).testBit i = false) :
    sqSumGmp (gmpGreedyPre m0 m1 m2 m3 m4 m5 m6 0 ((view i g).map mkEdgePre)) < 90 := by
  have he := greedy_rep i g hg rs _ hr 0
  rw [Nat.zero_add,greedy_scalar] at he
  rw [← he]
  apply score_ok i one ho _ _ _ h
  · rw [← List.length_map (f := Prod.fst),greedy_shape,List.length_map]
    exact hl
  · apply view_good
    rwa [greedy_shape]

private theorem greedy_twice (i full valid : Nat)
    (ho : full.testBit i = true) (hv : valid.testBit i = true)
    (g : Graph) (hg : goodEnds (g.map Prod.fst)) (hl : g.length < 128)
    (rs : Mat) (m0 m1 m2 m3 m4 m5 m6 : Nat)
    (hr : rowReps i rs [m0,m1,m2,m3,m4,m5,m6])
    (orig rev : List (Nat × Nat × Nat))
    (h : let bad := valid &&& scoreV full (greedyV g rs)
         (bad == 0 || (bad &&& scoreV full (greedyV g (rs.drop 3 ++ rs.take 3))) == 0) = true) :
    gmpTryPre 90 m0 m1 m2 m3 m4 m5 m6 ((view i g).map mkEdgePre) orig rev = true := by
  have test : (scoreV full (greedyV g rs)).testBit i = false ∨
      (scoreV full (greedyV g (rs.drop 3 ++ rs.take 3))).testBit i = false := by
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h
    · have t := congrArg (fun n : Nat => n.testBit i) h
      left
      simpa [Nat.testBit_and,hv] using t
    · have t := congrArg (fun n : Nat => n.testBit i) h
      simpa only [Nat.testBit_and,hv,Bool.true_and,Nat.zero_testBit,Bool.and_eq_false_iff] using t
  have rotate : rowReps i (rs.drop 3 ++ rs.take 3) [m3,m4,m5,m6,m0,m1,m2] := by
    rcases rs with _ | ⟨r0,_ | ⟨r1,_ | ⟨r2,_ | ⟨r3,_ | ⟨r4,_ | ⟨r5,_ | ⟨r6,_ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [rowReps] at hr ⊢
    exact ⟨hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2,hr.1,hr.2.1,hr.2.2.1⟩
  simp only [gmpTryPre,Bool.or_eq_true,decide_eq_true_eq]
  rcases test with t | t
  · have h0 := greedy_ok i full ho g hg hl _ _ _ _ _ _ _ _ hr t
    simp [h0]
  · have h1 := greedy_ok i full ho g hg hl _ _ _ _ _ _ _ _ rotate t
    simp [h1]

-- 初めに追加する2個のブロックの組を並べ、彩色時に行の組の分だけ複製する。
private def short (w x : Nat) : Prop := ∀ k, w ≤ k → x.testBit k = false

private theorem tile_short {w x : Nat} (hx : short w x) (a : Nat) :
    short (a*w) (tiled w x a) := by
  induction a with
  | zero => simp [short,tiled]
  | succ a ih =>
    intro k hk
    rw [Nat.succ_mul] at hk
    rw [tiled,Nat.testBit_or,Nat.testBit_shiftLeft,hx k (by omega),ih _ (by omega)]
    simp

private theorem tile_at {w x : Nat} (hx : short w x) {a b n : Nat} (ha : a < n) (hb : b < w) :
    (tiled w x n).testBit (a*w+b) = x.testBit b := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [tiled,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases a with
    | zero => simp [Nat.not_le_of_lt hb]
    | succ a =>
      rw [Nat.succ_mul, hx _ (by omega), show a*w+w+b-w = a*w+b by omega,
        ih (by omega), decide_eq_true (by omega : a*w+w+b ≥ w)]
      simp

private theorem ones_at (w k : Nat) : (ones w).testBit k = decide (k < w) :=
  Nat.testBit_two_pow_sub_one _ _

private theorem stripe_short (w : Nat) (f : Block → Bool) (xs : List Block) :
    short (xs.length*w) (stripe w f xs) := by
  induction xs with
  | nil => simp [short,stripe]
  | cons x xs ih =>
    intro k hk
    rw [List.length_cons,Nat.succ_mul] at hk
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ (by omega)]
    cases f x <;> simp [ones_at,show ¬ k < w from by omega]

private theorem stripe_at (w : Nat) (f : Block → Bool) (xs : List Block)
    {a b : Nat} (ha : a < xs.length) (hb : b < w) :
    (stripe w f xs).testBit (a*w+b) = f xs[a] := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    rw [stripe,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases a with
    | zero => cases h : f x <;> simp_all [Nat.not_le_of_lt hb,ones_at]
    | succ a =>
      rw [List.getElem_cons_succ,Nat.succ_mul,show a*w+w+b-w = a*w+b by omega,
        ih (by simp at ha; exact ha),decide_eq_true (by omega : a*w+w+b ≥ w)]
      cases f x <;> simp [ones_at,show ¬ a*w+w+b < w from by omega]

private theorem tx_at (ts es : List Block) (f : Block → Bool)
    {t e : Nat} (ht : t < ts.length) (he : e < es.length) :
    (txBits ts es f).testBit (t*es.length+e) = f ts[t] :=
  stripe_at es.length f ts ht he

private theorem ex_at (ts es : List Block) (f : Block → Bool)
    {t e : Nat} (ht : t < ts.length) (he : e < es.length) :
    (exBits ts es f).testBit (t*es.length+e) = f es[e] := by
  have hs : short es.length (stripe 1 f es) := by simpa using stripe_short 1 f es
  rw [exBits,tile_at hs ht he]
  simpa using stripe_at 1 f es he (show 0 < 1 by decide)

private theorem block_lt {a b n w : Nat} (ha : a < n) (hb : b < w) :
    a*w + b < n*w := by
  have h := Nat.mul_le_mul_right w ha
  rw [Nat.succ_mul] at h
  omega

private theorem shifted_at {a k b w : Nat} (hb : b < w) :
    (ones w <<< (k*w)).testBit (a*w+b) = (k == a) := by
  rw [Nat.testBit_shiftLeft,ones_at]
  by_cases h : k = a
  · subst k
    simp [hb]
  rcases Nat.lt_or_gt_of_ne h with lt | gt
  · have ht := Nat.mul_le_mul_right w lt
    rw [Nat.succ_mul] at ht
    simp [h,show ¬ a*w+b-k*w < w from by omega]
  · have ht := block_lt gt hb
    simp [h,Nat.not_le_of_lt ht]

private theorem shifted_short {w k : Nat} (hk : k < 7) :
    short (7*w) (ones w <<< (k*w)) := by
  intro x hx
  have ht := Nat.mul_le_mul_right w hk
  rw [Nat.succ_mul] at ht
  rw [Nat.testBit_shiftLeft,ones_at]
  simp [show ¬ x-k*w < w from by omega]

private def lane (n r i j : Nat) : Nat := i*(7*n)+(j*n+r)

private theorem lane_lt {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) :
    lane n r i j < 49*n := by
  have he : 49*n = 7*(7*n) := by omega
  rw [he]
  exact block_lt hi (block_lt hj hr)

private theorem wide_at {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) (x : Nat) :
    (wide n x).testBit (lane n r i j) = x.testBit r := by
  have hs : short n (x % 2^n) := by
    intro k hk
    simp [Nat.testBit_mod_two_pow,Nat.not_lt_of_ge hk]
  rw [wide,lane,tile_at (tile_short hs 7) hi (block_lt hj hr),tile_at hs hj hr]
  simp [Nat.testBit_mod_two_pow,hr]

private theorem chooseI_at {n r i j : Nat} (hr : r < n) (hj : j < 7) (k : Nat) :
    (chooseI n k).testBit (lane n r i j) = (k == i) :=
  shifted_at (block_lt hj hr)

private theorem chooseJ_at {n r i j k : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) (hk : k < 7) :
    (chooseJ n k).testBit (lane n r i j) = (k == j) := by
  rw [chooseJ,lane,tile_at (shifted_short hk) hi (block_lt hj hr),shifted_at hr]

private theorem disjoint_bits {a b : Nat} (h : disjoint a b = true) (k : Nat) :
    (a.testBit k && b.testBit k) = false := by
  rw [← Nat.testBit_and, show a &&& b = 0 from beq_iff_eq.mp h, Nat.zero_testBit]

private theorem disjoint_or (a b c : Nat) :
    disjoint (a ||| b) c = (disjoint a c && disjoint b c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [disjoint,Bool.and_eq_true,beq_iff_eq,Nat.and_or_distrib_right]
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro k
      have h1 := congrArg (fun n : Nat => n.testBit k) h
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1
      rw [Nat.zero_testBit]
      exact h1.1
    · apply Nat.eq_of_testBit_eq
      intro k
      have h1 := congrArg (fun n : Nat => n.testBit k) h
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1
      rw [Nat.zero_testBit]
      exact h1.2
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    rfl

private theorem edge_test (e : E) (a : Nat) :
    (!disjoint (edgeMask e) a) = a.testBit (12 * e.1 + e.2) := by
  rw [disjoint,edgeMask,Nat.and_comm]
  exact one_bit a _

private theorem view_free (ts es : List Block) (mask : Nat) {t x : Nat}
    (ht : t < ts.length) (hx : x < es.length) :
    view (t*es.length+x) (freeEdges mask ts es) =
      pairs.filter (fun e => disjoint (edgeMask e) (mask ||| (Block.edges ts[t]) ||| (Block.edges es[x]))) := by
  have hr := block_lt ht hx
  unfold freeEdges
  dsimp only
  generalize pairs = ps
  induction ps with
  | nil => rfl
  | cons e ps ih =>
    rw [List.map_cons,view,ih,List.filter_cons]
    have hbit (a : Nat) : disjoint (edgeMask e) a = !(a.testBit (12*e.1+e.2)) := by
      rw [← edge_test]
      simp
    have ht' := tx_at ts es (fun b => !disjoint (edgeMask e) (Block.edges b)) ht hx
    have hx' := ex_at ts es (fun b => !disjoint (edgeMask e) (Block.edges b)) ht hx
    by_cases h : disjoint (edgeMask e) mask = true
    · rw [if_pos h,Nat.testBit_xor,ones_at,Nat.testBit_or,ht',hx',edge_test,edge_test,
        hbit (mask ||| (Block.edges ts[t]) ||| (Block.edges es[x])),Nat.testBit_or,Nat.testBit_or]
      rw [hbit] at h
      simp at h
      simp [hr,h]
    · rw [if_neg h,Nat.zero_testBit,hbit (mask ||| (Block.edges ts[t]) ||| (Block.edges es[x])),
        Nat.testBit_or,Nat.testBit_or]
      rw [hbit] at h
      simp at h
      simp [h]

private theorem fold_clean {α : Type} (xs : List α) (f : α → Nat) (z i : Nat)
    (hz : z.testBit i = false) (h : ∀ x ∈ xs, (f x).testBit i = false) :
    (xs.foldr (fun x m => f x ||| m) z).testBit i = false := by
  induction xs with
  | nil => exact hz
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem extra_ok (ts es : List Block) {t x : Nat} (ht : t < ts.length) (hx : x < es.length)
    (h : disjoint (Block.edges ts[t]) (Block.edges es[x]) = true) :
    (extraClash ts es).testBit (t*es.length+x) = false := by
  unfold extraClash
  apply fold_clean _ (fun e =>
    txBits ts es (fun b => !disjoint (edgeMask e) (Block.edges b)) &&&
      exBits ts es (fun b => !disjoint (edgeMask e) (Block.edges b)))
  · simp
  · intro e _
    rw [Nat.testBit_and,tx_at _ _ _ ht hx,ex_at _ _ _ ht hx,edge_test,edge_test]
    exact disjoint_bits h _

-- 選ばれた2行のいずれにも頂点の重複がなければ、その配置は検査対象に残る。
private def represents (r : Nat) (v : W) (m : Nat) : Prop :=
  ∀ k < 12, (atV v k).testBit r = m.testBit k

private theorem static_rep {r one : Nat} (ho : one.testBit r = true) (m : Nat) :
    represents r (staticMask one m) m := by
  intro k hk
  rw [staticMask,at_map_range _ hk]
  cases m.testBit k <;> simp [ho]

private theorem base_rep {r one : Nat} (ho : one.testBit r = true)
    (base : List Block) (hl : base.length = 7) (k : Nat) (hk : k < 7) :
    represents r ((base.map (fun b => staticMask one (Block.vertices b))).getD k [])
      (base.map Block.vertices)[k]! := by
  have hb : k < base.length := by omega
  rw [getElem!_pos _ _ (by simp [hb]),List.getElem_map,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hb]),List.getElem_map]
  exact static_rep ho (Block.vertices base[k])

private theorem base_graph {r one : Nat} (ho : one.testBit r = true)
    (base : List Block) {tx ex : W} {t x : Block}
    (ht : represents r tx (Block.vertices t)) (hx : represents r ex (Block.vertices x)) :
    matchBlocks r ((base.map (fun b => staticMask one (Block.vertices b))) ++ [tx,ex])
      (base ++ [t,x]) := by
  induction base with
  | nil =>
    apply block_cons r ht
    apply block_cons r hx
    simp [matchBlocks,blockDegree,marked]
  | cons b bs ih =>
    rw [List.map_cons,List.cons_append,List.cons_append]
    exact block_cons r (static_rep ho _) ih

private theorem intersects_clear {r m n : Nat} {u v : W} (hu : represents r u m)
    (hv : represents r v n) (hd : disjoint m n = true) :
    (intersects u v).testBit r = false := by
  unfold intersects
  apply fold_clean _ (fun k => atV u k &&& atV v k)
  · simp
  · intro k hk
    have h := List.mem_range.mp hk
    rw [Nat.testBit_and,hu k h,hv k h]
    exact disjoint_bits hd k

private theorem clash_clear {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) (ne : i ≠ j)
    (bs : Mat) (ms : Nat → Nat) (hs : ∀ k < 7, represents r (bs.getD k []) (ms k))
    {tx ex : W} {t x : Nat} (ht : represents r tx t) (hx : represents r ex x)
    (hdi : disjoint (ms i) t = true) (hdj : disjoint (ms j) x = true)
    (k : Nat) (hk : k < 7) :
    (rowClash n bs tx ex k).testBit (lane n r i j) = false := by
  simp only [rowClash,Nat.testBit_or,Nat.testBit_and,wide_at hr hi hj,
    chooseI_at hr hj,chooseJ_at hr hi hj hk]
  by_cases h : k = i
  · subst k
    rw [intersects_clear (hs i hi) ht hdi]
    simp [ne]
  by_cases h' : k = j
  · subst k
    rw [intersects_clear (hs j hj) hx hdj]
    simp [h]
  simp [h,h']

private def maskPlus (m t x i j k : Nat) : Nat :=
  m + (if k == i then t else 0) + (if k == j then x else 0)

private theorem free_rep {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) (ne : i ≠ j)
    (bs : Mat) (ms : Nat → Nat) (hs : ∀ k < 7, represents r (bs.getD k []) (ms k))
    {tx ex : W} {t x : Nat} (ht : represents r tx t) (hx : represents r ex x)
    (hdi : disjoint (ms i) t = true) (hdj : disjoint (ms j) x = true)
    (k : Nat) (hk : k < 7) :
    rowRep (lane n r i j) (freeV n bs tx ex k) (maskPlus (ms k) t x i j k) := by
  refine ⟨by simp [freeV], ?_⟩
  intro u hu
  unfold freeV
  rw [at_map_range _ hu]
  simp only [Nat.testBit_xor,ones_at,decide_eq_true (lane_lt hr hi hj),Nat.testBit_or,
    Nat.testBit_and,wide_at hr hi hj,chooseI_at hr hj,chooseJ_at hr hi hj hk,hs k hk u hu,
    ht u hu,hx u hu,maskPlus]
  by_cases h : k = i
  · subst k
    simp [ne,← or_eq_add_of_disjoint hdi,Nat.testBit_or]
  by_cases h' : k = j
  · subst k
    rw [show (j == i) = false from by simp [h]]
    simp [← or_eq_add_of_disjoint hdj,Nat.testBit_or]
  rw [show (k == i) = false from by simp [h], show (k == j) = false from by simp [h']]
  simp

private theorem mask_get (ms : Nat → Nat) (i : Nat) (hi : i < 7) :
    maskAt (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) (ms 5) (ms 6) i = ms i := by
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem reps_seven {r : Nat} (rs : Nat → W) (ms : Nat → Nat)
    (h : ∀ k < 7, rowRep r (rs k) (ms k)) :
    rowReps r ((List.range 7).map rs) [ms 0,ms 1,ms 2,ms 3,ms 4,ms 5,ms 6] := by
  have hr : List.range 7 = [0,1,2,3,4,5,6] := by decide
  rw [hr]
  simp only [List.map_cons,List.map_nil,rowReps]
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),trivial⟩

private theorem valid_at {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7)
    (bs : Mat) (tx ex : W) (m : Nat) (hm : m.testBit r = false)
    (hc : ∀ k < 7, (rowClash n bs tx ex k).testBit (lane n r i j) = false) :
    (ones (49*n) ^^^ ((List.range 7).foldr (fun k a => rowClash n bs tx ex k ||| a)
      (wide n m))).testBit (lane n r i j) = true := by
  have hw := (wide_at hr hi hj m).trans hm
  rw [Nat.testBit_xor,ones_at,decide_eq_true (lane_lt hr hi hj),
    fold_clean _ (rowClash n bs tx ex) _ _ hw (fun k hk => hc k (List.mem_range.mp hk))]
  rfl

private def orderV (n : Nat) (g : Graph) : Graph :=
  (g.filter (fun e => e.1.2 == 11) ++ g.filter (fun e => e.1.2 != 11)).map
    (fun e => (e.1,wide n e.2))

private def orderE (es : List E) : List E :=
  es.filter (fun e => e.2 == 11) ++ es.filter (fun e => e.2 != 11)

private theorem order_shape (n : Nat) (g : Graph) :
    (orderV n g).map Prod.fst = orderE (g.map Prod.fst) := by
  simp only [orderV, List.map_map, List.map_append, orderE, List.filter_map]
  rfl

private theorem order_good (n : Nat) (g : Graph) (hg : g.map Prod.fst = pairs) :
    goodEnds ((orderV n g).map Prod.fst) ∧ (orderV n g).length < 128 := by
  rw [← List.length_map (f := Prod.fst),order_shape,hg]
  unfold goodEnds
  decide +kernel

private theorem view_amp {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7)
    (g : Graph) :
    view (lane n r i j) (g.map (fun e => (e.1,wide n e.2))) = view r g := by
  induction g with
  | nil => rfl
  | cons em g ih =>
    obtain ⟨e,a⟩ := em
    simp only [List.map_cons,view,wide_at hr hi hj,ih]

private theorem view_append (r : Nat) (g h : Graph) :
    view r (g ++ h) = view r g ++ view r h := by
  induction g with
  | nil => rfl
  | cons em g ih =>
    obtain ⟨e,a⟩ := em
    cases ha : a.testBit r <;> simp [view,ha,ih]

private theorem view_filter (r : Nat) (g : Graph) (f : E → Bool) :
    view r (g.filter (fun e => f e.1)) = (view r g).filter f := by
  induction g with
  | nil => rfl
  | cons em g ih =>
    obtain ⟨e,a⟩ := em
    cases ha : a.testBit r <;> cases hf : f e <;> simp [view,ha,hf,ih]

private theorem view_order {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7)
    (g : Graph) :
    view (lane n r i j) (orderV n g) = orderE (view r g) := by
  rw [orderV, view_amp hr hi hj, view_append, view_filter r g (fun e => e.2 == 11),
    view_filter r g (fun e => e.2 != 11)]
  rfl

-- 有効な配置で、最初か2番目の行順が平方和の条件を満たすことを示す。
private def allGreedy (n : Nat) (bs : Mat) (tx ex : W) (ps : Graph) (clash : Nat) : Bool :=
  let full := ones (49*n)
  let sorted := orderV n ps
  let valid := full ^^^ ((List.range 7).foldr (fun k m => rowClash n bs tx ex k ||| m) (wide n clash))
  let rows := (List.range 7).map (freeV n bs tx ex)
  let bad := valid &&& scoreV full (greedyV sorted rows)
  bad == 0 || (bad &&& scoreV full (greedyV sorted (rows.drop 3 ++ rows.take 3))) == 0

private def layoutOk (ms : Nat → Nat) (t x i j : Nat) (graph : List E) : Prop :=
  let f := fun k => maskPlus (ms k) t x i j k
  let orig := graph.map mkEdgePre
  gmpTryPre 90 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
    ((orderE graph).map mkEdgePre) orig orig.reverse = true

private theorem allGreedy_ok {n r i j : Nat} (hr : r < n) (hi : i < 7) (hj : j < 7) (ne : i ≠ j)
    (bs : Mat) (ms : Nat → Nat) (hs : ∀ k < 7, represents r (bs.getD k []) (ms k))
    {tx ex : W} {t x : Nat} (ht : represents r tx t) (hx : represents r ex x)
    (hdi : disjoint (ms i) t = true) (hdj : disjoint (ms j) x = true)
    (ps : Graph) (hp : ps.map Prod.fst = pairs) (clash : Nat) (hc : clash.testBit r = false)
    (h : allGreedy n bs tx ex ps clash = true) :
    layoutOk ms t x i j (view r ps) := by
  have hv := valid_at hr hi hj bs tx ex clash hc
    (clash_clear hr hi hj ne bs ms hs ht hx hdi hdj)
  have hf : (ones (49*n)).testBit (lane n r i j) = true := by
    rw [ones_at,decide_eq_true (lane_lt hr hi hj)]
  have hreps := reps_seven (freeV n bs tx ex) (fun k => maskPlus (ms k) t x i j k)
    (free_rep hr hi hj ne bs ms hs ht hx hdi hdj)
  have hg := order_good n ps hp
  let orig := (view r ps).map mkEdgePre
  have hh := greedy_twice _ _ _ hf hv _ hg.1 hg.2 _ _ _ _ _ _ _ _ hreps orig orig.reverse h
  rw [view_order hr hi hj] at hh
  exact hh

private theorem verify_alloc (base : List Block) (hl : base.length = 7) (mask : Nat)
    (ts es : List Block) {t x : Nat} (ht : t < ts.length) (hx : x < es.length)
    (hdis : disjoint (Block.edges ts[t]) (Block.edges es[x]) = true)
    (h : verifyCore base mask ts es = true) (i j : Nat) (hi : i < 7) (hj : j < 7) (ne : i ≠ j)
    (hdi : disjoint (base.map Block.vertices)[i]! (Block.vertices ts[t]) = true)
    (hdj : disjoint (base.map Block.vertices)[j]! (Block.vertices es[x]) = true) :
    layoutOk (fun k => (base.map Block.vertices)[k]!) (Block.vertices ts[t]) (Block.vertices es[x]) i j
      (pairGraph (base ++ [ts[t],es[x]]) (mask ||| (Block.edges ts[t]) ||| (Block.edges es[x]))) := by
  let n := ts.length*es.length
  let r := t*es.length+x
  let one := ones n
  let tx := (List.range 12).map fun k => txBits ts es (fun b => (Block.vertices b).testBit k)
  let ex := (List.range 12).map fun k => exBits ts es (fun b => (Block.vertices b).testBit k)
  let bs := base.map (fun b => staticMask one (Block.vertices b))
  let ps := pruneV one (bs ++ [tx,ex]) 66 (freeEdges mask ts es)
  have hr : r < n := block_lt ht hx
  have ho : one.testBit r = true := (ones_at n r).trans (decide_eq_true hr)
  have rt : represents r tx (Block.vertices ts[t]) := by
    intro k hk
    unfold tx
    rw [at_map_range _ hk]
    exact tx_at ts es _ ht hx
  have rx : represents r ex (Block.vertices es[x]) := by
    intro k hk
    unfold ex
    rw [at_map_range _ hk]
    exact ex_at ts es _ ht hx
  have hg : (freeEdges mask ts es).map Prod.fst = pairs := by
    simp [freeEdges,List.map_map,Function.comp_def]
  have hp : ps.map Prod.fst = pairs := (prune_shape _ _ _ _).trans hg
  have hgph : view r ps =
      pairGraph (base ++ [ts[t],es[x]]) (mask ||| (Block.edges ts[t]) ||| (Block.edges es[x])) := by
    have hm := base_graph (t := ts[t]) (x := es[x]) ho base rt rx
    unfold ps
    rw [view_prune r one ho hm (by simp [hl]) 66 _ hg]
    unfold pairGraph r
    rw [view_free _ _ _ ht hx]
  rw [← hgph]
  exact allGreedy_ok hr hi hj ne bs (fun k => (base.map Block.vertices)[k]!) (base_rep ho base hl)
    rt rx hdi hdj ps hp (extraClash ts es) (extra_ok _ _ ht hx hdis) h

private theorem guard_ok {cond result : Bool} (h : ¬ cond = true → result = true) :
    (if cond then true else result) = true := by
  cases cond <;> simp_all

private theorem verify_graph (base : List Block) (hl : base.length = 7) (mask : Nat)
    (ts es : List Block) (tx ex : Block) (ht : tx ∈ ts) (hx : ex ∈ es)
    (hdis : disjoint (Block.edges tx) (Block.edges ex) = true)
    (h : verifyCore base mask ts es = true) :
    checkGraph base tx ex (mask ||| (Block.edges tx) ||| (Block.edges ex)) = true := by
  obtain ⟨t,hti,rfl⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨x,hxi,rfl⟩ := List.mem_iff_getElem.mp hx
  let ms := fun k : Nat => (base.map Block.vertices)[k]!
  have hget (i : Nat) (hi : i < 7) :
      maskAt (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) (ms 5) (ms 6) i = ms i :=
    mask_get ms i hi
  simp only [checkGraph,pairGraphFast_eq,disjMaskFast_eq]
  apply guard_ok
  intro _
  apply List.all_eq_true.mpr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [hget i hi']
  apply guard_ok
  intro hdi
  simp only [Bool.not_eq_true',Bool.not_eq_false] at hdi
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [hget j hj']
  apply guard_ok
  intro hdj
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',not_or,Bool.not_eq_false] at hdj
  rw [Bool.or_eq_true]
  left
  exact verify_alloc base hl mask ts es hti hxi hdis h i j hi' hj' hdj.1 hdi hdj.2

private theorem verify_layout (bs : List (List Nat)) (hl : bs.length = 7)
    (h : verifyRows bs = true) (tx ex : List Nat) (ht : tx ∈ triplesWithX) (hx : ex ∈ smallRows) :
    checkLayout 3 (bs.map block) (block tx) (block ex) = true := by
  simp only [checkLayout,show (3 == (4 : Nat)) = false from rfl, Bool.false_and,
    Bool.false_eq_true, if_false,show ¬ (3 : Nat) = 0 from by decide, unionEdges_append_two]
  unfold verifyRows at h
  cases hu : unionEdges (bs.map block) with
  | none => rfl
  | some mask =>
    simp only [hu] at h
    dsimp only
    by_cases ht' : disjoint mask (Block.edges (block tx)) = true
    · rw [if_pos ht']
      by_cases he' : disjoint (mask + (Block.edges (block tx))) (Block.edges (block ex)) = true
      · simp only [if_pos he']
        rw [← or_eq_add_of_disjoint he',← or_eq_add_of_disjoint ht']
        rw [← or_eq_add_of_disjoint ht',disjoint_or,Bool.and_eq_true] at he'
        exact verify_graph (bs.map block) (by simpa using hl) mask _ _ (block tx) (block ex)
          (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx,ht,rfl⟩,ht'⟩)
          (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ex,hx,rfl⟩,he'.1⟩) he'.2 h
      · simp only [if_neg he']
    · rw [if_neg ht']

-- 各基本配置は、追加する2個のブロックの全候補をまとめて検査できる。
private def checkAt (k : Nat) : Bool :=
  (((allRawCores 3).drop k).take 1).all fun bs => bs.length == 7 && verifyRows bs

private theorem verify_all (h : ∀ k < 36, checkAt k = true) (bs : List (List Nat))
    (hbs : bs ∈ allRawCores 3) : bs.length = 7 ∧ verifyRows bs = true := by
  have hlen : (allRawCores 3).length = 36 := by decide +kernel
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hbs
  have he := h k (by omega)
  rw [checkAt,List.drop_eq_getElem_cons hk] at he
  simpa only [List.take_succ_cons,List.take_zero,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_eq_true,beq_iff_eq] using he

private theorem verify_window (h : ∀ k < 36, checkAt k = true) (i : Fin 55) :
    checkWindow 3 0 i.val 1 = true := by
  unfold checkWindow
  apply List.all_eq_true.mpr
  intro tx ht
  apply List.all_eq_true.mpr
  intro ex hx
  apply List.all_eq_true.mpr
  intro col hc
  apply List.all_eq_true.mpr
  intro bs hb
  have hm : bs ∈ allRawCores 3 := List.mem_flatMap.mpr ⟨col,hc,hb⟩
  have hv := verify_all h bs hm
  exact verify_layout bs hv.1 hv.2 tx ex (List.mem_of_mem_drop (List.mem_of_mem_take ht)) hx

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_0 : checkAt 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_1 : checkAt 1 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_2 : checkAt 2 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_3 : checkAt 3 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_4 : checkAt 4 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_5 : checkAt 5 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_6 : checkAt 6 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_7 : checkAt 7 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_8 : checkAt 8 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_9 : checkAt 9 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_10 : checkAt 10 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_11 : checkAt 11 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_12 : checkAt 12 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_13 : checkAt 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_14 : checkAt 14 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_15 : checkAt 15 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_16 : checkAt 16 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_17 : checkAt 17 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_18 : checkAt 18 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_19 : checkAt 19 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_20 : checkAt 20 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_21 : checkAt 21 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_22 : checkAt 22 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_23 : checkAt 23 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_24 : checkAt 24 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_25 : checkAt 25 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_26 : checkAt 26 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_27 : checkAt 27 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_28 : checkAt 28 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_29 : checkAt 29 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_30 : checkAt 30 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_31 : checkAt 31 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_32 : checkAt 32 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_33 : checkAt 33 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_34 : checkAt 34 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
private theorem checked_35 : checkAt 35 = true := by decide +kernel

set_option maxHeartbeats 5000000 in
private theorem checked_all (k : Nat) (hk : k < 36) : checkAt k = true := by
  interval_cases k
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35

end Cert19

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1.H1 := by
  exact Cert19.verify_window Cert19.checked_all
