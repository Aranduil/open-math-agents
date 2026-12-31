import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Seven-color certificates for the length-eight tails with two outside triples. -/

namespace OMA.Erdos19Branch2144LengthEight

open private Shape Shape.bound Shape.nodup Shape.full Maximal PaintCertificate Packed
  nextBlocks nextBlocks_mem masksUnion required missing coverPairs pairs7
  pairwise_symmetric_mem pool pop pop_eq count12 digit smaller smaller_false maximal_prefix
  sameRows badRows clearBit ordered_digits
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-- Read the two cross-pairs for each uncovered pentad point. -/
private def extraPairs : List Nat → Nat → Option (List Nat)
  | [], _ => some []
  | p :: ps, code => do
    let (a,b) ← (coverPairs p)[code &&& 31]?
    let rest ← extraPairs ps (code >>> 5)
    return a :: b :: rest

private theorem extraPairs_sound {ps : List Nat} {code : Nat} {xs : List Nat}
    (h : extraPairs ps code = some xs) :
    ∀ p ∈ ps, ∃ ab ∈ coverPairs p, ab.1 ∈ xs ∧ ab.2 ∈ xs := by
  induction ps generalizing xs code with
  | nil => simp
  | cons p ps ih =>
    cases he : (coverPairs p)[code &&& 31]? with
    | none => simp [extraPairs, he] at h
    | some ab =>
      obtain ⟨a,b⟩ := ab
      cases hr : extraPairs ps (code >>> 5) with
      | none => simp [extraPairs, he, hr] at h
      | some res =>
        simp [extraPairs, he, hr] at h
        subst xs
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hm
        · exact ⟨(a,b), List.mem_of_getElem? he, by simp, by simp⟩
        · obtain ⟨ab,ha,hb,hc⟩ := ih hr q hm
          exact ⟨ab,ha,by simp [hb],by simp [hc]⟩

private def colorDigit (code : Nat) : Fin 7 :=
  ⟨(code &&& 7) % 7, Nat.mod_lt _ (by decide)⟩

private def assigned : List Nat → Nat → List (Nat × Fin 7)
  | [], _ => []
  | a :: as, code => (a, colorDigit code) :: assigned as (code >>> 3)

private theorem assigned_values (xs : List Nat) (code : Nat) :
    (assigned xs code).map Prod.fst = xs := by
  induction xs generalizing code with
  | nil => rfl
  | cons a as ih => simp [assigned, ih]

private def slot (a : Nat × Fin 7) : Nat :=
  a.1 <<< (12 * a.2.val)

/-- The seven occupancy masks have disjoint 12-bit fields. -/
private def validate : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | a :: as, code, used =>
    let s := a <<< (12 * ((code &&& 7) % 7))
    s &&& used == 0 && validate as (code >>> 3) (s ||| used)

private theorem validate_sound {xs : List Nat} {code used : Nat}
    (h : validate xs code used = true) :
    let ys := (assigned xs code).map slot
    (∀ a ∈ ys, a &&& used = 0) ∧ ys.Pairwise (fun a b => a &&& b = 0) := by
  induction xs generalizing code used with
  | nil => simp [assigned]
  | cons a as ih =>
    let s := slot (a, colorDigit code)
    change (s &&& used == 0 && validate as (code >>> 3) (s ||| used)) = true at h
    obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ht,hp⟩ := ih hr
    have hpair (b : Nat) (hb : b ∈ (assigned as (code >>> 3)).map slot) :
        b &&& s = 0 ∧ b &&& used = 0 := by
      simpa only [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] using ht b hb
    change (∀ b ∈ s :: (assigned as (code >>> 3)).map slot, b &&& used = 0) ∧ _
    refine ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, hp⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact beq_iff_eq.mp ha
      · exact (hpair b hb).2
    · rw [Nat.and_comm]
      exact (hpair b hb).1

private theorem packing_sound {xs : List Nat} {code : Nat} (h : validate xs code 0 = true) :
    Packed [xs] := by
  classical
  let ys := assigned xs code
  have hx (a : Nat) (ha : a ∈ xs) : ∃ c : Fin 7, (a,c) ∈ ys := by
    rw [← assigned_values xs code] at ha
    obtain ⟨⟨a',c⟩,hy,he⟩ := List.mem_map.mp ha
    cases he
    exact ⟨c,hy⟩
  let color (a : Nat) : Fin 7 := if ha : a ∈ xs then (hx a ha).choose else 0
  refine ⟨color, ?_⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  intro a ha b hb hn hm he
  have hA : (a,color a) ∈ ys := by simpa [color, ha] using (hx a ha).choose_spec
  have hB : (b,color b) ∈ ys := by simpa [color, hb] using (hx b hb).choose_spec
  have hne : slot (a,color a) ≠ slot (b,color b) := by
    intro heq
    apply hn
    have hc := congrArg (fun v : Nat => v >>> (12 * (color b).val)) heq
    simpa [slot, he] using hc
  have hd := pairwise_symmetric_mem (validate_sound h).2
    (List.mem_map_of_mem hA) (List.mem_map_of_mem hB) hne
  apply hm
  change (a <<< (12 * (color a).val)) &&& (b <<< (12 * (color b).val)) = 0 at hd
  rw [he, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq_zero_iff] at hd
  exact hd

private def codedPaint (req ps : List Nat) (code : Nat) : Bool :=
  match extraPairs ps code with
  | none => false
  | some extras => validate (req ++ extras) (code >>> 15) 0

private theorem codedPaint_sound {cs : List Nat} {code : Nat}
    (h : codedPaint (required cs) (missing cs) code = true) : PaintCertificate cs := by
  cases he : extraPairs (missing cs) code with
  | none => simp [codedPaint, he] at h
  | some extras =>
    have hgood := packing_sound (show validate (required cs ++ extras) (code >>> 15) 0 = true by
      simpa only [codedPaint, he] using h)
    refine ⟨[required cs ++ extras], hgood, ?_, ?_⟩
    · intro a ha
      simpa using List.mem_append_left extras ha
    · intro p hp
      obtain ⟨ab,hm,ha,hb⟩ := extraPairs_sound he p hp
      exact ⟨ab,hm,by simp [ha],by simp [hb]⟩

open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

private def inBand (k : Nat) : Bool := decide (k ≤ 142405282062913)

private def root : List Nat := [3968, 2144]

private def insideRoots : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | n+1, pre =>
    (nextBlocks pre).flatMap fun a =>
      let p := pre ++ [a]
      if (decide (p.length ≠ 6) || inBand (prefixKey (p.drop 2))) &&
          (128 ≤ a && !smaller p) then insideRoots n p else []

private theorem next_parts {pre : List Nat} {a : Nat} (h : a ∈ nextBlocks pre) :
    a ∈ pool ∧ (pop a = 3 ∨ pre.length = 1) ∧
      badRows (sameRows pre) a = 0 ∧ ∀ b ∈ pre, (clearBit (b &&& a) == 0) = true := by
  simp only [nextBlocks, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1,h.2.1.1.1,h.2.1.2,fun b hb => beq_iff_eq.mpr (h.2.2 b hb)⟩

private def outsidePool : List Nat := [
  112, 104, 100, 98, 97, 88, 84, 82, 81, 76, 74, 73, 70, 69, 67, 56, 52, 50,
  49, 44, 42, 41, 38, 37, 35, 28, 26, 25, 22, 21, 19, 14, 13, 11, 7]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem outsidePool_eq :
    outsidePool = pool.filter (fun a => a < 128 && pop a == 3) := by decide +kernel

private def outBase (pre : List Nat) : List Nat :=
  outsidePool.filter fun a => pre.all (fun b => clearBit (b &&& a) == 0)

private def suffixes (pre : List Nat) : List (Nat × Nat) :=
  let base := outBase pre
  let u := masksUnion pre
  let eq := sameRows pre
  base.flatMap fun a =>
    if badRows eq a == 0 then
      let eq' := eq &&& (2047 ^^^ (a ^^^ (a >>> 1)))
      base.filterMap fun b =>
        if b < a && badRows eq' b == 0 && clearBit (a &&& b) == 0 &&
            (u ||| a ||| b) == 4095 then some (a,b) else none
    else []

set_option maxRecDepth 16384 in
private theorem masksUnion_append (as bs : List Nat) :
    masksUnion (as ++ bs) = masksUnion as ||| masksUnion bs := by
  induction as with
  | nil => simp [masksUnion]
  | cons a as ih =>
    change a ||| masksUnion (as ++ bs) = (a ||| masksUnion as) ||| masksUnion bs
    rw [ih,Nat.or_assoc]

set_option maxRecDepth 16384 in
private theorem row_append (pre : List Nat) (a : Nat) :
    sameRows (pre ++ [a]) = sameRows pre &&& (2047 ^^^ (a ^^^ (a >>> 1))) := by
  induction pre with
  | nil => rfl
  | cons b bs ih =>
    change sameRows (bs ++ [a]) &&& (2047 ^^^ (b ^^^ (b >>> 1))) = _
    rw [ih]
    change (sameRows bs &&& _) &&& _ = (sameRows bs &&& _) &&& _
    ac_rfl

private theorem suffix_mem {pre : List Nat} {a b : Nat}
    (h : Shape (pre ++ [a,b])) (hm : Maximal (pre ++ [a,b]))
    (hp : pre.head? = some 3968) (hlen : 2 ≤ pre.length)
    (ha : a < 128) (hb : b < 128) (hab : b < a) :
    (a,b) ∈ suffixes pre := by
  have hp' : (pre ++ [a]).head? = some 3968 := by cases pre <;> simp_all
  have hn := next_parts (nextBlocks_mem h hm hp)
  have hn' := next_parts (nextBlocks_mem (pre := pre ++ [a]) (post := []) (b := b)
    (by simpa using h) (by simpa using hm) hp')
  have hlen' : (pre ++ [a]).length ≠ 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have ap : a ∈ outBase pre := by
    apply List.mem_filter.mpr
    refine ⟨?_, List.all_eq_true.mpr hn.2.2.2⟩
    rw [outsidePool_eq]
    exact List.mem_filter.mpr ⟨hn.1, by simp [ha, hn.2.1.resolve_right (by omega)]⟩
  have bp : b ∈ outBase pre := by
    apply List.mem_filter.mpr
    refine ⟨?_, List.all_eq_true.mpr fun c hc => hn'.2.2.2 c (List.mem_append_left _ hc)⟩
    rw [outsidePool_eq]
    exact List.mem_filter.mpr ⟨hn'.1, by simp [hb, hn'.2.1.resolve_right hlen']⟩
  have hr := hn'.2.2.1
  rw [row_append] at hr
  have hlin := hn'.2.2.2 a (by simp)
  have hfull : (masksUnion pre ||| a ||| b) = 4095 := by
    have hh := Shape.full h
    rw [masksUnion_append] at hh
    change masksUnion pre ||| (a ||| (b ||| 0)) = 4095 at hh
    simpa [Nat.or_assoc] using hh
  unfold suffixes
  apply List.mem_flatMap.mpr
  refine ⟨a,ap,?_⟩
  simp only [hn.2.2.1, beq_self_eq_true, if_true]
  exact List.mem_filterMap.mpr ⟨b,bp,by simp [hab,hr,hlin,hfull]⟩

private def outsidePairs : List Nat := [
  3, 5, 9, 17, 33, 65, 6, 10, 18, 34, 66, 12, 20, 36, 68, 24, 40, 72, 48, 80, 96]

set_option maxRecDepth 16384 in
private theorem outsidePairs_eq : outsidePairs = pairs7 := by decide +kernel

private def suffixPaint (pre : List Nat) (openPairs : List Nat) (ab : Nat × Nat) (code : Nat) : Bool :=
  let cs := pre ++ [ab.1, ab.2]
  let req := 3968 :: cs ++ openPairs.filter (fun p => p &&& ab.1 != p && p &&& ab.2 != p)
  codedPaint req (missing cs) code

private def allPaired {α : Type} (f : α → Nat → Bool) : List α → List Nat → Bool
  | [], [] => true
  | a :: as, c :: cs => f a c && allPaired f as cs
  | _, _ => false

private theorem paired_mem {α : Type} {f : α → Nat → Bool} {xs : List α} {codes : List Nat}
    (hc : allPaired f xs codes = true) : ∀ a ∈ xs, ∃ k, f a k = true := by
  induction xs generalizing codes with
  | nil => simp
  | cons x xs ih =>
    cases codes with
    | nil => simp [allPaired] at hc
    | cons k ks =>
      obtain ⟨hf,hr⟩ := Bool.and_eq_true_iff.mp hc
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨k,hf⟩
      · exact ih hr a ha

private def checkRow (pre : List Nat) (codes : List Nat) : Bool :=
  let front := pre.tail
  let pairs := outsidePairs.filter (fun p => front.all (fun a => p &&& a != p))
  allPaired (suffixPaint front pairs) (suffixes pre) codes

private def Terminal (pre : List Nat) : Prop :=
  ∀ a b : Nat, (a,b) ∈ suffixes pre → PaintCertificate (pre ++ [a,b]).tail

private theorem checkRow_sound {pre : List Nat} {codes : List Nat}
    (hp : pre.head? = some 3968) (hc : checkRow pre codes = true) : Terminal pre := by
  intro a b hm
  obtain ⟨code,h⟩ := paired_mem hc (a,b) hm
  obtain ⟨front,rfl⟩ := List.head?_eq_some_iff.mp hp
  have hreq : required (front ++ [a,b]) =
      3968 :: (front ++ [a,b]) ++
        (outsidePairs.filter (fun p => front.all (fun c => p &&& c != p))).filter
          (fun p => p &&& a != p && p &&& b != p) := by
    simp [required, outsidePairs_eq, List.filter_filter, List.all_append, Bool.and_comm]
  apply codedPaint_sound (code := code)
  change codedPaint (required (front ++ [a,b])) (missing (front ++ [a,b])) code = true
  rw [hreq]
  exact h

private theorem tail_sorted {pre tail : List Nat} (h : Shape (pre ++ tail))
    (hm : Maximal (pre ++ tail)) (hp : pre.head? = some 3968)
    (hlen : 2 ≤ pre.length) : tail.Pairwise (fun a b => b < a) := by
  have ho := (List.pairwise_append.mp (ordered_digits (Shape.bound h) hm)).2.1
  have hN := (List.nodup_append.mp (Shape.nodup h)).2.1
  have triples (a : Nat) (ha : a ∈ tail) : count12 a = 3 := by
    obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp ha
    have hS : Shape ((pre ++ as) ++ a :: bs) := by simpa using h
    have hM : Maximal ((pre ++ as) ++ a :: bs) := by simpa using hm
    have hP : (pre ++ as).head? = some 3968 := by cases pre <;> simp_all
    have hL : (pre ++ as).length ≠ 1 := by simp; omega
    have h3 := (next_parts (nextBlocks_mem hS hM hP)).2.1.resolve_right hL
    exact (pop_eq (Shape.bound hS a (by simp))).symm.trans h3
  apply (ho.and hN).imp_of_mem
  intro a b ha hb hab
  obtain ⟨hle,hne⟩ := hab
  have he := triples a ha
  have hf := triples b hb
  unfold digit at hle
  omega

private theorem count_all_outside {xs : List Nat} (h : ∀ a ∈ xs, a < 128) :
    outsideCount xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    simp only [outsideCount] at hr ⊢
    simp [ha, hr]

private theorem insideRoots_append (pre : List Nat) (m n : Nat) :
    insideRoots (m+n) pre = (insideRoots m pre).flatMap (insideRoots n) := by
  induction m generalizing pre with
  | zero => simp [insideRoots]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [insideRoots, List.flatMap_assoc]
    apply List.flatMap_congr
    intro a ha
    split <;> simp [ih]

private theorem merge_terminal {pre : List Nat} {m n : Nat}
    (h : ∀ p ∈ insideRoots m pre, ∀ q ∈ insideRoots n p, Terminal q) :
    ∀ q ∈ insideRoots (m+n) pre, Terminal q := by
  intro q hq
  rw [insideRoots_append] at hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  exact h p hp q hq

private theorem route {m : Nat} {pre tail : List Nat}
    (h : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hpre : 2 ≤ pre.length)
    (hn : tail.length = m + 2) (ho : tail.Pairwise (fun a b => b < a))
    (hc : outsideCount tail = 2)
    (hband : inBand (prefixKey ((pre ++ tail).drop 2)) = true)
    (hv : ∀ q ∈ insideRoots m pre, Terminal q) :
    PaintCertificate (pre ++ tail).tail := by
  induction m generalizing pre tail with
  | zero =>
    have hlen : tail.length = 2 := by simpa using hn
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hlen
    have hab : b < a := (List.pairwise_cons.mp ho).1 b (by simp)
    have ha : a < 128 := by
      by_contra hg
      by_cases hb : b < 128 <;> simp [outsideCount, hg, hb] at hc
    have hb : b < 128 := by omega
    exact hv pre (by simp [insideRoots]) a b (suffix_mem h hm hp hpre ha hb hab)
  | succ m ih =>
    cases tail with
    | nil => simp at hn
    | cons a as =>
      have hord := List.pairwise_cons.mp ho
      have hai : 128 ≤ a := by
        by_contra hnai
        have ha : a < 128 := by omega
        have hall := count_all_outside (xs := a :: as) (fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact (hord.1 b hb).trans ha)
        omega
      have ht : outsideCount as = 2 := by
        simpa [outsideCount, List.countP_cons, Nat.not_lt_of_ge hai] using hc
      have hmax : Maximal ((pre ++ [a]) ++ as) := by simpa using hm
      have hnBand : inBand (prefixKey (((pre ++ [a]) ++ as).drop 2)) = true := by
        simpa only [List.append_assoc, List.singleton_append] using hband
      have hgate : (decide ((pre ++ [a]).length ≠ 6) ||
          inBand (prefixKey ((pre ++ [a]).drop 2))) = true := by
        by_cases hlen : (pre ++ [a]).length = 6
        · rw [List.drop_append_of_le_length (by omega : 2 ≤ (pre ++ [a]).length)] at hnBand
          unfold prefixKey at hnBand ⊢
          rw [List.take_append_of_le_length (by rw [List.length_drop, hlen])] at hnBand
          exact Bool.or_eq_true_iff.mpr (Or.inr hnBand)
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hlen))
      have hvalid : ∀ q ∈ insideRoots m (pre ++ [a]), Terminal q := by
        intro q hq
        apply hv
        apply List.mem_flatMap.mpr
        refine ⟨a,nextBlocks_mem h hm hp,?_⟩
        dsimp only
        rw [hgate]
        simpa [hai, smaller_false (maximal_prefix _ _ hmax)] using hq
      rw [show pre ++ a :: as = (pre ++ [a]) ++ as by simp]
      apply ih (by simpa using h) hmax (by cases pre <;> simp_all)
      · simp; omega
      · simp only [List.length_cons] at hn
        omega
      · exact hord.2
      · exact ht
      · exact hnBand
      · exact hvalid

private abbrev Checked (n : Nat) := {p : List Nat // ∀ q ∈ insideRoots n p, Terminal q}

private theorem checked_leaf {p : List Nat} (hp : Terminal p) :
    ∀ q ∈ insideRoots 0 p, Terminal q := by
  intro q hq
  have he : q = p := by simpa [insideRoots] using hq
  exact he.symm ▸ hp

private theorem checked_children {p : List Nat} {n : Nat} (ds : List (Checked n))
    (h : insideRoots 1 p = ds.map Subtype.val) :
    ∀ q ∈ insideRoots (1+n) p, Terminal q := by
  apply merge_terminal (m := 1) (n := n)
  rw [h]
  intro r hr
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
  exact d.property

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 4 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 5 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 4) [row766] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 3) [row763, row764] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 2) [row761] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 2) [row757, row758, row759] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 2) [row755] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 3) [row754, row756, row760] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 2) [row751, row752] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 3) [row750] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 2) [row748] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 2) [row742, row743, row744, row745, row746] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 2) [row737, row738, row739, row740] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 2 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 2) [row732, row733, row734, row735] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 3) [row731, row736, row741, row747] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 5 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 4) [row730, row749, row753, row762] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 2) [row728] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 3) [row727] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 1) [row723] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 2) [row722, row724] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 1) [row720] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 1) [row718] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 2) [row717, row719] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 1) [row713, row714] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 2) [row712, row715] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 1) [row710] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 1) [row708] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 1) [row705, row706] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 1) [row699, row700, row701, row702, row703] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 2) [row698, row704, row707, row709] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 1) [row694, row695] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 1) [row688, row689, row690, row691, row692] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 1) [row683, row684, row685, row686] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 2) [row682, row687, row693, row696] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 1) [row680] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 1) [row678] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 1) [row674, row675, row676] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 1) [row665, row666, row667, row668, row669, row670, row671, row672] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 1) [row660, row661, row662, row663] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 1) [row651, row652, row653, row654, row655, row656, row657, row658] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 1) [row647, row648, row649] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 2) [row646, row650, row659, row664, row673, row677, row679] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 265], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 273, 138], checked_leaf (checkRow_sound (codes := [0x159cad6048ca440000, 0x31a80d5c8ca440000, 0x1ab36a6048ca440000, 0x303aa15c8ca440000, 0x159ca87448ca440000, 0x15dca87848ca440000, 0x1ab3686348ca440000, 0x1a866b5448ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 273], checked_children (n := 0) [row643] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 1) [row642, row644] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 273, 137], checked_leaf (checkRow_sound (codes := [0xc1b2a1446ca440000, 0x119d2a1446ca440000, 0x11ea6ba0468a440000, 0x15886a1446ca440000, 0x131d2a1446ca440000, 0x101b2a1446ca440000, 0x13336ba0468a440000, 0x10586a1446ca440000, 0x1896a1a46ca440000, 0x10076a19c70a440000, 0x1a865db0468a440000, 0x1a0a60ac468a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 273], checked_children (n := 0) [row640] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 137], checked_leaf (checkRow_sound (codes := [0x103a4590368a440000, 0x181b06b0368a440000, 0x129d2d80368a440000, 0x17036c10368a440000, 0x13066594368a440000, 0x169d30b0368a440000, 0x163c64a0368a440000, 0x141bac10368a440000, 0x166c6414368a440000, 0x174664a0368a440000, 0x135a26b0368a440000, 0x141d44b0368a440000, 0x13464594368a440000, 0x176970b0368a440000, 0x1a0a6cb0368a440000, 0x12e0c590368a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 138], checked_leaf (checkRow_sound (codes := [0xc1a3570468a440000, 0x199a2674468a440000, 0x11ba6894468a440000, 0x158868ac468a440000, 0x15886874468a440000, 0x119a2674468a440000, 0x11c36874468a440000, 0x101a358c468a440000, 0x106368ac468a440000, 0x10586874468a440000, 0x19a2562468a440000, 0x35a20ae468a440000, 0x101a1d8c468a440000, 0x1858688c468a440000, 0x1a8a18b1c68a440000, 0x2e66870468a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 145], checked_leaf (checkRow_sound (codes := [0x1598d6a0474a440000, 0x141ad50c470a440000, 0x1462e314468a440000, 0x1442e3d4468a440000, 0x14466354474a440000, 0x1599ad60468a440000, 0x141946ac468a440000, 0x1463250c468a440000, 0x14386574468a440000, 0x161c20ac468a440000, 0x1730d0b0474a440000, 0x174828ac468a440000, 0x146860a1c68a440000, 0x143860a1c68a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274], checked_children (n := 0) [row636, row637, row638] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 137], checked_leaf (checkRow_sound (codes := [0x33b0581b28a440000, 0x166b5081b30a440000, 0xe635d803a8a440000, 0x1a575081b30a440000, 0x1053429036ca440000, 0xeeb1d80328a440000, 0x1a82ec10368a440000, 0x1a575a80330a440000, 0xecd1ca0328a440000, 0xc5d541032ca440000, 0xf4b1ca0328a440000, 0x143944b0328a440000, 0x1a56e580328a440000, 0x198ac590328a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 145], checked_leaf (checkRow_sound (codes := [0x103ae210334a440000, 0x15eb151032ca440000, 0x11e95ca0328a440000, 0x13395c14328a440000, 0x118b151032ca440000, 0x19d92c4032ca440000, 0x1059541432ca440000, 0x2bb0581b28a440000, 0x133b5d80328a440000, 0x17562c41b30a440000, 0x103d428c330a440000, 0x1056ec10328a440000, 0x1351428c330a440000, 0x1a4a2d8c328a440000, 0x1a0b058c328a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 146], checked_leaf (checkRow_sound (codes := [0x103a2b90328a440000, 0x19ca2e70328a440000, 0x19dd2870328a440000, 0x118d288c328a440000, 0x19d91ca0328a440000, 0x118b2870328a440000, 0x17571d10328a440000, 0x1047ac0c328a440000, 0x10571d10328a440000, 0x1a571d80328a440000, 0x1741250c328a440000, 0x133b6081b28a440000, 0x16096881b28a440000, 0x16092815b28a440000, 0x17472881b28a440000, 0x10581d8c328a440000, 0x133b5d80328a440000, 0x103ba870328a440000, 0x183b0562328a440000, 0x1a3b2881b28a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276], checked_children (n := 0) [row632, row633, row634] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289, 146], checked_leaf (checkRow_sound (codes := [0x1052c590368a440000, 0xc1944b0368a440000, 0x119d2d80368a440000, 0x19ca6580368a440000, 0x118a6510368a440000, 0x13197414368a440000, 0x141ba510368a440000, 0x13586d80368a440000, 0x1a506d10368a440000, 0x129d2d80368a440000, 0x141944b0368a440000, 0x144a6510368a440000, 0x1ae06cb0368a440000, 0x15d1a0b0368a440000, 0x19d828b0368a440000, 0x173d28b0368a440000, 0x163144b0368a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289, 148], checked_leaf (checkRow_sound (codes := [0x2574581968a440000, 0x15e78582168a440000, 0x1989ac14168a440000, 0x15e91d80168a440000, 0x1053458c368a440000, 0x11eb1d80168a440000, 0x19cb1d80168a440000, 0x11d12870168a440000, 0x174b8581968a440000, 0x34b6581968a440000, 0xc4ac4b0168a440000, 0xe51058c168a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289], checked_children (n := 0) [row629, row630] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 1) [row628, row631, row635, row639] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274, 137], checked_leaf (checkRow_sound (codes := [0x1053429052da440000, 0x11dd622042da440000, 0x118c2a1292da440000, 0xe6a8d8018da440000, 0xe0d405612da440000, 0x13102d9036ca440000, 0x19cb158012da440000, 0x1a3b644012da440000, 0x16302c5012da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274, 145], checked_leaf (checkRow_sound (codes := [0x2588521b2e2440000, 0xe0d404652da440000, 0x1a08ea22b2e2440000, 0xe0c2a1352da440000, 0x1640e84432e2440000, 0x1a30153432e2440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274], checked_children (n := 0) [row625, row626] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 145], checked_leaf (checkRow_sound (codes := [0x164148ac14e2440000, 0x11dd0d8014da440000, 0x1441858614da440000, 0x1748ed0434e2440000, 0xe5c0d8214da440000, 0xec383a294e2440000, 0x12c06d0434e2440000, 0x12cd48a194e2440000, 0x2c958a194e2440000, 0x1a3b0d8014da440000, 0x1a3b058414da440000, 0x1288ed0434e2440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 146], checked_leaf (checkRow_sound (codes := [0x160d452194e2440000, 0x1359582194e2440000, 0x174941a194e2440000, 0x1449580594e2440000, 0x12636b8034ca440000, 0x2582b2194e2440000, 0x12cd686434e2440000, 0x12c1686414e2440000, 0x12600d21b4e2440000, 0x2cb4805b4e2440000, 0x2c941a1b4e2440000, 0x19cb298014da440000, 0x1849586414e2440000, 0x24b486434e2440000, 0xe50253014da440000, 0x2e958a0b4e2440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 148], checked_leaf (checkRow_sound (codes := [0x2c1650e14ca440000, 0x1a075d8214ca440000, 0x17562b8214ca440000, 0x15ca1e8214ca440000, 0x3576c6214ca440000, 0x349650194ca440000, 0x165b188194ca440000, 0x1b49458194ca440000, 0x2515c8194ca440000, 0x17075d8214ca440000, 0x2d82b8194ca440000, 0x105b2c6194ca440000, 0x135ae08194ca440000, 0x134ae88194ca440000, 0x1748dd8014ca440000, 0x185b187014ca440000, 0x166623b014ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x141940ae44ca440000, 0x16036561c4ca440000, 0x15839d1044ca440000, 0x158d450644da440000, 0x144a433044ea440000, 0x158929a444da440000, 0x15890e3444da440000, 0x15894c0444da440000, 0xec02d0644da440000, 0x12d00b3044ea440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290], checked_children (n := 0) [row620, row621, row622, row623] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 1) [row619, row624] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 2) [row618, row627, row641] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 261], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 265, 133], checked_leaf (checkRow_sound (codes := [0xc4d688c328a440000, 0x105d5890328a440000, 0xedd5890328a440000, 0x1669688c328a440000, 0xe696b80328a440000, 0x19cb2b80328a440000, 0xee76c02328a440000, 0x1db2c01b28a440000, 0x11db2881b28a440000, 0xf4b5c80328a440000, 0x19cb5c80328a440000, 0xc4d448c328a440000, 0xc4b4390328a440000, 0xf514390328a440000, 0xc496c0c328a440000, 0x18376c10328a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 265], checked_children (n := 0) [row614] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 1) [row613, row615, row616] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 265, 133], checked_leaf (checkRow_sound (codes := [0xc4d458c328a440000, 0x105ac590328a440000, 0xe4ced80328a440000, 0x1a395d80328a440000, 0xdebac02328a440000, 0x12eb0581b28a440000, 0x1cba501b28a440000, 0xf4ae580328a440000, 0xe5d4390328a440000, 0x19cae580328a440000, 0xf562d90328a440000, 0x1437ac10328a440000, 0x10574590328a440000, 0x1a3b1d80328a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 265], checked_children (n := 0) [row611] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 268], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 131], checked_leaf (checkRow_sound (codes := [0x1057052c468a440000, 0x106ac530468a440000, 0x123ced20468a440000, 0x19caed20468a440000, 0x1608dd04468a440000, 0xe3d4634468a440000, 0x12bb4630468a440000, 0xe6b1d20468a440000, 0xec11d04468a440000, 0xf4d5d20468a440000, 0x103ac530468a440000, 0xc586b14468a440000, 0xe6a2d2c468a440000, 0xe01462e468a440000, 0xe015d06468a440000, 0x12b15d22468a440000, 0xec1052c468a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 133], checked_leaf (checkRow_sound (codes := [0x1057058c168a440000, 0x106ac590168a440000, 0x123ced80168a440000, 0x19caed80168a440000, 0x1a8b1b10168a440000, 0x174ba501968a440000, 0x239ac01968a440000, 0xf4d5d80168a440000, 0x103ac590168a440000, 0xe6a2d8c168a440000, 0xee0ed90168a440000, 0x1a376580168a440000, 0xe51458c168a440000, 0xc49a50c168a440000, 0xf472d80168a440000, 0x12b62d10168a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 137], checked_leaf (checkRow_sound (codes := [0x1067058c168a440000, 0x10374590168a440000, 0x15cd5d80168a440000, 0x1a58dd80168a440000, 0x12515b10168a440000, 0xebbac02168a440000, 0x23bac01968a440000, 0xe6b1d80168a440000, 0x288ed81968a440000, 0x11eb1d80168a440000, 0x1a46ed80168a440000, 0x143d4470168a440000, 0xe41458c168a440000, 0xc49ac0c168a440000, 0x12c6c0b0168a440000, 0x2b95d10168a440000, 0xe4a1d10168a440000, 0xec1058c168a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 140], checked_leaf (checkRow_sound (codes := [0x1056298c468a440000, 0x13316990368a440000, 0x1a8b1830368a440000, 0x12515830368a440000, 0x1adb3101c68a440000, 0xe6ae980468a440000, 0x288ec21d68a440000, 0xf6ae980468a440000, 0xc4b18b0168a440000, 0xf4a2bb0168a440000, 0xf4b21a0368a440000, 0xf6a2530368a440000, 0xf496c20368a440000, 0x12c60530368a440000, 0x12b103b0168a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289], checked_children (n := 0) [row605, row606, row607, row608] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 521, 261], checked_leaf (checkRow_sound (codes := [0x54c4d458c328a440000, 0x6505ac590328a440000, 0x14e4ced80328a440001, 0x55a395d80328a440000, 0x34debac02328a440000, 0x552eb0581b28a440000, 0x441cba501b28a440000, 0x54f4ae580328a440000, 0x54e5d4390328a440000, 0x559cae580328a440000, 0x34f562d90328a440000, 0x55437ac10328a440000, 0x650574590328a440000, 0x55a3b1d80328a440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 521], checked_children (n := 0) [row603] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 524], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 1) [row601, row602, row604, row609, row610] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 265, 131], checked_leaf (checkRow_sound (codes := [0x105342903aca440000, 0x11dd622038ca440000, 0x118c2a12b2ca440000, 0xe6a8d8032e2440000, 0xe0d405632ca440000, 0x144ac43026ca440000, 0x19cb158032ca440000, 0x1a3b644032ca440000, 0x16302c5032ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 265], checked_children (n := 0) [row599] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 266], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 131], checked_leaf (checkRow_sound (codes := [0x16402d2c44ca440000, 0x11dd642034ca440000, 0x174943a444da440000, 0x1441858634ca440000, 0x12cc2d21c4ca440000, 0x2c82d61c4ca440000, 0xe5d602234ca440000, 0xec383a2c4ca440000, 0x12c141a444da440000, 0x1a3b642034ca440000, 0x1a3b640434ca440000, 0x128943a444da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 133], checked_leaf (checkRow_sound (codes := [0x144b04ac14ca440000, 0x118ba46294ca440000, 0x1d9a46294ca440000, 0x16096c0c14ca440000, 0x170ba4a194ca440000, 0x145da4a194ca440000, 0x1361658194ca440000, 0x106ba58194ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 137], checked_leaf (checkRow_sound (codes := [0x1640358c14ca440000, 0x11dd616044ca440000, 0x1749458434da440000, 0x1441687194ca440000, 0x1aca24a194ca440000, 0x12c1407194ca440000, 0x1a5ba021c4ca440000, 0x1289858194ca440000, 0x2d9010634da440000, 0x1a3b646014ca440000, 0x1641587014ca440000, 0x1289858434da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 138], checked_leaf (checkRow_sound (codes := [0x16c9858434ca440000, 0x14416831b4ca440000, 0xec306b034ca440000, 0x12c0687034ca440000, 0xe8845a234ca440000, 0x2d9056234ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289], checked_children (n := 0) [row593, row594, row595, row596] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 131], checked_leaf (checkRow_sound (codes := [0x160d4521c4ca440000, 0x13595821c4ca440000, 0x174941a1c4ca440000, 0x14495805c4ca440000, 0xe63758034ca440000, 0x2582b21c4ca440000, 0x12cd686444da440000, 0x12c1686444ca440000, 0x12600d21c4da440000, 0x2cb4805c4da440000, 0x2c941a1c4da440000, 0x19cb298034ca440000, 0x1849586444ca440000, 0x24b486444da440000, 0xe50253034ca440000, 0x2e958a0c4da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 133], checked_leaf (checkRow_sound (codes := [0x160d458194ca440000, 0x12d918a194ca440000, 0x1ac8eb8014ca440000, 0x174c041594ca440000, 0x1a4a2e8194ca440000, 0x2582b8194ca440000, 0x164b08a194da440000, 0x349458194ca440000, 0x1449486214da440000, 0x25b186214ca440000, 0xf59286214ca440000, 0x1ac8e3a014ca440000, 0xc49688c14ca440000, 0x1ab02c7014ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 137], checked_leaf (checkRow_sound (codes := [0x160b84a194ca440000, 0x1749458194ca440000, 0x14416b1194ca440000, 0xe6a6c6014e2440000, 0x1acb20a434da440000, 0x12c1687014ca440000, 0x174d418194e2440000, 0x2d80d0634da440000, 0x2b903a214ca440000, 0x19cb2c6014ca440000, 0x12ca037014ca440000, 0x2d9a0a0b4da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 138], checked_leaf (checkRow_sound (codes := [0x13594181b4ca440000, 0x14494085b4ca440000, 0x14416831b4ca440000, 0x1a4b418194da440000, 0x2cb408594da440000, 0x12c1403194da440000, 0x1449432214da440000, 0x25b032234ca440000, 0x2d8286614da440000, 0x2d9006634ca440000, 0x104b438434ca440000, 0x1342057014da440000, 0x24b438414da440000, 0x1a40457034ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 140], checked_leaf (checkRow_sound (codes := [0x184d283194ea440000, 0x1600ec2194e2440000, 0x1a0a241594ca440000, 0x16095ca194ca440000, 0x1ad15c2214da440000, 0x1a0aec2214da440000, 0x1a8b632214da440000, 0x289616214da440000, 0x12db042194da440000, 0x1281a4a194ca440000, 0x289642194da440000, 0x106b058194ca440000, 0x34b418194e2440000, 0x12e12ca194ca440000, 0xc4b058c14ca440000, 0x1a5ac57014ca440000, 0x2b9457014ca440000, 0x16402b3014da440000, 0xec0258c14ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x144a19b044ca440000, 0x1589317444ca440000, 0x1589606444ca440000, 0x1609682c44ca440000, 0x17096c6444da440000, 0x12831e22c4da440000, 0xe88286644ca440000, 0x2896b21c4ca440000, 0x128234a1c4ca440000, 0x12820531c4da440000, 0x12830115c4da440000, 0x12d1a521c4ca440000, 0x12b01d3044ca440000, 0xec11806c4ca440000, 0x12d019b044ca440000, 0x12d1056444da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290], checked_children (n := 0) [row586, row587, row588, row589, row590, row591] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 521, 259], checked_leaf (checkRow_sound (codes := [0x262d90a0252da440000, 0x271d94a0342da440000, 0x159c3558032e2440000, 0x6b2dd0b8022da440000, 0x27a898c41d2e2440000, 0x6b2d00b9022da440000, 0x3ba5b638022ca440000, 0x47a394ca022da440000, 0x552b0159032ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 521], checked_children (n := 0) [row584] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 522], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 1) [row582, row583, row585, row592, row597, row598] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 265, 131], checked_leaf (checkRow_sound (codes := [0x126d688c22ca440000, 0x135ce18022da440000, 0x1319688c22da440000, 0x134ba88c22ca440000, 0x13579d1022ca440000, 0x11d9b31422ca440000, 0x25b2c01a2ca440000, 0x186a2c11a2ca440000, 0x1a5b018c22da440000, 0x12ba019022da440000, 0x135a048c22ca440000, 0x1a576c8022ca440000, 0x128a2181a2da440000, 0x1dbb38222ca440000, 0x12e7298022da440000, 0x12d18481a2ca440000, 0x1cb6c8c22ca440000, 0x128ce89022ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 265], checked_children (n := 0) [row580] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 266, 137], checked_leaf (checkRow_sound (codes := [0x160a240996ca440000, 0x20b628196ca440000, 0x1439455016ca440000, 0x1656055016ca440000, 0x12cac05016ca440000, 0x1646288816ca440000, 0x1d8ad1016ca440000, 0x16462a1016ca440000, 0x1589655016ca440000, 0x1640e88116ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 266], checked_children (n := 0) [row578] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 273], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 131], checked_leaf (checkRow_sound (codes := [0x199d6c1014da440000, 0x101b2c0c14da440000, 0x1052ec1014da440000, 0x16666c8014da440000, 0x12b0651014da440000, 0x1291689014da440000, 0x1ab160b014da440000, 0x12bd05b014da440000, 0x135d448194da440000, 0x1a56658014da440000, 0x25665b014da440000, 0x2e66c1014da440000, 0x1606651014da440000, 0x1a0768b014da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 133], checked_leaf (checkRow_sound (codes := [0x15eac59014ca440000, 0x1acd458c14ca440000, 0x1a6b058c14ca440000, 0x105b2c0c14ca440000, 0x105b2c0c14ca440000, 0x2cd358194ca440000, 0x2dd358194ca440000, 0x2dda48194ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 137], checked_leaf (checkRow_sound (codes := [0x12cd688c14ca440000, 0x1037689014ca440000, 0x1849688c14ca440000, 0x1358dd8014ca440000, 0x1a515b1014ca440000, 0x105aec1014ca440000, 0x105b2c0c14ca440000, 0x20b638194ca440000, 0x11d15e8214ca440000, 0x14072b8214ca440000, 0x1a5d058194ca440000, 0x140ae48194ca440000, 0x1a4d688194ca440000, 0x118b288c14ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 138], checked_leaf (checkRow_sound (codes := [0x1601a885b4ca440000, 0x160a2831b4ca440000, 0x15c131b034ca440000, 0x1646283034ca440000, 0x15c141a234ca440000, 0x144ac4a234ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x173a689014da440000, 0x144a688c14da440000, 0x103a60b014da440000, 0x12e621b014da440000, 0x13460db014da440000, 0x103a6c1014da440000, 0x103b2c0414da440000, 0x103d291014da440000, 0x1a57618014da440000, 0x12c6291014da440000, 0x34b618194da440000, 0x100b618194da440000, 0x25761b014da440000, 0x2474db014da440000, 0x25761b014da440000, 0x1a870db014da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 266], checked_leaf (checkRow_sound (codes := [0x2b601a885b4ca440000, 0x2b60a2831b4ca440000, 0x2d5c131b034ca440000, 0x2b646283034ca440000, 0x295c141a234ca440000, 0x2344ac4a234ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289], checked_children (n := 0) [row570, row571, row572, row573, row574, row575] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 131], checked_leaf (checkRow_sound (codes := [0x12e9842c54ca440000, 0x11d7a42054ca440000, 0x12ba853046ca440000, 0x1287603026ca440000, 0x12e668b026ca440000, 0x11d8ee2044ca440000, 0x12c0ea0446ca440000, 0x1660ec21a8ca440000, 0x1650a02c58ca440000, 0x1600e405d4ca440000, 0x12d1098c54da440000, 0x12cb818c54ca440000, 0x12ccc3a444ca440000, 0x17416421e4ca440000, 0x164cc1a444da440000, 0x164601a444da440000, 0x1cb6c2c28ca440000, 0x15c1052c44ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 133], checked_leaf (checkRow_sound (codes := [0x11d7445818ca440000, 0x12ccec4016ca440000, 0x174b444c18ca440000, 0x1287605016ca440000, 0x25ac44198ca440000, 0x1741605416ca440000, 0x2c7328296ca440000, 0x105a444c18da440000, 0x133aec4018ca440000, 0x12b9407014ca440000, 0x2d72a8216ca440000, 0x15ca044c18ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 137], checked_leaf (checkRow_sound (codes := [0x12eb844c18ca440000, 0x135ccc4018da440000, 0x12e284ac18da440000, 0x1357a85016ca440000, 0x11d8ee8014ca440000, 0x1a515a1016ca440000, 0x1a81a0b194ca440000, 0x20b5a8198ca440000, 0x1a5a0c4c18da440000, 0x1a576c4018ca440000, 0x12cac07014ca440000, 0x12d10ca194da440000, 0x14072a8216ca440000, 0x1cb6c4c18ca440000, 0x11d1058c14ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 138], checked_leaf (checkRow_sound (codes := [0x16616141b8ca440000, 0x160120a5b4ca440000, 0x160a2831b4ca440000, 0x12e1614c18da440000, 0x12ccc58434ca440000, 0x12cac03034ca440000, 0x15c1695038ca440000, 0x1646283034ca440000, 0x164cc58414da440000, 0x164a183014da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 140], checked_leaf (checkRow_sound (codes := [0x12cc21ac64ca440000, 0x1357264016ca440000, 0x1287055016ca440000, 0x12e7455016ca440000, 0x11d9718034ca440000, 0x11c1683034ca440000, 0x160725419aca440000, 0x166114a43ada440000, 0x1600e831d4ca440000, 0x12ca468434da440000, 0x12e8443434da440000, 0x164a0ca434da440000, 0x164a013034da440000, 0x2c66c8454da440000, 0x164144c434da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 145], checked_leaf (checkRow_sound (codes := [0x159ba89014da440000, 0x1443a88c14da440000, 0x1458c8b014da440000, 0x1ac8cd8014da440000, 0x165608b014da440000, 0x12c608b014da440000, 0x14394d1014da440000, 0x1439740414da440000, 0x14394d1014da440000, 0x1ac70d8014da440000, 0x12c60d1014da440000, 0x25b0d8194da440000, 0x14090d8194da440000, 0x1646058414da440000, 0x164a183014da440000, 0x1747058414da440000, 0x1a5d583014da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 161], checked_leaf (checkRow_sound (codes := [0x123ba98026ca440000, 0x103b489026ca440000, 0x1358e98026ca440000, 0x12c0e88426ca440000, 0x1a51583026ca440000, 0x185b0d1026ca440000, 0x1449ac0426ca440000, 0x17472c2026ca440000, 0x13422d1026ca440000, 0x2dd291026ca440000, 0x12d6283026ca440000, 0x1646283026ca440000, 0x1a5141b026ca440000, 0x12d108b026ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 261], checked_leaf (checkRow_sound (codes := [0x5d1d7445818ca440000, 0x4b2ccec4016ca440000, 0x3d74b444c18ca440000, 0x6b287605016ca440000, 0x6a25ac44198ca440000, 0x4d741605416ca440000, 0x2a2c7328296ca440000, 0x6b05a444c18da440000, 0x3b33aec4018ca440000, 0x552b9407014ca440000, 0x2a2d72a8216ca440000, 0x6b5ca044c18ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 265], checked_leaf (checkRow_sound (codes := [0x3b2eb844c18ca440000, 0x6b35ccc4018da440000, 0x2d2e284ac18da440000, 0x4b357a85016ca440000, 0x351d8ee8014ca440000, 0x2ba515a1016ca440000, 0x35a81a0b194ca440000, 0x2a20b5a8198ca440000, 0x6ba5a0c4c18da440000, 0x3ba576c4018ca440000, 0x552cac07014ca440000, 0x652d10ca194da440000, 0x2b4072a8216ca440000, 0x6a1cb6c4c18ca440000, 0x551d1058c14ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 268], checked_leaf (checkRow_sound (codes := [0x352cc21ac64ca440000, 0x53357264016ca440000, 0x53057285016ca440000, 0x432e7455016ca440000, 0x351d9718034ca440000, 0x351c1683034ca440000, 0x6360725419aca440000, 0x2d66114a43ada440000, 0x55600e831d4ca440000, 0x452ca468434da440000, 0x152e8443434da440000, 0x6564a0ca434da440000, 0x5564a013034da440000, 0x642c66c8454da440000, 0x5564144c434da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290], checked_children (n := 0) [row559, row560, row561, row562, row563, row564, row565, row566, row567, row568] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 137], checked_leaf (checkRow_sound (codes := [0x12e90d4016da440000, 0x14532c0816da440000, 0x16598a8016da440000, 0x12c3721016da440000, 0x12d00c5016da440000, 0x1a5b644016ca440000, 0x12ca027016ca440000, 0x359345416ca440000, 0x2436ab016da440000, 0x1351032116ea440000, 0x1ad8608116da440000, 0x128d445016ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 138], checked_leaf (checkRow_sound (codes := [0x104b508436ca440000, 0x12ca023036ca440000, 0x164a2c4416da440000, 0x1641423016da440000, 0x1641442136ca440000, 0x1641840536ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 145], checked_leaf (checkRow_sound (codes := [0x144b485016da440000, 0x105a640816da440000, 0x1351085016da440000, 0x12c050b016da440000, 0x25b0d5016da440000, 0x24a6ab016da440000, 0x12d0244416da440000, 0x1641423016da440000, 0x2d1240516da440000, 0x146b042116da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 161], checked_leaf (checkRow_sound (codes := [0x1053343426da440000, 0x185b34a426ca440000, 0x1859a58426da440000, 0x253343426da440000, 0x35b34a426ca440000, 0x359a58426da440000, 0x160b04a426da440000, 0x160b20a426da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 162], checked_leaf (checkRow_sound (codes := [0x126a4ca026da440000, 0x101b283026da440000, 0x134a698026da440000, 0x1749688426ca440000, 0x1343683026da440000, 0x1acb0ca026ca440000, 0x104b588426ca440000, 0x1443608426da440000, 0x12ca033026ca440000, 0x164a0ca426da440000, 0x16400d8426da440000, 0x1641413026da440000, 0x2e94580a6da440000, 0x12e80414a6da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265], checked_leaf (checkRow_sound (codes := [0x592e90d4016da440000, 0x1b4532c0816da440000, 0x2b6598a8016da440000, 0x1b2c3721016da440000, 0x6b2d00c5016da440000, 0x3ba5b644016ca440000, 0x552ca027016ca440000, 0x3c359345416ca440000, 0x1c2436ab016da440000, 0x69351032116ea440000, 0x1bad8608116da440000, 0x3b28d445016ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 266], checked_leaf (checkRow_sound (codes := [0x63053605016da440000, 0x5334202b016da440000, 0x68259284416da440000, 0x55641423016da440000, 0x5826b200516da440000, 0x5344a448116da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292], checked_children (n := 0) [row551, row552, row553, row554, row555, row556, row557] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 290], checked_leaf (checkRow_sound (codes := [0x6503b291022da440000, 0x65439691022da440000, 0x552c6291022da440000, 0x6505a298c22da440000, 0x6345660b022da440000, 0x5363a40b022da440000, 0x642596c0422da440000, 0x554092981a2da440000, 0x642c8e88422da440000, 0x5564a183022da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292], checked_leaf (checkRow_sound (codes := [0x63053605032da440000, 0x5334202b032da440000, 0x68259284432da440000, 0x55641423032da440000, 0x5826b200532da440000, 0x5344a448132da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522], checked_children (n := 0) [row548, row549] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 1) [row547, row550, row558, row569, row576, row577, row579] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 2) [row546, row581, row600, row612] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 3) [row545, row617, row645, row681, row697, row711, row716, row721, row725] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 1) [row543] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 2) [row542] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 1) [row538, row539] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 1) [row535, row536] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 1) [row532, row533] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 1) [row526, row527, row528, row529, row530] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 262], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0x1252b1a03713440000, 0xecc52801ae3440000, 0x10a15d0c4853440000, 0x24d5c2466ab440000, 0x160a2228435b440000, 0x114d4a20571b440000, 0xe0c81b018d3440000, 0x11d2b52048d3440000, 0x24316615a5b440000, 0x11cd2aa012d3440000, 0x1462240d5a63440000, 0x1a9098ac4853440000, 0x1a401524271b440000, 0x104baaa19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x1252b1605713440000, 0xecc52204ae3440000, 0x24d5cc416ab440000, 0x2675544332b440000, 0x24315013a5b440000, 0x11cd2a2052d3440000, 0x10522c41385b440000, 0x12cc9c203353440000, 0x2431501565b440000, 0x105310a1465b440000, 0x1640a844331b440000, 0x1a401544171b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266], checked_children (n := 0) [row522, row523] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0x1a011588325b440000, 0x1549a1a0329b440000, 0xe040dd042d3440000, 0x11d5a98042d3440000, 0x245a8641713440000, 0x1648b0a1325b440000, 0x11d516605263440000, 0x146120ad5263440000, 0x10516261425b440000, 0x12c4f1606313440000, 0x25aa0a1325b440000, 0x1848a811325b440000, 0x10588581325b440000, 0x25ad40c4253440000, 0x160d53041713440000, 0x2dcd1844753440000, 0x184d54a1c253440000, 0x10442ba1c253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 268], checked_children (n := 0) [row520] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 1) [row519, row521, row524] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 261, 131], checked_leaf (checkRow_sound (codes := [0xe4ba9802653440000, 0x16cc528052e3440000, 0x1a415d0c2253440000, 0x1641582428d3440000, 0x1a0a2a88325b440000, 0x154d4c202b1b440000, 0xe0b41702313440000, 0x11d935202653440000, 0x16401561425b440000, 0x11cd2aa03253440000, 0x146a240d5263440000, 0x1a51588c2253440000, 0x1a502c2426d3440000, 0x144ba581a253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 261], checked_children (n := 0) [row517] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 262], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 131], checked_leaf (checkRow_sound (codes := [0xe4b8d602853440000, 0x1641418426d3440000, 0x162c2d64445b440000, 0x1a0a2c28345b440000, 0x154d49a0351b440000, 0x11d931602a53440000, 0x11d930642a53440000, 0x16402b21445b440000, 0x144a2461545b440000, 0x105a0c05351b440000, 0x12cd59602853440000, 0x18591161585b440000, 0x1606a4043a53440000, 0x1289ad2c2853440000, 0x106b2a306653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 133], checked_leaf (checkRow_sound (codes := [0x1611282846d3440000, 0xe4b8d403853440000, 0x1641414446d3440000, 0x12d99a801653440000, 0x1a0a2c68145b440000, 0x154d4960551b440000, 0x11d931403a53440000, 0x25c550446d3440000, 0x16402b81145b440000, 0x185b2461145b440000, 0x25ccd214753440000, 0x1858e5811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 134], checked_leaf (checkRow_sound (codes := [0x1a51018816d3440000, 0xe4c6b405853440000, 0x26b2304245b440000, 0x12d994203653440000, 0x154d4d60151b440000, 0x11d930443a53440000, 0x166050a446d3440000, 0x12cd4b403853440000, 0x18532261585b440000, 0x24d610116d3440000, 0x1449442116d3440000, 0x105941053713440000, 0x12d083843463440000, 0x1289a94c5853440000, 0x105a205296d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 137], checked_leaf (checkRow_sound (codes := [0x1611288816d3440000, 0xe4b8b405853440000, 0x1641444416d3440000, 0x26b1404345b440000, 0x12d99a204653440000, 0x19982a0c5853440000, 0x24b4881345b440000, 0x144a24a1345b440000, 0x18496c21345b440000, 0x12cd59403853440000, 0x591115385b440000, 0x532215385b440000, 0x263640116d3440000, 0x1449440516d3440000, 0x1449442116d3440000, 0x1640a884345b440000, 0x11d8102c5853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289], checked_children (n := 0) [row511, row512, row513, row514] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 1) [row510, row515, row516] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 2) [row509, row518, row525, row531, row534, row537, row540] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 1) [row507] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 2) [row506] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 1) [row502, row503] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0xf4c2d302653440000, 0x131b1ba02853440000, 0xe9935102653440000, 0x13441b345853440000, 0x1a1b02ac6853440000, 0x12b932203a53440000, 0x12dd182c2853440000, 0x164c318c2a53440000, 0x169118ac2853440000, 0x16054c2c3b13440000, 0x17102c302ad3440000, 0x16302c242ad3440000, 0x12ca1181ba53440000, 0x129100b5a853440000, 0x12e10035a853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261, 134], checked_leaf (checkRow_sound (codes := [0x12cd59403853440000, 0x131b1d403853440000, 0xc1930505653440000, 0x104159543853440000, 0x118360a83853440000, 0x1630604458d3440000, 0x135951603853440000, 0x103151d018d3440000, 0x103151d042d3440000, 0x1a5b11603853440000, 0x26a142c3853440000, 0x12dd014c3853440000, 0x15c121085653440000, 0x12912a0458d3440000, 0x17418b503a53440000, 0x1691054c3853440000, 0x1605616c1b13440000, 0x12d801683853440000, 0x129982743853440000, 0x12d22015b853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261], checked_children (n := 0) [row495, row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 1) [row494, row497, row498, row499, row500] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 1) [row489, row490, row491, row492] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 1) [row486, row487] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 1) [row483, row484] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 137, 134], checked_leaf (checkRow_sound (codes := [0xf1985503353440000, 0xf1b63c04293440000, 0x131883b442d3440000, 0x1a1b60cc4293440000, 0x12b866605293440000, 0x23a65044693440000, 0x1352ec604293440000, 0x10314e304693440000, 0x1663546042d3440000, 0x25a0b8c4293440000, 0x23a0d503313440000, 0x129a02a446d3440000, 0x1703a56c4293440000, 0x16c183b03293440000, 0x12e985845693440000, 0x16e060065693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 137], checked_children (n := 0) [row478] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x11cd69604293440000, 0xe9930b03293440000, 0x34a296c4293440000, 0x1a3b29604293440000, 0x26a60644693440000, 0x135ad1604313440000, 0x14318d701893440000, 0x1a58e9604293440000, 0x26a232c4293440000, 0x23a21b03293440000, 0x2cae90c4293440000, 0x12916b044693440000, 0x160a616c5893440000, 0x163021445753440000, 0x12c08c61d353440000, 0x129986943293440000, 0x12dd01a1c293440000, 0x2d3a0163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 138], checked_children (n := 0) [row476] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 140, 131], checked_leaf (checkRow_sound (codes := [0xe998d602913440000, 0x1752e3205893440000, 0x298e50c1893440000, 0x1ad8616028d3440000, 0x198941642913440000, 0x12b366203893440000, 0x165cdca01893440000, 0xee948303893440000, 0x299588c1893440000, 0x17495ca01693440000, 0x259a8701693440000, 0x1350c1ac4293440000, 0x174121a426d3440000, 0x12d98181d293440000, 0x16884311d293440000, 0x12898182b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 140], checked_children (n := 0) [row474] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a9d287022d3440000, 0x17585c602313440000, 0x181b057022d3440000, 0x144a5c0c2313440000, 0x1a0b287022d3440000, 0x10cced801693440000, 0xee929103293440000, 0xcac5901693440000, 0x17431b801a93440000, 0x128303ac1893440000, 0x12d218ac4293440000, 0x158931045693440000, 0x160b0c2c3a93440000, 0x17501c242713440000, 0x15dc0c305693440000, 0x1ac62cc21693440000, 0x128300d59893440000, 0x2c328819a93440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 134], checked_leaf (checkRow_sound (codes := [0x1a99435062d3440000, 0x175863403313440000, 0x171983b03293440000, 0x144a604c3313440000, 0x11d060a44693440000, 0x11c171741893440000, 0xc5901b03293440000, 0x12c1696c1893440000, 0x1a5065643893440000, 0x11e965201693440000, 0x10314e704293440000, 0x126af1a01693440000, 0x26a212c3893440000, 0x24a6c0c3293440000, 0x1290ec044693440000, 0x1611352c5893440000, 0x160b216c1a93440000, 0x15d205844693440000, 0x168806663a93440000, 0x129803a43893440000, 0x12d06005b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x1a9d285032d3440000, 0x17585c403313440000, 0x181b055032d3440000, 0x1a0b285032d3440000, 0x11d064045693440000, 0x135aca801713440000, 0x10318d903293440000, 0x1662ea801713440000, 0x26a1a841713440000, 0x120a0bac1893440000, 0x1a90ed444713440000, 0x160931443ad3440000, 0x1688ccb01693440000, 0x17501c441713440000, 0x15dc0cb01693440000, 0x2c035659893440000, 0x168830463ad3440000, 0x2c760a0b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x15cd65601293440000, 0xee928701293440000, 0x1a41656c1293440000, 0x173921601a93440000, 0x35860843693440000, 0x1358e5601293440000, 0x14318d704293440000, 0x1669516018d3440000, 0x26a232c1893440000, 0x25625701293440000, 0x24aec0c1293440000, 0x12912c043693440000, 0x160a616c4a93440000, 0x165021a43693440000, 0x12c174619293440000, 0x1ac8c4741293440000, 0x1ad904a19293440000, 0x2dd20159293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 140], checked_leaf (checkRow_sound (codes := [0x14d9ab4042d3440000, 0x1752e3a04293440000, 0x1852e04c4313440000, 0x160985703293440000, 0x11d120a41693440000, 0x121d6c603293440000, 0xee948704293440000, 0x133969601893440000, 0x35918841693440000, 0x104b917418d3440000, 0x18305db04293440000, 0x1a512b2c1893440000, 0x1a0ae1b01693440000, 0x252ec0c4293440000, 0x12872c041693440000, 0x1609752c1893440000, 0x1750e1a44693440000, 0x15e225844693440000, 0x128806359893440000, 0x12d103059893440000, 0x128b03a43893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0xf5385901693440000, 0x185385901693440000, 0x170b0eb01693440000, 0x19d384b01693440000, 0x1ad0cd901693440000, 0x1ad0cd901693440000, 0x19cb4d801693440000, 0x118b45841693440000, 0x171ae5801693440000, 0x12eacd801693440000, 0x2dc29901693440000, 0x1ab18d901693440000, 0x2b965841693440000, 0x2cacd101693440000, 0x1cba5041693440000, 0x19c94d801693440000, 0x1653a5101693440000, 0x135a08b01693440000, 0x1a421d941693440000, 0x12502d841693440000, 0x1b0868b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x173983b01293440000, 0x12cce3a01293440000, 0x1658856c1313440000, 0x144ae04c1313440000, 0x1a4adcc01293440000, 0x15d918b01293440000, 0x2c61cb01293440000, 0x17411cac1293440000, 0x12e754201713440000, 0x1031ac701293440000, 0x160d54ac1313440000, 0x2ca238c1293440000, 0x1608147412d3440000, 0x12d0c44c1313440000, 0x1640e1cc1a93440000, 0x174d428c1313440000, 0x170d216c1a93440000, 0x166821cc1a93440000, 0x163a048c1293440000, 0x16c1620c1313440000, 0x170820559313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 148], checked_leaf (checkRow_sound (codes := [0xf4965201693440000, 0x165985301693440000, 0x185b28301693440000, 0x15e968301693440000, 0x185a1c301693440000, 0x2562c301693440000, 0x1cb48b01693440000, 0x198a2c301693440000, 0x13515c301693440000, 0x1a572c201693440000, 0x2e10db01693440000, 0x1ab16c301693440000, 0x35629901693440000, 0x1dd65301693440000, 0x1d960841693440000, 0x17476c201693440000, 0x16096c041693440000, 0x17680db01693440000, 0x12dc25301693440000, 0x103165301693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261], checked_children (n := 0) [row461, row462, row463, row464, row465, row466, row467, row468] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x1ad3287022d3440000, 0x1ae90c6022d3440000, 0x18cb287022d3440000, 0x1acc6c0c2313440000, 0x1309286422d3440000, 0x12b86cc03293440000, 0x160931a42753440000, 0x160b0cac3293440000, 0x16601c642353440000, 0x174224ac2353440000, 0x2c03585b293440000, 0x2ca08b1b293440000, 0x2e700a63293440000, 0x2bd08a23293440000, 0x2c708a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x1ad3285032d3440000, 0x1ae90c4032d3440000, 0x18cb285032d3440000, 0x1309284432d3440000, 0x1ac05c045693440000, 0x135aca803313440000, 0x10318d901693440000, 0x1663628032d3440000, 0x26a1a843313440000, 0x1a0a0aac4313440000, 0x129a18444713440000, 0x160931445753440000, 0x1688ccb03293440000, 0x16601c443353440000, 0x17522c5032d3440000, 0x2c03565c293440000, 0x1a8818465753440000, 0x2c760a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 134], checked_leaf (checkRow_sound (codes := [0x1ad9435012d3440000, 0x1ae9234012d3440000, 0x174883b012d3440000, 0x1acc604c5313440000, 0x12b866605293440000, 0x2b862045713440000, 0x135ad4601313440000, 0x10314e304693440000, 0x1663546042d3440000, 0x25a0b8c4293440000, 0x2562b501313440000, 0x129a02843713440000, 0x160b256c1293440000, 0x16c0c3b01293440000, 0x1a8802a63753440000, 0x2c86006b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x169985703293440000, 0xee863a04293440000, 0x12dc60ac4293440000, 0x198943444313440000, 0x12b366604293440000, 0x2b962041713440000, 0x158c620c4313440000, 0x101b9eb03293440000, 0x143075304693440000, 0x1a0129b03293440000, 0x120b5d843293440000, 0x160da95032d3440000, 0x12d0c2841713440000, 0x19d8052c1893440000, 0x174125643293440000, 0x174c0c943293440000, 0x2c80466b293440000, 0x2c903069693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 148], checked_leaf (checkRow_sound (codes := [0x135b234012d3440000, 0x1a59435012d3440000, 0x174d604c1313440000, 0x2c76a1012d3440000, 0x1989620c1313440000, 0x13515c701293440000, 0x25d147412d3440000, 0x2c15c8c1293440000, 0x2595cac1293440000, 0x34a235012d3440000, 0x1a5b234012d3440000, 0x19d9608c1293440000, 0x105d226292d3440000, 0x1a8ba20c1313440000, 0x144b5c819293440000, 0x1a8160599313440000, 0x144163ac1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265], checked_children (n := 0) [row455, row456, row457, row458, row459] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 131], checked_leaf (checkRow_sound (codes := [0xf598d602313440000, 0x1752e3205893440000, 0x298e50c1893440000, 0x1ad8616028d3440000, 0x1309416428d3440000, 0x12b366203893440000, 0x125cdca01293440000, 0xee948303893440000, 0x299588c1893440000, 0x1748dca01293440000, 0x25958701293440000, 0x12c0c58c1293440000, 0x174121a43693440000, 0x128806959293440000, 0x2d943119293440000, 0x1288c5819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 133], checked_leaf (checkRow_sound (codes := [0x14d9ab4018d3440000, 0x1752e3a01893440000, 0x1052e0ac1893440000, 0x160985701693440000, 0x11d120a43293440000, 0xe1d75604293440000, 0xee948701893440000, 0x133969604293440000, 0x35918843293440000, 0x106ad1744313440000, 0x18305db01893440000, 0x1a512b2c4293440000, 0x1a0ae1b03293440000, 0x26ae90c4293440000, 0x160725043293440000, 0x1609752c4293440000, 0x174121645693440000, 0x16622c845693440000, 0x12880635c293440000, 0x12d10305c293440000, 0x128b03a44693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 134], checked_leaf (checkRow_sound (codes := [0x175319a03893440000, 0x299282c3893440000, 0x1ad90b4018d3440000, 0x12b331605893440000, 0x35913043313440000, 0x120b8c741693440000, 0xc5809b03893440000, 0x1a4829741693440000, 0x1a082d701693440000, 0x1a512b843293440000, 0x106b8bb03293440000, 0x10306bb04293440000, 0x1a51298c3293440000, 0x160129703293440000, 0x1a0a6a703313440000, 0x26b4c0c3293440000, 0x12d013843313440000, 0x1709a1ac1893440000, 0x16622ca44693440000, 0x2d94031b293440000, 0x12d10085b293440000, 0x2eb00663293440000, 0x1a8300a65693440000, 0x16c100665693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x169985701693440000, 0xee863a01893440000, 0x1ad860ac1893440000, 0x1309434418d3440000, 0x12b366601893440000, 0x358e2043313440000, 0x118a650c1893440000, 0x106af1b03293440000, 0x18305d305893440000, 0x16012b303293440000, 0x160761b03293440000, 0x1a0a6b503313440000, 0x12d0c2843313440000, 0x19d8052c4293440000, 0x174125641693440000, 0x174c0c941693440000, 0x2e806363293440000, 0x2c90306b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x1b59585012d3440000, 0x2cae04c1313440000, 0x1ad8634018d3440000, 0x269585012d3440000, 0x15c120ac1293440000, 0x160d735012d3440000, 0x164819ac1a93440000, 0x12b9b4601293440000, 0x198b018c1893440000, 0x12cce3a01293440000, 0x16412bac1293440000, 0x16811d8c1293440000, 0x1a8b947012d3440000, 0x1442e54c1953440000, 0x1609758c1293440000, 0x11896c0c1293440000, 0x12e845c19893440000, 0x128d01159893440000, 0x1288434298d3440000, 0x168d050e1293440000, 0x1447288c1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x1ac71e401313440000, 0x2c7284c1313440000, 0x174b054c1313440000, 0x12bb31601893440000, 0x118b282c1893440000, 0x1a56e1c01893440000, 0x15d8c1b01893440000, 0x2dac44c1313440000, 0x258c3b01293440000, 0x19d1aa8c1313440000, 0x12baa6601313440000, 0x1830ed301893440000, 0x1b515c2c1893440000, 0x1680ec2c1893440000, 0x1a0b5a701313440000, 0x257610c1893440000, 0x174a2c2c1893440000, 0x118b540c1313440000, 0x2bb442c1893440000, 0x19eb442c1893440000, 0x1b5a1c419313440000, 0x168824159293440000, 0x130a24159293440000, 0x16862c4c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x1759583022d3440000, 0x259583022d3440000, 0x1a5b232022d3440000, 0x358e3042313440000, 0x1a8b206428d3440000, 0x126aec203293440000, 0x1a58ec203293440000, 0x25958303293440000, 0x35918644293440000, 0x1a8b03843893440000, 0x101bb3b022d3440000, 0x1a0acd704293440000, 0x1a0a6b702313440000, 0x160720645293440000, 0x170871ac4893440000, 0x1189690c4293440000, 0x128b05843693440000, 0x2cb28063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268], checked_children (n := 0) [row447, row448, row449, row450, row451, row452, row453] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 1) [row446, row454, row460, row469, row470, row471, row472, row473, row475, row477, row479, row480, row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 138, 133], checked_leaf (checkRow_sound (codes := [0x12eb2c4016d3440000, 0x14480d5016d3440000, 0x2d9088816d3440000, 0x174d14a016d3440000, 0x35950b016d3440000, 0x1ae1559016d3440000, 0x18088db016d3440000, 0x2c08db016d3440000, 0x1b0b559016d3440000, 0x1609455016d3440000, 0x1a01655016d3440000, 0x1a612c5416d3440000, 0x170815b016d3440000, 0x174b2c0116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 138], checked_children (n := 0) [row442] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 140, 131], checked_leaf (checkRow_sound (codes := [0x145a0b9022d3440000, 0x135323a022d3440000, 0x2dd291022d3440000, 0x2694b1022d3440000, 0x1663226052d3440000, 0x247691022d3440000, 0x1647751022d3440000, 0x16510bb022d3440000, 0x1a53047422d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 140], checked_children (n := 0) [row440] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 162, 137], checked_leaf (checkRow_sound (codes := [0x135321a034d3440000, 0x1a5829d034d3440000, 0x165d20a434d3440000, 0x253250434d3440000, 0x1a5d250434d3440000, 0x100b4c3034d3440000, 0x250653034d3440000, 0x2514c8434d3440000, 0x268653434d3440000, 0x160061b034d3440000, 0x1ad061b034d3440000, 0x1ad9608434d3440000, 0x1351a0b0b4d3440000, 0x174960a0b4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 162], checked_children (n := 0) [row436] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 134], checked_leaf (checkRow_sound (codes := [0x14480bb014d3440000, 0x1b4b21a014d3440000, 0x35b291014d3440000, 0x1a6b203414d3440000, 0x1a89683014d3440000, 0x185ae99014d3440000, 0x14482bb014d3440000, 0x1aea299014d3440000, 0x1a582bb014d3440000, 0x258e91014d3440000, 0x1608c53014d3440000, 0x1ac8ec2014d3440000, 0x160161b014d3440000, 0x35d63b014d3440000, 0x165d2c2014d3440000, 0x1289453014d3440000, 0x1a512bb014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 138], checked_leaf (checkRow_sound (codes := [0x1358698034d3440000, 0x14480d3034d3440000, 0x1a1954a032d3440000, 0x219a85032d3440000, 0x258691034d3440000, 0x1609456414d3440000, 0x1669458434d3440000, 0x1601633014d3440000, 0x2cb088434d3440000, 0x1ae1653014d3440000, 0x16c1a58414d3440000, 0x1289853014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 140], checked_leaf (checkRow_sound (codes := [0x145a0b9014d3440000, 0x135323a014d3440000, 0x2dd291014d3440000, 0x35b0b1014d3440000, 0x12eb226012d3440000, 0x247691014d3440000, 0x1a476a1012d3440000, 0x16510bb014d3440000, 0x1a53047414d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0x135b232014d3440000, 0x1aeb283014d3440000, 0x1a1b207414d3440000, 0x130b20a414d3440000, 0x14481d3014d3440000, 0x35a2c3014d3440000, 0x1a181db014d3440000, 0x1a8a253014d3440000, 0x25a233014d3440000, 0x1acb232014d3440000, 0x2cb188414d3440000, 0x17496c2014d3440000, 0x17496c0414d3440000, 0x16111db014d3440000, 0x1281653014d3440000, 0x1b016c3014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 148], checked_leaf (checkRow_sound (codes := [0x1658ab1012d3440000, 0x136b21a014d3440000, 0x3296e1012d3440000, 0x174d6a1012d3440000, 0x347751012d3440000, 0x2d8ab1012d3440000, 0x1a476a8012d3440000, 0x1ae942b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259], checked_children (n := 0) [row430, row431, row432, row433, row434] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 131], checked_leaf (checkRow_sound (codes := [0x1749542032d3440000, 0x1748a83032d3440000, 0x1ac8a1a032d3440000, 0x2c8a88432d3440000, 0x269691022d3440000, 0x128b046422d3440000, 0x1a5b252022d3440000, 0x1601633022d3440000, 0x298a8b032d3440000, 0x12c1a63422d3440000, 0x16c0a58432d3440000, 0x1289423032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 133], checked_leaf (checkRow_sound (codes := [0x12eb2c4012d3440000, 0x1748a87012d3440000, 0x1a5d448812d3440000, 0x174b146012d3440000, 0x35950b012d3440000, 0x1409557012d3440000, 0x100aac7012d3440000, 0x2e0a5b012d3440000, 0x2c1557012d3440000, 0x1609455012d3440000, 0x1601635012d3440000, 0x1a60ac7412d3440000, 0x170815b012d3440000, 0x1689046112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 134], checked_leaf (checkRow_sound (codes := [0x135b614042d3440000, 0x1b5a817042d3440000, 0x166b442842d3440000, 0x1a5a856442d3440000, 0x1351552242d3440000, 0x100aa33442d3440000, 0x100aab3042d3440000, 0x2e0a9b042d3440000, 0x250ac6442d3440000, 0x1a00ac3442d3440000, 0x1b0a295042d3440000, 0x128a234442d3440000, 0x1a5b294042d3440000, 0x1290ad6242d3440000, 0x120a8066c2d3440000, 0x13515422c2d3440000, 0x1251406542d3440000, 0x2cc2c2142d3440000, 0x1843ac5442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x1409553032d3440000, 0x100aac3032d3440000, 0x2c1553032d3440000, 0x250ac8432d3440000, 0x128b044432d3440000, 0x12d1423032d3440000, 0x1601615032d3440000, 0x129015b032d3440000, 0x1689042132d3440000, 0x1289280532d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x1b5a147012d3440000, 0x26b608812d3440000, 0x1659946012d3440000, 0x136b50b012d3440000, 0x12e1539012d3440000, 0x2e0acb012d3440000, 0x2c153b012d3440000, 0x1a80a5b012d3440000, 0x269685012d3440000, 0x1a5b254012d3440000, 0x12d1427012d3440000, 0x13596c4012d3440000, 0x120a15b012d3440000, 0x174b288112d3440000, 0x2cc2c8112d3440000, 0x1289427012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 146], checked_leaf (checkRow_sound (codes := [0x1700a96242d3440000, 0x25d418842d3440000, 0x2ca846442d3440000, 0x36b552242d3440000, 0x1408ab3442d3440000, 0x2e0ad3042d3440000, 0x250ac6442d3440000, 0x1a80ad3042d3440000, 0x1a90ad7042d3440000, 0x1610147442d3440000, 0x26a8066c2d3440000, 0x595422c2d3440000, 0x160b406542d3440000, 0x170d403142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 148], checked_leaf (checkRow_sound (codes := [0x1ad0ac7012d3440000, 0x1645457012d3440000, 0x25b058812d3440000, 0x34d42b012d3440000, 0x1a5d42b012d3440000, 0x128aab9012d3440000, 0x128563b012d3440000, 0x28566b012d3440000, 0x35d2ab012d3440000, 0x34ba85012d3440000, 0x1a4b546012d3440000, 0x128a157012d3440000, 0x2c5457012d3440000, 0x1280ad7012d3440000, 0x166a86b012d3440000, 0x125a86b012d3440000, 0x251658112d3440000, 0x185d2d5012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x1749616022d3440000, 0x1a59616022d3440000, 0x259a86422d3440000, 0x26b703022d3440000, 0x166b703022d3440000, 0x14096b3022d3440000, 0x2c16b3022d3440000, 0x2c1ac6422d3440000, 0x1681a53022d3440000, 0x130b056422d3440000, 0x1a5b216022d3440000, 0x12d1417022d3440000, 0x1289417022d3440000, 0x1853a5b022d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266], checked_children (n := 0) [row421, row422, row423, row424, row425, row426, row427, row428] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 1) [row420, row429, row435, row437, row438, row439, row441, row443, row444] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 1) [row411, row412, row413, row414, row415, row416, row417, row418] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 137, 134], checked_leaf (checkRow_sound (codes := [0x17518d421713440000, 0x15c204a83313440000, 0x161602845713440000, 0x1610a96c5913440000, 0x171045505713440000, 0x163045445713440000, 0x14d185423313440000, 0x170845423313440000, 0x168204aa3313440000, 0x2d203563313440000, 0x12e585845713440000, 0x1a8844543313440000, 0x12e843543313440000, 0x12b042845713440000, 0x16e050065713440000, 0x12b108153313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 137], checked_children (n := 0) [row407] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 140, 131], checked_leaf (checkRow_sound (codes := [0x131adca02313440000, 0x1ac7a1602313440000, 0xc5a0b302913440000, 0x2ca216c2313440000, 0x1a535c202713440000, 0x25a588c2313440000, 0x12bc51a03913440000, 0x198a0b842913440000, 0x17514c622313440000, 0x1690c58c2313440000, 0x16e2c42c2913440000, 0x174381942713440000, 0x174343842713440000, 0x170a41a22713440000, 0x170201d62713440000, 0x170601a62713440000, 0x1683442c2913440000, 0x12d0e9842713440000, 0x16b382705313440000, 0x12820595a313440000, 0x128c0195a313440000, 0x1a8a4311a313440000, 0x2c20571a313440000, 0x128ac181a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 140], checked_children (n := 0) [row405] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161, 134], checked_leaf (checkRow_sound (codes := [0x1ad0ce501713440000, 0x1758cb401913440000, 0x180acd501713440000, 0x144a0b4c1913440000, 0x1a0b43501713440000, 0x11d045843513440000, 0x15d065621513440000, 0x161a03843513440000, 0x163a014c1b13440000, 0x15eb85843513440000, 0x1611616c5513440000, 0x175043443913440000, 0x15dc41b03513440000, 0x15d205843513440000, 0x16a0c1b01713440000, 0x1a8a03a63513440000, 0x129a05843513440000, 0x1ad243b03513440000, 0x12d043843513440000, 0x1ad045443913440000, 0x1aba05063513440000, 0x12b16810b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161, 140], checked_leaf (checkRow_sound (codes := [0x131ae5401713440000, 0x1ac78b401913440000, 0x29a232c4513440000, 0x19d361604513440000, 0x12bc4d604513440000, 0x130a0b444713440000, 0x35898641913440000, 0x2bdab844513440000, 0x14d1a3421b13440000, 0x1650c3841513440000, 0x163d45843513440000, 0x15d2058c1513440000, 0x174344643513440000, 0x166345843513440000, 0x174c41943513440000, 0x12d14c643513440000, 0x16b383b01513440000, 0x12d0c3841513440000, 0x12d0458c1513440000, 0x2ca03319513440000, 0x16c003859513440000, 0x1ac344a43513440000, 0x128ac5843513440000, 0x2cae8063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161], checked_children (n := 0) [row400, row401] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 131], checked_leaf (checkRow_sound (codes := [0x135669802713440000, 0x14405d302713440000, 0xda146c1913440000, 0x1a1ad4a01713440000, 0x21d58501713440000, 0x1a0169842713440000, 0x1682c42c2913440000, 0x160345642713440000, 0x16514b842713440000, 0x1713458c2913440000, 0x144343222713440000, 0x144a43222713440000, 0x146a03a62713440000, 0x145a58062713440000, 0x16c1a1a42713440000, 0x169382705713440000, 0x168382845713440000, 0x1a804435a913440000, 0x1a8a0b05a913440000, 0x2da4421a913440000, 0x1a8ac4a42713440000, 0x2cc45222713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 137], checked_leaf (checkRow_sound (codes := [0x1602c2a43b13440000, 0x16608ca43b13440000, 0x171042943913440000, 0x144a45421713440000, 0x144ac5421713440000, 0x171545621713440000, 0x141883161713440000, 0x16c0a5641713440000, 0x16e342701713440000, 0x1682c2a43913440000, 0x168c428c1913440000, 0x2c0c5851713440000, 0x16c019111713440000, 0x2cc45811713440000, 0x2ca42621713440000, 0x2ccc280bb13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 138], checked_leaf (checkRow_sound (codes := [0x174aa1601713440000, 0x174541701713440000, 0x24d41a81713440000, 0x1ac50d601713440000, 0x2c544641713440000, 0x2e283a43913440000, 0x176884341713440000, 0x1686214c1913440000, 0x160a2b441713440000, 0x171a2c4c1913440000, 0x15d0118c1913440000, 0x144a19421713440000, 0x1417404e1b13440000, 0x141880761713440000, 0x1a8021559913440000, 0x1a8a18459913440000, 0x2e098359913440000, 0x169080959913440000, 0x168823211713440000, 0x16e018651913440000, 0x1682288d1913440000, 0x168611ac1913440000, 0x1a82c04e9913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164], checked_children (n := 0) [row396, row397, row398] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 193], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 1) [row393, row394, row395, row399, row402, row403, row404, row406, row408, row409] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 262], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0x10c5ad803653440000, 0x16632a803653440000, 0xee9151012d3440000, 0xcd42903653440000, 0x1a1b2a803653440000, 0x174313805653440000, 0x14e5588c5853440000, 0x164a158c12d3440000, 0x15c128b012d3440000, 0x16054c2c58d3440000, 0x15c00c3858d3440000, 0x15c0142458d3440000, 0x12ca158192d3440000, 0x1ac100b612d3440000, 0x1ad710a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0x14cc15705653440000, 0x166314605653440000, 0xc69103052d3440000, 0x18c42c705653440000, 0x1a99108c5653440000, 0x160310705653440000, 0x14e544ac3853440000, 0x15e5053052d3440000, 0x1640ac2c52d3440000, 0x15c1053052d3440000, 0x15e101d052d3440000, 0x15c1028452d3440000, 0x173302b052d3440000, 0x160561ac18d3440000, 0x1738118458d3440000, 0x12c4058452d3440000, 0x16b1100652d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x164a152c42d3440000, 0x15c1303442d3440000, 0x15c1284442d3440000, 0x16054cac18d3440000, 0x15c00cd418d3440000, 0x15c014a418d3440000, 0x12cc163442d3440000, 0x12c428a442d3440000, 0x12e7284442d3440000, 0x12871022c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266], checked_children (n := 0) [row388, row389, row390] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268, 134], checked_leaf (checkRow_sound (codes := [0x1ae8ab103253440000, 0xee8a91018d3440000, 0xee565604253440000, 0x295250c3853440000, 0x1a1525603a53440000, 0x174722605253440000, 0x1a215eb03253440000, 0xee955803253440000, 0xc68813058d3440000, 0x1848156c5253440000, 0x199885943853440000, 0x160885703253440000, 0x105aa06c4253440000, 0x12a8058c3253440000, 0x1758442c3953440000, 0x1748419466d3440000, 0x1748428456d3440000, 0x1751216c1953440000, 0x1a88453056d3440000, 0x16e8423056d3440000, 0x2d8a811b253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0x122d6c603253440000, 0x134955603253440000, 0xee8a83018d3440000, 0x1a1954603a53440000, 0x298a88c3853440000, 0x17489ca03253440000, 0x258a8703253440000, 0x172ac4ac4253440000, 0x1749453016d3440000, 0x1749819416d3440000, 0x1749428416d3440000, 0x174061d446d3440000, 0x1740a1a446d3440000, 0x1ac941a216d3440000, 0x1ad8852216d3440000, 0x2d8a80616d3440000, 0x1288028696d3440000, 0x1288818296d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268], checked_children (n := 0) [row385, row386] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 133], checked_leaf (checkRow_sound (codes := [0x15eb509012d3440000, 0x1756a58012d3440000, 0x12d9508c12d3440000, 0x1446ad1012d3440000, 0x1ad7509012d3440000, 0x11e5658012d3440000, 0x1757541012d3440000, 0x2dd028c12d3440000, 0x357429012d3440000, 0x1ad7628012d3440000, 0x1731429012d3440000, 0x158b151012d3440000, 0x15c428b012d3440000, 0x158b151012d3440000, 0x245458c12d3440000, 0x2c744b012d3440000, 0x19d02d9012d3440000, 0x339159412d3440000, 0x16062d9012d3440000, 0x12b014b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 134], checked_leaf (checkRow_sound (codes := [0xedcac2042d3440000, 0x1356a52042d3440000, 0x358a90c42d3440000, 0x1856a83042d3440000, 0x1a56ac2042d3440000, 0x1a3b622042d3440000, 0x118b620442d3440000, 0x11e56c2042d3440000, 0x1757502242d3440000, 0x12d4282e42d3440000, 0x1357502242d3440000, 0x19d39082c2d3440000, 0x1333a84242d3440000, 0x118aa03442d3440000, 0x19d4053042d3440000, 0x11ea028442d3440000, 0x1054052e42d3440000, 0x1287452242d3440000, 0x12b1500642d3440000, 0x12ea2221c2d3440000, 0x1a07443442d3440000, 0x1267423442d3440000, 0x1631428442d3440000, 0x173215a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 137], checked_leaf (checkRow_sound (codes := [0x15eb151012d3440000, 0x1346ac1412d3440000, 0x24b150c12d3440000, 0x2d7541012d3440000, 0x1a46aca012d3440000, 0x1a3b644012d3440000, 0x15ea159012d3440000, 0x15ea14b012d3440000, 0x2c5458c12d3440000, 0x19e02d9012d3440000, 0x19e02cb012d3440000, 0x1a3b158012d3440000, 0x12ea244192d3440000, 0x1a8728b012d3440000, 0x1267605412d3440000, 0x173b605012d3440000, 0x1b3a159012d3440000, 0x1057445012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 138], checked_leaf (checkRow_sound (codes := [0xed4353042d3440000, 0x1757503042d3440000, 0x2d42c2c42d3440000, 0x1ad7542042d3440000, 0x1e350b042d3440000, 0x33350b042d3440000, 0x1585652242d3440000, 0x1d4250642d3440000, 0x254252c42d3440000, 0x1cb6622c2d3440000, 0x2b9508442d3440000, 0x10542035c2d3440000, 0x1286253442d3440000, 0x12b3909442d3440000, 0x1057623442d3440000, 0x1439620442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 140], checked_leaf (checkRow_sound (codes := [0x1758a91032d3440000, 0x12e5252032d3440000, 0x1445683032d3440000, 0x2e8a91032d3440000, 0x1a45652032d3440000, 0x1a3b222052d3440000, 0x132b2c2032d3440000, 0x175aa03032d3440000, 0x35a143032d3440000, 0x1adb142032d3440000, 0x198c25b012d3440000, 0x33d605012d3440000, 0x1458a83032d3440000, 0x1621453032d3440000, 0x2ec299032d3440000, 0x2dbb43032d3440000, 0x1a89453032d3440000, 0x126b023432d3440000, 0x16016c3032d3440000, 0x163ca8b012d3440000, 0x1749423032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 145], checked_leaf (checkRow_sound (codes := [0x15eb502242d3440000, 0x176a152242d3440000, 0x1606ad2242d3440000, 0x19dc152242d3440000, 0x1a56a52042d3440000, 0x1cb404642d3440000, 0x11e5652042d3440000, 0x2dd022c42d3440000, 0x357423042d3440000, 0x1ad7622042d3440000, 0x1983859442d3440000, 0x1731423042d3440000, 0x198b503042d3440000, 0x11d4203442d3440000, 0x198b503042d3440000, 0x11ea204442d3440000, 0x1b56352242d3440000, 0x16b1284442d3440000, 0x16062d3042d3440000, 0x1630153442d3440000, 0x1ab10046c2d3440000, 0x1b3a153042d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274], checked_children (n := 0) [row378, row379, row380, row381, row382, row383] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 134], checked_leaf (checkRow_sound (codes := [0x185a83903253440000, 0x174523a03253440000, 0x35aa3103253440000, 0x2c5250c3253440000, 0x1a5525603253440000, 0x198b2a103253440000, 0xf5b15803253440000, 0xc4885b03253440000, 0x16215cb03253440000, 0x185a15903253440000, 0x19da84b03253440000, 0x25aa3103253440000, 0x2c96c0c3253440000, 0x1a8b05703253440000, 0x19c96a803253440000, 0x1aa823b03253440000, 0x1a816b903253440000, 0x1dca5b03253440000, 0x1a5b05703253440000, 0x1add02b03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 138], checked_leaf (checkRow_sound (codes := [0x135b14603253440000, 0x185a84703253440000, 0x26a14703253440000, 0x175a14703253440000, 0x165a848c3253440000, 0x1a50a5703253440000, 0x1a0ac4ac4253440000, 0x1ac96c0c3253440000, 0x174d428c4253440000, 0x2a825703253440000, 0x34d25743253440000, 0x2cca88c4253440000, 0x106d60a1c253440000, 0x105d620c4253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 140], checked_leaf (checkRow_sound (codes := [0x145a819032d3440000, 0x132b21a032d3440000, 0x3296e103253440000, 0x2daa11032d3440000, 0x1a29652032d3440000, 0x2cbb5103253440000, 0x1769453032d3440000, 0x166946b03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 146], checked_leaf (checkRow_sound (codes := [0xf4565604253440000, 0x175c858c4253440000, 0x1454e88c4253440000, 0x165a838c4253440000, 0x174560ac4253440000, 0x1607620c4253440000, 0x1a5a98624253440000, 0x146750624253440000, 0x166ad0a24253440000, 0x15ea50a242d3440000, 0x145a980e4253440000, 0x174ad0624253440000, 0x2a625704253440000, 0x1a016c6c4253440000, 0x1a016b8c4253440000, 0x19caa5604253440000, 0x25ca88c4253440000, 0x174ba0ac4253440000, 0x174ba20c4253440000, 0x144ba0a1c253440000, 0x174aa0a1c253440000, 0x144ae2144253440000, 0x174aa0a1c253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276], checked_children (n := 0) [row373, row374, row375, row376] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 133], checked_leaf (checkRow_sound (codes := [0x18eb10b03653440000, 0xee364a03453440000, 0x14cb10b03653440000, 0x14191c0c5453440000, 0x160310b03653440000, 0x10cced803453440000, 0xee9291014d3440000, 0xcd42903653440000, 0x17431b805453440000, 0x128303ac4453440000, 0x10d818ac4453440000, 0x1189a90444d3440000, 0x160b0c2c54d3440000, 0x15c0242454d3440000, 0x17322c3054d3440000, 0x1ac614c23a53440000, 0x128300d5c453440000, 0x2c32881d453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 134], checked_leaf (checkRow_sound (codes := [0x14e9ab103453440000, 0xee365604453440000, 0xc9ab103453440000, 0x299250c3453440000, 0x1a1b25603453440000, 0x174322605653440000, 0x1283620c4653440000, 0x18c15eb03453440000, 0xc69013054d3440000, 0x14c15cb03453440000, 0x199d05b03453440000, 0x160305703453440000, 0x10d8058c3453440000, 0x19d8053014d3440000, 0x160b21ac14d3440000, 0x17380c8454d3440000, 0x2cc06763453440000, 0x2d32811b453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 137], checked_leaf (checkRow_sound (codes := [0x14eb15103653440000, 0x16631ca03453440000, 0xcb15103653440000, 0x1a1b1ca03453440000, 0x25315103653440000, 0x17432c403653440000, 0x19d831a444d3440000, 0x160b0cac14d3440000, 0x15c024a414d3440000, 0x17322cb014d3440000, 0x2c014d63653440000, 0x2cc18d63453440000, 0x2e300d63453440000, 0x2c32882b453440000, 0x2c728a23453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 138], checked_leaf (checkRow_sound (codes := [0x10cd6c603453440000, 0xee9283014d3440000, 0xca2c703453440000, 0x299288c3453440000, 0x17431ca03453440000, 0x25328703453440000, 0x14eac4ac4453440000, 0x15e9453014d3440000, 0x160a61ac44d3440000, 0x15c021a444d3440000, 0x17380d8444d3440000, 0x12c1742194d3440000, 0x12c1458414d3440000, 0x1ad7052214d3440000, 0x2d7280614d3440000, 0x1287018294d3440000, 0x1287053014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 140], checked_leaf (checkRow_sound (codes := [0x1758ab101653440000, 0xeeb25601453440000, 0x298e50c4453440000, 0x1a18e5605453440000, 0x258ab101653440000, 0x174962601653440000, 0x125cdca01453440000, 0xee9483044d3440000, 0x299588c4453440000, 0x1748dca01453440000, 0x25958701453440000, 0x12c0c58c1453440000, 0x174121a434d3440000, 0x128806959453440000, 0x2d943119453440000, 0x1288c5819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 145], checked_leaf (checkRow_sound (codes := [0xed3741014d3440000, 0x2c3740c14d3440000, 0x3570d1014d3440000, 0x1ad70d8014d3440000, 0x333ac1014d3440000, 0x17310d1014d3440000, 0xeeb0d8014d3440000, 0x34a458c14d3440000, 0x2e7291014d3440000, 0x1a3b0d8014d3440000, 0x118b058414d3440000, 0x15ca08b014d3440000, 0x1189a88414d3440000, 0x15ca08b014d3440000, 0x12c3a88194d3440000, 0x12660d9414d3440000, 0x1630258414d3440000, 0x173a0d9014d3440000, 0x1439058414d3440000, 0x10570d1014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 146], checked_leaf (checkRow_sound (codes := [0x15d9a91014d3440000, 0x1357252014d3440000, 0x259a90c14d3440000, 0x1447683014d3440000, 0x1a47652014d3440000, 0x1339652014d3440000, 0x118b250414d3440000, 0x11eb2c2014d3440000, 0x1757603014d3440000, 0x2d82c2c14d3440000, 0x1983a5b014d3440000, 0x23328b014d3440000, 0x198b6c3014d3440000, 0x15c1453014d3440000, 0x1589a83014d3440000, 0x11d1058414d3440000, 0x258252c14d3440000, 0x33b653014d3440000, 0x1738258414d3440000, 0x160b2c2194d3440000, 0x1633a8b014d3440000, 0x12b0253014d3440000, 0x1b3a2c3014d3440000, 0x17062c3014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 148], checked_leaf (checkRow_sound (codes := [0xf4965601453440000, 0x165885701653440000, 0x2c8e50c1453440000, 0x174960ac1453440000, 0x128b220c1653440000, 0x185a1c701453440000, 0x26a14701653440000, 0x165a1c8c1453440000, 0x170a14701653440000, 0x2c625701453440000, 0x1dd65701453440000, 0x25d288c1453440000, 0x174b20a19453440000, 0x106d60b19453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 161], checked_leaf (checkRow_sound (codes := [0x14eb2b102653440000, 0xcb2b102653440000, 0x2532b102653440000, 0x17432c602653440000, 0x1283640c2653440000, 0x10cb9ca03453440000, 0xcd44702653440000, 0x17431ca03453440000, 0x2532b103453440000, 0x1283058c3453440000, 0x118988a444d3440000, 0x11d8083444d3440000, 0x1ac626622a53440000, 0x1ac198705453440000, 0x128b18b03453440000, 0x2c728625453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268], checked_leaf (checkRow_sound (codes := [0x2d758ab101653440000, 0x34eeb25601453440000, 0x54298e50c4453440000, 0x55a18e5605453440000, 0x2c258ab101653440000, 0x2b74962601653440000, 0x4525cdca01453440001, 0x64ee9483044d3440000, 0x64299588c4453440000, 0x55748dca01453440000, 0x6425958701453440000, 0x652c0c58c1453440000, 0x5574121a434d3440000, 0x3528806959453440000, 0x642d943119453440000, 0x55288c5819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290], checked_children (n := 0) [row362, row363, row364, row365, row366, row367, row368, row369, row370, row371] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 134], checked_leaf (checkRow_sound (codes := [0x1748a91016d3440000, 0x174521a016d3440000, 0x255691016d3440000, 0x1a5b222016d3440000, 0x12ed6a1016d3440000, 0x1b5b118016d3440000, 0x1b4885b016d3440000, 0x175a119016d3440000, 0x175a345016d3440000, 0x1a0941b016d3440000, 0x1a8b023016d3440000, 0x1acb222016d3440000, 0x160161b016d3440000, 0x35ca5b016d3440000, 0x1a6b023416d3440000, 0x1289423016d3440000, 0x1b50acb016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 138], checked_leaf (checkRow_sound (codes := [0x1b4851a056d3440000, 0x1748a83016d3440000, 0x166814a456d3440000, 0x16180d5066d3440000, 0x269691016d3440000, 0x160982641753440000, 0x165982843753440000, 0x1a00a53016d3440000, 0x2ca888446d3440000, 0x1ae0a53016d3440000, 0x16c0a58416d3440000, 0x1289423016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 140], checked_leaf (checkRow_sound (codes := [0x145a33901653440000, 0x132b23a01653440000, 0x32b291016d3440000, 0x35a8c1016d3440000, 0x12eb22601653440000, 0x2eb291016d3440000, 0x1a476a101653440000, 0x1650b3b01653440000, 0x125332a016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 146], checked_leaf (checkRow_sound (codes := [0x1b45652016d3440000, 0x1755283016d3440000, 0x1a5b222016d3440000, 0x1a5b220416d3440000, 0x171aa0b016d3440000, 0x2ea143016d3440000, 0x31d605016d3440000, 0x1a8a143016d3440000, 0x1b01699016d3440000, 0x1a4aa52016d3440000, 0x1740a58416d3440000, 0x126b023416d3440000, 0x160b028416d3440000, 0x161ca8b016d3440000, 0x1280a53016d3440000, 0x105a223016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 148], checked_leaf (checkRow_sound (codes := [0x1658ab101653440000, 0x132b21a016d3440000, 0x3296e101653440000, 0x174d6a101653440000, 0x34775101653440000, 0x2d8ab101653440000, 0x1a436a8016d3440000, 0x1ae942b01653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 162], checked_leaf (checkRow_sound (codes := [0x1b43652026d3440000, 0xe96e102653440000, 0x1a582e3026d3440000, 0x174960a426d3440000, 0x1a43650426d3440000, 0x1749483026d3440000, 0x2ea653026d3440000, 0x2cb088426d3440000, 0x2c961a426d3440000, 0x1a00653026d3440000, 0x1a4a652026d3440000, 0x1740658426d3440000, 0x1ae0653026d3440000, 0x16c10d8426d3440000, 0x168121a426d3440000, 0x105b20a426d3440000, 0x174b20a0a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266], checked_leaf (checkRow_sound (codes := [0x2b749542016d3440000, 0x65748a83016d3440000, 0x55ac8a1a016d3440000, 0x642c8a88416d3440000, 0x64269691016d3440000, 0x2930b02a416d3440000, 0x2ba5b222016d3440000, 0x55a80ac3016d3440000, 0x62298a8b016d3440000, 0x452c0a63416d3440000, 0x656c0a58416d3440000, 0x2b289423016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292], checked_children (n := 0) [row354, row355, row356, row357, row358, row359, row360] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 134], checked_leaf (checkRow_sound (codes := [0x1b18a91056d3440000, 0x1748a91016d3440000, 0x1ac521601753440000, 0x1354652046d3440000, 0x1ac9622016d3440000, 0x105a620446d3440000, 0x1a60553056d3440000, 0x1ac854203753440000, 0x348813056d3440000, 0x175a843016d3440000, 0x1448818456d3440000, 0x1352028446d3440000, 0x1a8b01b016d3440000, 0x1608428456d3440000, 0x16e842303753440000, 0x1b5a888446d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 138], checked_leaf (checkRow_sound (codes := [0x1a6a11b016d3440000, 0x1358143416d3440000, 0x2ea843016d3440000, 0x1359518016d3440000, 0xdaa0b016d3440000, 0x1ac8a52016d3440000, 0x2c8a88416d3440000, 0x1729453016d3440000, 0x1b0941b016d3440000, 0x128b02a416d3440000, 0x1a9b22a016d3440000, 0x148174b016d3440000, 0x1a80ac3016d3440000, 0x298a8b016d3440000, 0x166b02a416d3440000, 0x12e9423016d3440000, 0x1750a99016d3440000, 0x1058a83016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 140], checked_leaf (checkRow_sound (codes := [0xb5b84701653440000, 0x35a84701653440000, 0x172b2c601653440000, 0x35a8c1016d3440000, 0x132b298016d3440000, 0x185a84701653440000, 0x1a58ea801653440000, 0x16ccf1101753440000, 0x1acaea101653440000, 0x17436a1016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 146], checked_leaf (checkRow_sound (codes := [0x1b58a91016d3440000, 0x1a15661416d3440000, 0x358a91016d3440000, 0x1a65652016d3440000, 0x135b222016d3440000, 0x105b220416d3440000, 0x1b2b2c2016d3440000, 0x1ac8a83016d3440000, 0x175b142016d3440000, 0x181c25b016d3440000, 0x29d285016d3440000, 0x1a8a143016d3440000, 0x1458a83016d3440000, 0x1351028416d3440000, 0x1a816c3016d3440000, 0x35aa53016d3440000, 0x1740a58416d3440000, 0x175b023016d3440000, 0x144b220416d3440000, 0x1b50ac3016d3440000, 0x105a223016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 148], checked_leaf (checkRow_sound (codes := [0x25885701653440000, 0x1a2965601653440000, 0x2daa11016d3440000, 0x1a29652016d3440000, 0x1858ea101653440000, 0x1469453016d3440000, 0x2d8a91016d3440000, 0x1a436a8016d3440000, 0x104a6a1016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 162], checked_leaf (checkRow_sound (codes := [0x18d9a91026d3440000, 0x1ac861602753440000, 0x1353252026d3440000, 0x259a90426d3440000, 0x1a58652026d3440000, 0x1053250426d3440000, 0x134a61a026d3440000, 0x1749483026d3440000, 0x359483026d3440000, 0x146a61b026d3440000, 0x2c9488426d3440000, 0x144821a426d3440000, 0x104d08a426d3440000, 0x129104a426d3440000, 0x160121a426d3440000, 0x1a1b21a026d3440000, 0x1740658426d3440000, 0x12e1252426d3440000, 0x101a253026d3440000, 0x105b20a426d3440000, 0x105a20b0a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 164], checked_leaf (checkRow_sound (codes := [0x1810a1a246d3440000, 0x1aa861604753440000, 0x2daa10446d3440000, 0x2d9aa8446d3440000, 0x352f2a44713440000, 0x1052c2a44713440000, 0x2ca8c0446d3440000, 0x174d428446d3440000, 0x30b2a80c6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296], checked_children (n := 0) [row346, row347, row348, row349, row350, row351, row352] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 137], checked_leaf (checkRow_sound (codes := [0x15d211a248d3440000, 0x173a16a23853440000, 0x161a152c48d3440000, 0x15c0703448d3440000, 0x15c0684448d3440000, 0x173811a448d3440000, 0x142a08ae18d3440000, 0x158948a218d3440000, 0x15e870a218d3440000, 0x158880a618d3440000, 0x1732a8a218d3440000, 0x2b014d63853440000, 0x2dc18563853440000, 0x1a8668b018d3440000, 0x12d6158418d3440000, 0x16e6685018d3440000, 0x2c34051b853440000, 0x2e280d63853440000, 0x2c2a882b853440000, 0x2cae8423853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 145], checked_leaf (checkRow_sound (codes := [0x10ab9ba04853440000, 0x1718ea604853440000, 0xeac2704853440000, 0x299426c4853440000, 0x1a1b5a604853440000, 0x298ab0c4853440000, 0x1742ea604853440000, 0x1a0342ac4853440000, 0x15d214a218d3440000, 0x14aa18ac4853440000, 0x163c13c2c853440000, 0x162c28ac4853440000, 0x161a142c58d3440000, 0x1750588c1953440000, 0x15c0709418d3440000, 0x173814a418d3440000, 0x1732685058d3440000, 0x16bc13a24853440000, 0x1a86683058d3440000, 0x16c611a448d3440000, 0x16b0684448d3440000, 0x29980d5c853440000, 0x1a8280d5c853440000, 0x2c2a8a1c853440000, 0x2c3804ec853440000, 0x1a82b062c853440000, 0x2c2a862c853440000, 0x1ac0c04ec853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 146], checked_leaf (checkRow_sound (codes := [0xf2a353018d3440000, 0x19d8a83018d3440000, 0x2aa2c2c18d3440000, 0x256143418d3440000, 0x19d9542018d3440000, 0x1e2a8b018d3440000, 0x232a8b018d3440000, 0x1630143418d3440000, 0x15d0ac2218d3440000, 0x15a1453018d3440000, 0x15d0ac2218d3440000, 0x15a1458418d3440000, 0x1421462e18d3440000, 0x1707462218d3440000, 0x1d96e2218d3440000, 0x173c81a218d3440000, 0x1730850618d3440000, 0x2a1453198d3440000, 0x1a87453018d3440000, 0x16e7423018d3440000, 0x16b1428418d3440000, 0x1447682218d3440000, 0x2b2b01618d3440000, 0x2b8852218d3440000, 0x14476a3018d3440000, 0x14396a0418d3440000, 0x2bc852218d3440000, 0x2c7422218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 161], checked_leaf (checkRow_sound (codes := [0x10ab9ca03853440000, 0x1718ec602853440000, 0xeac4702853440000, 0x299446c2853440000, 0x1a1b5c602853440000, 0x1742ec602853440000, 0x252ab103853440000, 0x1282858c3853440000, 0x15d20ca228d3440000, 0x173a34622853440000, 0x162c288c5853440000, 0x161a2c2c28d3440000, 0x15c0688428d3440000, 0x17380ca428d3440000, 0x173268b028d3440000, 0x1ad626622853440000, 0x1aa198705853440000, 0x12d6298428d3440000, 0x16e6683028d3440000, 0x16b0688428d3440000, 0x2c34071a853440000, 0x2c3808ea853440000, 0x128758b02853440000, 0x2cae8622853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 162], checked_leaf (checkRow_sound (codes := [0x10dcdca02853440000, 0xee9483028d3440000, 0xea14703853440000, 0x299588c2853440000, 0x1742dca02853440000, 0x25358702853440000, 0x12821d8c2853440000, 0x14d0c4ac2853440000, 0x1750b4623853440000, 0x1661458c2853440000, 0x168641622953440000, 0x158801a628d3440000, 0x173341a228d3440000, 0x1730450628d3440000, 0x1ab0a6625853440000, 0x1a8cc5702853440000, 0x12820695a853440000, 0x2d34311a853440000, 0x2c344a1a853440000, 0x1282c581a853440000, 0x2c34462a853440000, 0x128ac3b02853440000, 0x2c745622853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 164], checked_leaf (checkRow_sound (codes := [0x171754604853440000, 0x1745483038d3440000, 0xda146c4853440000, 0x161cd4a03853440000, 0x21d58503853440000, 0x2955cac4853440000, 0x1682c42c4953440000, 0x1583428448d3440000, 0x17408ca438d3440000, 0x171342b038d3440000, 0x144383223953440000, 0x144443223953440000, 0x140546a638d3440000, 0x145458063953440000, 0x12b0a98458d3440000, 0x16e3423038d3440000, 0x1683428438d3440000, 0x29404d5c853440000, 0x2954311d853440000, 0x29544a1c853440000, 0x128ac2b03853440000, 0x2c545623853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 168], checked_leaf (checkRow_sound (codes := [0x55cdca04853440000, 0x18c754605853440000, 0x1745483038d3440000, 0x18dad4604853440000, 0xd5588c4853440000, 0x161d54603853440000, 0x29558704853440000, 0x181a158c4853440000, 0x1690a9c238d3440000, 0x1511458438d3440000, 0x1603819438d3440000, 0x1603428438d3440000, 0x17408ca438d3440000, 0x16e2c2303953440000, 0x144201d638d3440000, 0x144401a638d3440000, 0x16e441623953440000, 0x1704450638d3440000, 0x12ea428438d3440000, 0x12ea423038d3440000, 0x2e4052638d3440000, 0x2e4452238d3440000, 0x2c40586b8d3440000, 0x2dc422238d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322], checked_children (n := 0) [row338, row339, row340, row341, row342, row343, row344] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 1) [row337, row345, row353, row361, row372, row377, row384, row387, row391] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 261, 131], checked_leaf (checkRow_sound (codes := [0xf4c2d302653440000, 0x1ae91b802253440000, 0xc5928702253440000, 0x18ca1b902a53440000, 0x1acd042c2a53440000, 0x12b932203a53440000, 0x128b1d2c2853440000, 0x164a158c3253440000, 0x1651188c2253440000, 0x16054c2c3b13440000, 0x16400c3426d3440000, 0x1650142456d3440000, 0x12ca1581b253440000, 0x1a992881aa53440000, 0x12e928a1a253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 261], checked_children (n := 0) [row334] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262, 131], checked_leaf (checkRow_sound (codes := [0x1aca1d302653440000, 0x1ae91c202653440000, 0xc5928302653440000, 0x1aca1c302653440000, 0x198b05302653440000, 0x130928642653440000, 0x128b298c2653440000, 0x1607252c2a53440000, 0x16c163302653440000, 0x1651042c2653440000, 0x175101702653440000, 0x166105642653440000, 0x175303b02653440000, 0x160561ac3313440000, 0x163a298428d3440000, 0x12ca03842653440000, 0x12892805a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262, 133], checked_leaf (checkRow_sound (codes := [0x1aca1d501653440000, 0x1ae91c401653440000, 0xc5928501653440000, 0x1aca1c501653440000, 0x198b20881653440000, 0x1ac060443ad3440000, 0x135525601653440000, 0x103191b042d3440000, 0x103191b018d3440000, 0x166d11604653440000, 0x26a142c4653440000, 0x12dd014c4653440000, 0x15c121085653440000, 0x1290ac0438d3440000, 0x16c163501653440000, 0x1651044c1653440000, 0x1605616c5313440000, 0x12d801684653440000, 0x1ac883941653440000, 0x12d120159653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262], checked_children (n := 0) [row331, row332] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 131], checked_leaf (checkRow_sound (codes := [0x16c62c302653440000, 0x164118342653440000, 0x163128a42653440000, 0x168b0c7022d3440000, 0x16400c7422d3440000, 0x16302ca422d3440000, 0x12c629942653440000, 0x16c628842653440000, 0x16890085a653440000, 0x2e118362653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 133], checked_leaf (checkRow_sound (codes := [0x13551ca01653440000, 0x1031aa304653440000, 0x143191b01713440000, 0x166d1a204653440000, 0x25a222c4653440000, 0x25614b01653440000, 0x17411c285653440000, 0x29d2d4438d3440000, 0x16c62c501653440000, 0x168b0c5032d3440000, 0x16400c5432d3440000, 0x165014a432d3440000, 0x12d818284653440000, 0x12c629544653440000, 0x1ac898941653440000, 0x12ed20541653440000, 0x168720811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 134], checked_leaf (checkRow_sound (codes := [0x135525203653440000, 0x143191b018d3440000, 0x103191b042d3440000, 0x166d11803653440000, 0x25a14303653440000, 0x26a14843653440000, 0x174121a83653440000, 0x29d2a6458d3440000, 0x16c161503653440000, 0x164101543653440000, 0x165102a43653440000, 0x168b235012d3440000, 0x12d801883653440000, 0x1aca04443653440000, 0x1ac884343653440000, 0x2e222163653440000, 0x1aca20053653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265], checked_children (n := 0) [row327, row328, row329] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 268], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 131], checked_leaf (checkRow_sound (codes := [0x1ac635702253440000, 0x12cd0a6052d3440000, 0x16440cac3353440000, 0x136b058c2253440000, 0x164b102c52d3440000, 0x12b932a03253440000, 0x160b1cac2253440000, 0x16072cac2253440000, 0x164c34ac2253440000, 0x1751188c2253440000, 0x164118742253440000, 0x166928ac2253440000, 0x12ca14a1b253440000, 0x12e928a1a253440000, 0x12e928a1a253440000, 0x1ac928ac2253440000, 0x12891862a253440000, 0x1a8b188c2253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 133], checked_leaf (checkRow_sound (codes := [0x164d4c4032d3440000, 0xee90c403353440000, 0x175c0a9032d3440000, 0x19cb2c403253440000, 0x128b202832d3440000, 0x13591aa03253440000, 0x1585ad903253440000, 0x14606a9032d3440000, 0x12e762803253440000, 0x2dc15903253440000, 0x1b016a903253440000, 0x2ea1a903253440000, 0x174d485032d3440000, 0x17410c0832d3440000, 0x16e3285032d3440000, 0x16c1085032d3440000, 0x16c828883253440000, 0x16e614b03253440000, 0x176b44503253440000, 0x1ad214b032d3440000, 0x1688608132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 134], checked_leaf (checkRow_sound (codes := [0x1aca13d012d3440000, 0x12cd13a012d3440000, 0x1644256c1353440000, 0x164b10ac12d3440000, 0x1609606812d3440000, 0x12ed13803253440000, 0x1031959012d3440000, 0x160526ac6253440000, 0x164054ac3353440000, 0x1701548c12d3440000, 0x160814743253440000, 0x160b254c3253440000, 0x15c120a83253440000, 0x1607254c5253440000, 0x17419d503253440000, 0x1751044c3253440000, 0x175103503253440000, 0x15eb02b03253440000, 0x12d803883253440000, 0x12b160113253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 137], checked_leaf (checkRow_sound (codes := [0x1a5b1a803253440000, 0x12ea1a903253440000, 0x1a5b1a803253440000, 0x2ca228c3253440000, 0x25a14703253440000, 0x2c62ab03253440000, 0x2595d883253440000, 0x1a50ed503253440000, 0x2e750903253440000, 0x12d158503253440000, 0x12ba28503253440000, 0x12d818883253440000, 0x175715103253440000, 0x125ac0503253440000, 0x144b5c503253440000, 0x120768813253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a216bd012d3440000, 0x1ac9a34012d3440000, 0x1768254c4253440000, 0x164881ac52d3440000, 0x1609056812d3440000, 0x12b995604253440000, 0x118b284c4253440000, 0x12e8d3806253440000, 0x1031559012d3440000, 0x1640a3ac1353440000, 0x168113ac4253440000, 0x1680a58c12d3440000, 0x1a0aa57012d3440000, 0x1458e54c4253440000, 0x1609a0a83253440000, 0x158b220c4253440000, 0x1749435012d3440000, 0x174984543253440000, 0x19eb2a0c4253440000, 0x1ac945423253440000, 0x16e885623253440000, 0x168910163253440000, 0x1288c442b253440000, 0x168904a13253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273], checked_children (n := 0) [row320, row321, row322, row323, row324] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 131], checked_leaf (checkRow_sound (codes := [0x12eb1c2022d3440000, 0x1589053022d3440000, 0x2ca1c3022d3440000, 0x1ad91c2022d3440000, 0x253288c22d3440000, 0x353607022d3440000, 0x14eb057022d3440000, 0x166b038422d3440000, 0x2ca297022d3440000, 0x1ad02c3022d3440000, 0x2b9608422d3440000, 0x16096b3022d3440000, 0x160a2c3022d3440000, 0x163225b022d3440000, 0x16cd033022d3440000, 0x16cd038422d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 133], checked_leaf (checkRow_sound (codes := [0x12eb1c4012d3440000, 0x1589055012d3440000, 0x2ca1c5012d3440000, 0x1ad91c4012d3440000, 0x2bb208812d3440000, 0x1a5b142032d3440000, 0x12ea143032d3440000, 0x1a5b142032d3440000, 0x2b815b012d3440000, 0x25a143032d3440000, 0x14eb055032d3440000, 0x1a5b042832d3440000, 0x2ea255012d3440000, 0x1ad02c5012d3440000, 0x1351288812d3440000, 0x160a2c5012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 134], checked_leaf (checkRow_sound (codes := [0x12dce14042d3440000, 0x15d011a242d3440000, 0x128ac14242d3440000, 0x1052284e42d3440000, 0x12ba002a42d3440000, 0x1353434242d3440000, 0x1a5aa16042d3440000, 0x12ea117042d3440000, 0x1a54e52042d3440000, 0x1b31553042d3440000, 0x2ca142c42d3440000, 0x2c62a3442d3440000, 0x1a0a138442d3440000, 0x14ea2b5042d3440000, 0x12ea216842d3440000, 0x1a5c1c4442d3440000, 0x12ea294242d3440000, 0x163a2c4442d3440000, 0x1351442842d3440000, 0x1355191442d3440000, 0x1b322d4242d3440000, 0x14476c2142d3440000, 0x2c784a142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 137], checked_leaf (checkRow_sound (codes := [0x1a5b146012d3440000, 0x12ea147012d3440000, 0x1a5b146012d3440000, 0x25a147012d3440000, 0x2ca148c12d3440000, 0x256255012d3440000, 0x1a5b046812d3440000, 0x1a5a83b012d3440000, 0x2dc235012d3440000, 0x12d02b5012d3440000, 0x12ba02b012d3440000, 0x12d1206812d3440000, 0x17456b1012d3440000, 0x12516a1012d3440000, 0x144b2b5012d3440000, 0x14476c8112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 145], checked_leaf (checkRow_sound (codes := [0x164d594042d3440000, 0x2ca195042d3440000, 0x1a5313a042d3440000, 0x253284c42d3440000, 0x2bb202842d3440000, 0x15c0684c4313440000, 0x12ed116042d3440000, 0x1609962c4353440000, 0x2ca132c4313440000, 0x168053ac4313440000, 0x2ca142c42d3440000, 0x16881d444313440000, 0x2e4e90c4313440000, 0x1749416842d3440000, 0x164d434442d3440000, 0x19916a0c4313440000, 0x16e9416842d3440000, 0x1b5a852c4313440000, 0x17634541c313440000, 0x16c07015c313440000, 0x1acb034442d3440000, 0x2c7600542d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 261], checked_leaf (checkRow_sound (codes := [0x438e96c4032d3440001, 0x6345394b032d3440001, 0x638416c5032d3440000, 0x53a532c4032d3440000, 0x522ca608832d3440000, 0x2ba5b142032d3440000, 0x552ea143032d3440000, 0x2ba5b142032d3440000, 0x422e815b032d3440000, 0x2a25a143032d3440000, 0x534eb055032d3440001, 0x6ba5b042832d3440000, 0x4a2dc215032d3440000, 0x592d0295032d3440000, 0x6b2d1202832d3440000, 0x536022c5032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274], checked_children (n := 0) [row313, row314, row315, row316, row317, row318] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 131], checked_leaf (checkRow_sound (codes := [0x135b146012d3440000, 0xc5b84702253440000, 0x26a147012d3440000, 0x175a147012d3440000, 0x165a848c12d3440000, 0x1651617022d3440000, 0x2c8ec0c2253440000, 0x128b042c22d3440000, 0x174d428c1313440000, 0x358217022d3440000, 0x1701617022d3440000, 0x2cae08c2253440000, 0x106d60a19313440000, 0x105d620c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 133], checked_leaf (checkRow_sound (codes := [0x135b142032d3440000, 0xc5b84503253440000, 0x26a143032d3440000, 0x175a143032d3440000, 0x158b44883253440000, 0x35958503253440000, 0x1a89553032d3440000, 0x11d0acb03253440000, 0x26b143432d3440000, 0x2e0a5b03253440000, 0x23154b03253440000, 0x165d60503253440000, 0x1a8b05503253440000, 0x358215032d3440000, 0x19816c503253440000, 0x165104a83253440000, 0x135722a03253440000, 0x1a516c503253440000, 0x176815b03253440000, 0x166b423032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 134], checked_leaf (checkRow_sound (codes := [0x185aec503253440000, 0xc4945503253440000, 0x1a50e5503253440000, 0x1dd65503253440000, 0x118b05883253440000, 0x1a8953b03253440000, 0x1350ab903253440000, 0x1a88abb03253440000, 0x1a58ab803253440000, 0x250a58c3253440000, 0x250a5703253440000, 0x2eaa3b03253440000, 0x2c9604c3253440000, 0x128a2b503253440000, 0x1a595c403253440000, 0x14591d503253440000, 0x19d12d503253440000, 0x160943883253440000, 0x134b53803253440000, 0x100b1581b253440000, 0x166a15703253440000, 0x2382d813253440000, 0x10312d503253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 137], checked_leaf (checkRow_sound (codes := [0x1a89557012d3440000, 0x11d0ac705253440000, 0x26b147412d3440000, 0x2c154ac3253440000, 0x340ac8c5253440000, 0x1651635012d3440000, 0x128b044c12d3440000, 0x19c1428c1313440000, 0x358235012d3440000, 0x1a81635012d3440000, 0x15c0158c1313440000, 0x1689606812d3440000, 0x105d226292d3440000, 0x1285650c1313440000, 0x105962a1b253440000, 0x144b548192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 140], checked_leaf (checkRow_sound (codes := [0x134aac603253440000, 0x145625503253440000, 0x1a58ac603253440000, 0x2d705503253440000, 0x25b05883253440000, 0x2cac2b03253440000, 0x128ac2b03253440000, 0x128aae903253440000, 0x128566b03253440000, 0x2e566b03253440000, 0x35ab4b03253440000, 0x16052eb03253440000, 0x34ba8503253440000, 0x174ba8503253440000, 0x135b95103253440000, 0x170ba5503253440000, 0x1350aeb03253440000, 0x1a0ba5503253440000, 0x164a86b03253440000, 0x125a86b03253440000, 0x1a5b90b03253440000, 0x1660aeb03253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 145], checked_leaf (checkRow_sound (codes := [0x135b132042d3440000, 0x26a133042d3440000, 0x175a133042d3440000, 0x165a842c42d3440000, 0x158b44684253440000, 0x1589604c4253440000, 0x1a0b117442d3440000, 0x26b117442d3440000, 0x240abac4253440000, 0x2c153ac4253440000, 0x340acac4253440000, 0x2caec4c4253440000, 0x16514b5042d3440000, 0x2c8e84c4253440000, 0x128b014c42d3440000, 0x174d422c4313440000, 0x19c1422c4313440000, 0x1651016842d3440000, 0x1b54052c4313440000, 0x1ac94541c253440000, 0x16c11015c253440000, 0x170a022f4313440000, 0x1741440d4253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 146], checked_leaf (checkRow_sound (codes := [0xe5b83424253440000, 0x146a832242d3440000, 0x15ea85624253440000, 0x145a802e42d3440000, 0x144b406a4253440000, 0x15c1420e4253440000, 0x15c0ac744253440000, 0x2eaa97042d3440000, 0x2509d8c4253440000, 0x2c0ab8c4253440000, 0x350ad8c4253440000, 0x258eaac4253440000, 0x3510b5042d3440000, 0x12815c4c4253440000, 0x2cac44c4253440000, 0x19c0158c4253440000, 0x168b016842d3440000, 0x1605a0ac4253440000, 0x144b0541c253440000, 0x16c01415c253440000, 0x144b304c4253440000, 0x1709440d4253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 259], checked_leaf (checkRow_sound (codes := [0x32e696c602253440000, 0x6385ac4702253440000, 0x6223a2c702253440000, 0x321dd6c702253440000, 0x3374d058c2253440000, 0x1d651617022d3440000, 0x522c8ec0c2253440000, 0x1b28b042c22d3440000, 0x33749458c2253440000, 0x1a358217022d3440000, 0x1b701617022d3440000, 0x622cae08c2253440000, 0x3344b20a1a253440000, 0x3306d650c2253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276], checked_children (n := 0) [row304, row305, row306, row307, row308, row309, row310, row311] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 131], checked_leaf (checkRow_sound (codes := [0xf4c29702a53440000, 0x1ae91c202653440000, 0x18ca1cb02653440000, 0x1acd01ac2853440000, 0x12b931a03453440000, 0x130928642653440000, 0x16072c2c2a53440000, 0x164a2c2c3453440000, 0x165118645453440000, 0x1743288c2a53440000, 0x12ca2c21b453440000, 0x16c628642853440000, 0x16890065a853440000, 0x1a89002ea853440000, 0x1a8b182c2853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 133], checked_leaf (checkRow_sound (codes := [0xf4c29503a53440000, 0x1ae91c401653440000, 0x17441cb01653440000, 0x1acd014c5853440000, 0x12b931605453440000, 0x358620438d3440000, 0x13551d601853440000, 0x1031a9704453440000, 0x166d19604453440000, 0x25a216c4453440000, 0x25615701853440000, 0x1290a50438d3440000, 0x164a2c6c1453440000, 0x12ca2c619453440000, 0x12e998741453440000, 0x12b3a0943453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 134], checked_leaf (checkRow_sound (codes := [0x1aca29503653440000, 0x1ae921403653440000, 0x1aca21503653440000, 0x130928443653440000, 0x1ac0606454d3440000, 0x13552b203853440000, 0x10318d9014d3440000, 0x166d0b803453440000, 0x26a14643853440000, 0x120a1d2c4453440000, 0x1290a86448d3440000, 0x1607214c5a53440000, 0x16c119b03453440000, 0x166103443a53440000, 0x175305503653440000, 0x12ca04443653440000, 0x12e884343653440000, 0x12ba2012b453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 137], checked_leaf (checkRow_sound (codes := [0x13551d203853440000, 0x1031a9903453440000, 0x166d19803453440000, 0x25a218c3453440000, 0x25615303853440000, 0x26a14643853440000, 0x29d2d6444d3440000, 0x1dd652c4453440000, 0x16c621b03453440000, 0x165118a43453440000, 0x163820343453440000, 0x12c60c543a53440000, 0x16c628443853440000, 0x129998943453440000, 0x16c8c0343453440000, 0x16890045b853440000, 0x12ed20343453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 140], checked_leaf (checkRow_sound (codes := [0x166169703453440000, 0xee8e1a04453440000, 0x12d831ac4453440000, 0x12b98d604453440000, 0x198943444853440000, 0x359106418d3440000, 0x158d102c4853440000, 0x103bb5303453440000, 0x10314d9014d3440000, 0x1a0165303453440000, 0x160cb5303653440000, 0x120aeca43453440000, 0x1285286418d3440000, 0x158b210c4453440000, 0x174944643453440000, 0x174d01943453440000, 0x12880466b453440000, 0x12ed04343453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 145], checked_leaf (checkRow_sound (codes := [0x174c0bb014d3440000, 0x12cd0ba014d3440000, 0x16440d6c1953440000, 0x1769054c1853440000, 0x12b935601453440000, 0x1589620c1853440000, 0x12ed1b801453440000, 0x1031ab901453440000, 0x160536ac1853440000, 0x2ca238c1453440000, 0x2ea1c701453440000, 0x160814741653440000, 0x16072c4c1a53440000, 0x11d0a50c1853440000, 0x164c256c1453440000, 0x1669284c1a53440000, 0x15d8208c1453440000, 0x12ca25619453440000, 0x12d9408c1453440000, 0x1ac9284c1a53440000, 0x1a8b184c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 146], checked_leaf (checkRow_sound (codes := [0x12eb214016d3440000, 0x2ca215016d3440000, 0x1ad9214016d3440000, 0x353605016d3440000, 0x12b068b014d3440000, 0x1a5b216014d3440000, 0x1a5b216014d3440000, 0x25a217014d3440000, 0x256253014d3440000, 0x1a0a148416d3440000, 0x166b044416d3440000, 0x1a5a853016d3440000, 0x1669691014d3440000, 0x1251683014d3440000, 0x174b01b014d3440000, 0x16cd044416d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 148], checked_leaf (checkRow_sound (codes := [0x135b232014d3440000, 0x26a233014d3440000, 0x175a233014d3440000, 0x35958701453440000, 0x1589608c1453440000, 0x1a89697014d3440000, 0x26b217414d3440000, 0x2c163ac1453440000, 0x2caec8c1453440000, 0x1a512b3014d3440000, 0x174d442c1513440000, 0x19c1442c1513440000, 0x105d216294d3440000, 0x1061602e9513440000, 0x105963a19453440000, 0x105d602c1513440000, 0x14415c8c1453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 276], checked_leaf (checkRow_sound (codes := [0x2b35b232014d3440000, 0x2a26a233014d3440000, 0x2b75a233014d3440000, 0x2235958701453440000, 0x23589608c1453440000, 0x19a89697014d3440000, 0x1a26b217414d3440000, 0x222c163ac1453440000, 0x222caec8c1453440000, 0x2da512b3014d3440000, 0x2b74d442c1513440000, 0x1b9c1442c1513440000, 0x1b05d216294d3440000, 0x1b061602e9513440000, 0x2305963a19453440000, 0x2b05d602c1513440000, 0x234415c8c1453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289], checked_children (n := 0) [row294, row295, row296, row297, row298, row299, row300, row301, row302] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 131], checked_leaf (checkRow_sound (codes := [0x174171702653440000, 0xee928303453440000, 0x1ac0dc305453440000, 0x15eb03305453440000, 0x12bd31803453440000, 0x128903645453440000, 0x12e8c18c5453440000, 0x1609652c2653440000, 0x160a61ac3513440000, 0x1650216454d3440000, 0x163a0c8454d3440000, 0x12c17421b453440000, 0x16c144642653440000, 0x1ad90421d453440000, 0x16c10305d453440000, 0x12890162a653440000, 0x1a8b042c2653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 133], checked_leaf (checkRow_sound (codes := [0x174171503653440000, 0xee928701453440000, 0x1ac0dcb01453440000, 0x12bd31604453440000, 0x358608434d3440000, 0x1358e5601453440000, 0x14318d701513440000, 0x166951604653440000, 0x26a232c4453440000, 0x25625701453440000, 0x258e50c1453440000, 0x12912c0434d3440000, 0x160a616c5513440000, 0x165021a434d3440000, 0x12c174619453440000, 0x1ac8c4741453440000, 0x1ad904a19453440000, 0x2dd20159453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 134], checked_leaf (checkRow_sound (codes := [0x1ac0f1b03453440000, 0xc5901b03453440000, 0x1ac0e1b03453440000, 0x15eb01b03453440000, 0x128903a43453440000, 0x1a88646454d3440000, 0x13592b203453440000, 0x10318d3044d3440000, 0x16698b803453440000, 0x26a218c3453440000, 0x25a21703453440000, 0x26a24643453440000, 0x1a0a2c2c4453440000, 0x259290c3453440000, 0x1291606444d3440000, 0x1609294c5653440000, 0x160b0d6c1513440000, 0x163a0ca444d3440000, 0x16c023a43453440000, 0x12e81c343453440000, 0x16c100a5b453440000, 0x2d82035b453440000, 0x2e220763453440000, 0x128a2072b453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 137], checked_leaf (checkRow_sound (codes := [0x1358e5203453440000, 0x14318d303513440000, 0x166951803653440000, 0x25a23303453440000, 0x25625303453440000, 0x26a23843453440000, 0x29d6a6448d3440000, 0x19db052c4453440000, 0x168863b014d3440000, 0x165023a414d3440000, 0x1638019414d3440000, 0x12c14c543653440000, 0x16c144443653440000, 0x1ac8c4343453440000, 0x16c804343453440000, 0x2e101d63453440000, 0x2e223163453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 140], checked_leaf (checkRow_sound (codes := [0x160ba9703453440000, 0xee941704453440000, 0x15e819b05453440000, 0x12b98d604453440000, 0x12881ba44453440000, 0x359046414d3440000, 0x198b042c4453440000, 0x105cf5303453440000, 0x18306d3044d3440000, 0x1a415c2c5453440000, 0x160129b03453440000, 0x160cf5303453440000, 0x120b63a43453440000, 0x257610c4453440000, 0x1289606414d3440000, 0x1589290c4453440000, 0x17310d4448d3440000, 0x1732243444d3440000, 0x1ad829623453440000, 0x2d940663453440000, 0x2d900363453440000, 0x168900363453440000, 0x12880c62b453440000, 0x1a8300d63453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 145], checked_leaf (checkRow_sound (codes := [0x1ac1ab501653440000, 0x1640656c1553440000, 0x164b01ac14d3440000, 0x12bd34601453440000, 0x1589608c1453440000, 0x12e953801653440000, 0x1609a6ac1453440000, 0x164063ac1553440000, 0x1680658c14d3440000, 0x2ea14701653440000, 0x160823741453440000, 0x1608e54c1a53440000, 0x1609654c1653440000, 0x11d12c0c1453440000, 0x12c0a5619a53440000, 0x12d8058c1453440000, 0x12e905c19453440000, 0x16e820159453440000, 0x128903429653440000, 0x1a8b044c1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 146], checked_leaf (checkRow_sound (codes := [0x1ad0e99014d3440000, 0x15d901b014d3440000, 0x350e99014d3440000, 0x243458c14d3440000, 0x25303b014d3440000, 0x1a506bb014d3440000, 0x1a59616014d3440000, 0x12ea217014d3440000, 0x2eb617014d3440000, 0x2b82d3014d3440000, 0x2ca242c14d3440000, 0x2c62d3014d3440000, 0x1a0a238414d3440000, 0x34ba91014d3440000, 0x24b5c0414d3440000, 0x1a5a1d3014d3440000, 0x2e14b9014d3440000, 0x12b82d8414d3440000, 0x12ba053014d3440000, 0x174b591014d3440000, 0x1251583014d3440000, 0x16b306b014d3440000, 0x123046b014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 148], checked_leaf (checkRow_sound (codes := [0xc5a23d01453440000, 0x260a3b01653440000, 0x165a242c14d3440000, 0x1cb45701453440000, 0x1589428c1853440000, 0x11d165701453440000, 0x259a17414d3440000, 0x2415cac1453440000, 0x34164ac1453440000, 0x2cb628c1653440000, 0x3410bb014d3440000, 0x2cb044c1653440000, 0x15c02c2c1513440000, 0x1059316294d3440000, 0x128b282c1513440000, 0x10095ca19453440000, 0x16c024159453440000, 0x144b642194d3440000, 0x184164ac1453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 161], checked_leaf (checkRow_sound (codes := [0x17414b506653440000, 0x1ac0e1b03453440000, 0x12bd0c606453440000, 0x128903a43453440000, 0x358606444d3440000, 0x1589602c4453440000, 0x1358eb204453440000, 0x16694b802653440000, 0x2562b304453440000, 0x26a23644453440000, 0x1a0a2c2c4453440000, 0x1291286444d3440000, 0x1609614c5653440000, 0x11d1290c4453440000, 0x12c1a161d453440000, 0x16c143444653440000, 0x1ac8c4343453440000, 0x12d8018c5453440000, 0x1a8b014c4653440000, 0x128a6012b453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261], checked_leaf (checkRow_sound (codes := [0x34f4169d03453440000, 0x64ee928701453440000, 0x65ac0dcb01453440000, 0x552bd31604453440000, 0x54358608434d3440000, 0x55358e5601453440000, 0x354318d701513440000, 0x2b66951604653440000, 0x5426a232c4453440000, 0x3425625701453440000, 0x64258e50c1453440000, 0x552912c0434d3440000, 0x6560a616c5513440000, 0x4565021a434d3440000, 0x552c174619453440000, 0x65ac8c4741453440000, 0x35ad904a19453440000, 0x342dd20159453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 273], checked_leaf (checkRow_sound (codes := [0x59ac1ab501653440000, 0x65640656c1553440000, 0x6564b01ac14d3440000, 0x552bd34601453440000, 0x55589608c1453440000, 0x2b2e953801653440000, 0x35609a6ac1453440000, 0x1564063ac1553440000, 0x15680658c14d3440000, 0x2a2ea14701653440000, 0x5560823741453440000, 0x1d608e54c1a53440001, 0x1d609654c1653440001, 0x551d12c0c1453440000, 0x2d2c0a5619a53440000, 0x552d8058c1453440000, 0x352e905c19453440000, 0x356e820159453440000, 0x5928903429653440000, 0x6ba8b044c1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 276], checked_leaf (checkRow_sound (codes := [0x32c5a23d01453440000, 0x22260a3b01653440000, 0x6565a242c14d3440000, 0x321cb45701453440000, 0x23589428c1853440000, 0x331d165701453440000, 0x14259a17414d3440000, 0x422415cac1453440000, 0x3234164ac1453440000, 0x222cb628c1653440000, 0x143410bb014d3440000, 0x622cb044c1653440000, 0x155c02c2c1513440000, 0x15059316294d3440000, 0x1528b282c1513440000, 0x430095ca19453440000, 0x336c024159453440000, 0x1544b642194d3440000, 0x3384164ac1453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290], checked_children (n := 0) [row281, row282, row283, row284, row285, row286, row287, row288, row289, row290, row291, row292] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 131], checked_leaf (checkRow_sound (codes := [0x1358698026d3440000, 0x1748a8303653440000, 0x166814a466d3440000, 0x16180d5066d3440000, 0x258691026d3440000, 0x160945642653440000, 0x1669458426d3440000, 0x160163302653440000, 0x16514c8426d3440000, 0x1ae0a5303653440000, 0x16c0a5843653440000, 0x128942303653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 133], checked_leaf (checkRow_sound (codes := [0x12eb2c401653440000, 0x1748a8701653440000, 0x2d9088816d3440000, 0x174b14601653440000, 0x35950b01653440000, 0x140955701653440000, 0x100aac701653440000, 0x2c08db016d3440000, 0x2c155701653440000, 0x160945501653440000, 0x160163501653440000, 0x1a60ac741653440000, 0x170815b01653440000, 0x168904611653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 134], checked_leaf (checkRow_sound (codes := [0x10598c5416d3440000, 0x14482d5016d3440000, 0x160b618816d3440000, 0x1a582d5016d3440000, 0x1a8942b016d3440000, 0x100aa99016d3440000, 0x1408a9b016d3440000, 0x2c0a9b016d3440000, 0x2512a3016d3440000, 0x1a81623016d3440000, 0x259485016d3440000, 0x1608295016d3440000, 0x1ac9614016d3440000, 0x35d655016d3440000, 0x1a512d5016d3440000, 0x168816b016d3440000, 0x1688242116d3440000, 0x2ca242116d3440000, 0x130b2d5016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 137], checked_leaf (checkRow_sound (codes := [0x12e151903653440000, 0x100aac303653440000, 0x1a03119456d3440000, 0x16030d5056d3440000, 0x160945443653440000, 0x1ac102a446d3440000, 0x160161503653440000, 0x1ac015843713440000, 0x168904213653440000, 0x128928053653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 140], checked_leaf (checkRow_sound (codes := [0x134b4c4016d3440000, 0x1450655016d3440000, 0x25b018816d3440000, 0x1ae88ca016d3440000, 0x2e9423016d3440000, 0x2db028416d3440000, 0x1a5a853016d3440000, 0x100a8d9016d3440000, 0x100466b016d3440000, 0x1a8561b016d3440000, 0x1a8a8cb016d3440000, 0x16086ab016d3440000, 0x24b485016d3440000, 0x1a4b503016d3440000, 0x1a5a11b016d3440000, 0x1705a53016d3440000, 0x13508eb016d3440000, 0x1a094c5416d3440000, 0x16086d5016d3440000, 0x1200ad8416d3440000, 0x1200ad3016d3440000, 0x1749488116d3440000, 0x10586d8116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 145], checked_leaf (checkRow_sound (codes := [0x135814741653440000, 0x1a5d018816d3440000, 0x175b14601653440000, 0x1a5350b016d3440000, 0x12e153901653440000, 0x2e0acb01653440000, 0x2c153b01653440000, 0x1a80a5b01653440000, 0x258685016d3440000, 0x176942701653440000, 0x12d142701653440000, 0x1a112c5416d3440000, 0x120a15b01653440000, 0x128d03811653440000, 0x2cc2c811653440000, 0x128942701653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 146], checked_leaf (checkRow_sound (codes := [0x1448295016d3440000, 0x2d9042816d3440000, 0x1a182d5016d3440000, 0x128342b016d3440000, 0x1808ad3016d3440000, 0x2c0ad3016d3440000, 0x2512a3016d3440000, 0x2cb628416d3440000, 0x2cb044416d3440000, 0x12d0153016d3440000, 0x16112d5016d3440000, 0x120216b016d3440000, 0x144b642116d3440000, 0x128a240516d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 148], checked_leaf (checkRow_sound (codes := [0x1ad0ac701653440000, 0x164545701653440000, 0x25b05881653440000, 0x34d42b01653440000, 0x1a5d42b01653440000, 0x128aab901653440000, 0x128563b01653440000, 0x28566b01653440000, 0x35d2ab01653440000, 0x34ba8501653440000, 0x1a4b54601653440000, 0x128a15701653440000, 0x2c545701653440000, 0x1280ad701653440000, 0x166a86b01653440000, 0x125a86b01653440000, 0x25165811653440000, 0x185d2d501653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 161], checked_leaf (checkRow_sound (codes := [0x13584ca026d3440000, 0x165834a426d3440000, 0x1a5829d026d3440000, 0x253288426d3440000, 0x1a5d288426d3440000, 0x12e14b902653440000, 0x251298426d3440000, 0x251293026d3440000, 0x269293426d3440000, 0x160983a42653440000, 0x165984a426d3440000, 0x1ad92c0426d3440000, 0x128941702653440000, 0x12833012a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 162], checked_leaf (checkRow_sound (codes := [0x174941702653440000, 0x2eb29702653440000, 0x2cb04642653440000, 0x2c304a426d3440000, 0x2e964a426d3440000, 0x100b63302653440000, 0x2e12d302653440000, 0x2512b302653440000, 0x25164642653440000, 0x2586ca426d3440000, 0x1a0129702653440000, 0x2ca44642713440000, 0x1ac02c642713440000, 0x1ae129702653440000, 0x16c12c642653440000, 0x128224a426d3440000, 0x1a8824a426d3440000, 0x105b05642713440000, 0x14494414a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259], checked_leaf (checkRow_sound (codes := [0x57358698026d3440000, 0x6744835302653440001, 0x27a1954a016d3440000, 0x26219a85016d3440000, 0x56258691026d3440000, 0x3960945642653440000, 0x17669458426d3440000, 0x3b60163302653440000, 0x662cb088426d3440000, 0x67ae165302653440000, 0x676c1a5842653440001, 0x5728985302653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265], checked_leaf (checkRow_sound (codes := [0x2700a559016d3440000, 0x45408a9b016d3440000, 0x26251158416d3440000, 0x26251295016d3440000, 0x57608455016d3440000, 0x1729142b016d3440000, 0x572812c4416d3440000, 0x552d011b016d3440000, 0x4760a2c0516d3440000, 0x57688218116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273], checked_leaf (checkRow_sound (codes := [0x2b35814741653440000, 0x57a5d018816d3440000, 0x2b75b14601653440000, 0x15a5350b016d3440000, 0x2b2e153901653440000, 0x342e0acb01653440000, 0x282c153b01653440000, 0x35a80a5b01653440000, 0x56258685016d3440000, 0x2b76942701653440000, 0x2b2d142701653440000, 0x17a112c5416d3440000, 0x3520a15b01653440000, 0x3b28d03811653440000, 0x662cc2c811653440000, 0x2b28942701653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 274], checked_leaf (checkRow_sound (codes := [0x67448295016d3440000, 0x562d9042816d3440000, 0x63a182d5016d3440000, 0x2328342b016d3440000, 0x45808ad3016d3440000, 0x442c0ad3016d3440000, 0x262512a3016d3440000, 0x262cb628416d3440000, 0x662cb044416d3440000, 0x552d0153016d3440000, 0x636112d5016d3440000, 0x5320216b016d3440000, 0x6744b642116d3440000, 0x5728a240516d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292], checked_children (n := 0) [row266, row267, row268, row269, row270, row271, row272, row273, row274, row275, row276, row277, row278, row279] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 133], checked_leaf (checkRow_sound (codes := [0x1650f5501653440000, 0x1748e5401653440000, 0x2ea84701653440000, 0x134969403653440000, 0x185903881653440000, 0x1ac8a5601653440000, 0x160b43501653440000, 0x146ad1905653440000, 0x16e0d5901653440000, 0x1290acb03653440000, 0x21154b03653440000, 0x2d195901653440000, 0x1288e9084653440000, 0x128aea101653440000, 0x18816c503653440000, 0x1a80ac701653440000, 0x171942b03653440000, 0x16cd01813653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 134], checked_leaf (checkRow_sound (codes := [0x126b0d403653440000, 0x174929403653440000, 0x2c941503653440000, 0x145a21503653440000, 0x185904283653440000, 0x184944443653440000, 0x160b42303653440000, 0x146a8cb03653440000, 0x16e0ac303653440000, 0x1a88ad303653440000, 0x250a1b03653440000, 0x2c162843653440000, 0x1a8b62303653440000, 0x128948883653440000, 0x128b50303653440000, 0x26b51103653440000, 0x1b5948503653440000, 0x1ac960443653440000, 0x1ac961403653440000, 0x1a912d503653440000, 0x161c16b03653440000, 0x168824053653440000, 0x2ca24213653440000, 0x10032d503653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 161], checked_leaf (checkRow_sound (codes := [0x1a6a0d702653440000, 0x1ac8e1a02653440000, 0x13594c602653440000, 0x1a5961602653440000, 0x259a8642653440000, 0x160b43302653440000, 0x1059282c2653440000, 0x146accb02653440000, 0x16e0ec302653440000, 0x21165702653440000, 0x1b0b4c702653440000, 0x2c163842653440000, 0x1a8b63302653440000, 0x128ae8302653440000, 0x26ae9102653440000, 0x160b210c2653440000, 0x160944642653440000, 0x1a196c602653440000, 0x16c1018c2653440000, 0x166b05642653440000, 0x171945702653440000, 0x12e941702653440000, 0x1b5b01702653440000, 0x10032bb02653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 162], checked_leaf (checkRow_sound (codes := [0x134b29602653440000, 0x2ea21702653440000, 0xdb05702653440000, 0x35b29702653440000, 0x2c944642653440000, 0x21b45702653440000, 0x144b042c2653440000, 0x146b4c702653440000, 0x129165702653440000, 0x25119b02653440000, 0x1b0b4c702653440000, 0x2c11d842653440000, 0x1a8b1d302653440000, 0x1287a8302653440000, 0x174a29702653440000, 0x1289610c2653440000, 0x1a8161702653440000, 0x29945702653440000, 0x21b2d8c2653440000, 0x17514c702653440000, 0x161c1eb02653440000, 0x105941702653440000, 0x10031eb02653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 164], checked_leaf (checkRow_sound (codes := [0x1ac6a1a04653440000, 0x175501624653440000, 0xd944684653440000, 0x355a5644713440000, 0xb32664653440000, 0x2815a32c653440000, 0x281622e4653440000, 0x1b56a8224653440000, 0x1b055d224653440000, 0x28aa1644713440000, 0x28b1a844653440000, 0x26b1a344653440000, 0x105615844653440000, 0x18cb54604653440000, 0x1688118c4653440000, 0x140b0b444713440000, 0x2d444644713440000, 0x16808c2c4713440000, 0x30a21654713440000, 0x2e11c054653440000, 0x2115d814653440000, 0x28b1560c713440000, 0x2115d424653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296], checked_children (n := 0) [row260, row261, row262, row263, row264] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 131], checked_leaf (checkRow_sound (codes := [0x158749a22913440000, 0x158d5d222853440000, 0x168743222853440000, 0x170829622853440000, 0x158819162853440000, 0x15882a063853440000, 0x15dc1a225853440000, 0x160549ac3913440000, 0x1640097428d3440000, 0x163029a428d3440000, 0x163a298428d3440000, 0x168683305853440000, 0x28d6205b853440000, 0x1a82297028d3440000, 0x16bc11b03853440000, 0x16e814645853440000, 0x2e82205d853440000, 0x2ca2521a853440000, 0x2c61912a853440000, 0x2c62a223853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 133], checked_leaf (checkRow_sound (codes := [0x170d494238d3440000, 0x15c129083853440000, 0x1611620438d3440000, 0x168743421853440000, 0x170829423853440000, 0x1605496c5913440000, 0x1640095438d3440000, 0x165011a438d3440000, 0x1a812d099853440000, 0x168683b01853440000, 0x1a80ad0638d3440000, 0x1a82295038d3440000, 0x1ad211b038d3440000, 0x12d0428438d3440000, 0x2c84206b8d3440000, 0x2cac5111853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 134], checked_leaf (checkRow_sound (codes := [0x15874d421913440000, 0x15c108685853440000, 0x1611506448d3440000, 0x158d69423853440000, 0x168a19423853440000, 0x168829423853440000, 0x17580b423853440000, 0x158828463853440000, 0x17521d423853440000, 0x16054d6c1913440000, 0x163a294448d3440000, 0x128148a9c853440000, 0x2856865c853440000, 0x1a80a86658d3440000, 0x16e814a43853440000, 0x12d0426448d3440000, 0x16c04205c8d3440000, 0x16b104053853440000, 0x2b944213853440000, 0x2c74540c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 137], checked_leaf (checkRow_sound (codes := [0x1701486a18d3440000, 0x17410a7418d3440000, 0x17008b1618d3440000, 0x1683434218d3440000, 0x1458084e18d3440000, 0x14580b4218d3440000, 0x1433021618d3440000, 0x168b0b5018d3440000, 0x16400b5418d3440000, 0x16302d4418d3440000, 0x1638023418d3440000, 0x12d0606818d3440000, 0x1a89434418d3440000, 0x128a635418d3440000, 0x1ac10a7418d3440000, 0x16c10a1418d3440000, 0x2e00b5618d3440000, 0x2e2027618d3440000, 0x1688204598d3440000, 0x12ed023418d3440000, 0x1aca006518d3440000, 0x1687042118d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 140], checked_leaf (checkRow_sound (codes := [0x14636b4218d3440000, 0x160968283853440000, 0x160b106418d3440000, 0x160711143853440000, 0x170169423853440000, 0x170188563853440000, 0x170158463853440000, 0x170c11163853440000, 0x17110b5448d3440000, 0x17310d4448d3440000, 0x1732143448d3440000, 0x1a814b5018d3440000, 0x16b18d5018d3440000, 0x12d0ec443853440000, 0x12d0146418d3440000, 0x12d0152c4853440000, 0x2c11846b853440000, 0x2c8106698d3440000, 0x2c0c852b853440000, 0x16c0140598d3440000, 0x2ca28313853440000, 0x2ca2c053853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 145], checked_leaf (checkRow_sound (codes := [0x15874d421913440000, 0x15c128681853440000, 0x15854d621913440000, 0x15c1620c1853440000, 0x17079d421853440000, 0x17082b421853440000, 0x158818561853440000, 0x15ea1aa21853440000, 0x15d1020e1853440000, 0x128160a99853440000, 0x16879d501853440000, 0x2d1620e1853440000, 0x1a822b5018d3440000, 0x16bc15701853440000, 0x12d102ac1853440000, 0x2ca25419853440000, 0x2c618529853440000, 0x16c0c0b11853440000, 0x2b944611853440000, 0x2c62a621853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 146], checked_leaf (checkRow_sound (codes := [0x148d6b4218d3440000, 0x15c148684853440000, 0x1607694c4853440000, 0x15c1510c4853440000, 0x16044d6c5913440000, 0x16400b5418d3440000, 0x163a2c4418d3440000, 0x1638023418d3440000, 0x1a816829c853440000, 0x2856865c853440000, 0x2d1510e4853440000, 0x16880d4c4853440000, 0x16e813a44853440000, 0x16e1022c4853440000, 0x2e82845c853440000, 0x2ca2941c853440000, 0x16b103054853440000, 0x2b943214853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 148], checked_leaf (checkRow_sound (codes := [0x143c1d421853440000, 0x17416b421853440000, 0x1741684e1853440000, 0x15e155621853440000, 0x1588150e1853440000, 0x142a4d6c4913440000, 0x16010b5418d3440000, 0x16318d4448d3440000, 0x1630143418d3440000, 0x28d6829c853440000, 0x285a86658d3440000, 0x28b150e1853440000, 0x1a914d4c4913440000, 0x16e2156448d3440000, 0x1ad2152c4913440000, 0x2c21066c8d3440000, 0x2c16941c853440000, 0x2c21505c8d3440000, 0x2ba2b214853440000, 0x2c615a0c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 161], checked_leaf (checkRow_sound (codes := [0x1611606428d3440000, 0x158d59425853440000, 0x15c1610c2853440000, 0x168619a22853440000, 0x158828662853440000, 0x15dc19a22853440000, 0x15d1010e2853440000, 0x168619b02853440000, 0x28d6065a853440000, 0x1a80a86658d3440000, 0x2d1610e2853440000, 0x2e820a5a853440000, 0x2c84066a8d3440000, 0x2ca21a1a853440000, 0x2c629622853440000, 0x2c74580a8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 162], checked_leaf (checkRow_sound (codes := [0x158a4d622913440000, 0x1611286428d3440000, 0x170ad9c22853440000, 0x15c1510c4853440000, 0x160a4d6c2913440000, 0x16500ba428d3440000, 0x163a0ca428d3440000, 0x1638013428d3440000, 0x168419b03853440000, 0x28d5065c853440000, 0x1a81686628d3440000, 0x2d1290e2853440000, 0x16bc0d702853440000, 0x16c625642853440000, 0x12d0446428d3440000, 0x12d1052c2853440000, 0x2c60872a853440000, 0x16c04405a8d3440000, 0x2c629622853440000, 0x2cb8460a8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164], checked_leaf (checkRow_sound (codes := [0x144169423853440000, 0x14416b423853440000, 0x171155623853440000, 0x141810763853440000, 0x16014d4438d3440000, 0x16514c4438d3440000, 0x1640113438d3440000, 0x16e08d703853440000, 0x16c0a5643853440000, 0x1682156448d3440000, 0x1288152c5853440000, 0x16c003313853440000, 0x2b823055853440000, 0x2ba23214853440000, 0x2c151623853440000, 0x2ca2c40b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 168], checked_leaf (checkRow_sound (codes := [0x160948683853440000, 0x1608d0343853440000, 0x146ae9423853440000, 0x160b110c3853440000, 0x1440c8563853440000, 0x144150663853440000, 0x16e0d1a23853440000, 0x1688110e3853440000, 0x16004b543913440000, 0x16014b443913440000, 0x16514b443913440000, 0x16c0112c3913440000, 0x2c11066b853440000, 0x1a8c10363853440000, 0x2e169423853440000, 0x2e08872b853440000, 0x129813d43853440000, 0x128808753853440000, 0x168823053853440000, 0x2ca23213853440000, 0x2d191623853440000, 0x2d22342b853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321], checked_children (n := 0) [row247, row248, row249, row250, row251, row252, row253, row254, row255, row256, row257, row258] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 137], checked_leaf (checkRow_sound (codes := [0x1700c52a3853440000, 0x1744c4343853440000, 0x170602363853440000, 0x16b161503853440000, 0x1640c1543853440000, 0x163145443853440000, 0x163802343853440000, 0x16d0c1423853440000, 0x1458014e3853440000, 0x1458c1423853440000, 0x143310163853440000, 0x12d0c1883853440000, 0x12b14c543853440000, 0x16b144443853440000, 0x1ac4c4343853440000, 0x16c602343853440000, 0x16880445b853440000, 0x12ed02343853440000, 0x2e0c1563853440000, 0x2e213163853440000, 0x168704213853440000, 0x1aca03053853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 145], checked_leaf (checkRow_sound (codes := [0xf616b501853440000, 0x1ae8d9404853440000, 0x1720d9b04853440000, 0x1acc254c1853440000, 0x199b43505853440000, 0x198b03284853440000, 0x12b995601853440000, 0x1589508c1853440000, 0x1450c54e1853440000, 0x1700c3aa1853440000, 0x143c044e9853440000, 0x158a028e1853440000, 0x1650a16c5853440000, 0x1650c14c4853440000, 0x1640c3541853440000, 0x1743454c4853440000, 0x15d8028c1853440000, 0x12d0c3881853440000, 0x12d0a5619853440000, 0x12da028c1853440000, 0x1a994541c853440000, 0x1ad881a1c853440000, 0x16e810159853440000, 0x1ac9454c1853440000, 0x1288c3429853440000, 0x168703214853440000, 0x2cb280d1853440000, 0x1a8ac44c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 146], checked_leaf (checkRow_sound (codes := [0x166ae14018d3440000, 0x1588295018d3440000, 0x2d0e15018d3440000, 0x1ad8e14018d3440000, 0x253444c18d3440000, 0x2bb042818d3440000, 0x263435018d3440000, 0x1630429418d3440000, 0x14ea2b5018d3440000, 0x174a216818d3440000, 0x166a1c4418d3440000, 0x18455c2298d3440000, 0x176a0b4218d3440000, 0x2d94b4218d3440000, 0x143b404618d3440000, 0x2bb152218d3440000, 0x1aca2c2818d3440000, 0x16ea195018d3440000, 0x5b542218d3440000, 0x144b414218d3440000, 0x2b3405618d3440000, 0x3855c218d3440000, 0x16cc195018d3440000, 0x16cc1c4418d3440000, 0x2c6283118d3440000, 0x2c7408518d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 161], checked_leaf (checkRow_sound (codes := [0xf614b505853440000, 0x1ae8e1403853440000, 0x1720e1b03853440000, 0x1acc0d4c4853440000, 0x12b98d602853440000, 0x130943443853440000, 0x358506448d3440000, 0x1589502c4853440000, 0x1744c3344853440000, 0x143c014ec853440000, 0x158a018e2853440000, 0x1651616c2853440000, 0x1650c3a42853440000, 0x1743444c5853440000, 0x15d8018c2853440000, 0x12d16161a853440000, 0x16b143444853440000, 0x129cc3942853440000, 0x12da018c2853440000, 0x16880345c853440000, 0x12b384742853440000, 0x1ac9414c5853440000, 0x1a8ac14c4853440000, 0x1a88580ea853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 162], checked_leaf (checkRow_sound (codes := [0x170b8b503853440000, 0xee941702853440000, 0x1a86e1b02853440000, 0x15ea19b02853440000, 0x12bd8c602853440000, 0x12881ba42853440000, 0x358446428d3440000, 0x1589442c2853440000, 0x140631ae2853440000, 0x174623342853440000, 0x1460214eb853440000, 0x1580298e2853440000, 0x170a19423853440000, 0x145819423853440000, 0x1453404e3853440000, 0x143300762853440000, 0x168a23443853440000, 0x1ac623342853440000, 0x12d0298c2853440000, 0x1ad821a1a853440000, 0x16c018a5a853440000, 0x2dd0035a853440000, 0x16e80035a853440000, 0x12880b42b853440000, 0x12838095a853440000, 0x1a8a214c3853440000, 0x1a8a408ea853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 164], checked_leaf (checkRow_sound (codes := [0xf5761404853440000, 0x174541703853440000, 0x15ea1c284853440000, 0x12cca9603853440000, 0x15dc1aa44853440000, 0x2c284a438d3440000, 0x199b428c4853440000, 0x1686214c4853440000, 0x160a2b443853440000, 0x171a2c4c4853440000, 0x15d0118c4853440000, 0x144a19423853440000, 0x1417404e5853440000, 0x141880763853440000, 0x1a802155c853440000, 0x1a8a1845c853440000, 0x2e09835c853440000, 0x16908095c853440000, 0x168823213853440000, 0x16e018654853440000, 0x1682288d4853440000, 0x168611ac4853440000, 0x1a82c04ec853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 168], checked_leaf (checkRow_sound (codes := [0x1687a9503853440000, 0x1747a1403853440000, 0x2ca19503853440000, 0x1750a1ac4853440000, 0x18da1d503853440000, 0x18581c283853440000, 0x12cca9603853440000, 0x104a1e443853440000, 0x2e2838448d3440000, 0x144a842c3853440000, 0x140a0c6a3853440000, 0x140614363853440000, 0x175629503853440000, 0x1450118e3853440000, 0x16060c543853440000, 0x160a14643853440000, 0x16e611b03853440000, 0x16c0118c3853440000, 0x166c2142b853440000, 0x16642162b853440000, 0x14142872b853440000, 0x1610808eb853440000, 0x12801466b853440000, 0x1acc14343853440000, 0x12ea29503853440000, 0x12e40c62b853440000, 0x29098d63853440000, 0x2c00c753853440000, 0x16c018853853440000, 0x128a18313853440000, 0x12dc11703853440000, 0x12d01852b853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 193], checked_leaf (checkRow_sound (codes := [0x22ae10c5853440000, 0x35af3225853440000, 0x35ad3225853440000, 0x2ad610c5853440000, 0x35751625853440000, 0x23858545853440000, 0x358c84c5853440000, 0x2c3742c58d3440000, 0x2b963445853440000, 0x359a14c5853440000, 0x33b14645953440000, 0x2d20b5058d3440000, 0x24b594c5853440000, 0x23b4c4458d3440000, 0x239484458d3440000, 0x339558458d3440000, 0x180ae3225853440000, 0x143119425853440000, 0x140cf3425853440000, 0x105b9421d853440000, 0x1754625853440000, 0x101b4441d853440000, 0x184b6141d853440000, 0x1008ab05d853440000, 0x100b1321d853440000, 0x695521d853440000, 0x595305d853440000, 0x105b1321d853440000, 0x1853604c5853440000, 0x106b4c41d853440000, 0x105b1121d8d3440000, 0x144763215853440000, 0x106b2b645853440000, 0x1468352c5853440000, 0x1858c14c5853440000, 0x10505d4c5853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322], checked_children (n := 0) [row238, row239, row240, row241, row242, row243, row244, row245] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 1) [row237, row246, row259, row265, row280, row293, row303, row312, row319, row325, row326, row330, row333, row335] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 131], checked_leaf (checkRow_sound (codes := [0x1ad701d02653440000, 0x164b052c3453440000, 0x164b032c5453440000, 0x12bda4203453440000, 0x15892c043453440000, 0x10cd5ca02653440000, 0x2cac4302653440000, 0x253046c5453440000, 0x1ad91c202653440000, 0x2632b102653440000, 0x1741042c2653440000, 0x164a216c2a53440000, 0x164a21ac2653440000, 0x164a18842653440000, 0x12852c21ba53440000, 0x12e82c21e453440000, 0x128a2405d453440000, 0x12881c22a653440000, 0x1a8a1c062653440000, 0x1a8a242c2653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 133], checked_leaf (checkRow_sound (codes := [0x1ad703d01453440000, 0x164b056c1453440000, 0x164b03ac1453440000, 0x10cd5c405653440000, 0x2cac4501653440000, 0x25304ac3453440000, 0x1a531ca03453440000, 0x1741044c1653440000, 0x12ece4203453440000, 0x1609acac1453440000, 0x16406cac3453440000, 0x1701646c1453440000, 0x16081c741453440000, 0x164a214c3a53440000, 0x164a214c5653440000, 0x135d608c1453440000, 0x12d1640c1453440000, 0x16ec040e1453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 137], checked_leaf (checkRow_sound (codes := [0x1ad706501653440000, 0x164b016c5453440000, 0x164b01ac3453440000, 0x12bda4601453440000, 0x1589640c1453440000, 0x12ece4601453440000, 0x1609accc1453440000, 0x16406c6c5453440000, 0x1701642c3453440000, 0x2ea14701653440000, 0x16081c741453440000, 0x164a234c1a53440000, 0x164a254c1653440000, 0x11db008c1453440000, 0x12852c619a53440000, 0x12d1640c1453440000, 0x12e82cc19453440000, 0x1ad8040e1453440000, 0x12881c429653440000, 0x1a8a244c1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289], checked_children (n := 0) [row233, row234, row235] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 137], checked_leaf (checkRow_sound (codes := [0x173981b03453440000, 0x12cce1a03453440000, 0x1658816c5853440000, 0x1769604c1853440000, 0x12b966601453440000, 0x1589620c1853440000, 0x12e754601853440000, 0x1031ac303453440000, 0x160d54cc1853440000, 0x2ca1c8c1453440000, 0x2ea23701453440000, 0x160814741653440000, 0x1640e54c1a53440000, 0x11da028c1853440000, 0x170d256c1453440000, 0x1668254c1a53440000, 0x15d8048c1453440000, 0x128965619453440000, 0x1741620c1853440000, 0x170820559853440000, 0x1a8a234c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 140], checked_leaf (checkRow_sound (codes := [0x1ac71e401853440000, 0x1447054c1853440000, 0x174b054c1853440000, 0x12bb31604453440000, 0x118b282c4453440000, 0x1a56e1c04453440000, 0x15d8c1b04453440000, 0x2dac44c1853440000, 0x258c3b01453440000, 0x19d1aa8c1853440000, 0x12baa6601853440000, 0x1830ed304453440000, 0x1b515c2c4453440000, 0x1680ec2c4453440000, 0x1a0b5a701853440000, 0x160621ac4453440000, 0x174a2c2c4453440000, 0x11d014ac1853440000, 0x2bb442c4453440000, 0x19eb442c4453440000, 0x1b5a1c419853440000, 0x168824159453440000, 0x130a24159453440000, 0x16862c4c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 161], checked_leaf (checkRow_sound (codes := [0x1ab80eb03453440000, 0x1658296c2853440000, 0x12b961606453440000, 0x1609a0a42653440000, 0x1589602c2853440000, 0x1a4ae1c03453440000, 0x2c621b03453440000, 0x25318b03453440000, 0x174121ac3453440000, 0x19d0758c2853440000, 0x12e761602853440000, 0x168d61702653440000, 0x2ea23303453440000, 0x160823342653440000, 0x168825842653440000, 0x16410d4c3a53440000, 0x1640c4a43453440000, 0x174d442c2853440000, 0x11da042c2853440000, 0x12896161d453440000, 0x16c1602c2853440000, 0x1741602c2853440000, 0x1a8a214c3853440000, 0x1686458c2853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265], checked_leaf (checkRow_sound (codes := [0x4573981b03453440000, 0x452cce1a03453440000, 0x2d658816c5853440000, 0x3b769604c1853440000, 0x452b966601453440000, 0x2b589620c1853440000, 0x2b2e754601853440000, 0x35031ac303453440000, 0x2760d54cc1853440000, 0x542ca1c8c1453440000, 0x542ea23701453440000, 0x2b60814741653440000, 0x1d640e54c1a53440001, 0x2b1da028c1853440000, 0x5570d256c1453440000, 0x47668254c1a53440000, 0x555d8048c1453440000, 0x6528965619453440000, 0x2b741620c1853440000, 0x3b70820559853440000, 0x6ba8a234c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 268], checked_leaf (checkRow_sound (codes := [0x53ac71e401853440000, 0x522c7284c1853440000, 0x3374b054c1853440000, 0x452bb31604453440000, 0x4518b282c4453440000, 0x55a56e1c04453440001, 0x655d8c1b04453440000, 0x622dac44c1853440000, 0x62258c3b01453440000, 0x239d1aa8c1853440000, 0x232baa6601853440000, 0x45830ed304453440000, 0x45b515c2c4453440000, 0x45680ec2c4453440000, 0x23a0b5a701853440000, 0x64257610c4453440000, 0x6574a2c2c4453440000, 0x2318b540c1853440000, 0x442bb442c4453440000, 0x459eb442c4453440000, 0x63b5a1c419853440000, 0x3368824159453440000, 0x3330a24159453440000, 0x236862c4c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290], checked_children (n := 0) [row227, row228, row229, row230, row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 137], checked_leaf (checkRow_sound (codes := [0x135b21403653440000, 0x166b20283653440000, 0x1a5b22601653440000, 0x1a536a103653440000, 0x1350ac303653440000, 0x2e155901653440000, 0x2511d501653440000, 0x1a8154b01653440000, 0x25a21503653440000, 0x1acb21403653440000, 0x12d013b01653440000, 0x1a1b04543653440000, 0x120b42b01653440000, 0x128c1c811653440000, 0x2cd05811653440000, 0x105a22701653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 138], checked_leaf (checkRow_sound (codes := [0x144829503653440000, 0x2d904283653440000, 0x1a182d503653440000, 0x128342b03653440000, 0x1808ad303653440000, 0x2c0ad303653440000, 0x2512a303653440000, 0x2cb62843653440000, 0x2cb04443653440000, 0x12d015303653440000, 0x16112d503653440000, 0x120216b03653440000, 0x144b64213653440000, 0x128a24053653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 161], checked_leaf (checkRow_sound (codes := [0x1a5b21602653440000, 0x1a5b20642653440000, 0x1a5368702653440000, 0x2ea21702653440000, 0x31d60702653440000, 0x128a29702653440000, 0x128343b02653440000, 0x2c16b302653440000, 0x2511d302653440000, 0x12816b302653440000, 0x2cb5c842653440000, 0x126b01742653440000, 0x160b04642653440000, 0x120b45302653440000, 0x105a21702653440000, 0x1443448c2653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 162], checked_leaf (checkRow_sound (codes := [0x1b4b29602653440000, 0x175941702653440000, 0x1a5929602653440000, 0x1a4b28642653440000, 0x166b70302653440000, 0x171b05702653440000, 0x21945702653440000, 0x1a8b29702653440000, 0x12835eb02653440000, 0x135163302653440000, 0x2c0ed302653440000, 0x2c0ed302653440000, 0x1a8163302653440000, 0x2cae5842653440000, 0x1a4b29602653440000, 0x17412c642653440000, 0x1650242c2653440000, 0x12d01d302653440000, 0x161d45702653440000, 0x128129702653440000, 0x12021eb02653440000, 0x170161702653440000, 0x1602258c2653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265], checked_leaf (checkRow_sound (codes := [0x4526560741653440000, 0x4624d65081653440000, 0x2ba5b22601653440000, 0x2736b6a101653440000, 0x552e09cb01653440000, 0x262e155901653440000, 0x262511d501653440000, 0x27a8154b01653440000, 0x67b016c501653440000, 0x67a596c401653440000, 0x552d013b01653440000, 0x6735b25401653440000, 0x2720b42b01653440000, 0x6744b5c811653440000, 0x57b4b28811653440000, 0x2b05a22701653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 266], checked_leaf (checkRow_sound (codes := [0x6371a85704653440000, 0x322e345884653440000, 0x6229a84744653440000, 0x23a8382944653440000, 0x33402ab944653440000, 0x34360ac344653440000, 0x33a82ad704653440000, 0x35a80ad844653440000, 0x642ca84644653440000, 0x3584b5422c653440000, 0x3329d44544653440000, 0x3368216944653440000, 0x3205344754653440000, 0x6705b44054653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292], checked_children (n := 0) [row220, row221, row222, row223, row224, row225] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 133], checked_leaf (checkRow_sound (codes := [0x1b5941503653440000, 0x1ac8e5401653440000, 0x185829503653440000, 0x106b20283653440000, 0x134aec401653440000, 0x146a23501653440000, 0x175b14601653440000, 0x25360883653440000, 0x1a8a25501653440000, 0x136b14203653440000, 0x1350ac303653440000, 0x25154303653440000, 0x1a8b54303653440000, 0x12d104283653440000, 0x185aa0701653440000, 0x1a4aea801653440000, 0x1a816c501653440000, 0x1acb21403653440000, 0x1ac013b01653440000, 0x1b4342b03653440000, 0x2cb04213653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 134], checked_leaf (checkRow_sound (codes := [0x1ac929403653440000, 0x1a5929403653440000, 0x34b29083653440000, 0x1ac911a03653440000, 0x184928443653440000, 0x134b61403653440000, 0x185a21503653440000, 0x181a25503653440000, 0x160b64283653440000, 0x181d2d503653440000, 0x1a4aa1a03653440000, 0x1b50a5303653440000, 0x1b0aa5303653440000, 0x1b0b62303653440000, 0x2cb62843653440000, 0x130b60283653440000, 0x26b54043653440000, 0x1a4b54203653440000, 0x1acb04443653440000, 0x1ac015303653440000, 0x1ac216b03653440000, 0x16cc24213653440000, 0x168824053653440000, 0x1b422d503653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 161], checked_leaf (checkRow_sound (codes := [0x1b5948702653440000, 0x35948702653440000, 0x135b21602653440000, 0x105b20642653440000, 0x144b202c2653440000, 0x134a21742653440000, 0x175b21602653440000, 0x29d28702653440000, 0x128a29702653440000, 0x1603448c2653440000, 0x136b21602653440000, 0x25161702653440000, 0x1b0b63302653440000, 0x1a8b61702653440000, 0x2cb63842653440000, 0x145941702653440000, 0x135104642653440000, 0x1a4aec202653440000, 0x12d8042c2653440000, 0x175b01702653440000, 0x144b20642653440000, 0x1b4345702653440000, 0x105a21702653440000, 0x1b422bb02653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 162], checked_leaf (checkRow_sound (codes := [0x1ac731a02653440000, 0x1a6b29602653440000, 0x1a6b29602653440000, 0x105928642653440000, 0x1059282c2653440000, 0x1b5961602653440000, 0x1ac941702653440000, 0x181d2d702653440000, 0x181d2d702653440000, 0x185b61702653440000, 0x253658c2653440000, 0x135961602653440000, 0x135161702653440000, 0x1b0b1d302653440000, 0x1b0b1d302653440000, 0x1a8b61702653440000, 0x2cb1d842653440000, 0x12882c642653440000, 0x1647ac202653440000, 0x16402c2c2653440000, 0x35b29702653440000, 0x17412c642653440000, 0x1ac01d302653440000, 0x16c0242c2653440000, 0x1b5161702653440000, 0x1ac21eb02653440000, 0x1b5161702653440000, 0x1ac21eb02653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 164], checked_leaf (checkRow_sound (codes := [0x1457a9424653440000, 0x146b61624653440000, 0x170b51624653440000, 0x142b44644653440000, 0x1455442c4653440000, 0x140d59424653440000, 0x145b1c284653440000, 0x14e12a62c653440000, 0x2caa162c653440000, 0x141a228c4653440000, 0x2e541624653440000, 0x14615a224653440000, 0x25ca162c653440000, 0x168d1a844653440000, 0x1acb61404653440000, 0x2d504644653440000, 0x1a809d304653440000, 0x1680a42c4653440000, 0x145b1c214653440000, 0x25a25214653440000, 0x14095d844653440000, 0x144151744653440000, 0x141c1d504653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296], checked_children (n := 0) [row214, row215, row216, row217, row218] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 137], checked_leaf (checkRow_sound (codes := [0x1ad6c6501853440000, 0x12cc99a03853440000, 0x164a816c5853440000, 0x164a81ac3853440000, 0x136b604c1853440000, 0x160958283853440000, 0x12bda2601853440000, 0x1589620c1853440000, 0x140b434e1853440000, 0x1581286a1853440000, 0x140ae84e1853440000, 0x1581620e1853440000, 0x16050d6c1953440000, 0x16500b4c1913440000, 0x17501b501853440000, 0x17422d4c1913440000, 0x15d8028c1853440000, 0x12d0e0681853440000, 0x12852d619853440000, 0x12d1620c1853440000, 0x1a982d419913440000, 0x1ad80aa19913440000, 0x16e802159853440000, 0x12881b429853440000, 0x1ac82d4c1853440000, 0x168703211913440000, 0x2cb050d1853440000, 0x1a8a234c1853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 138], checked_leaf (checkRow_sound (codes := [0x148d6b423853440000, 0x161128683853440000, 0x170b9d423853440000, 0x170098363853440000, 0x16044d6c4953440000, 0x16400b543853440000, 0x163a2c443853440000, 0x163802343853440000, 0x12d101683853440000, 0x128b19543853440000, 0x16c110343853440000, 0x16880d4c1913440000, 0x16e813a41913440000, 0x16e1022c1913440000, 0x168c19423853440000, 0x168c18463853440000, 0x128705213853440000, 0x2c705a13853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 145], checked_leaf (checkRow_sound (codes := [0x10bbab401913440000, 0x2b358501913440000, 0x253584c1913440000, 0x253584c1913440000, 0x1a529ba01913440000, 0x2bb0b081913440000, 0x1740c84c1913440000, 0x15c050ac1913440000, 0x1603434c1913440000, 0x2545d0c1913440000, 0x1740c8681913440000, 0x160743441913440000, 0x2578a0c1913440000, 0x19ca8d601913440000, 0x15c14a0c1913440000, 0x168188a99913440000, 0x16e18aac1913440000, 0x2d14a0e1913440000, 0x1a8808559913440000, 0x2ca0d419913440000, 0x16c042159913440000, 0x16880d4c1913440000, 0x16c01b441913440000, 0x16e1022c1913440000, 0x2ca0d419913440000, 0x2cc420e9913440000, 0x2ca28459913440000, 0x1acb822c1913440000, 0x16b800651913440000, 0x2c743211913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 161], checked_leaf (checkRow_sound (codes := [0x1ad60e503853440000, 0x164a296c2853440000, 0x164a19ac2853440000, 0x12bda1602853440000, 0x158928642853440000, 0x1589602c2853440000, 0x148b432c2913440000, 0x160b414c3853440000, 0x140b18463853440000, 0x1740ed642913440000, 0x1591650c2853440000, 0x12852961d853440000, 0x1690e8642913440000, 0x12d1602c2853440000, 0x1a823035a913440000, 0x2c22d21a913440000, 0x1ad10505a913440000, 0x12881942b853440000, 0x1a8a18a62853440000, 0x1a830505a913440000, 0x1a8a214c3853440000, 0x1688c3a42913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 162], checked_leaf (checkRow_sound (codes := [0x173c19b02853440000, 0x12ccd9a02853440000, 0x1654296c4853440000, 0x144ac14c4853440000, 0x1743454c4853440000, 0x12b971602853440000, 0x160990a43853440000, 0x1589502c4853440000, 0x158969423853440000, 0x1407884ec853440000, 0x1408d8a62853440000, 0x174155643913440000, 0x1591350c2853440000, 0x16084d6c2953440000, 0x17420d4c5913440000, 0x163a1ca42853440000, 0x15c205642913440000, 0x15d8042c2853440000, 0x12896961a853440000, 0x1690d8a42913440000, 0x12d1282c2853440000, 0x16c60d642913440000, 0x16b00d642913440000, 0x16e1012c2913440000, 0x1ac8294c5853440000, 0x16c20505a913440000, 0x1a8a194c4853440000, 0x1688c5642913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 164], checked_leaf (checkRow_sound (codes := [0x166959403853440000, 0xd4e82c4913440000, 0x164d43283853440000, 0x12ed11603853440000, 0x174950643853440000, 0x198a852c4853440000, 0x16804b4c4913440000, 0x17114d4c4913440000, 0x16515c443853440000, 0x159015644913440000, 0x15d0142c4853440000, 0x291b055c853440000, 0x2d06941c913440000, 0x1a8c1505c913440000, 0x16c08d643913440000, 0x16808d643913440000, 0x168811343913440000, 0x12881d213853440000, 0x168c01ad4853440000, 0x128a1c053853440000, 0x168099ac4853440000, 0x168835443913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 168], checked_leaf (checkRow_sound (codes := [0x16ec0b503853440000, 0x1668e9403853440000, 0x165419ac4853440000, 0x175501ac4853440000, 0x144b81683853440000, 0x129d15603853440000, 0x144950643853440000, 0x144b102c3853440000, 0x160348683913440000, 0x146a43443913440000, 0x146955623853440000, 0x160d55643913440000, 0x160a510c3913440000, 0x16010b543853440000, 0x16e08bb03853440000, 0x165163443853440000, 0x161015643913440000, 0x16c0142c3853440000, 0x2e068463953440000, 0x2e069423953440000, 0x2981506b913440000, 0x12e169503853440000, 0x1a9813a43913440000, 0x16880b053913440000, 0x16c008653913440000, 0x2ca0b213913440000, 0x2c15066b913440000, 0x16cc33443913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266], checked_leaf (checkRow_sound (codes := [0x5d60ae94c1913440001, 0x3b5c148681913440000, 0x1d607694c1913440001, 0x2b5c1510c1913440000, 0x6b68ad9501913440000, 0x6b650194c1913440000, 0x636521c4c1953440000, 0x3363202741913440000, 0x67a8168299913440000, 0x6428568659913440000, 0x2a2d1510e1913440000, 0x576880d4c1913440000, 0x656e813a41913440000, 0x556e1022c1913440000, 0x562e828459913440000, 0x562ca29419913440000, 0x576b103051913440000, 0x562b943211913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321], checked_children (n := 0) [row205, row206, row207, row208, row209, row210, row211, row212] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 1) [row204, row213, row219, row226, row232] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 2) [row203, row236, row336, row392, row410, row419, row445, row482, row485, row488, row493, row501, row504] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 1) [row201] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 134], checked_leaf (checkRow_sound (codes := [0x1ab554204663440000, 0x13541b04663440000, 0x34a142c2663440000, 0x1754142c4a63440000, 0x155b018c3463440000, 0x195aa10c4663440000, 0xa0a44ac3463440000, 0xe8544284663440000, 0x17346a804663440000, 0x2e8118c2663440000, 0x1601516c2863440000, 0x16c0e94c2863440000, 0x143b10302663440000, 0x142d2c0c5463440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 138], checked_leaf (checkRow_sound (codes := [0x15d43901463440000, 0x1ab515801663440000, 0x15d604c1663440000, 0x19d515801663440000, 0x2b515101663440000, 0x1027550c1863440000, 0x15af5701463440000, 0x15ac4701463440000, 0x16c094ac1663440000, 0x155b038c1463440000, 0x1454146c1a63440000, 0x14d604c1663440000, 0xa0ac4ac1463440000, 0x14352c081663440000, 0x17352a801663440000, 0x1aa8158c1663440000, 0x168113881a63440000, 0x16c0ea4c1863440000, 0x143a14a81663440000, 0x1d155811663440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 140], checked_leaf (checkRow_sound (codes := [0x15ac1903463440000, 0x2e169113663440000, 0x1ac0a9813663440000, 0x174074a13663440000, 0x143968303463440000, 0x170295823663440000, 0x2aa052a3663440000, 0x142968283663440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 146], checked_leaf (checkRow_sound (codes := [0x1ab551804663440000, 0x175a81814663440000, 0x15da81814663440000, 0x155c688c4463440000, 0x143550304663440000, 0x14266c0c4463440000, 0x1a3ca8214663440000, 0x142360a14663440000, 0x173d60214663440000, 0x150c0b0ec463440000, 0x173a60a14663440000, 0x173aa0214663440000, 0x2e0918c4663440000, 0xa01696c4463440000, 0x143a11884663440000, 0x173a91804663440000, 0x1540cdac4463440000, 0x143a90304663440000, 0x142d6c0c4463440000, 0x155c6881c463440000, 0x142c2895c463440000, 0x1450540d4a63440000, 0x15ea90224663440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259], checked_children (n := 0) [row191, row192, row193, row194] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 1) [row190, row195, row196, row197, row198, row199] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 146, 133], checked_leaf (checkRow_sound (codes := [0x166cd18032a3440000, 0x1a55418c32a3440000, 0x1a1ad58032a3440000, 0x144ad03032a3440000, 0x1052950c42e3440000, 0x16e09c3022e3440000, 0x2e0942c3323440000, 0x1682ab8c2323440000, 0x14509c2c2323440000, 0x1700918c3323440000, 0x16e111ac42a3440000, 0x1453624c42e3440000, 0x170114cc52a3440000, 0x1d8852232a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 146], checked_children (n := 0) [row186] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 148, 131], checked_leaf (checkRow_sound (codes := [0x1d5419032a3440000, 0x19a951803363440000, 0x2dd606c22a3440000, 0x1aa8558032e3440000, 0x103a550c42a3440000, 0x852c4ac2323440000, 0x145ce88c22a3440000, 0x17232a8032e3440000, 0x14696c0c22a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 148], checked_children (n := 0) [row184] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 134], checked_leaf (checkRow_sound (codes := [0xe65652016a3440000, 0xe4c57042a3440000, 0x133571a016a3440000, 0x315288c32a3440000, 0x1a54690c38a3440000, 0x1a84456438a3440000, 0x1ac543a438a3440000, 0x1601516c18a3440000, 0xec18d4438a3440000, 0x1ab544a446a3440000, 0x128443a438a3440000, 0x12b1a94446a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0x166cd16018a3440000, 0x1a55416c18a3440000, 0x1a54d52018e3440000, 0x199551016a3440000, 0x105ad30418a3440000, 0x1ab5443016a3440000, 0x29bb4ac1523440000, 0x295038c1aa3440000, 0x2d51c2c1aa3440000, 0x1a5a116c18a3440000, 0x1ac1552c18a3440000, 0xec1ab4418a3440000, 0x16e4c3301aa3440000, 0x168582841723440000, 0x171528b016a3440000, 0x1681142c1aa3440000, 0x1051532c18a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 148], checked_leaf (checkRow_sound (codes := [0x334c59012a3440000, 0x15a991a01723440000, 0x2d5606c12a3440000, 0x172950ac1323440000, 0x103a550c18a3440000, 0x852c4ac1523440000, 0x1454e88c12a3440000, 0x1aab058c12a3440000, 0x14296c0c12a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 162], checked_leaf (checkRow_sound (codes := [0xee3518046a3440000, 0x135a516038a3440000, 0x1d855042723440000, 0x1052d50428e3440000, 0x18d5447032a3440000, 0xd5438c42a3440000, 0x1064697438a3440000, 0x1054296438a3440000, 0x1a81516438a3440000, 0x1ac1556438a3440000, 0xec06b4468a3440000, 0x1ab1558446a3440000, 0x12b14c4466a3440000, 0x1281516438a3440000, 0x1455468446a3440000, 0x2d54660b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259], checked_children (n := 0) [row178, row179, row180, row181] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 131], checked_leaf (checkRow_sound (codes := [0x166cd16042a3440000, 0x1a55416c42a3440000, 0x1a54d52042e3440000, 0x199551032a3440000, 0x1854d3044323440000, 0xe9b83b022a3440000, 0x29b34ac22a3440000, 0x29b038c22a3440000, 0x2db1c2c22a3440000, 0x1700916c4323440000, 0x1ac1552c42a3440000, 0xec1ab4442a3440000, 0x16e4c33052a3440000, 0x1685028432e3440000, 0x169d285032a3440000, 0x1681142c52a3440000, 0x1051532c42a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 133], checked_leaf (checkRow_sound (codes := [0x166cd18032a3440000, 0x1a55418c32a3440000, 0x1a54d58012e3440000, 0x144ad03032a3440000, 0x1052950c42e3440000, 0x16e09c3022e3440000, 0x2e0942c3323440000, 0x150ab8c1323440000, 0x14509c2c2323440000, 0x1700918c3323440000, 0x1ac1558c12a3440000, 0x16e0144c12e3440000, 0x168114ac12a3440000, 0x2d8856212a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 134], checked_leaf (checkRow_sound (codes := [0xe9b855032a3440000, 0x29ba54c42a3440000, 0x29b044c32a3440000, 0x352847432a3440000, 0x2d3628c22e3440000, 0x16e0995042e3440000, 0x2e0a16c2323440000, 0x150ac2c3323440000, 0x2d11a3022e3440000, 0x14511a8422e3440000, 0x1a808b8c2323440000, 0xec1aa8432a3440000, 0x1750122c42e3440000, 0x16e419b032a3440000, 0x12841d8432a3440000, 0x17112d5032a3440000, 0x14521aa222e3440000, 0x14582a0632a3440000, 0x18522a8c22e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 137], checked_leaf (checkRow_sound (codes := [0x25cd39412a3440000, 0x165b034c12a3440000, 0x144ad07012a3440000, 0x1839557012a3440000, 0x16bac45012a3440000, 0x2b594741323440000, 0x2d6848c12a3440000, 0x2db1c4c12a3440000, 0x16e09c5012e3440000, 0x2e0946c1323440000, 0x2d11a5012e3440000, 0x14509c4c1323440000, 0x1700938c1323440000, 0x16e114ac12a3440000, 0xec0254c12a3440000, 0x16e4c3b012a3440000, 0x128683b012a3440000, 0x10562c4192a3440000, 0x1d8856212a3440000, 0x1051538c12a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 138], checked_leaf (checkRow_sound (codes := [0x5b4e1132e3440000, 0x1459a1a132e3440000, 0x144a817032a3440000, 0x1459595032a3440000, 0x105b584432a3440000, 0x5aa11132e3440000, 0x1010ad8132e3440000, 0x184ab53032a3440000, 0x10aa1d032e3440000, 0x17032c6132a3440000, 0x142aa422b2e3440000, 0x100b630532a3440000, 0x5aa20632e3440000, 0x30b702a32e3440000, 0x17112d5032a3440000, 0x1702258832e3440000, 0x102a252132e3440000, 0x102a250532e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 140], checked_leaf (checkRow_sound (codes := [0x1aa6ab801323440000, 0x1a56ab8012a3440000, 0x2c6a87012a3440000, 0x1caa87012a3440000, 0x1054a88c12e3440000, 0x16d6235012a3440000, 0x1aa8a3a012e3440000, 0x2d81c4c12a3440000, 0x2da246812e3440000, 0x2db128c12e3440000, 0x285635012e3440000, 0x1684a56c1323440000, 0x16855c4c1323440000, 0x1459527012e3440000, 0x1704ab8c1323440000, 0x145b128c12e3440000, 0x145ac27012a3440000, 0x172753801323440000, 0x1055507012e3440000, 0x16e9427012a3440000, 0x16812a8c12a3440000, 0x14515a6212a3440000, 0x1450a28c12e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 145], checked_leaf (checkRow_sound (codes := [0x1460a96142e3440000, 0x1469696142e3440000, 0x170ae9c142e3440000, 0x1409426542e3440000, 0x140b022d42e3440000, 0x145b316142e3440000, 0x1410ac6142e3440000, 0x170b5c2142e3440000, 0x1700817542e3440000, 0x1702140d42e3440000, 0x16871d2142a3440000, 0x1686ec2142a3440000, 0x14511d2c42a3440000, 0x14211d4442e3440000, 0x1685026442e3440000, 0x1702827442e3440000, 0x168111ac42a3440000, 0x1682254c42a3440000, 0x1421452d4323440000, 0x14215c0542e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 148], checked_leaf (checkRow_sound (codes := [0x17468ba042a3440000, 0x174b414c42a3440000, 0x143a81ac42a3440000, 0x1447584442a3440000, 0x145ca02c42a3440000, 0x1404e98142e3440000, 0x1726c182c2a3440000, 0x1409584ec2a3440000, 0x1435402ec2a3440000, 0x15ad0162c2a3440000, 0x1415840ec2a3440000, 0x18581b2142a3440000, 0x143ac52142a3440000, 0x1458182d42a3440000, 0x1408c52d42a3440000, 0x1458c30542a3440000, 0x1ad08b8c42a3440000, 0x1a8aa98c42a3440000, 0xe8d5a8442a3440000, 0x17012a2c42a3440000, 0xc5b022c42a3440000, 0x1456988442a3440000, 0x145aa02c42a3440000, 0x16e881a1c2a3440000, 0x141d0215c2a3440000, 0x14608635c2a3440000, 0x14654505c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 161], checked_leaf (checkRow_sound (codes := [0x16540bac42a3440000, 0x298d0b032a3440000, 0x1854d0843323440000, 0x144a902c42e3440000, 0x29aa5cc2323440000, 0x2db214c32a3440000, 0x2d3628c22e3440000, 0x2e0a16c2323440000, 0x2d11a3022e3440000, 0x1450a14c3323440000, 0x14511a8422e3440000, 0x16e4c1b032a3440000, 0x1685046422e3440000, 0x168284ac2323440000, 0x1051518c32a3440000, 0x1452144c42e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 162], checked_leaf (checkRow_sound (codes := [0x16668d8022e3440000, 0x1a56a98022e3440000, 0x31aa87022e3440000, 0x185698842323440000, 0x1052a88c22e3440000, 0x16ba215032a3440000, 0x29a1c4c42a3440000, 0x2dae14c42a3440000, 0x2d3528c42e3440000, 0x16e0e15022e3440000, 0x1515c2c2323440000, 0x2d0d23042e3440000, 0x1450e14c2323440000, 0x1420eb842323440000, 0x1ac0a9cc42a3440000, 0xec15ac442a3440000, 0x16e0222c22e3440000, 0xec02a2c42a3440000, 0x1691765032a3440000, 0x1680a1ac42a3440000, 0x16822a8c42a3440000, 0x145099ac42a3440000, 0x1452228c22e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274], checked_children (n := 0) [row167, row168, row169, row170, row171, row172, row173, row174, row175, row176] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 1) [row166, row177, row182, row183, row185, row187, row188] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164, 131], checked_leaf (checkRow_sound (codes := [0x1a94296c4523440000, 0x1763502c4523440000, 0x173a50644523440000, 0x2d2d3044523440000, 0x1d4c1a44523440000, 0x2d19505c523440000, 0x2d315043523440000, 0x1856150cc523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164, 138], checked_leaf (checkRow_sound (codes := [0x14e283943523440000, 0xba858c1523440000, 0x1abb43441523440000, 0x29a9d843523440000, 0x2d298843523440000, 0x6aa1d8c1523440000, 0x2b421ac1523440000, 0x2aae9843523440000, 0x29563a43523440000, 0xd1588d1523440000, 0x5ac1853523440000, 0x146620651523440000, 0x17650d1523440000, 0x2eaab843523440000, 0x1d632841523440000, 0x2bae2229523440000, 0x2bac2301523440000, 0x5c8166b523440000, 0x143a22059523440000, 0x6a22359523440000, 0x18509894b523440000, 0x1ae2ac1523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164], checked_children (n := 0) [row162, row163] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 1) [row160, row161, row164] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 146, 133], checked_leaf (checkRow_sound (codes := [0x1ad7142032a3440000, 0x17509c3032a3440000, 0x1abb142032a3440000, 0x351142c32a3440000, 0x1a0a8bac18a3440000, 0x2d0d43032a3440000, 0x10509d2c42a3440000, 0x16e1a94232a3440000, 0x6c0c54c42a3440000, 0xed1042832a3440000, 0x16b0a98232a3440000, 0x14d982ac42a3440000, 0x16e7014232a3440000, 0x141b054232a3440000, 0x1a9ac54232a3440000, 0x175ac14232a3440000, 0x1e3500ec2a3440000, 0x1ad7042832a3440000, 0x35802aec2a3440000, 0x141a0451d2a3440000, 0x2eb0541c2a3440000, 0x12e342ac42a3440000, 0x1cb442132a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 146], checked_children (n := 0) [row156] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 148, 131], checked_leaf (checkRow_sound (codes := [0x14c0a52c3aa3440000, 0x1052c4ac22a3440000, 0x1452c57022a3440000, 0xed10d6428a3440000, 0x1ad304ac22a3440000, 0x1ad3852c28a3440000, 0x1ad2c3a428a3440000, 0x1ad844ac22a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 148], checked_children (n := 0) [row154] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 133], checked_leaf (checkRow_sound (codes := [0xf4a652034a3440000, 0x17505c3034a3440000, 0x135671a034a3440000, 0x3510b2c44a3440000, 0x350d42438a3440000, 0x1851116446a3440000, 0x6c0c52c44a3440000, 0x14d1826446a3440000, 0xec18d6444a3440000, 0xc518286b8a3440000, 0x687052234a3440000, 0x29ac52234a3440000, 0x141a062e54a3440000, 0xe91440634a3440000, 0x12b1a98434a3440000, 0x10518266c6a3440000, 0x14d1828438a3440000, 0x141a0631d4a3440000, 0x12834305c4a3440000, 0x29b0521c4a3440000, 0x146b428438a3440000, 0x2eb4260c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 145], checked_leaf (checkRow_sound (codes := [0x1752d38018a3440000, 0x1aca538016a3440000, 0x3510b8c14a3440000, 0x2d10b7014a3440000, 0x350557016a3440000, 0x1851138416a3440000, 0x10514c4c16a3440000, 0x6c0c42c54a3440000, 0xec1ac6414a3440000, 0x28c458e14a3440000, 0x18510266c6a3440000, 0xcd804ac14a3440000, 0x1291ac6194a3440000, 0x14d0c3a444a3440000, 0x165044ac14a3440000, 0x181a0631d4a3440000, 0x29b0421d4a3440000, 0x1a0b6005d4a3440000, 0x143a456214a3440000, 0x1db056214a3440000, 0x141b4405c4a3440000, 0x184a458c14a3440000, 0x144743a444a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 148], checked_leaf (checkRow_sound (codes := [0x1a8ae17014a3440000, 0x2e9a1ac14a3440000, 0x2885d8c14a3440000, 0x28ae42c14a3440000, 0x358e98c14a3440000, 0x35a628c16a3440000, 0x14382b2214a3440000, 0x1450352e14a3440000, 0x2d1a02e14a3440000, 0xe8a206614a3440000, 0xe8a08ae14a3440000, 0x16bc256444a3440000, 0x1688146416a3440000, 0x168234ac14a3440000, 0x141a18a5c4a3440000, 0x2d82c2194a3440000, 0x26b00c5d4a3440000, 0x141ac0a5c4a3440000, 0x2d82e2194a3440000, 0x145a208594a3440000, 0x1da2560c4a3440000, 0x185b808cc4a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162], checked_children (n := 0) [row150, row151, row152] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164, 131], checked_leaf (checkRow_sound (codes := [0x1452c42c28a3440000, 0x1453046426a3440000, 0x16510ba426a3440000, 0x18d304ac2aa3440000, 0x1751a1a426a3440000, 0x18d2c3b02aa3440000, 0x1453068426a3440000, 0x1858c58426a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164, 146], checked_leaf (checkRow_sound (codes := [0x1a85633016a3440000, 0x141aa56c18a3440000, 0x2855c2c18a3440000, 0x1418eab016a3440000, 0x180a8b8446a3440000, 0x180ae28416a3440000, 0x2d8194216a3440000, 0x1ad4296216a3440000, 0x1450e04616a3440000, 0x35a802e16a3440000, 0xc1a80ae1aa3440000, 0x18d61d501aa3440000, 0x1458146416a3440000, 0x145a142c18a3440000, 0xd4189598a3440000, 0x354298198a3440000, 0x101a80b19aa3440000, 0x145ac03116a3440000, 0x2da232116a3440000, 0x158a188518a3440000, 0x2d8116216a3440000, 0x141b004e16a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164], checked_children (n := 0) [row147, row148] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 134], checked_leaf (checkRow_sound (codes := [0x1690ab2238a3440000, 0x6a8058c32a3440000, 0x1aac039432a3440000, 0x1690a52c46a3440000, 0x160a452c38a3440000, 0xf0a41d446a3440000, 0xe8a42a446a3440000, 0x199a429446a3440000, 0x6a0c56242a3440000, 0x148a056e42a3440000, 0x19a831642a3440000, 0x2cc0272b2a3440000, 0x183a443446a3440000, 0x133a423446a3440000, 0x158a428446a3440000, 0x21aa015b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 146], checked_leaf (checkRow_sound (codes := [0xec0a52296a3440000, 0xea1043416a3440000, 0xee0ae2216a3440000, 0xea1058416a3440000, 0x2a1052e16a3440000, 0x143b052216a3440000, 0xc5a063296a3440000, 0x19da852216a3440000, 0x158a840616a3440000, 0x2a1043596a3440000, 0x183b043416a3440000, 0x133b023416a3440000, 0x158b028416a3440000, 0x2ba043296a3440000, 0x19ab01296a3440000, 0x1da842296a3440000, 0x2ba023616a3440000, 0x158a028616a3440000, 0x1ea852216a3440000, 0x2bb022216a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 148], checked_leaf (checkRow_sound (codes := [0x14c0a52c56a3440000, 0x1452c52c48a3440000, 0xc5386b016a3440000, 0x19d08d8456a3440000, 0x19d3029416a3440000, 0x1ad3852c48a3440000, 0x19d3028456a3440000, 0x2dc028e12a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 162], checked_leaf (checkRow_sound (codes := [0x6c0c58c22a3440000, 0x1ac0b562b2a3440000, 0x1ae1058c22a3440000, 0x687056222a3440000, 0x29ac56222a3440000, 0x141a06ae22a3440000, 0x19a1c1622a3440000, 0x1ab0a662c2a3440000, 0x1a8cc57022a3440000, 0x141a06b1a2a3440000, 0x21b0315a2a3440000, 0x29b0581a2a3440000, 0x141ac4a1a2a3440000, 0x29b056222a3440000, 0x144ac39422a3440000, 0x185a03ae22a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 164], checked_leaf (checkRow_sound (codes := [0x1852c52c48a3440000, 0xc5302a456a3440000, 0x1ad08d8436a3440000, 0x18d3029436a3440000, 0x12d0a98436a3440000, 0x1353023436a3440000, 0x1453028436a3440000, 0x1458c29432a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 176], checked_leaf (checkRow_sound (codes := [0x17108d81c6a3440000, 0x2d3852c48a3440000, 0x15d0a98446a3440000, 0xf53023446a3440000, 0xc5302a446a3440000, 0x1752c23448a3440000, 0x1752c2a448a3440000, 0x1dc423446a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 194], checked_leaf (checkRow_sound (codes := [0x14b0ab2258a3440000, 0x540c58c52a3440000, 0x19c0b562d2a3440000, 0x1961058c52a3440000, 0x14c0a52c56a3440000, 0x1602c52c58a3440000, 0xe8381b056a3440000, 0xe8302a456a3440000, 0x19d08d8456a3440000, 0x1993029456a3440000, 0x507056252a3440000, 0x1481056e52a3440000, 0x148183ae52a3440000, 0x294c56252a3440000, 0x141406ae52a3440000, 0x1941c1652a3440000, 0x1a30a662d2a3440000, 0x190cc57052a3440000, 0x1833043456a3440000, 0x12b0a98456a3440000, 0x1333023456a3440000, 0x1583028456a3440000, 0x141c04b1d2a3440000, 0x141406b1d2a3440000, 0x2150315d2a3440000, 0x2950581d2a3440000, 0x14118271d2a3440000, 0x29c028e52a3440000, 0x1414c4a1d2a3440000, 0x295056252a3440000, 0x1438c29452a3440000, 0x185802ae52a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259], checked_children (n := 0) [row137, row138, row139, row140, row141, row142, row143] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 131], checked_leaf (checkRow_sound (codes := [0x16b0ab2242a3440000, 0x16c0c42c22a3440000, 0x16b0ab2242a3440000, 0x16c0c38422a3440000, 0x2b1033622a3440000, 0x146ac32222a3440000, 0x1a9ac56222a3440000, 0x175ac32222a3440000, 0x145ac40622a3440000, 0x16ccc33022a3440000, 0x145b042c22a3440000, 0x1a9ac3b022a3440000, 0x160ac38422a3440000, 0x145a0431a2a3440000, 0x141b0311a2a3440000, 0x2cb0521a2a3440000, 0x1aeac33022a3440000, 0x1adac38422a3440000, 0x2db0421a2a3440000, 0x35b032222a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 133], checked_leaf (checkRow_sound (codes := [0x1767142032a3440000, 0x17509c3032a3440000, 0x1aa71ca012a3440000, 0x351142c32a3440000, 0x3508b2c48a3440000, 0x2d0d43032a3440000, 0x10509d2c42a3440000, 0x16b0ab8212a3440000, 0x16c0c44c12a3440000, 0x1ad0c46812a3440000, 0x16b0ab8212a3440000, 0x1ad5058c12a3440000, 0x2b1035612a3440000, 0x146ac34212a3440000, 0x1a9ac54232a3440000, 0x19da856212a3440000, 0x1eb500e12a3440000, 0x145104a992a3440000, 0x1ad5058c12a3440000, 0x145a045192a3440000, 0x2cb054192a3440000, 0x12e342ac42a3440000, 0x2bb446112a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 134], checked_leaf (checkRow_sound (codes := [0x1766a16042a3440000, 0x1750997042a3440000, 0x1aa6e52042a3440000, 0x350a16c42a3440000, 0x350898c38a3440000, 0x2d09c2c42a3440000, 0x1d12a3032a3440000, 0x18509b8442a3440000, 0x16c0214c32a3440000, 0x1ad0232832a3440000, 0x16c01c4432a3440000, 0x1754252c42a3440000, 0x2e0195632a3440000, 0x146a194232a3440000, 0xc5b804632a3440000, 0x15d1402e42a3440000, 0x1850232ab2a3440000, 0x2c01952b2a3440000, 0x1ad42c2c42a3440000, 0x185a295032a3440000, 0x1a9a1d5032a3440000, 0x160a1c4432a3440000, 0x141b0051b2a3440000, 0x1803508ec2a3440000, 0x1a83407132a3440000, 0x15c1408532a3440000, 0x12b1404ec2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 137], checked_leaf (checkRow_sound (codes := [0x1767146012a3440000, 0x17509c7012a3440000, 0x1ad7146012a3440000, 0x351146c12a3440000, 0x2d0d47012a3440000, 0x2d09c8c12a3440000, 0x1d12b5012a3440000, 0x10509d8c12a3440000, 0x16b0a98232a3440000, 0x1ad0c42832a3440000, 0x16b0ab8212a3440000, 0xed8028c12a3440000, 0x2b1035612a3440000, 0x146ac14232a3440000, 0x1a9ac34252a3440000, 0x19da816252a3440000, 0xf0b500e12a3440000, 0x145104a992a3440000, 0x16ccc35012a3440000, 0x1858028e92a3440000, 0x145b044c12a3440000, 0x1a9ac35052a3440000, 0x160b428c12a3440000, 0x1aeac35012a3440000, 0x2db044192a3440000, 0x143b581112a3440000, 0x2bb442132a3440000, 0x35b034212a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 138], checked_leaf (checkRow_sound (codes := [0x1ad8a16032a3440000, 0x1750a17032a3440000, 0x1ad8a16032a3440000, 0x350998c18a3440000, 0x2d0a17032a3440000, 0x2d0a42c32a3440000, 0x2b12a3032a3440000, 0x1850a38432a3440000, 0x6e8235432a3440000, 0x1ad8216832a3440000, 0x16e81c4432a3440000, 0x1ad41d3032a3440000, 0x2880b5632a3440000, 0x1a9a2b4232a3440000, 0x158a204632a3440000, 0x18b5032b2a3440000, 0x1ad8252832a3440000, 0x12e8195432a3440000, 0x10501532b2a3440000, 0x28a2152b2a3440000, 0x19b0052b2a3440000, 0x118340d2b2a3440000, 0x1aea195032a3440000, 0x12ea1d4432a3440000, 0x143b403132a3440000, 0x2bb408532a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 140], checked_leaf (checkRow_sound (codes := [0x163aa66012a3440000, 0x284e57012a3440000, 0x160a8d6c18a3440000, 0x12855d8c12a3440000, 0x1406a57012a3440000, 0x1404e4ac12a3440000, 0x18595a7012a3440000, 0x16062c4c12a3440000, 0x168623a812a3440000, 0x16cc158c12a3440000, 0xec014ac12a3440000, 0x14561e4212a3440000, 0x1ad62b4212a3440000, 0x158a20ae12a3440000, 0xe8a80ae12a3440000, 0x1458254c12a3440000, 0x1ad61d5012a3440000, 0x160a14ac12a3440000, 0x1450255192a3440000, 0x1458185192a3440000, 0x128a80b192a3440000, 0x1ad61e5012a3440000, 0x12ea158c12a3440000, 0x2ea80ae12a3440000, 0x143ac0b112a3440000, 0x143b004e12a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 145], checked_leaf (checkRow_sound (codes := [0x1767116042a3440000, 0x1aa71d2042a3440000, 0x351116c42a3440000, 0x3508b8c18a3440000, 0x2d0d17042a3440000, 0x2d09c2c42a3440000, 0x14409d2c42a3440000, 0x18509c6442a3440000, 0x16c14b4c42a3440000, 0x16c0c14c42a3440000, 0x1ad0c32842a3440000, 0x16c0cd4c42a3440000, 0x16c0c34442a3440000, 0x1ad5052c42a3440000, 0xed8022c42a3440000, 0x14510529c2a3440000, 0x1ad5052c42a3440000, 0x1858022ec2a3440000, 0x145b014c42a3440000, 0x160ac34442a3440000, 0x160b422c42a3440000, 0x145a0151c2a3440000, 0x35b0141c2a3440000, 0x253500ec2a3440000, 0x1adac34442a3440000, 0x1add422c42a3440000, 0x2db0141c2a3440000, 0x1803540ec2a3440000, 0x2bb432142a3440000, 0x15c1430542a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 148], checked_leaf (checkRow_sound (codes := [0x1985633052a3440000, 0x25cae2c42a3440000, 0x308a16c52a3440000, 0x2845d8c18a3440000, 0x30aab2c42a3440000, 0x284ed2c42a3440000, 0x2e4ee2c42a3440000, 0x1d95aa442a3440000, 0x16661942c2a3440000, 0x1ad61942c2a3440000, 0x1ad60b42c2a3440000, 0x19d41982c2a3440000, 0x1d8c046c2a3440000, 0x1da802ec2a3440000, 0xc5a802ec2a3440000, 0x28c2e29c2a3440000, 0x2c0152ec2a3440000, 0x2c0152ec2a3440000, 0x1adc294c42a3440000, 0x2d02545c2a3440000, 0x1aea152c42a3440000, 0x1adc2941c2a3440000, 0x2d82941c2a3440000, 0x31a80cec2a3440000, 0x2d02545c2a3440000, 0x1aea152c42a3440000, 0x2d82941c2a3440000, 0x31a80cec2a3440000, 0x2ba2b2142a3440000, 0x2bac0a542a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 161], checked_leaf (checkRow_sound (codes := [0x1767216022a3440000, 0x1aa7252032a3440000, 0x351216c22a3440000, 0x2d0e17022a3440000, 0x1d12b3022a3440000, 0x1050a98c32a3440000, 0x18509c8432a3440000, 0x16b1598222a3440000, 0x16b1598222a3440000, 0x16c0c44432a3440000, 0x14dd04ac22a3440000, 0xed8042c22a3440000, 0x16ccc15032a3440000, 0x1ad5042c52a3440000, 0x258052ea2a3440000, 0x1a9ac55032a3440000, 0x158b046422a3440000, 0x160b442c22a3440000, 0x1aeac15032a3440000, 0x1adac44432a3440000, 0x12e3458c22a3440000, 0x35b014232a3440000, 0x1433600e22a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 162], checked_leaf (checkRow_sound (codes := [0x173aa16042a3440000, 0x1750e17022a3440000, 0x1ab8e52022a3440000, 0x350598c28a3440000, 0x2d0e42c22a3440000, 0x3515b3022a3440000, 0x1050e98c22a3440000, 0x1850e38422a3440000, 0x1686298c22a3440000, 0x1a882c4432a3440000, 0x1ad82c2c22a3440000, 0xed02c2c22a3440000, 0x288296e22a3440000, 0x19da296222a3440000, 0x158a206622a3440000, 0x1eb402e22a3440000, 0xf0b402e22a3440000, 0x2e03152b2a3440000, 0x1ad82c2c22a3440000, 0x250252ea2a3440000, 0x101a1895a2a3440000, 0x2ca2981a2a3440000, 0x128340b1a2a3440000, 0x2da2141c2a3440000, 0x2e340ae22a3440000, 0x35a194242a3440000, 0x183340ae22a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164], checked_leaf (checkRow_sound (codes := [0x1a85633032a3440000, 0x30aa16c42a3440000, 0x2855c2c42a3440000, 0x288ea3032a3440000, 0x1404e52c42a3440000, 0x180ae28432a3440000, 0x2d8194232a3440000, 0x1ad4296232a3440000, 0x1450e04632a3440000, 0x35a802e32a3440000, 0xc1a80ae52a3440000, 0x18d61d5052a3440000, 0x1458146432a3440000, 0x145a142c42a3440000, 0xd41895c2a3440000, 0x3542981c2a3440000, 0x101a80b1d2a3440000, 0x145ac03132a3440000, 0x2da232132a3440000, 0x158a188542a3440000, 0x2d8116232a3440000, 0x141b004e32a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 168], checked_leaf (checkRow_sound (codes := [0x15da97032a3440000, 0x1a85617032a3440000, 0x28aa17032a3440000, 0x855d3038a3440000, 0x2895a3032a3440000, 0x25a8d6438a3440000, 0x1a895a8432a3440000, 0x1688216832a3440000, 0x16062c4432a3440000, 0x16e6158438a3440000, 0x16c0142c32a3440000, 0x2d00b52b2a3440000, 0x1ad4296232a3440000, 0x1454206632a3440000, 0x10da8066b8a3440000, 0x185a802e32a3440000, 0x350117632a3440000, 0x2d02c4632a3440000, 0x18da156438a3440000, 0x354296232a3440000, 0xda80a638a3440000, 0x145a183132a3440000, 0x25a216132a3440000, 0x160a188532a3440000, 0x2d8116232a3440000, 0x1a0a1846b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 176], checked_leaf (checkRow_sound (codes := [0x16ba98c42a3440000, 0x1858a96c42a3440000, 0x14155d8c42a3440000, 0x1aab8c42a3440000, 0x54e52c42a3440000, 0xc6d5a3442a3440000, 0x284e98c42a3440000, 0x18ae2a442a3440000, 0x1439416842a3440000, 0x3595161c2a3440000, 0x1459502c42a3440000, 0x146b502c42a3440000, 0x1409414ec2a3440000, 0x1a8951c1c2a3440000, 0x28d5085c2a3440000, 0x1a815031c2a3440000, 0x180d4155c2a3440000, 0x14855d81c2a3440000, 0x3054195c2a3440000, 0x290ad11c2a3440000, 0x8b5381c2a3440000, 0x28b5085c2a3440000, 0x1b01502ec2a3440000, 0x3054195c2a3440000, 0x1680a519c2a3440000, 0x1d0e52142a3440000, 0x1451418d42a3440000, 0xc515d0542a3440000, 0x285598c42a3440000, 0x191654c42a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 193], checked_leaf (checkRow_sound (codes := [0x1418434c58a3440000, 0x14264b825aa3440000, 0x180ac32a52a3440000, 0x1447014c52a3440000, 0x6ad08652a3440000, 0x1804d886d8a3440000, 0xc89540c52a3440000, 0x142a4c6c58a3440000, 0x12804b4c58a3440000, 0x1680cb5052a3440000, 0x1a910c4c5aa3440000, 0x15c11d4452a3440000, 0xe10156458a3440000, 0xec0152c52a3440000, 0x1287016852a3440000, 0x142b2161d2a3440000, 0x1487506458a3440000, 0x1609502c52a3440000, 0x18d12141daa3440000, 0x18512045daa3440000, 0x3506141d8a3440000, 0x1a0a1405daa3440000, 0x14504c4c58a3440000, 0x1630cd4458a3440000, 0x1600cb4458a3440000, 0x160a112c58a3440000, 0x1450d94252a3440000, 0x1850d84652a3440000, 0x141a1085d8a3440000, 0x1ad1214c52a3440000, 0x17101505d8a3440000, 0x103a1c2152a3440000, 0x2ca202d52a3440000, 0x128a1c0552a3440000, 0x1851194c52a3440000, 0x144a136458a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 194], checked_leaf (checkRow_sound (codes := [0x1606214c52a3440000, 0x1a86232852a3440000, 0x16061c4452a3440000, 0x1aa82c2c52a3440000, 0xec0142c52a3440000, 0x188195652a3440000, 0x1466194252a3440000, 0x1a962b4252a3440000, 0x19d4296252a3440000, 0x1456204652a3440000, 0x1ea802e52a3440000, 0xf0a802e52a3440000, 0x14082529d2a3440000, 0x1666195052a3440000, 0x1aa82c2c52a3440000, 0x1840142ed2a3440000, 0x1458214c52a3440000, 0x1a961d5052a3440000, 0x16061c4452a3440000, 0x160a142c52a3440000, 0x14502151d2a3440000, 0x14181851d2a3440000, 0x2c82941d2a3440000, 0x128280b1d2a3440000, 0x1ae6195052a3440000, 0x1ad61c4452a3440000, 0x12e2158c52a3440000, 0x2d82141d2a3440000, 0x2e280ae52a3440000, 0x143ac03152a3440000, 0x2ba232152a3440000, 0x15c0188552a3440000, 0x358194252a3440000, 0x1433004e52a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274], checked_children (n := 0) [row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131, row132, row133, row134, row135] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 1) [row120, row136, row144, row145, row146, row149, row153, row155, row157, row158] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 2) [row119, row159, row165, row189, row200] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 1) [row117] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 261, 131], checked_leaf (checkRow_sound (codes := [0xf0320305693440000, 0x12c4e1c054cb440000, 0x161b20ac1693440000, 0x113b21c02acb440000, 0xd0b2030568b440000, 0x16c860ac3293440000, 0xec5a520350b440000, 0xd696c20270b440000, 0x160a0c8c3293440000, 0x1683208c1693440000, 0x1a116c0c1693440000, 0x18586c0c3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 261], checked_children (n := 0) [row115] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 265, 133], checked_leaf (checkRow_sound (codes := [0x19a82c08330b440000, 0xf5325103293440000, 0x15c531a0270b440000, 0x2ca650c3293440000, 0x17391340530b440000, 0x15473140570b440000, 0xd0b20b0328b440000, 0x1949606c528b440000, 0x19ca0ca43893440000, 0x1768e021570b440000, 0x12d503a1330b440000, 0x184023b5330b440000, 0x18442cad330b440000, 0x2646c0c32ab440000, 0x19c360043893440000, 0x1a99456c4293440000, 0x14297481d28b440000, 0x1051a281b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 265], checked_children (n := 0) [row113] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 1) [row112, row114] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 261, 131], checked_leaf (checkRow_sound (codes := [0xe4ba980268b440000, 0xecc6a803313440000, 0x1641418c268b440000, 0x12cc2d2c288b440000, 0xe0b4190268b440000, 0x121d62203ad3440000, 0x1b0b2d2c288b440000, 0x114d5a204acb440000, 0xf0281b03aa3440000, 0x1a892c2c268b440000, 0x1350a82c688b440000, 0x1859642c268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 261], checked_children (n := 0) [row109] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265, 131], checked_leaf (checkRow_sound (codes := [0xe4ba960288b440000, 0xecc6a203913440000, 0x1641416c288b440000, 0x19ca0a043913440000, 0x160ca0283acb440000, 0xe0b4170288b440000, 0x121d62a032d3440000, 0x1746e280528b440000, 0x2cda422a68b440000, 0x1ad9540132cb440000, 0x106900b532cb440000, 0x19d108443913440000, 0x1859646c228b440000, 0x144ba581a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265, 133], checked_leaf (checkRow_sound (codes := [0x15c82828388b440000, 0xe4ba940388b440000, 0xecc6a601913440000, 0x1641414c388b440000, 0x1a495a203a8b440000, 0x17489a8052cb440000, 0xe0b4150388b440000, 0x121d626052d3440000, 0x19c16234388b440000, 0x1ac0620456d3440000, 0x19d82d21388b440000, 0x1a8b1c01328b440000, 0x1841688d328b440000, 0x1859644c328b440000, 0x14416a11b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265], checked_children (n := 0) [row106, row107] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 266, 133], checked_leaf (checkRow_sound (codes := [0x15c801883a8b440000, 0xe4d4c403a8b440000, 0x12cc51a046d3440000, 0x12ea294c488b440000, 0x1a4951a0368b440000, 0x1748942056cb440000, 0x114d518056cb440000, 0xf0281705aa3440000, 0x15d990303a8b440000, 0x1650604446d3440000, 0x19896101388b440000, 0x164a2c21368b440000, 0x14414431368b440000, 0x175081ac488b440000, 0x1041a859d88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 266], checked_children (n := 0) [row104] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268, 131], checked_leaf (checkRow_sound (codes := [0x160501c83acb440000, 0xe882970288b440000, 0x121b11c03ad3440000, 0x349610c2a8b440000, 0x17471420568b440000, 0x114ad1c04acb440000, 0xf040db032a3440000, 0x1a89616c288b440000, 0x12d8294438d3440000, 0x13455902c68b440000, 0x2dca32158cb440000, 0x1068053538cb440000, 0x18488531374b440000, 0x355690c488b440000, 0x160856043753440000, 0x1455216c588b440000, 0x144d2c21aa8b440000, 0x104c2ca1aa8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268, 133], checked_leaf (checkRow_sound (codes := [0xe882950388b440000, 0x121b11606ad3440000, 0x1b09614c588b440000, 0x1a41542c568b440000, 0x1ac1106452d3440000, 0x114ad1806acb440000, 0xf040d7052a3440000, 0x1a89614c388b440000, 0x1658852c668b440000, 0x1651034442d3440000, 0x1a891901568b440000, 0x160ae021468b440000, 0x18414431568b440000, 0x14402531568b440000, 0x186951cc588b440000, 0x1a895330568b440000, 0x145521ac388b440000, 0x1289614c52d3440000, 0x14415031ba8b440000, 0x14414651ea8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268], checked_children (n := 0) [row101, row102] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 131], checked_leaf (checkRow_sound (codes := [0x1a478d60288b440000, 0x1643416c28ab440000, 0x19ca0d843513440000, 0x2e8a52838cb440000, 0xf5901702a8b440000, 0x1746e220588b440000, 0x2cae22c588b440000, 0x114d59a044cb440000, 0x1a89296c288b440000, 0x12d9052434d3440000, 0x3472982a68b440000, 0x184d053538cb440000, 0x15890a043953440000, 0x1a89622c688b440000, 0x18692d21a88b440000, 0x145d8a05d8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 133], checked_leaf (checkRow_sound (codes := [0x19c16028388b440000, 0x1a478d40388b440000, 0x1643414c38ab440000, 0x17489a2058cb440000, 0x2c8aa2c58cb440000, 0xf5901503a8b440000, 0x34c6a6458d3440000, 0x114d598054cb440000, 0x1a89294c388b440000, 0x1650606444d3440000, 0x19896101388b440000, 0x1841652d388b440000, 0x11d81034388b440000, 0x145d2221b88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 137], checked_leaf (checkRow_sound (codes := [0x19c16068188b440000, 0x1a478b40588b440000, 0x1643434c18ab440000, 0x3474a043b13440000, 0x17489aa018cb440000, 0x2e8a56818cb440000, 0xf5903501a8b440000, 0x1746e2a0188b440000, 0x34a6a0438d3440000, 0x1ac11942c68b440000, 0x180b290d4b0b440000, 0x185b226118cb440000, 0x358e901468b440000, 0x184ac411168b440000, 0x14494461168b440000, 0x19d108644513440000, 0x14693541988b440000, 0x145d2261988b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 138], checked_leaf (checkRow_sound (codes := [0x19c14168488b440000, 0x1a4c6b40388b440000, 0x34753041b13440000, 0x174891a038cb440000, 0x114d4d8034cb440000, 0x12d9056414d3440000, 0x1650608434d3440000, 0x3470c42d68b440000, 0x185b222138cb440000, 0x13094861388b440000, 0x14494421368b440000, 0x599d2d488b440000, 0x158910641953440000, 0x1a8951cc488b440000, 0x105a2052b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 140], checked_leaf (checkRow_sound (codes := [0x2e5296848cb440000, 0xf580b504a8b440000, 0x174711a0388b440000, 0x34b530418d3440000, 0x114ace8054cb440000, 0x1a894b4c488b440000, 0x12d8296444d3440000, 0x1651038414d3440000, 0x1a494842b68b440000, 0x18094c0d5b0b440000, 0x185b132148cb440000, 0x5d152d48cb440000, 0x3594c01368b440000, 0x184a0d11368b440000, 0x10582c21368b440000, 0x158850644953440000, 0x2d99110368b440000, 0x145d11a1c88b440000, 0x18511175c88b440000, 0x144b3056368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289], checked_children (n := 0) [row95, row96, row97, row98, row99] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 133], checked_leaf (checkRow_sound (codes := [0x164181a8368b440000, 0x124391a03753440000, 0x1661614c588b440000, 0x1748d42054cb440000, 0x12d8102c44cb440000, 0x121d11605ad3440000, 0x1b0b694c488b440000, 0x1ac0506458d3440000, 0xe6a84d03a8b440000, 0x1a5063444ad3440000, 0x1a8b2021368b440000, 0x184163313a8b440000, 0x12d8014c18d3440000, 0x14611599d88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 137], checked_leaf (checkRow_sound (codes := [0x16418168568b440000, 0x124393a01753440000, 0x2ca6a043713440000, 0x1748d4a014cb440000, 0x160d016854cb440000, 0x121d15601ad3440000, 0x174714a0168b440000, 0x2ca6a0438d3440000, 0x1ad9606114cb440000, 0x185b238114cb440000, 0x1a8b2061168b440000, 0x1468e581168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 140], checked_leaf (checkRow_sound (codes := [0x16080e6854cb440000, 0x12188e605ad3440000, 0x34b084c588b440000, 0x1748a1a0368b440000, 0x2cb530418d3440000, 0xe6c23505a8b440000, 0x13580a644ad3440000, 0x1a511a841ad3440000, 0x2dd19a144cb440000, 0x1009591544cb440000, 0x185b1c2144cb440000, 0x105b002d44cb440000, 0x160b0181368b440000, 0x4b2911368b440000, 0x18596421368b440000, 0x12894aac18d3440000, 0x18642cd5c88b440000, 0x6aac19c88b440000, 0x144b0216368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x2cd2968468b440000, 0x2ca6b042713440000, 0x1748d1a044cb440000, 0x2c951ac44cb440000, 0x2e9296844cb440000, 0x174711a0468b440000, 0x2ca6b0428d3440000, 0x2cb11ac468b440000, 0x135901642ad3440000, 0x1a5063842ad3440000, 0x185b232144cb440000, 0x5d252d44cb440000, 0x1468e521468b440000, 0x59ac2d468b440000, 0x185b254c44cb440000, 0x184b254c568b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290], checked_children (n := 0) [row90, row91, row92, row93] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 515, 265], checked_leaf (checkRow_sound (codes := [0x55256b160588b440006, 0x3aecc6a204713440001, 0x2da6aa86c188b440000, 0x6b9ca0a044713440000, 0x6b58aa028470b440000, 0x2cf0a8590168b440000, 0x1721daaa018d3440000, 0x27746e2801a8b440000, 0x459c0ae22c68b440000, 0x6765014611acb440000, 0x2b8570035470b440000, 0x6b9d108444713440000, 0x2b2c02a6c188b440000, 0x2704baaa1988b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 515], checked_children (n := 0) [row88] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 259], checked_leaf (checkRow_sound (codes := [0x56e4ba960288b440006, 0x18f4c6aa03313440001, 0x5d641416c288b440000, 0x4d2c14d4438d3440001, 0x5960ca0283acb440000, 0x3ce0b4170288b440000, 0x1921d62a032d3440000, 0x27746e280528b440000, 0x3c2cda422a68b440000, 0x69ad9540132cb440000, 0x2906900b532cb440000, 0x6bad1084438d3440000, 0x6b859646c228b440000, 0x5744ba581a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 261], checked_leaf (checkRow_sound (codes := [0x3b5c82828388b440000, 0x56e4ba940388b440006, 0x18f4c6a605313440001, 0x5d641414c388b440000, 0x29a495a203a8b440000, 0x577489a8052cb440000, 0x3ce0b4150388b440000, 0x1921d626052d3440000, 0x2d9c16234388b440000, 0x57ac0620458d3440000, 0x3d9d82d21388b440000, 0x59a8b1c01328b440000, 0x4b841688d328b440000, 0x6b859644c328b440000, 0x2b4416a11b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 266], checked_leaf (checkRow_sound (codes := [0x3b5c80168588b440000, 0x56e4d4b40588b440006, 0x172cc54a032d3440001, 0x29a4951603a8b440000, 0x6b34a106418d3440000, 0x5774894a032cb440000, 0x3c2cda142c68b440000, 0x6765014a132cb440000, 0x27051a52138cb440000, 0x5785b228132cb440000, 0x3a358d901588b440000, 0x6964a2c61328b440000, 0x594494461328b440000, 0x6bad1026418d3440000, 0x2706b2642b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 268], checked_leaf (checkRow_sound (codes := [0x5960501686acb440000, 0x3ce882b50428b440000, 0x1921b166052d3440000, 0x2a2cb110c388b440000, 0x2774714a0328b440000, 0x562cb2a0418d3440000, 0x3c3495942b88b440000, 0x662dca3a142cb440001, 0x278096c0d530b440000, 0x278512b8142cb440000, 0x5785b138142cb440000, 0x3a3595901388b440000, 0x5760ae081328b440000, 0x3b84a1c11328b440000, 0x390582c61328b440000, 0x5c3686a6458d3440000, 0x6545523ac428b440000, 0x5744d2c41d28b440000, 0x2b4415071d28b440000, 0x2b44b0551b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289], checked_leaf (checkRow_sound (codes := [0x3b9c16068428b440000, 0x56e4b8b40588b440006, 0x1d643434c42ab440001, 0x683474a045713440000, 0x577489aa042cb440000, 0x5c2e8a56842cb440000, 0x3cf590350528b440000, 0x27746e2a0428b440000, 0x562ca650428d3440000, 0x3c2cda142c68b440000, 0x2780b2c0d530b440000, 0x5785b226142cb440000, 0x3a358e901388b440000, 0x3b84ac411328b440000, 0x594494461328b440000, 0x6bad1086428d3440000, 0x574693541c28b440000, 0x2b45d2261c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290], checked_leaf (checkRow_sound (codes := [0x3b5c14168488b440000, 0x1924393a03353440001, 0x682ca6a043713440000, 0x57748d4a022cb440000, 0x5960d01682acb440000, 0x1921d156052d3440000, 0x2774714a0328b440000, 0x562ca6a0448d3440000, 0x69ad9606122cb440000, 0x5785b238122cb440000, 0x59a8b2061328b440000, 0x67468e581328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521], checked_children (n := 0) [row81, row82, row83, row84, row85, row86] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522, 289], checked_leaf (checkRow_sound (codes := [0x3b9c14168488b440000, 0x6ba4c6b40468b440006, 0x6834753045313440000, 0x59ad891c0370b440000, 0x2954d4d6028cb440000, 0x692d9056422d3440000, 0x6765060842ad3440000, 0x3c3470c42ba8b440000, 0x294616039370b440000, 0x4b3094861468b440000, 0x594494421368b440000, 0x6a0599d2d488b440000, 0x6b58910644353440000, 0x2ba8951cc488b440000, 0x2305a2052b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522], checked_children (n := 0) [row79] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 1) [row78, row80, row87, row89, row94, row100, row103, row105, row108, row110] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 261, 131], checked_leaf (checkRow_sound (codes := [0x859283034cb440000, 0x12a9542066cb440000, 0x136a62203ad3440000, 0x12c3542066d3440000, 0x859283026cb440000, 0x1a99322056d3440000, 0x136b0a203ad3440000, 0x1ac3322056d3440000, 0x181b503034e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 261], checked_children (n := 0) [row76] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289, 133], checked_leaf (checkRow_sound (codes := [0x1ac0683034d3440000, 0x1a99291034d3440000, 0x172b291034cb440000, 0x1a55642034cb440000, 0x161a240434d3440000, 0x1a4301b434d3440000, 0x85901b034cb440000, 0x168864a434d3440000, 0x12e94c6014d3440000, 0x1a532c2034d3440000, 0x1250688434d3440000, 0x1a59498034d3440000, 0x166a099034d3440000, 0x1a1b008434d3440000, 0x129d089434d3440000, 0x1ac2208434d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289, 137], checked_leaf (checkRow_sound (codes := [0x1ac0687014d3440000, 0x181b439014d3440000, 0x172b2b1014cb440000, 0x2e86d1014d3440000, 0x1a55646014cb440000, 0x12ea457014d3440000, 0x1a6aa46014cb440000, 0x2eb151014cb440000, 0x1ac5407014cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289], checked_children (n := 0) [row73, row74] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 131], checked_leaf (checkRow_sound (codes := [0x16cd616024cb440000, 0x195131b034cb440000, 0x1541683034cb440000, 0x185b053024cb440000, 0x105a0c7024cb440000, 0x1acb216024cb440000, 0x34b143434cb440000, 0x1a8b103034cb440000, 0x1a5b216024cb440000, 0x135b847024cb440000, 0x1b542cb034cb440000, 0x1a55252034cb440000, 0x16e5443034cb440000, 0x1a89453024cb440000, 0x1a5b142034cb440000, 0x185560b034cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 133], checked_leaf (checkRow_sound (codes := [0x1351052834cb440000, 0x12c9714034cb440000, 0x1751295034cb440000, 0x1a2b21a034cb440000, 0x1a2b2c2034cb440000, 0x12aa283034cb440000, 0x105a0c5034cb440000, 0x1acb214034cb440000, 0x2e951b034cb440000, 0x1a89503034cb440000, 0x1a5b214034cb440000, 0x135b845034cb440000, 0x1b58853034cb440000, 0x1a8885b034cb440000, 0x184b210134cb440000, 0x1459602134cb440000, 0x1650853034cb440000, 0x1ac0355034cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 137], checked_leaf (checkRow_sound (codes := [0x1351056814cb440000, 0x16cd634014cb440000, 0x1951357014cb440000, 0x1ae1147414cb440000, 0x1541687014cb440000, 0x1a2b2c6014cb440000, 0x185b055014cb440000, 0x1ac9435014cb440000, 0x1acb234014cb440000, 0x1b4b507014cb440000, 0x34b147414cb440000, 0x1a89507014cb440000, 0x1ac56c6014cb440000, 0x16e5447014cb440000, 0x1a4c85b014cb440000, 0x1b5885b014cb440000, 0x3596c0114cb440000, 0x1459606114cb440000, 0x1458258114cb440000, 0x1a89455014cb440000, 0x1b0aacb014cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 138], checked_leaf (checkRow_sound (codes := [0x1350296844cb440000, 0x19518d7044cb440000, 0x1a2b0d6044cb440000, 0x1951417044cb440000, 0x1a2b616044cb440000, 0x105d0b5444cb440000, 0x105c2b5044cb440000, 0x1b4a817444cb440000, 0x1b542d7044cb440000, 0x1a0a847444cb440000, 0x1a55296044cb440000, 0x16e5417044cb440000, 0x1360a9a244cb440000, 0x1b40ac22c4cb440000, 0x184b086144cb440000, 0x1651417144cb440000, 0x12c1403544cb440000, 0x1acb442144cb440000, 0x185aa87044cb440000, 0x1745296044cb440000, 0x1661aa6244cb440000, 0x1b0aad3044cb440000, 0x1b08ac3444cb440000, 0x1709729444cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 140], checked_leaf (checkRow_sound (codes := [0x184a215444cb440000, 0x146b8b5044cb440000, 0x1a8a8d7044cb440000, 0x1ad8a16044cb440000, 0x1a8a817044cb440000, 0x146b4b5044cb440000, 0x14612b5444cb440000, 0x1b54297044cb440000, 0x1b212c7444cb440000, 0x1a842d7044cb440000, 0x16cd614044cb440000, 0x1acc295044cb440000, 0x2d5843444cb440000, 0x1b542d3044cb440000, 0x1b54243444cb440000, 0x1451417144cb440000, 0x145b016144cb440000, 0x14512c2144cb440000, 0x2ab296244cb440000, 0x1455296244cb440000, 0x1459726244cb440000, 0x1455ae2244cb440000, 0x145c229444cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 161], checked_leaf (checkRow_sound (codes := [0x1603016844eb440000, 0x175a434244cb440000, 0x1509696244cb440000, 0x1761566444e3440000, 0x14a1286444eb440000, 0x1a5a294244cb440000, 0x25a434244cb440000, 0x1710556244eb440000, 0x17021066c4e3440000, 0x1440684644eb440000, 0x17494b4044cb440000, 0x1b55416444e3440000, 0x1682856444e3440000, 0x1a5b294044cb440000, 0x252a8a444e3440000, 0x298b4a444eb440000, 0x184b086144cb440000, 0x144c0c2144eb440000, 0x16880c0544eb440000, 0x105a506444e3440000, 0x1ac9516044cb440000, 0x31b550444e3440000, 0x146884a444eb440000, 0x165d8540c4e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 162], checked_leaf (checkRow_sound (codes := [0x160a0c6844cb440000, 0x11510e62c4cb440000, 0x150b417044cb440000, 0x1a2b296044cb440000, 0x22b2962c4cb440000, 0x35b4e5044cb440000, 0x1a5b0b4044cb440000, 0x35aa97044cb440000, 0x1a88817444cb440000, 0x2eaa97044cb440000, 0x265456244cb440000, 0x14658072c4cb440000, 0x1ac0ad6244cb440000, 0x12654162c4cb440000, 0x1b50ad2244cb440000, 0x1b0aad2244cb440000, 0x104b416144cb440000, 0x1650283144cb440000, 0x170c283144cb440000, 0x1845447444cb440000, 0x12c0327444cb440000, 0x20baaa244cb440000, 0x186b72b044cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 259], checked_leaf (checkRow_sound (codes := [0x356c58d8034cb440006, 0x35569698034cb440001, 0x65541683034cb440000, 0x6585b053034cb440000, 0x2d854299034cb440000, 0x2b85b119834cb440000, 0x2c34b143434cb440000, 0x2ba8b103034cb440000, 0x55855a99034cb440000, 0x4384435b034cb440000, 0x63b542cb034cb440000, 0x55a55252034cb440000, 0x656e5443034cb440000, 0x2385b151034cb440000, 0x2ba5b142034cb440000, 0x6385560b034cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265], checked_leaf (checkRow_sound (codes := [0x39351056814cb440000, 0x476cd634014cb440006, 0x65951357014cb440000, 0x2dae1147414cb440000, 0x65541687014cb440000, 0x35a2b2c6014cb440000, 0x6785b055014cb440000, 0x3dac9435014cb440000, 0x3bacb234014cb440000, 0x2bb4b507014cb440000, 0x2c34b147414cb440000, 0x2ba89507014cb440000, 0x45ac56c6014cb440000, 0x656e5447014cb440000, 0x35a4c85b014cb440000, 0x35b5885b014cb440000, 0x463596c0114cb440000, 0x39459606114cb440000, 0x67458258114cb440000, 0x67a89455014cb440000, 0x35b0aacb014cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 266], checked_leaf (checkRow_sound (codes := [0x39350296844cb440000, 0x659518d7044cb440000, 0x35a2b0d6044cb440000, 0x65951417044cb440000, 0x35a2b616044cb440000, 0x3b05d0b5444cb440000, 0x3305c2b5044cb440000, 0x35b4a817444cb440000, 0x63b542d7044cb440000, 0x33a0a847444cb440000, 0x55a55296044cb440000, 0x656e5417044cb440000, 0x35360a9a244cb440000, 0x35b40ac22c4cb440000, 0x3b84b086144cb440000, 0x3b651417144cb440000, 0x672c1403544cb440000, 0x67acb442144cb440000, 0x2385aa87044cb440000, 0x55745296044cb440000, 0x23661aa6244cb440000, 0x35b0aad3044cb440000, 0x35b08ac3444cb440000, 0x23709729444cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292], checked_children (n := 0) [row62, row63, row64, row65, row66, row67, row68, row69, row70, row71] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 517, 259], checked_leaf (checkRow_sound (codes := [0x3d10b419034cb440001, 0x3b2a9ac2034cb440006, 0x1936a62203ad3440001, 0x392abac2034cb440006, 0x2d709053034cb440000, 0x4d30aad3034cb440000, 0x1936b0a203ad3440001, 0x2aa8daa3038cb440000, 0x65709053032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 517], checked_children (n := 0) [row60] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 1) [row59, row61, row72, row75] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 261, 131], checked_leaf (checkRow_sound (codes := [0xe6041905693440000, 0xd697520388b440000, 0x11e88534388b440000, 0x1a19688c1693440000, 0x15c885303a8b440000, 0xe55b520468b440000, 0xe214190568b440000, 0x12215e34468b440000, 0x1a58688c3293440000, 0x16215c30568b440000, 0x1611250c1693440000, 0x1611ac8c1a93440000, 0x1448650c3293440000, 0x146b218c5293440000, 0x1449488c3293440000, 0x1652048c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 261], checked_children (n := 0) [row57] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 265, 133], checked_leaf (checkRow_sound (codes := [0xe6041b03893440000, 0xd697560428b440000, 0x1ae8ab10328b440000, 0x149690c388b440000, 0x1a292b203a8b440000, 0x17391380528b440000, 0xe55b580328b440000, 0xe2141b0388b440000, 0x1a215eb0328b440000, 0x1a58686c1893440000, 0x19c42c34388b440000, 0x16442b10328b440000, 0x16112e2c3893440000, 0x174234346693440000, 0x17421c845693440000, 0x14486e6c1893440000, 0x101d606c4293440000, 0x1358018c3293440000, 0x1ac22b103293440000, 0x1ac21eb03293440000, 0x16c44011b2ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 265], checked_children (n := 0) [row55] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 131], checked_leaf (checkRow_sound (codes := [0x162931a0368b440000, 0xe502c701293440000, 0x166ab110368b440000, 0x22b6110368b440000, 0x1a4aa1a0368b440000, 0x1744e420568b440000, 0x1609286c1293440000, 0x160d64ac1293440000, 0x146b0c2c5893440000, 0x160909143693440000, 0x160b0b045693440000, 0x184b646c1293440000, 0x1aca2181d293440000, 0x12cc2d819293440000, 0x12cc2e819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 133], checked_leaf (checkRow_sound (codes := [0x16293160568b440000, 0xe0b44303293440000, 0x1660a970568b440000, 0x1a216170568b440000, 0x1a442c2c568b440000, 0x16441830568b440000, 0x1609282c3293440000, 0x160b1d303293440000, 0x174159103293440000, 0x15c164043293440000, 0x1740ed303293440000, 0x146b0cac1893440000, 0x160a63a44693440000, 0x184b642c3293440000, 0x12872c2c5293440000, 0x1aca0405b293440000, 0x12ca03843293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 137], checked_leaf (checkRow_sound (codes := [0x122ba560168b440000, 0xe502b304293440000, 0x166ab070168b440000, 0x1a4aa160568b440000, 0x2c5610c468b440000, 0x1744e4a0168b440000, 0x2456b10168b440000, 0x160ba5303293440000, 0x1741a1d43293440000, 0x1740e4a43293440000, 0x170909744693440000, 0x17090ba44693440000, 0x184b632c4293440000, 0x1aca0ca23293440000, 0x1ac62d223293440000, 0x2c745063293440000, 0x12880386b293440000, 0x1288c182b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 138], checked_leaf (checkRow_sound (codes := [0x160b2b303293440000, 0x164108743293440000, 0x164158a43293440000, 0x145929701693440000, 0x160908741693440000, 0x160b18a41693440000, 0x12c629943293440000, 0x1aca04643293440000, 0x2c94505b293440000, 0x2e8c1163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 259], checked_leaf (checkRow_sound (codes := [0x2722af1a0468b440006, 0x1ce6b4c103293440000, 0x2722ce9a0468b440000, 0x2622ce914468b440000, 0x67340ae34468b440000, 0x3b2ccab20468b440000, 0x1d60b486c4293440000, 0x3360a76ac4293440000, 0x3d46b0c2c5893440000, 0x6770b09105693440000, 0x3960b0b045693440000, 0x532e80d6c4293440000, 0x172c02915c293440000, 0x532c00e15c293440000, 0x332ca3181d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268], checked_children (n := 0) [row49, row50, row51, row52, row53] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 273, 133], checked_leaf (checkRow_sound (codes := [0xe6a6c103293440000, 0x195aec10328b440000, 0x15b2c0c328b440000, 0x15ba310328b440000, 0x1aab6380328b440000, 0x19d95010328b440000, 0x1a9745903293440000, 0xe2144b0328b440000, 0x1a854590328b440000, 0x16215cb0328b440000, 0x1eb0db03293440000, 0x21b250c3293440000, 0x25aa310328b440000, 0x1ad82b10328b440000, 0x1ac35c803293440000, 0x185a68903293440000, 0x1aa823b0328b440000, 0x1cd4db03293440000, 0x1a582bb0328b440000, 0x1ae815b0328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 273], checked_children (n := 0) [row47] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 133], checked_leaf (checkRow_sound (codes := [0x1602c4b01693440000, 0x165874a01693440000, 0x35a65101693440000, 0x2cd31941693440000, 0x1acb41101693440000, 0x1aba45901693440000, 0x160ac4b01693440000, 0x1b5a45901693440000, 0x1a415db01693440000, 0x23a65101693440000, 0x164629101693440000, 0x1ac761801693440000, 0x145860b01693440000, 0x36b1db01693440000, 0x12cc31941693440000, 0x12ca29101693440000, 0x1a095db01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 137], checked_leaf (checkRow_sound (codes := [0x1682c5901693440000, 0x1a9aec101693440000, 0x2ea6c101693440000, 0x35b0b101693440000, 0x135d1380168b440000, 0x23a65101693440000, 0x1a4750b0168b440000, 0x16510bb01693440000, 0x1a5223941693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 140], checked_leaf (checkRow_sound (codes := [0x1253a9803693440000, 0x160225303693440000, 0x164ca1a0368b440000, 0x24b9110368b440000, 0x25329103693440000, 0x164148303693440000, 0x1acb0c203693440000, 0x160b18301693440000, 0x2d864043693440000, 0x128d34341693440000, 0x168d24a41693440000, 0x128985301693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x162ae510168b440000, 0x195aec10168b440000, 0x16d6c10168b440000, 0x174d50b0168b440000, 0x2bd6c10168b440000, 0x2d8ab10168b440000, 0x1a571580168b440000, 0x1ae815b0168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268], checked_leaf (checkRow_sound (codes := [0x6764ba5201693440006, 0x3d60c25301693440000, 0x33ac10cd41693440000, 0x3dae124a41693440000, 0x3da8d44301693440000, 0x6b2d118841693440000, 0x33a594d801693440000, 0x6b60b18301693440000, 0x1a2e969101693440000, 0x3d28d34341693440000, 0x3d68d24a41693440000, 0x3306968301693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289], checked_children (n := 0) [row41, row42, row43, row44, row45] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 131], checked_leaf (checkRow_sound (codes := [0xf4ba980348b440000, 0x1b4429b0368b440000, 0x18cb446c1893440000, 0x164429b0368b440000, 0x16442830368b440000, 0xe0a0c70548b440000, 0x126761a0348b440000, 0x2576110348b440000, 0x1746e420548b440000, 0x12c0e82c448b440000, 0x14690c2c5a93440000, 0x15890c043a93440000, 0x170b0d303693440000, 0x12c0296c448b440000, 0x128961043693440000, 0x12c03035c48b440000, 0x2ca2421d48b440000, 0x1ac614c23a8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 133], checked_leaf (checkRow_sound (codes := [0xf4ba960448b440000, 0x174d5910348b440000, 0x24b4c0c348b440000, 0x24d5910348b440000, 0x1a4959a0348b440000, 0x17489c20568b440000, 0x12d8802c468b440000, 0xe0a0cb0348b440000, 0x1a0af1b0348b440000, 0x160ae1b0348b440000, 0x19c169d0348b440000, 0x16415830348b440000, 0x14690cac1a93440000, 0x1583a5843893440000, 0x12c0298c348b440000, 0x12d8042c1693440000, 0x2ca0531b48b440000, 0x2cc0676348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 137], checked_leaf (checkRow_sound (codes := [0xf4bac60148b440000, 0x174d5b10148b440000, 0x24b4b0c448b440000, 0x1a495960548b440000, 0x2455d10168b440000, 0x17489ca0168b440000, 0xe0a0bb0448b440000, 0x125ce3a0148b440000, 0x2cae10c448b440000, 0x1746e4a0148b440000, 0x24aeb10148b440000, 0x17090ca43693440000, 0x12c02b8c148b440000, 0x12c03095948b440000, 0x2ca0571948b440000, 0x1288c581948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 138], checked_leaf (checkRow_sound (codes := [0x16498ba0348b440000, 0x174d4b10348b440000, 0x2454d10368b440000, 0x1a494d60348b440000, 0x2456910368b440000, 0x1748a1a0368b440000, 0x146921ac1a93440000, 0x158920641a93440000, 0x170921ac1a93440000, 0x12d821a43693440000, 0x2c014d6368b440000, 0x2cc0676348b440000, 0x2e80636348b440000, 0x2c94422b48b440000, 0x2c94562348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 140], checked_leaf (checkRow_sound (codes := [0xe0063b0548b440000, 0x1a5b8870348b440000, 0x25b0870348b440000, 0x2cb0c0c348b440000, 0x174721a0348b440000, 0x24b5910348b440000, 0x146861ac4a93440000, 0x160858a43a93440000, 0x16031d843a93440000, 0x17510bac448b440000, 0x128961ac1693440000, 0x1ac16b221693440000, 0x2ca2b061693440000, 0x12c14c741693440000, 0x16c023a41693440000, 0x2e80b161693440000, 0x1a88298c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 145], checked_leaf (checkRow_sound (codes := [0x12c3ac601693440000, 0x24b630c148b440000, 0x16442d70168b440000, 0x1a580d8c14b3440000, 0x12d8808c168b440000, 0xe5d6070148b440000, 0x2576070148b440000, 0x2cae40c148b440000, 0x1750a070168b440000, 0x2c72870148b440000, 0x1ad90c601693440000, 0x2d8640c1693440000, 0x175904a1948b440000, 0x1a8160399893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 161], checked_leaf (checkRow_sound (codes := [0x12c78ca0348b440000, 0x25c7510348b440000, 0x2e95910348b440000, 0x13595980348b440000, 0x12eb81b0348b440000, 0x165660b0348b440000, 0x12c7a980348b440000, 0x24ae910348b440000, 0x2eba1b0348b440000, 0x1a0b18b0348b440000, 0x1a4b5980348b440000, 0x2cae910348b440000, 0x12c7a980348b440000, 0x160ce9b0348b440000, 0x1a8ba0b0348b440000, 0x1058f0b0348b440000, 0x12816570348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 162], checked_leaf (checkRow_sound (codes := [0x174acd10268b440000, 0x24acd10268b440000, 0x24ae910268b440000, 0x1748e1a0268b440000, 0x12d8018c268b440000, 0x125d0ba0348b440000, 0x26b0870268b440000, 0x174721a0348b440000, 0x24ae910348b440000, 0x12c1418c348b440000, 0x128948644693440000, 0x12d8012c4693440000, 0x1ac626622a8b440000, 0x1ac18370548b440000, 0x1288c5b0348b440000, 0x2c94362548b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259], checked_leaf (checkRow_sound (codes := [0x34f4ba980348b440006, 0x2cf4c29b0348b440000, 0x5d8cb446c1893440001, 0x2d64c29b0348b440000, 0x699c42834388b440000, 0x2ce0a0c70548b440000, 0x2926761a0348b440000, 0x2a2576110348b440000, 0x27746e420548b440000, 0x2b2c0e82c448b440000, 0x3d45d0c2c5893440000, 0x597070d043893440000, 0x6b58d0e303a93440000, 0x2b2c0296c448b440000, 0x67a5829644693440000, 0x272c03035c48b440000, 0x262ca2421d48b440000, 0x53ac614c23a8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265], checked_leaf (checkRow_sound (codes := [0x34f4bac60148b440006, 0x2b74d5b10148b440000, 0x2c24b4b0c448b440000, 0x29a495960548b440000, 0x662455d10168b440000, 0x577489ca0168b440000, 0x2ce0a0bb0448b440000, 0x2925ce3a0148b440000, 0x2a2cae10c448b440000, 0x27746e4a0148b440000, 0x2a24aeb10148b440000, 0x3d7090ca43a93440000, 0x2b2c02b8c148b440000, 0x272c03095948b440000, 0x2c2ca0571948b440000, 0x29288c581948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266], checked_leaf (checkRow_sound (codes := [0x556498ba0348b440006, 0x2b74d4b10348b440000, 0x2a24d4b10348b440000, 0x29a494d60348b440000, 0x2a24d5910348b440000, 0x59ad899c0388b440000, 0x3d46921ac1a93440000, 0x6b58920641a93440000, 0x3d70921ac1a93440000, 0x6976829644693440000, 0x222c02cd6348b440000, 0x222cc0676348b440000, 0x262e80636348b440000, 0x262c94422b48b440000, 0x222c94562348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292], checked_children (n := 0) [row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 133], checked_leaf (checkRow_sound (codes := [0x17020d903693440000, 0xa4b29c0368b440000, 0x10cd4c605693440000, 0x12e949803693440000, 0x129988943693440000, 0x1a1940843693440000, 0x12d329c03693440000, 0x17020d704693440000, 0x13530ca03693440000, 0x170948303693440000, 0x1a5060843693440000, 0x1ac149103693440000, 0x161164043693440000, 0x1a5aa420368b440000, 0x145324a43693440000, 0x12c205843693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 137], checked_leaf (checkRow_sound (codes := [0x181b43901693440000, 0xb59ac60168b440000, 0xb5c2570168b440000, 0x14e128701693440000, 0x1a5a64601693440000, 0x15682870168b440000, 0x1acaa460168b440000, 0x1a5a45701693440000, 0x1a5a8570168b440000, 0x16c3b21016ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 140], checked_leaf (checkRow_sound (codes := [0x1a91a5701693440000, 0x128163301693440000, 0x1a5b23201693440000, 0x1a5b0c601693440000, 0x3594d101693440000, 0x1b4a44741693440000, 0x1a5104641693440000, 0x128368701693440000, 0x160b20641693440000, 0x1aca65601693440000, 0x185b08701693440000, 0x186b28301693440000, 0x184b69701693440000, 0x174a29701693440000, 0x1ae928841693440000, 0x1b5829b01693440000, 0x1b0b4cb01693440000, 0x186941b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 145], checked_leaf (checkRow_sound (codes := [0x135363101693440000, 0x1ad363101693440000, 0x2eb0d101693440000, 0x1a5b0c601693440000, 0x1aca8070168b440000, 0x1ac148701693440000, 0x2cd4d101693440000, 0x1a5aa460168b440000, 0x14696a10168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 161], checked_leaf (checkRow_sound (codes := [0x17426b024693440000, 0x1ad268624693440000, 0x30b08664693440000, 0x2e1a8664693440000, 0x35aa162468b440000, 0x161160644693440000, 0x25c65044693440000, 0x1a5aa160468b440000, 0x30b2e80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 164], checked_leaf (checkRow_sound (codes := [0x16cb8c60268b440000, 0x1ae10d70268b440000, 0x165d0d60268b440000, 0x17414170268b440000, 0x165d2160268b440000, 0x12dc0170268b440000, 0x18514c70268b440000, 0x1acb0bc0268b440000, 0x2e94d10268b440000, 0x34b2174268b440000, 0x1a894170268b440000, 0x1a8b0170268b440000, 0x185b2870268b440000, 0x1a5b2160268b440000, 0x34b6910268b440000, 0x145d6070268b440000, 0x1ac03570268b440000, 0x1a8dac30268b440000, 0x1451a530268b440000, 0x104b85b0268b440000, 0x130b35b0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261], checked_leaf (checkRow_sound (codes := [0x3d05344701693440001, 0x3dad344701693440001, 0x3b2eb0c601693440001, 0x67ac86d801693440000, 0x67acd08941693440001, 0x67a5a0d101693440000, 0x3b2c3ac601693440006, 0x1d30a2c701693440000, 0x5d30b0c741693440000, 0x57b0b08b01693440000, 0x17ac1a8b01693440000, 0x67ac06d101693440000, 0x57ac18d101693440000, 0x67a5b0d801693440000, 0x17a5c2eb01693440000, 0x6774a05301693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296], checked_children (n := 0) [row21, row22, row23, row24, row25, row26, row27] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 259], checked_leaf (checkRow_sound (codes := [0x2b62931a0368b440006, 0x3ce502c701293440000, 0x4b66ab110368b440000, 0x2a22b6110368b440000, 0x59a4aa1a0368b440000, 0x27744e420568b440000, 0x5d609286c1293440000, 0x3d60d64ac1293440000, 0x3d46b0c2c5893440000, 0x5960909143693440000, 0x3960b0b045693440000, 0x6b84b646c1293440000, 0x17aca2181d293440000, 0x472cc2d819293440000, 0x392cc2e819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 261], checked_leaf (checkRow_sound (codes := [0x2b6293160568b440006, 0x3ce0b44303293440000, 0x4d660a970568b440000, 0x2da216170568b440000, 0x2da442c2c568b440000, 0x276441830568b440000, 0x5d609282c3293440000, 0x5d60b1d303293440001, 0x1b74159103293440000, 0x3b5c164043293440000, 0x1d740ed303293440000, 0x3d46b0cac1893440000, 0x3d60a63a44693440000, 0x6b84b642c3293440000, 0x632872c2c5293440000, 0x4baca0405b293440000, 0x592ca03843293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 265], checked_leaf (checkRow_sound (codes := [0x2922ba560168b440006, 0x3ce502b304293440000, 0x4b66ab070168b440000, 0x59a4aa160568b440000, 0x2a2c5610c468b440000, 0x27744e4a0168b440000, 0x2a2456b10168b440000, 0x6760ba5303293440006, 0x19741a1d43293440000, 0x5d740e4a43293440000, 0x5d70909744693440000, 0x3d7090ba44693440000, 0x6b84b632c4293440000, 0x33aca0ca23293440000, 0x39ac62d223293440000, 0x382c745063293440000, 0x592880386b293440000, 0x33288c182b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 266], checked_leaf (checkRow_sound (codes := [0x5d60b2b303293440001, 0x1964108743293440000, 0x6964158a43293440000, 0x5d45929701693440000, 0x5960908741693440000, 0x3960b18a41693440000, 0x632c629943293440000, 0x59aca04643293440000, 0x682c94505b293440000, 0x522e8c1163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273], checked_leaf (checkRow_sound (codes := [0x2b2a9ac60168b440006, 0x1ce6b60701293440000, 0x2a22b6070168b440000, 0x6bacaa460168b440000, 0x2a2c5640c168b440000, 0x2c259630c1a8b440000, 0x1d60b0d701693440001, 0x6b2d1088c1693440000, 0x1da50a58c12b3440000, 0x2a2a92870168b440000, 0x6b70b08701693440000, 0x1a2d7240c1293440000, 0x2706b06a1988b440000, 0x5905d620c188b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289], checked_leaf (checkRow_sound (codes := [0x57253a9803693440006, 0x3d60225303693440000, 0x3964ca1a0368b440000, 0x3a24b9110368b440000, 0x3c25329103693440000, 0x3b64148303693440000, 0x3bacb0c203693440000, 0x6b60b18303293440000, 0x3a2d864043693440000, 0x3d28d34343293440000, 0x3d68d24a43293440000, 0x3328985303293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290], checked_leaf (checkRow_sound (codes := [0x2b6498d60268b440006, 0x4b66b8870268b440000, 0x6a26b0870268b440000, 0x59a4b0d60268b440000, 0x2774521a0368b440000, 0x262456910368b440000, 0x3d60d252c5293440000, 0x3b5c120645293440000, 0x1d74121ac5293440000, 0x6328729ac4293440000, 0x392cc3421d293440000, 0x576c603a44293440000, 0x6b6880385c293440000, 0x19a88052ec293440000, 0x53a88c1ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292], checked_leaf (checkRow_sound (codes := [0x3ce0163305293440000, 0x2ba5b8870268b440000, 0x2a25b0870268b440000, 0x2a2cb0c0c268b440000, 0x2774721a0268b440000, 0x2a24b5910268b440000, 0x3d46861ac5893440000, 0x3960858a45693440000, 0x3d6031d845693440000, 0x6b85b232c4293440000, 0x6328961ac3293440000, 0x39ac16b223293440000, 0x382ca2b063293440000, 0x632c14c743293440000, 0x576c023a43293440000, 0x522e80b163293440000, 0x43a88298c3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296], checked_leaf (checkRow_sound (codes := [0x43a91a5703293440000, 0x3d28163303293440000, 0x3ba5b23203293440000, 0x1ba5b0c603293440000, 0x163594d103293440000, 0x43b4a44743293440000, 0x3ba5104643293440000, 0x3328368703293440000, 0x3b60b20643293440000, 0x33aca65603293440000, 0x1b85b08703293440000, 0x6786b28303293440000, 0x1d84b69703293440000, 0x3374a29703293440000, 0x67ae928843293440000, 0x33b5829b03293440000, 0x33b0b4cb03293440000, 0x3386941b03293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524], checked_children (n := 0) [row11, row12, row13, row14, row15, row16, row17, row18, row19] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 1) [row10, row20, row28, row40, row46, row48, row54, row56] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 2) [row9, row58, row77, row111, row116] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 3) [row6, row7, row8, row118, row202, row505, row508, row541] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 3) [row3, row4] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 5 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 4) [row2, row5, row544, row726] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 6 := by
  refine ⟨[3968, 2144], checked_children (n := 5) [row1, row729, row765] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthEight

open OMA.Erdos19Branch2144LengthEight
open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand (prefixKey ((root ++ tail).drop 2)) = true := by
    change inBand (prefixKey tail) = true
    exact decide_eq_true hp.2
  exact route (m := 6) (pre := root) hs hm rfl (by decide) hp.1.2 hsorted hp.1.1 hband row0.property
