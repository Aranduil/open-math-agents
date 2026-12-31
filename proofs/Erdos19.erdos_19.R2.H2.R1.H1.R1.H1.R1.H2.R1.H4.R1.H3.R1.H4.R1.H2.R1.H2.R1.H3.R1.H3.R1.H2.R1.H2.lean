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

private def inBand (k : Nat) : Bool := decide (142405282062913 < k ∧ k ≤ 142405282185776)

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
private def row479 : Checked 4 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 5 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 4) [row479] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 3) [row476, row477] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 3) [row472, row473, row474] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 3) [row470] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 3) [row465, row466, row467, row468] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 5 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 4) [row464, row469, row471, row475] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 3) [row462] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 3) [row452, row453, row454, row455, row456, row457, row458, row459, row460] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 261, 131], checked_leaf (checkRow_sound (codes := [0x1abb2830268b440000, 0xe890530268b440000, 0x1758e420268b440000, 0x143d4430268b440000, 0x184aed10268b440000, 0x165d1c20268b440000, 0xee92c20268b440000, 0x18592870268b440000, 0x2e72d30268b440000, 0x144b042c268b440000, 0x1289610c268b440000, 0x2eb1d30268b440000, 0x1ad72910268b440000, 0x16c11830268b440000, 0x1ad70430268b440000, 0x1650242c268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 261], checked_children (n := 0) [row444] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x12b93560228b440000, 0xe890570228b440000, 0x1758e460228b440000, 0x143901b0268b440000, 0x160da42c2a8b440000, 0x1746e440528b440000, 0x1ad8296c288b440000, 0x16c62c70228b440000, 0x1651188c228b440000, 0x16511870228b440000, 0x1ad70470228b440000, 0x1650246c228b440000, 0x14612c41b28b440000, 0x12892834268b440000, 0x17476460228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265, 133], checked_leaf (checkRow_sound (codes := [0x1abb2850328b440000, 0xc592850328b440000, 0x1758e440328b440000, 0x1ab92850328b440000, 0x198b2408328b440000, 0x15c15510328b440000, 0x1ac95a80328b440000, 0x14511ab0328b440000, 0x14511570328b440000, 0x1a877290328b440000, 0x1a416a8c328b440000, 0x24b540c328b440000, 0x15c94088328b440000, 0x135ac050328b440000, 0x16c62c50328b440000, 0x1ad70450328b440000, 0x1650244c328b440000, 0x16c19c08328b440000, 0x174b1c40328b440000, 0x100b2c41b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265], checked_children (n := 0) [row441, row442] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 131], checked_leaf (checkRow_sound (codes := [0x1aca19d0268b440000, 0x17592160268b440000, 0x158905b0268b440000, 0x18512970268b440000, 0x1a4b282c268b440000, 0x1a0b2870268b440000, 0x1a8b2970268b440000, 0x1a896b30268b440000, 0x2cae110268b440000, 0x16c10170268b440000, 0x1651042c268b440000, 0x16510330268b440000, 0x175d0330268b440000, 0x168b2170268b440000, 0x33bacb0268b440000, 0x16580330268b440000, 0x1a3a25b0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0x164d6140368b440000, 0x1ae92140368b440000, 0x145910b0368b440000, 0x175c1190368b440000, 0x128b2028368b440000, 0x17416850368b440000, 0x1a5b1520368b440000, 0x175c1190368b440000, 0x14511530368b440000, 0x1adb1180368b440000, 0x2d81530368b440000, 0x2c56910368b440000, 0x17412108368b440000, 0x1a516a10368b440000, 0x16e94850368b440000, 0x16c10150368b440000, 0x168b2150368b440000, 0x16c80188368b440000, 0x174b2220368b440000, 0x164142b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x1ac95460168b440000, 0x14511570168b440000, 0x14511570168b440000, 0x1a855cb0168b440000, 0x1a81158c168b440000, 0x2ca1570168b440000, 0x17494468168b440000, 0x1a516a70168b440000, 0x2cae050168b440000, 0x1651044c168b440000, 0x16510350168b440000, 0x168b2350168b440000, 0x16c1a068168b440000, 0x16580350168b440000, 0x174b2260168b440000, 0x105b2a81968b440000, 0x16870481168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 261], checked_leaf (checkRow_sound (codes := [0x3b2eb1940468b440001, 0x6718b3154468b440000, 0x6318b4454468b440000, 0x6b0415954468b440000, 0x676316c28468b440000, 0x23a316054468b440000, 0x27a5b1520468b440000, 0x270315530468b440000, 0x550315434468b440000, 0x27a5b11a0468b440000, 0x5423a1434468b440000, 0x573694154468b440001, 0x6625b3528468b440000, 0x65a588334468b440000, 0x5d28ac142468b440000, 0x5718a2942468b440000, 0x5730d2954468b440000, 0x4725a01a8468b440000, 0x273596a20468b440000, 0x4323142d4468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266], checked_children (n := 0) [row436, row437, row438, row439] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0x19d88d10668b440000, 0x145ac190268b440000, 0x134561a0368b440000, 0x2c76910268b440000, 0x166721a0268b440000, 0x17472220568b440000, 0x1b3b2980268b440000, 0x175b1180368b440000, 0x170c2cb0268b440000, 0x144a19b0268b440000, 0x1ada8430368b440000, 0x1a8ac450668b440000, 0x1458c8b0268b440000, 0x163a01b0268b440000, 0x2c96910268b440000, 0x12dbb110268b440000, 0x2596b30268b440000, 0x174161b0268b440000, 0x160b01b0268b440000, 0x1a4b0234368b440000, 0x1b5885b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 133], checked_leaf (checkRow_sound (codes := [0x175ac842468b440000, 0x1750b162468b440000, 0x13572940468b440000, 0x12876942468b440000, 0x128c052a468b440000, 0x128aea22468b440000, 0x1b3b2940468b440000, 0x175b1160468b440000, 0x130c2554468b440000, 0x185a1950468b440000, 0x128b4428468b440000, 0x13518454468b440000, 0x1a395520468b440000, 0x10515530468b440000, 0x1060a534468b440000, 0x1b5151b0468b440000, 0x1360ac34468b440000, 0x185ac850468b440000, 0x12b80154468b440000, 0x13096908468b440000, 0x16460234468b440000, 0x1a476a20468b440000, 0x12816942468b440000, 0x1a612a22c68b440000, 0x1b51a950468b440000, 0x135c14d4468b440000, 0x100b2a22c68b440000, 0x12d014d4468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 137], checked_leaf (checkRow_sound (codes := [0x1ae8e850168b440000, 0x145ac450168b440000, 0x13456560168b440000, 0x1a456074168b440000, 0x2cd2508168b440000, 0x174722a0168b440000, 0x2caea10168b440000, 0x1a395580168b440000, 0x10515590168b440000, 0x1460acb0168b440000, 0x1ad154d0168b440000, 0x1a00a5b0168b440000, 0x1a8aec50168b440000, 0x1750e550168b440000, 0x12d80588168b440000, 0x12d602b0168b440000, 0x1aeb0550168b440000, 0x2596b50168b440000, 0x17416550168b440000, 0x166d2850168b440000, 0x1a4b0274168b440000, 0x164142b0168b440000, 0x1b4a15b0168b440000, 0x17082581168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 138], checked_leaf (checkRow_sound (codes := [0x16e0cd50468b440000, 0x166acd40468b440000, 0x146ac550468b440000, 0x1ada8170468b440000, 0x128b4188468b440000, 0x128b8354468b440000, 0x13518294468b440000, 0x173aa1a0468b440000, 0x1440a1b4468b440000, 0x1460a9b0468b440000, 0x1360a994468b440000, 0x1a80ac34468b440000, 0x1a8aea30468b440000, 0x143b0d42468b440000, 0x2d1290a468b440000, 0x2d711a2468b440000, 0x25b0854468b440000, 0x1aea2950468b440000, 0x2cb1954468b440000, 0x1accc454468b440000, 0x12d01694468b440000, 0x1b095422c68b440000, 0x10514435468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268], checked_children (n := 0) [row431, row432, row433, row434] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x1abb2b10228b440000, 0x158903b0228b440000, 0x2b92b10228b440000, 0x359640c228b440000, 0x1ad8e460228b440000, 0x1740e40c228b440000, 0x1aca1bd0228b440000, 0x17591c60228b440000, 0x18415d70228b440000, 0x144b046c228b440000, 0x1a4b286c228b440000, 0x1289606c228b440000, 0x160b34ac228b440000, 0x160734ac228b440000, 0x16c62e70228b440000, 0x16c11870228b440000, 0x1741188c228b440000, 0x173b1850528b440000, 0x128d288c228b440000, 0x12e128ac228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 133], checked_leaf (checkRow_sound (codes := [0x1abb4450328b440000, 0xf0b4450328b440000, 0x14390550328b440000, 0x184aed50328b440000, 0x15c16588328b440000, 0x164d5c40328b440000, 0xee92c40328b440000, 0x175c1a90328b440000, 0x144b044c328b440000, 0x128b2068328b440000, 0x170b9a90328b440000, 0x175c1a90328b440000, 0x1adb1a80328b440000, 0x2ca228c328b440000, 0x2d81570328b440000, 0x1289604c328b440000, 0x2c55d10328b440000, 0x17411c08328b440000, 0x19caa4a0328b440000, 0x16e72850328b440000, 0x16c11850328b440000, 0x19d82850328b440000, 0x16c81888328b440000, 0x16ccc050328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x1abb2850328b440000, 0x15890550328b440000, 0x2b92850328b440000, 0x1ad8e440328b440000, 0x2bb2408328b440000, 0x1a072a94328b440000, 0x18312ab0328b440000, 0x1a572a80328b440000, 0x2b82ab0328b440000, 0x1b015590328b440000, 0x170bac50328b440000, 0x1a594088328b440000, 0x2cba850328b440000, 0x1ad16050328b440000, 0x135a2088328b440000, 0x160b6050328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 138], checked_leaf (checkRow_sound (codes := [0x1aca1e50328b440000, 0x17592340328b440000, 0x175c1390328b440000, 0x1a4b284c328b440000, 0x128b2068328b440000, 0x17055cb0328b440000, 0x173a14d0328b440000, 0x1adb1460328b440000, 0x2d81570328b440000, 0x2ea148c328b440000, 0x168c1470328b440000, 0x2c56b10328b440000, 0x17412068328b440000, 0x2c56b10328b440000, 0x2d8e850328b440000, 0x16c10350328b440000, 0x1741044c328b440000, 0x175d0350328b440000, 0x16c80468328b440000, 0x2c74481328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 140], checked_leaf (checkRow_sound (codes := [0x175ae050328b440000, 0x175aa070328b440000, 0x2c76850328b440000, 0x12e76c40328b440000, 0x2cb2c08328b440000, 0x1b3b2c40328b440000, 0x175b1460328b440000, 0x144a1d50328b440000, 0x1ada8470328b440000, 0x128b4488328b440000, 0x182d1d94328b440000, 0x186154b0328b440000, 0x1b515590328b440000, 0x1760a5b0328b440000, 0x1b00acb0328b440000, 0x1458c550328b440000, 0x163a0550328b440000, 0x13096888328b440000, 0x1a476a80328b440000, 0x2c96850328b440000, 0x12dbb050328b440000, 0x1ae942b0328b440000, 0x160b0550328b440000, 0x1b5815b0328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273], checked_children (n := 0) [row425, row426, row427, row428, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x13398d40388b440000, 0xf58a1a0388b440000, 0x1ab94150388b440000, 0x1858e054388b440000, 0x198b2028388b440000, 0x1a8ad1c2388b440000, 0x1a502b42388b440000, 0x1a8790a2388b440000, 0x160a014e388b440000, 0x2ca032a388b440000, 0x1a5ad520388b440000, 0x10415334388b440000, 0x1adad180388b440000, 0x2ca118c388b440000, 0x2ea1330388b440000, 0x128b084c388b440000, 0x160ba14c588b440000, 0x1740e108388b440000, 0x1a516a2c488b440000, 0x1ad62150388b440000, 0x1650214c388b440000, 0x19ca0294388b440000, 0x1ad0e028388b440000, 0x1a516a0c488b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 274], checked_children (n := 0) [row423] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0xe810d62288b440000, 0xf556960488b440000, 0x15810d62288b440000, 0x17562962288b440000, 0x17562962288b440000, 0x1706022e588b440000, 0x1358d160588b440000, 0x15812ba2288b440000, 0x16c0d9a2288b440000, 0x145a116c488b440000, 0x175b0322288b440000, 0x25a8c0c388b440000, 0x1688c170288b440000, 0x1708c18c288b440000, 0x1669852c288b440000, 0x142b21ac388b440000, 0x1681616c288b440000, 0x1a58e8ac288b440000, 0x14582981a88b440000, 0x160a0435a88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276, 133], checked_leaf (checkRow_sound (codes := [0xe812942388b440000, 0x1a876942388b440000, 0x15810d42388b440000, 0x14660152b88b440000, 0x158a290a388b440000, 0x158aac22388b440000, 0x1a8cd1a2388b440000, 0x1a812b42388b440000, 0x1740d1a2388b440000, 0x145a118c388b440000, 0x160b0328388b440000, 0x170b6342388b440000, 0x1650d522388b440000, 0x1650ab22388b440000, 0x1760d1a2388b440000, 0x170a110e388b440000, 0x140a8332b88b440000, 0x133b0854388b440000, 0x1688c150388b440000, 0x19d14230388b440000, 0x184ae154388b440000, 0x1681614c388b440000, 0x19d015b0388b440000, 0x16c0c188388b440000, 0x1758e220388b440000, 0x17560230388b440000, 0x140b6221b88b440000, 0x140b13a2388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276], checked_children (n := 0) [row420, row421] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 131], checked_leaf (checkRow_sound (codes := [0x16393160548b440000, 0xe893170548b440000, 0x14390e70548b440000, 0x1746e420548b440000, 0x1a0ae40c548b440000, 0x1aca19d0268b440000, 0x17591960288b440000, 0x184159b0268b440000, 0x144b016c288b440000, 0x1707a0b0348b440000, 0x1289486c288b440000, 0x1607342c2a8b440000, 0x16c62170548b440000, 0x16511830268b440000, 0x173b1830548b440000, 0x14612c21b48b440000, 0x17476420348b440000, 0x12d12830268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 133], checked_leaf (checkRow_sound (codes := [0x1abb4190348b440000, 0xc5901b0348b440000, 0x183b4e90348b440000, 0x1a8b1d30348b440000, 0x175c1990348b440000, 0x17595980348b440000, 0x175c1990348b440000, 0x1059418c348b440000, 0x17416870348b440000, 0x1a5b1d20348b440000, 0x175c1990348b440000, 0x1adb1980348b440000, 0x2ca218c348b440000, 0x259290c348b440000, 0x135ac030348b440000, 0x1acae420348b440000, 0x1ad60d90348b440000, 0x19d82830348b440000, 0x174b1c20348b440000, 0x16ccc030348b440000, 0x100b2c21b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 137], checked_leaf (checkRow_sound (codes := [0x163933a0148b440000, 0xe8933b0148b440000, 0x14390eb0348b440000, 0x1746e4a0148b440000, 0x2cadd10148b440000, 0x1a5b1d60148b440000, 0x173a19d0448b440000, 0x1adb1960448b440000, 0x2ca216c448b440000, 0x2ca1570168b440000, 0x2e94b0c448b440000, 0x135ac070148b440000, 0x16c623b0148b440000, 0x16511850168b440000, 0x14612c61948b440000, 0x146b9c62148b440000, 0x17476460148b440000, 0x100b2c61948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 138], checked_leaf (checkRow_sound (codes := [0x1aca0e50368b440000, 0x17590b40388b440000, 0x175c0b90348b440000, 0x1a0b2850368b440000, 0x17416870348b440000, 0x1a5b2960348b440000, 0x173a0cd0348b440000, 0x1adb0c60348b440000, 0x2ca1530368b440000, 0x168c1430368b440000, 0x1a516870348b440000, 0x2c56910368b440000, 0x2cb0850368b440000, 0x16510150368b440000, 0x175d0150368b440000, 0x166801b0348b440000, 0x174b2160348b440000, 0x105162b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 140], checked_leaf (checkRow_sound (codes := [0x19d868d0348b440000, 0x145a0c70348b440000, 0x174721a0348b440000, 0x2cae910348b440000, 0x1b3b0c403a8b440000, 0x175b0c60348b440000, 0x144a0d70348b440000, 0x1a8ac4d0348b440000, 0x174185b0348b440000, 0x1a396980348b440000, 0x10516990348b440000, 0x1ad161d0348b440000, 0x1a8aec30348b440000, 0x14584570348b440000, 0x12d601b0348b440000, 0x1a476980348b440000, 0x2596970348b440000, 0x1ae941b0348b440000, 0x1a4b0174348b440000, 0x164141b0348b440000, 0x130a1db0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 145], checked_leaf (checkRow_sound (codes := [0x1a3918b4148b440000, 0x15d918b0148b440000, 0x2b918b0148b440000, 0x1740e4ac148b440000, 0x1aca1e50168b440000, 0x17591b40188b440000, 0x18415d50168b440000, 0x144b034c188b440000, 0x184d1d74148b440000, 0x173a1cd0148b440000, 0x1adb1c60148b440000, 0x2ca246c148b440000, 0x168c1470168b440000, 0x1289434c188b440000, 0x1607344c1a8b440000, 0x1a51658c148b440000, 0x17463550168b440000, 0x173b18b0148b440000, 0x163a208c148b440000, 0x12d9408c148b440000, 0x12e1284c1a8b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 146], checked_leaf (checkRow_sound (codes := [0x1a386bc0448b440000, 0x143873b0448b440000, 0x1746e1a0448b440000, 0x1a0ae0ac448b440000, 0x1a8acbc2448b440000, 0x1a8ac3c2448b440000, 0x26a08ae448b440000, 0x17478562448b440000, 0x1a5ae960448b440000, 0x1adacc60448b440000, 0x2ca0c6c448b440000, 0x2581334468b440000, 0x168c1330468b440000, 0x128a434c488b440000, 0x1607a14c4a8b440000, 0x1a51698c448b440000, 0x14616161c48b440000, 0x2d1610e448b440000, 0x17476160448b440000, 0x26a2941c88b440000, 0x1447688c448b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 148], checked_leaf (checkRow_sound (codes := [0xe806b42488b440000, 0x15806b42488b440000, 0x158aa962488b440000, 0x170601ae448b440000, 0x1358cba0448b440000, 0x16c0cd42468b440000, 0x145a0b8c448b440000, 0x146b6362448b440000, 0x1a6ac862448b440000, 0x17314ba2448b440000, 0x170a086e448b440000, 0x1440c52e448b440000, 0x25a606c448b440000, 0x1669814c4a8b440000, 0x23b290c448b440000, 0x1758e160448b440000, 0x17560170448b440000, 0x140b6161c48b440000, 0x160a0195c48b440000, 0x14411dac448b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266], checked_leaf (checkRow_sound (codes := [0x2b75c0b90348b440000, 0x2b7594b80348b440000, 0x2b75c0b90348b440000, 0x2370ba0b0348b440000, 0x236616870348b440000, 0x29a5b2960348b440000, 0x2773a0cd0348b440000, 0x2835b0d70348b440000, 0x262562530348b440000, 0x27a862c30348b440000, 0x23a516870348b440000, 0x262e96910348b440000, 0x2dad06b90348b440000, 0x2763101b0348b440000, 0x27a394194348b440000, 0x2766801b0348b440000, 0x2b74b2160348b440000, 0x2330765b0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268], checked_leaf (checkRow_sound (codes := [0x2b7598870348b440000, 0x2d45a0c70348b440000, 0x2774721a0348b440000, 0x262cae910348b440000, 0x2b3094c74348b440000, 0x2b75b0c60348b440000, 0x2944a0d70348b440000, 0x2370d0570348b440000, 0x2374185b0348b440000, 0x27a396980348b440000, 0x270516990348b440000, 0x27ad161d0348b440000, 0x27a8aec30348b440000, 0x2d4584570348b440000, 0x272d601b0348b440000, 0x27a476980348b440000, 0x2c2596970348b440000, 0x27ae941b0348b440000, 0x29a4b0174348b440000, 0x2764141b0348b440000, 0x2330a1db0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289], checked_children (n := 0) [row409, row410, row411, row412, row413, row414, row415, row416, row417, row418] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 131], checked_leaf (checkRow_sound (codes := [0x12c97160268b440000, 0x17592160268b440000, 0x14480eac348b440000, 0x34b610c288b440000, 0x160b262c548b440000, 0x17472320548b440000, 0x1741202c268b440000, 0x1740f170548b440000, 0x145d4470268b440000, 0x1740f170548b440000, 0x12d9032c548b440000, 0x17078450568b440000, 0x1609a1cc548b440000, 0x1609a52c268b440000, 0x1ad82170268b440000, 0x1acb608c268b440000, 0x1688e322548b440000, 0x1ad9a881a88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 133], checked_leaf (checkRow_sound (codes := [0x1ad94150368b440000, 0x17592140368b440000, 0x1ac94150368b440000, 0x184b6850368b440000, 0x15c16830348b440000, 0x1a416154368b440000, 0x145d4450368b440000, 0x1ae15190368b440000, 0x1a0babb0348b440000, 0x1a58d5203a8b440000, 0x14512b30348b440000, 0x1ad8e980348b440000, 0x2d82b30348b440000, 0x2cae910348b440000, 0x135a0230368b440000, 0x19cb2520348b440000, 0x1ad82150368b440000, 0x19d805b0348b440000, 0x174b2220368b440000, 0x12dc0530348b440000, 0x164143b0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 137], checked_leaf (checkRow_sound (codes := [0x12c9ab40168b440000, 0x17592340168b440000, 0x14480eb0348b440000, 0x160b26ac148b440000, 0x174723a0148b440000, 0x2caea10168b440000, 0x1a58d5601a8b440000, 0x14512b70148b440000, 0x1ad8e960448b440000, 0x2ea232c448b440000, 0x2ca2b70148b440000, 0x135a0270168b440000, 0x1ad82350168b440000, 0x1688e3a2148b440000, 0x185ae562148b440000, 0x105b2b81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 138], checked_leaf (checkRow_sound (codes := [0x1ad14b90348b440000, 0x145903b0348b440000, 0x1ad14b90348b440000, 0x12d9418c348b440000, 0x160b03b0348b440000, 0x1a0bad70348b440000, 0x1ac92960348b440000, 0x14512970348b440000, 0x1ad94c60348b440000, 0x2d82970348b440000, 0x2ea218c348b440000, 0x2ca2b30348b440000, 0x128a2b30348b440000, 0x2cb4b10348b440000, 0x1a5a2970348b440000, 0x2cb5910348b440000, 0x16890bb0348b440000, 0x173a26b0348b440000, 0x16c019b0348b440000, 0x17496160348b440000, 0x16bd06b0348b440000, 0x16414570348b440000, 0x105b2c21b48b440000, 0x10516570348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 140], checked_leaf (checkRow_sound (codes := [0x134b0d60348b440000, 0x2cb4870348b440000, 0x16690d60348b440000, 0x174919a0348b440000, 0x2cb5910348b440000, 0x1b594c60348b440000, 0x170d6570348b440000, 0x1ada2170348b440000, 0x1a8a23d0348b440000, 0x1741abb0348b440000, 0x1a4ae980348b440000, 0x146161b0348b440000, 0x176129b0348b440000, 0x1a012d30348b440000, 0x1a8b6330348b440000, 0x16500d70348b440000, 0x12d019b0348b440000, 0x1a4b5980348b440000, 0x174c2eb0348b440000, 0x1b582d70348b440000, 0x16402eb0348b440000, 0x1b4a2d30348b440000, 0x1b582d30348b440000, 0x130a2d70348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x1ad95850168b440000, 0x2c95850168b440000, 0x34b604c188b440000, 0x1ad92340168b440000, 0x1741204c168b440000, 0x1740f3b0148b440000, 0x1740f3b0148b440000, 0x12d903ac148b440000, 0x1848e574148b440000, 0x1ad8ec60148b440000, 0x2ea2370148b440000, 0x2ea238c148b440000, 0x168c2370148b440000, 0x1609a6ac148b440000, 0x1609a54c168b440000, 0x1351358c148b440000, 0x12d8058c148b440000, 0x2ea260e148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0xf590ba0448b440000, 0x35908ac448b440000, 0x160b31ac448b440000, 0x17396160448b440000, 0x1741014c468b440000, 0x1a874bc2448b440000, 0x1a502b42468b440000, 0x170783a2448b440000, 0x176a19a2448b440000, 0x144a1ba2448b440000, 0x1a56a9604a8b440000, 0x10415974448b440000, 0x1ad74c60448b440000, 0x2ea1970448b440000, 0x2ea198c448b440000, 0x2581b34448b440000, 0x168c1b30448b440000, 0x160d0eac448b440000, 0x160d294c468b440000, 0x1351a98c448b440000, 0x128b4c6c448b440000, 0x1acb444c468b440000, 0x12ba058c448b440000, 0x160b6161c48b440000, 0x16e130ac448b440000, 0x16e984a1c48b440000, 0x16ed042c448b440000, 0x1607458c448b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 148], checked_leaf (checkRow_sound (codes := [0xf5b4b80448b440000, 0x15d14e62448b440000, 0x15d14e62448b440000, 0x158b6162448b440000, 0x17316162448b440000, 0x15815d42488b440000, 0x1686cd42488b440000, 0x175a19c2448b440000, 0x146b5a62488b440000, 0x16515962448b440000, 0x1686cea2448b440000, 0x16bc19a2448b440000, 0x144c2962448b440000, 0x14461836448b440000, 0x14590d6c448b440000, 0x1a59454c468b440000, 0x16302cac448b440000, 0x17591160468b440000, 0x17501170468b440000, 0x176164a1c48b440000, 0x144b5c21c48b440000, 0x144b442c448b440000, 0x14412d4c468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 161], checked_leaf (checkRow_sound (codes := [0x16498ba0268b440000, 0x144873b0268b440000, 0x174721a0348b440000, 0x2cae910268b440000, 0x1a0b20ac268b440000, 0x1340ccb4348b440000, 0x1340ccb4348b440000, 0x170784b0268b440000, 0x170d2bb0348b440000, 0x1a58e9602a8b440000, 0x1ad8ccc0348b440000, 0x2ca2b30348b440000, 0x168c2330348b440000, 0x135a0170268b440000, 0x1609a14c568b440000, 0x174131ac448b440000, 0x1688e1a2348b440000, 0x184b2162a68b440000, 0x16c801ac448b440000, 0x1a87058c288b440000, 0x10516c8c268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261], checked_leaf (checkRow_sound (codes := [0x34edb8190348b440000, 0x34f4b6980348b440000, 0x3585a0e90348b440000, 0x3346b30b0348b440000, 0x355c16830348b440000, 0x65ad0e990348b440000, 0x6345903b0348b440000, 0x65ad0e990348b440000, 0x63a0babb0348b440000, 0x55ac8e520348b440000, 0x454512b30348b440000, 0x55668e1a0348b440000, 0x442d82b30348b440000, 0x642cae910348b440000, 0x351da0530348b440000, 0x359c96c20348b440000, 0x65688e1b0348b440000, 0x339d805b0348b440000, 0x55748ec20348b440000, 0x3535a0530348b440000, 0x5364143b0348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265], checked_leaf (checkRow_sound (codes := [0x4b2c9ab40168b440006, 0x6b7592340168b440000, 0x354480eb0348b440000, 0x3560b26ac148b440000, 0x3574723a0148b440000, 0x262caea10168b440000, 0x29a58d5601a8b440000, 0x454512b70148b440000, 0x55ad8e960448b440000, 0x542ea232c448b440000, 0x442ca2b70148b440000, 0x2b35a0270168b440000, 0x6bad82350168b440000, 0x65688e3a2148b440000, 0x4585ae562148b440000, 0x4505b2b81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 268], checked_leaf (checkRow_sound (codes := [0x4534b0d60348b440000, 0x442cb4870348b440000, 0x556690d60348b440000, 0x3574919a0348b440000, 0x342cb5910348b440000, 0x5534b4c60348b440001, 0x4370d6570348b440001, 0x65ada2170348b440000, 0x63a082d70348b440000, 0x33741abb0348b440000, 0x35a4ae980348b440000, 0x3546161b0348b440000, 0x3576129b0348b440000, 0x35a012d30348b440000, 0x35a8b6330348b440000, 0x656500d70348b440000, 0x352d019b0348b440000, 0x35a4b5980348b440000, 0x3374c2eb0348b440000, 0x63b582d70348b440000, 0x336402eb0348b440000, 0x35b4a2d30348b440000, 0x35b582d30348b440000, 0x3330a2d70348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273], checked_leaf (checkRow_sound (codes := [0x4dad95850168b440000, 0x5c2c95850168b440000, 0x3a34b604c188b440000, 0x6bad92340168b440000, 0x6b741204c168b440000, 0x65740f3b0148b440000, 0x65740f3b0148b440000, 0x652d903ac148b440000, 0x55848e574148b440000, 0x55ad8ec60148b440000, 0x542ea2370148b440000, 0x542ea238c148b440000, 0x5568c2370148b440000, 0x35609a6ac148b440000, 0x5d609a54c168b440000, 0x55351358c148b440000, 0x552d8058c148b440000, 0x542ea260e148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290], checked_children (n := 0) [row395, row396, row397, row398, row399, row400, row401, row402, row403, row404, row405, row406, row407] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x16c88b10568b440000, 0x174521a0368b440000, 0x2556910368b440000, 0x1a5b2220368b440000, 0x1a896830268b440000, 0x10599194368b440000, 0x14482bb0268b440000, 0x175a1190368b440000, 0x1a582bb0268b440000, 0x258e910268b440000, 0x1a8b0230368b440000, 0x1758c230568b440000, 0x160161b0268b440000, 0x1ad1a3b0268b440000, 0x1a6b0234368b440000, 0x12894530268b440000, 0x1a512bb0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 133], checked_leaf (checkRow_sound (codes := [0x16808ba2468b440000, 0x12eb2940468b440000, 0x10556962468b440000, 0x12d0016a468b440000, 0x13516a22468b440000, 0x10599174468b440000, 0x105a2354468b440000, 0x175a1170468b440000, 0x160b6328468b440000, 0x1a0b0354468b440000, 0x13515170468b440000, 0x100aa334468b440000, 0x1b0b5170468b440000, 0x250a334468b440000, 0x1050e942468b440000, 0x1651022c468b440000, 0x12812954468b440000, 0x12d014ac468b440000, 0x13512a22c68b440000, 0x120a13d4468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 137], checked_leaf (checkRow_sound (codes := [0x1748a870168b440000, 0x17452560168b440000, 0x2d92108368b440000, 0x1a5b2260168b440000, 0x3596a10168b440000, 0x13515190368b440000, 0x1408abb0168b440000, 0x2c151b0368b440000, 0x2512b50168b440000, 0x1a8b0270168b440000, 0x16016550168b440000, 0x1a6b0274168b440000, 0x170942b0168b440000, 0x16882381168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 138], checked_leaf (checkRow_sound (codes := [0x10598c54368b440000, 0x14482d50368b440000, 0x160b6188368b440000, 0x1a582d50368b440000, 0x1a8942b0368b440000, 0x100aa990368b440000, 0x1408a9b0368b440000, 0x2c0a9b0368b440000, 0x2512a30368b440000, 0x1a816230368b440000, 0x2594850368b440000, 0x16082950368b440000, 0x1ac96140368b440000, 0x35d6550368b440000, 0x1a512d50368b440000, 0x168816b0368b440000, 0x16882421368b440000, 0x2ca2421368b440000, 0x130b2d50368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 140], checked_leaf (checkRow_sound (codes := [0x17290d60468b440000, 0x2a90874468b440000, 0x2d90b08468b440000, 0x12eb1160468b440000, 0x2dd5110468b440000, 0x145c8d70468b440000, 0x14415d50468b440000, 0x13408d74468b440000, 0x128959a8468b440000, 0x1ad11c54468b440000, 0x1a8a1ab0468b440000, 0x2dc8b02468b440000, 0x2d41912c68b440000, 0x128a8ba2468b440000, 0x128559a2468b440000, 0x10515a22468b440000, 0x14070d42468b440000, 0x1ad11162468b440000, 0x2db110c468b440000, 0x144a0d42468b440000, 0x2d8850e468b440000, 0x12cc3154468b440000, 0x12e99114468b440000, 0x1a8b1c54468b440000, 0x16809eb0468b440000, 0x16811c21468b440000, 0x146a244c468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 145], checked_leaf (checkRow_sound (codes := [0x14481d50168b440000, 0x2556870168b440000, 0x2d92308168b440000, 0x1a896850168b440000, 0x10599474168b440000, 0x175a1470168b440000, 0x160b6388168b440000, 0x13515390168b440000, 0x2c153b0168b440000, 0x2c0abb0168b440000, 0x1a816350168b440000, 0x258e850168b440000, 0x1758c2b0168b440000, 0x1651028c168b440000, 0x12894550168b440000, 0x2ca2381168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x12eb4c40468b440000, 0x35b084c488b440000, 0x17090ba8468b440000, 0x17456160468b440000, 0x2d711ac488b440000, 0x12815c42c68b440000, 0x14500b4e488b440000, 0x2d0196a488b440000, 0x175c1aa2468b440000, 0x100a9994468b440000, 0x2d08c6c488b440000, 0x2d099d0468b440000, 0x2c15a34468b440000, 0x16819a30468b440000, 0x12814c54468b440000, 0x1ad19d50468b440000, 0x12d0158c468b440000, 0x174b1160468b440000, 0x2d12941c88b440000, 0x17519d42468b440000, 0x16881c21468b440000, 0x2ca1c21468b440000, 0x144b444c468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x132b0d60468b440000, 0x2ab4870468b440000, 0x25b0b08468b440000, 0x170911a2c68b440000, 0x2ab6162468b440000, 0x1ae688a2468b440000, 0x14095d42468b440000, 0x1aeb4842468b440000, 0x145a190a468b440000, 0x1a8b1aa2468b440000, 0x256a902468b440000, 0x160559a2468b440000, 0x1b5a8b02468b440000, 0x14541912c68b440000, 0x1aca1a22468b440000, 0x2c74850468b440000, 0x1a572940468b440000, 0x25b110c468b440000, 0x140b0d50468b440000, 0x1a0d5c54468b440000, 0x1600acac468b440000, 0x170b11a2468b440000, 0x28b2942468b440000, 0x16889ea2468b440000, 0x2c15c21468b440000, 0x170b1c54468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 161], checked_leaf (checkRow_sound (codes := [0x17494870268b440000, 0x1a5b2160268b440000, 0x3596910268b440000, 0x1a896970268b440000, 0x10598c74268b440000, 0x175a0c70268b440000, 0x165983b0268b440000, 0x1a8943b0268b440000, 0x13514b90268b440000, 0x2c14bb0268b440000, 0x2512b30268b440000, 0x1a816330268b440000, 0x1a8b0170268b440000, 0x1a496960268b440000, 0x1651018c268b440000, 0x1a6b0174268b440000, 0x170941b0268b440000, 0x12894170268b440000, 0x144b448c268b440000, 0x130b2bb0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 162], checked_leaf (checkRow_sound (codes := [0x17490d60268b440000, 0x25b4870268b440000, 0x1a592960268b440000, 0x2d97110268b440000, 0x128b4170268b440000, 0x1b482d70268b440000, 0x35d6570268b440000, 0x2e95eb0268b440000, 0x140959b0268b440000, 0x2c159b0268b440000, 0x2c15d30268b440000, 0x12815d30268b440000, 0x35d2d70268b440000, 0x12d0258c268b440000, 0x1b516570268b440000, 0x16881eb0268b440000, 0x160a258c268b440000, 0x128b1eb0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 259], checked_leaf (checkRow_sound (codes := [0x3d4480bb0268b440000, 0x67b4b21a0268b440000, 0x6635b2910268b440000, 0x67a6b2034268b440000, 0x67a896830268b440000, 0x6785ae990268b440000, 0x634482bb0268b440000, 0x67aea2990268b440000, 0x63a582bb0268b440000, 0x56258e910268b440000, 0x57608c530268b440000, 0x57ac8ec20268b440000, 0x6760161b0268b440000, 0x6235d63b0268b440001, 0x5765d2c20268b440000, 0x672894530268b440000, 0x63a512bb0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265], checked_leaf (checkRow_sound (codes := [0x2d748a870168b440000, 0x557452560168b440000, 0x562e92508168b440000, 0x2ba5b2260168b440000, 0x263596a10168b440000, 0x2700ad590168b440000, 0x45408abb0168b440000, 0x262e154b0168b440000, 0x262512b50168b440000, 0x2ba8b0270168b440000, 0x676016550168b440000, 0x29a6b0274168b440000, 0x2770942b0168b440000, 0x576882381168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266], checked_leaf (checkRow_sound (codes := [0x2bb5a8c60468b440000, 0x63b5a8474468b440000, 0x6736b4188468b440000, 0x6375a8478468b440000, 0x2330b8294468b440000, 0x2780ab194468b440000, 0x35ae0a9b0468b440000, 0x34360a994468b440000, 0x35b0aad30468b440000, 0x35b00ac34468b440000, 0x67a8a0c54468b440000, 0x2ba8a1170468b440000, 0x2bacb1160468b440000, 0x63ae0ad62468b440000, 0x63b50ad70468b440000, 0x3328c1694468b440000, 0x6705d4435468b440000, 0x663582c21468b440000, 0x2306dac54468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273], checked_leaf (checkRow_sound (codes := [0x3d4481d50168b440000, 0x442556870168b440000, 0x3a2d92308168b440000, 0x67a896850168b440000, 0x2b0599474168b440000, 0x2b75a1470168b440000, 0x6760b6388168b440000, 0x2b3515390168b440000, 0x282c153b0168b440000, 0x442c0abb0168b440000, 0x27a816350168b440000, 0x56258e850168b440000, 0x27758c2b0168b440000, 0x2b651028c168b440000, 0x672894550168b440000, 0x562ca2381168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292], checked_children (n := 0) [row380, row381, row382, row383, row384, row385, row386, row387, row388, row389, row390, row391, row392, row393] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x195981b0368b440000, 0x2c94170268b440000, 0x1acb2160268b440000, 0x1ac521a0368b440000, 0x1a5b2220368b440000, 0x1a896830268b440000, 0x16a129d0368b440000, 0x1a5b2160268b440000, 0x35b8470268b440000, 0x175a8430368b440000, 0x185a84b0368b440000, 0x166a0230368b440000, 0x1a8b01b0268b440000, 0x1a8b0230368b440000, 0x34b2234368b440000, 0x1b50a5b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 133], checked_leaf (checkRow_sound (codes := [0x17594150368b440000, 0x14482950368b440000, 0x1acb2140368b440000, 0x18592028368b440000, 0x160aa830368b440000, 0x16e12950368b440000, 0x1a5b2140368b440000, 0x35b8450368b440000, 0x144b4428368b440000, 0x1a898550368b440000, 0x172b2c20368b440000, 0x12e15530368b440000, 0x1b0aac30368b440000, 0x135801a8368b440000, 0x12ea0230368b440000, 0x1a552520368b440000, 0x1ac14230368b440000, 0x1ac015b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 137], checked_leaf (checkRow_sound (codes := [0x19598570168b440000, 0x2c94350168b440000, 0x1acb2340168b440000, 0x13456074168b440000, 0x18592068168b440000, 0x1a5b2260168b440000, 0x3596a10168b440000, 0x1aab2c60168b440000, 0x1a895570168b440000, 0x1b0aac70168b440000, 0x260a5b0168b440000, 0x1b0aacb0168b440000, 0x164a0468168b440000, 0x12ea0270168b440000, 0x1b0b0550168b440000, 0x1a8b0270168b440000, 0x1b5815b0168b440000, 0x174b6081168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x16a14e70468b440000, 0x1a5b0b40468b440000, 0x35a8474468b440000, 0x175a8170468b440000, 0x144b4168468b440000, 0x185a8570468b440000, 0x1a0b8274468b440000, 0x172b6160468b440000, 0x1660a174468b440000, 0x1b0aa970468b440000, 0x2e0ac34468b440000, 0x1b0aad30468b440000, 0x1b08ac34468b440000, 0x2d1290a468b440000, 0x2d52962468b440000, 0x142b2962468b440000, 0x26b3154468b440000, 0x26b1174468b440000, 0x34b1174468b440000, 0x174c8462c68b440000, 0x1b415422c68b440000, 0x100d4435468b440000, 0x2d82c21468b440000, 0x1809ac54468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x1aa90ba0468b440000, 0x1aa90d60468b440000, 0x18590168468b440000, 0x12eb1160468b440000, 0x35b5110468b440000, 0x130b0b54468b440000, 0x1acb0b40468b440000, 0x3442d70468b440000, 0x13442974468b440000, 0x10582968468b440000, 0x18442c74468b440000, 0x1a8c2a70468b440000, 0x16e0a962468b440000, 0x14608176468b440000, 0x16e54162468b440000, 0x135581a2468b440000, 0x12dd4222468b440000, 0x16502168468b440000, 0x17501170468b440000, 0x17292960468b440000, 0x1ad10d42468b440000, 0x1ad11162468b440000, 0x168d1162468b440000, 0x170ca462c68b440000, 0x1b50ad30468b440000, 0x1b50a434468b440000, 0x13594521468b440000, 0x185c2454468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 145], checked_leaf (checkRow_sound (codes := [0x165ba340168b440000, 0x185a2350168b440000, 0x1a556c60168b440000, 0x34b6c08168b440000, 0x1a896850168b440000, 0x16a12e70168b440000, 0x1a5b2340168b440000, 0x175a8470168b440000, 0x144b4468168b440000, 0x18695474168b440000, 0x1b515470168b440000, 0x360acb0168b440000, 0x1b0aa5b0168b440000, 0x13580568168b440000, 0x166a0270168b440000, 0x1a552560168b440000, 0x1a8b0550168b440000, 0x34b2274168b440000, 0x1ac14270168b440000, 0x1b4a15b0168b440000, 0x2d82c81168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x1ac50ba0468b440000, 0x146d0d4c488b440000, 0x17090d68468b440000, 0x17456160468b440000, 0x1a87014c488b440000, 0x186b4b42468b440000, 0x1281ab42468b440000, 0x300a976468b440000, 0x250296a468b440000, 0x166c2a62468b440000, 0x1ad6a960488b440000, 0x1b08a974468b440000, 0x35099ac488b440000, 0x2b15a34488b440000, 0x1b315a34488b440000, 0x17070868488b440000, 0x143d294c488b440000, 0x1a8b518c488b440000, 0x1a5ac44c4a8b440000, 0x11d0158c4a8b440000, 0x2e0142ec88b440000, 0x174b4421468b440000, 0x2ba1c21488b440000, 0x14698454468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x1aab4b80468b440000, 0x16e14e42468b440000, 0x1451486a468b440000, 0x14556162468b440000, 0x14202176468b440000, 0x1acd0b40468b440000, 0xc095d424a8b440000, 0x16d83142468b440000, 0x145a2168468b440000, 0x145b3262468b440000, 0x1b568862488b440000, 0x16855962488b440000, 0x14543182c68b440000, 0x14043636468b440000, 0x1ad7084c488b440000, 0x174c294c488b440000, 0x1d9510c488b440000, 0x1ac7454c488b440000, 0x1580acac488b440000, 0x145a9c21c88b440000, 0x145c8530468b440000, 0x140a2435468b440000, 0x140ba454468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 161], checked_leaf (checkRow_sound (codes := [0x1b586870268b440000, 0x1ac86870268b440000, 0x1a5b2160268b440000, 0x3596910268b440000, 0x185b2870268b440000, 0x1ae10d70268b440000, 0x1a5b0bc0268b440000, 0x145b8470268b440000, 0x1a898570268b440000, 0x1aeb2160268b440000, 0x12e16970268b440000, 0x2d1ac30268b440000, 0x170da530268b440000, 0x12ea0170268b440000, 0x166a0170268b440000, 0x166b2160268b440000, 0x1a8b0170268b440000, 0x34b2174268b440000, 0x1ac14170268b440000, 0x184b85b0268b440000, 0x180ba5b0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162], checked_leaf (checkRow_sound (codes := [0x1ac90ba0268b440000, 0x1ac90d60268b440000, 0x1a592960268b440000, 0x160b4170268b440000, 0x128b4170268b440000, 0x134b0d60268b440000, 0x3482d70268b440000, 0x175a2170268b440000, 0x185a2570268b440000, 0x1859ad70268b440000, 0x1a4b2960268b440000, 0x1b0b6170268b440000, 0x2612d30268b440000, 0x1b0b6530268b440000, 0x1b0b2d30268b440000, 0x12d02970268b440000, 0x16502970268b440000, 0x1a4b6160268b440000, 0x1b512d70268b440000, 0x1ac02d70268b440000, 0x1b582d30268b440000, 0x1b4a2d30268b440000, 0x1acc2eb0268b440000, 0x100b2eb0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164], checked_leaf (checkRow_sound (codes := [0x14690b42c68b440000, 0x2880c6ac68b440000, 0x16e91160468b440000, 0x2842972c68b440000, 0x2a92962c68b440000, 0x146b4b42468b440000, 0x140d2b42468b440000, 0x281296a468b440000, 0x1ad50562468b440000, 0x2817272c68b440000, 0x1a8ab162468b440000, 0x12e50162c68b440000, 0x165d0222c68b440000, 0x2553622c68b440000, 0x18581174468b440000, 0x1ad91160468b440000, 0x1a8a1170468b440000, 0x1b550474468b440000, 0x1a80a474468b440000, 0x175b0421468b440000, 0x2512d21468b440000, 0x185c2d50468b440000, 0x1a5c2d42468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259], checked_leaf (checkRow_sound (codes := [0x3d7594170268b440000, 0x3d4482970268b440000, 0x3bacb2160268b440000, 0x67acb21a0268b440000, 0x67a6b2034268b440000, 0x67a896830268b440000, 0x3b3096174268b440000, 0x3b7496160268b440000, 0x3235b8470268b440000, 0x1775b8430268b440002, 0x3385b06b0268b440000, 0x5774a0530268b440001, 0x67a8b01b0268b440000, 0x67b0b0530268b440000, 0x67ac96c20268b440000, 0x33b5970b0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261], checked_leaf (checkRow_sound (codes := [0x356cca960468b440006, 0x2da808d62468b440000, 0x57a8ba942468b440002, 0x572e0052a468b440000, 0x273516a22468b440000, 0x3572b2960468b440001, 0x1635d3154468b440002, 0x6235a8474468b440000, 0x6706b4428468b440000, 0x2330b8454468b440000, 0x27add1520468b440000, 0x272e15530468b440000, 0x3530aa634468b440000, 0x67a8b2908468b440000, 0x272e80234468b440000, 0x27acd6a20468b440000, 0x27b0b2a22c68b440000, 0x3335014d4468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296], checked_children (n := 0) [row366, row367, row368, row369, row370, row371, row372, row373, row374, row375, row376, row377, row378] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 131], checked_leaf (checkRow_sound (codes := [0x12b97160288b440000, 0xe882970288b440000, 0x1758e160288b440000, 0x14680eac288b440000, 0x359610c288b440000, 0x160da1ac288b440000, 0x1746e220588b440000, 0x1740e02c288b440000, 0x1609486c288b440000, 0x158761a2288b440000, 0x15856522388b440000, 0x16874162288b440000, 0x16881962288b440000, 0x1458182e288b440000, 0x14581b22288b440000, 0x173a1a22588b440000, 0x160561ac388b440000, 0x1650216c288b440000, 0x163a296428a3440000, 0x12856521b88b440000, 0x1a982521a8ab440000, 0x1a882505a8ab440000, 0x2ca2521a88b440000, 0x12d61d2428a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 133], checked_leaf (checkRow_sound (codes := [0x1abb4150388b440000, 0xc594150388b440000, 0x1758e140388b440000, 0x1ab94150388b440000, 0x130b4d4c18a3440000, 0x198b2028388b440000, 0x11d050a438a3440000, 0x1609484c388b440000, 0x15876142588b440000, 0x17411908388b440000, 0x16115a0438a3440000, 0x1660eac438a3440000, 0x16874142388b440000, 0x16881942388b440000, 0x1431022e588b440000, 0x1605616c588b440000, 0x1650214c388b440000, 0x15d202a438a3440000, 0x1ad11828388b440000, 0x12d15ac438a3440000, 0x1290ea0438a3440000, 0x12d04205b8a3440000, 0x12d0426438a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x12b9ab40188b440000, 0xe882b50188b440000, 0x1758e340188b440000, 0x14380d50388b440000, 0x160da14c588b440000, 0x173121a8388b440000, 0x1746e2a0188b440000, 0x23a6a0438a3440000, 0x140b434e188b440000, 0x1581606a188b440000, 0x17411a74188b440000, 0x16874342188b440000, 0x1458184e188b440000, 0x14581b42188b440000, 0x1605656c188b440000, 0x1650234c188b440000, 0x12d0586818a3440000, 0x12856561988b440000, 0x2c1a215988b440000, 0x1a98254198ab440000, 0x1ad822a1988b440000, 0x2dd0215988b440000, 0x1ac8c2d4188b440000, 0x16870461188b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x15874d42488b440000, 0x17410868388b440000, 0x1611506438a3440000, 0x160519a2b88b440000, 0x168a0b42388b440000, 0x16880b42388b440000, 0x1458014e388b440000, 0x14581942388b440000, 0x173a11a2388b440000, 0x16054d6c488b440000, 0x163a294438a3440000, 0x1ad10168388b440000, 0x1a8b1954388b440000, 0x12d1566438a3440000, 0x12d61d4418a3440000, 0x12d0426438a3440000, 0x16c04205b8a3440000, 0x16870421388b440000, 0x2c74421388b440000, 0x2c74540b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 140], checked_leaf (checkRow_sound (codes := [0x19cb8b40488b440000, 0xe814b50488b440000, 0xf550ba0488b440000, 0x35b084c488b440000, 0x17050dcc488b440000, 0x15e10d68488b440000, 0x174711a0388b440000, 0x23b530418a3440000, 0x145a434c18a3440000, 0x143b0d42388b440000, 0x140b01aa388b440000, 0x160ad06418a3440000, 0x160756a438a3440000, 0x1680cb42488b440000, 0x1450c14e488b440000, 0x1450d942488b440000, 0x143a110e488b440000, 0x16e10b4c488b440000, 0x166215a438a3440000, 0x1281485598a3440000, 0x1281903598a3440000, 0x12d0106598a3440000, 0x12d0e94438a3440000, 0x12d0136418a3440000, 0x16c0130598a3440000, 0x12821506b8a3440000, 0x128a2c21388b440000, 0x128a1d4438a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x1abb5850188b440000, 0x15881d50188b440000, 0x2b95850188b440000, 0x359604c188b440000, 0x1ad8e340188b440000, 0x2bb2308188b440000, 0x1740e04c188b440000, 0x1609434c188b440000, 0x15876542188b440000, 0x17411868188b440000, 0x15856562188b440000, 0x1460ad0e188b440000, 0x16877342188b440000, 0x16881b42188b440000, 0x1708184e188b440000, 0x173a1aa2188b440000, 0x143b020e188b440000, 0x128160a9988b440000, 0x1ac12aac188b440000, 0x12882855988b440000, 0x2ca2541988b440000, 0x16cc428c18ab440000, 0x2c74461188b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0x12bb8b40488b440000, 0xf588ba0488b440000, 0x1460754c488b440000, 0x359484c488b440000, 0x160d8d4c488b440000, 0x15e10d68488b440000, 0x1746d1a0488b440000, 0x1740c14c488b440000, 0x160a434c488b440000, 0x15870d42588b440000, 0x1740c868488b440000, 0x1604d9a2c88b440000, 0x1660d66458a3440000, 0x16050d6c588b440000, 0x16500b4c488b440000, 0x163a2b4418a3440000, 0x15d2026458a3440000, 0x1ad0c168488b440000, 0x1a8ad954488b440000, 0x1290d06458a3440000, 0x1a982941c8ab440000, 0x1a882845c8ab440000, 0x2ca2941c88b440000, 0x12d6194458a3440000, 0x12e20205d8a3440000, 0x16870321488b440000, 0x2c74321488b440000, 0x128ac34458a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0x15c458b0588b440000, 0x13574b40488b440000, 0x254686c488b440000, 0x359484c488b440000, 0x26d4d4c488b440000, 0x23b4b08488b440000, 0x233530458a3440000, 0x267694c488b440000, 0x143a0b42588b440000, 0x1740cb42588b440000, 0x1440c14e588b440000, 0x1730d1a2588b440000, 0x1438110e588b440000, 0x142b0d6c488b440000, 0x16010b4c588b440000, 0x16314b4458a3440000, 0x15d0156418a3440000, 0x28b08a9c88b440000, 0x128ad66458a3440000, 0x1287506418a3440000, 0x1ac1294198ab440000, 0x12821065d8a3440000, 0x2e16941c88b440000, 0x12e2136458a3440000, 0x2c21305d8a3440000, 0x12e0150598a3440000, 0x2c62b21488b440000, 0x2c62b40d8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 161], checked_leaf (checkRow_sound (codes := [0x16398ba0288b440000, 0xe898bb0288b440000, 0x143873b0288b440000, 0x1746e1a0288b440000, 0x23a6b0428a3440000, 0x1a0ae0ac288b440000, 0x1489432c28ab440000, 0x1611586428a3440000, 0x15856162588b440000, 0x1660ee6428a3440000, 0x16860ba2288b440000, 0x14581942388b440000, 0x173a19a2288b440000, 0x143b010e288b440000, 0x12856161d88b440000, 0x12d15e6428a3440000, 0x1290e86428a3440000, 0x12823035a8a3440000, 0x12d04065a8a3440000, 0x2c22521a8ab440000, 0x128ac3a428a3440000, 0x2c74560a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162], checked_leaf (checkRow_sound (codes := [0x12cb8b40388b440000, 0x17590b40388b440000, 0x1440756c288b440000, 0x34b484c488b440000, 0x160b31ac288b440000, 0x174719a0288b440000, 0x23a6b0428a3440000, 0x1741014c388b440000, 0x158b0d62288b440000, 0x1610e86428a3440000, 0x158b2962288b440000, 0x1661566438a3440000, 0x160b0d6c288b440000, 0x163a0ba428a3440000, 0x15d2056428a3440000, 0x128b2961a88b440000, 0x12d0d66458a3440000, 0x1291686428a3440000, 0x12d6296428a3440000, 0x12d0436428a3440000, 0x16c04305a8a3440000, 0x12e20505a8a3440000, 0x128ac56428a3440000, 0x2c743a0a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164], checked_leaf (checkRow_sound (codes := [0x16c458b0388b440000, 0xf5b0b40488b440000, 0x35b084c488b440000, 0x17090ba8388b440000, 0x165d1160388b440000, 0x253530438a3440000, 0x2d711ac488b440000, 0x1440cd42388b440000, 0x1440e942388b440000, 0x1750d1a2388b440000, 0x1458110e388b440000, 0x16810b4c488b440000, 0x16514b4438a3440000, 0x161015a438a3440000, 0x1a810155c88b440000, 0x2e01175c88b440000, 0x2d12941c88b440000, 0x12b0e94458a3440000, 0x128213a438a3440000, 0x16882321388b440000, 0x2ca2321388b440000, 0x12861d4458a3440000, 0x2ca2b40b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 168], checked_leaf (checkRow_sound (codes := [0x15cb8b40488b440000, 0x2ca0b50388b440000, 0x1acb0b40388b440000, 0x146d0d4c488b440000, 0x17090d68388b440000, 0x165d1160388b440000, 0x1d3530448a3440000, 0x1a87014c488b440000, 0x1608486838ab440000, 0x1485286438ab440000, 0x142b2962388b440000, 0x170d566438a3440000, 0x17404e4238ab440000, 0x1440684638ab440000, 0x1710556238ab440000, 0x17101066b8a3440000, 0x17408c6438ab440000, 0x1690156438a3440000, 0x1acc1434388b440000, 0x12901506b8a3440000, 0x1688210538ab440000, 0x2dc292138a3440000, 0x12dc354438a3440000, 0x2e814a0b8ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266], checked_leaf (checkRow_sound (codes := [0x3b70d714c18a3440000, 0x6763148a818a3440000, 0x27630d03418a3440000, 0x1d607694c18a3440001, 0x3b70c194298a3440000, 0x677060d4298a3440000, 0x3361c334298a3440000, 0x3343c334298a3440000, 0x2b63c116298a3440000, 0x6b707195018ab440000, 0x636521d4c18a3440000, 0x3329143a818a3440000, 0x3d2876b4418a3440001, 0x2d2e0d33418a3440000, 0x672d61d4418a3440000, 0x352d0c23418a3440000, 0x33ac3827418a3440000, 0x33287856118a3440000, 0x662c7852118a3440000, 0x222ca434298a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268], checked_leaf (checkRow_sound (codes := [0x279d468d0388b440000, 0x3d4660d50388b440000, 0x453454d60388b440000, 0x1a35b884c18a3440000, 0x576670d40388b440000, 0x562cd2908388b440000, 0x2774711a0388b440000, 0x2a23b530418a3440000, 0x1d45a434c18a3440000, 0x1542ccba298a3440000, 0x1b60ac86818a3440000, 0x2b60ad06418a3440000, 0x1d60d51ac18a3440000, 0x17580cd4298a3440000, 0x1b600c84e98a3440000, 0x2b431932298a3440000, 0x1563001ae98a3440000, 0x355c19e3018ab440000, 0x5363c11ac18a3440000, 0x17281485598a3440000, 0x27281903598a3440000, 0x2b2d0106598a3440000, 0x632b14b5418a3440000, 0x552d0136418a3440000, 0x556c0130598a3440000, 0x152ea162c18a3440000, 0x522c60b1518a3440000, 0x23286294c18a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321], checked_children (n := 0) [row351, row352, row353, row354, row355, row356, row357, row358, row359, row360, row361, row362, row363, row364] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0x1ad0d950688b440000, 0x1758e140388b440000, 0x17082b50388b440000, 0x180ae950388b440000, 0x144a214c388b440000, 0x128b0328388b440000, 0x13510354388b440000, 0x15d0cc42588b440000, 0x166a014c588b440000, 0x174a0168588b440000, 0x35aea22388b440000, 0x160c022ec88b440000, 0x16b16150388b440000, 0x16c0c150388b440000, 0x163a022c488b440000, 0x16d0c142388b440000, 0x16894142388b440000, 0x163c100ec88b440000, 0x128a0629c88b440000, 0x18576a22388b440000, 0x12da022c488b440000, 0x100b2a21b88b440000, 0x140953a2388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x15d0cd42488b440000, 0x174a01a8388b440000, 0x35aea62188b440000, 0x16b16350188b440000, 0x1650c44c188b440000, 0x1650c350188b440000, 0x16d0c342188b440000, 0x16894342188b440000, 0x1a8a04a9988b440000, 0x16a0c3b0188b440000, 0x18576a62188b440000, 0x12894154388b440000, 0x1ad74270188b440000, 0x100b2a61988b440000, 0x105b13a1988b440000, 0x2cae811188b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x1756cd40488b440000, 0x17568ba0488b440000, 0x17015b50488b440000, 0x18510b4c488b440000, 0x1281594c488b440000, 0x128a1968488b440000, 0x160c2b50388b440000, 0x13501a74488b440000, 0x15d00d50388b440000, 0x165021a8388b440000, 0x3575162588b440000, 0x175c11ac488b440000, 0x16e60b58488b440000, 0x1756214c488b440000, 0x25b5950388b440000, 0x2bb510c488b440000, 0x170a0d42388b440000, 0x1430a8ae488b440000, 0x128a0c54388b440000, 0x1ada1170388b440000, 0x100b5161c88b440000, 0x2e78056388b440000, 0x100cb581d88b440000, 0x105a9d21c88b440000, 0x1280a82ec88b440000, 0x2cb4031388b440000, 0x1287404ec88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0x1ad0de50188b440000, 0x1758e340188b440000, 0x180aeb50188b440000, 0x144a234c188b440000, 0x1a4b434c188b440000, 0x128b0368188b440000, 0x15d0e542188b440000, 0x166a054c188b440000, 0x174a03a8188b440000, 0x163a054c188b440000, 0x160c028e988b440000, 0x16b14b50488b440000, 0x16c0c350188b440000, 0x1650c14c488b440000, 0x173ac2b0188b440000, 0x163a028c188b440000, 0x128a04a9988b440000, 0x12da028c188b440000, 0x128d444c188b440000, 0x12e1454c188b440000, 0x2ea160e188b440000, 0x2cb280d188b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0x13568ba0488b440000, 0x10662b54488b440000, 0x150b0d6c488b440000, 0x14510b4c488b440000, 0x1a5a194c488b440000, 0x160a1968488b440000, 0x1a8c9c74488b440000, 0x16860b50488b440000, 0x17060c4c488b440000, 0x166c294c488b440000, 0x23b510c488b440000, 0x19d14b54488b440000, 0x1a8b4b4c488b440000, 0x1a57454c488b440000, 0x1a30adcc488b440000, 0x16860c68488b440000, 0x183d5162c88b440000, 0x16a021ac488b440000, 0x1aea0c4c488b440000, 0x140b5161c88b440000, 0x1ada214c488b440000, 0x140a9d62488b440000, 0x144a9d21c88b440000, 0x2c0a82ec88b440000, 0x2cb402d488b440000, 0x1440ed4c488b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x1ad0ce50388b440000, 0x1758cb40488b440000, 0x180acd50388b440000, 0x144a0b4c488b440000, 0x1a0b4350388b440000, 0x13510374288b440000, 0x15d06562288b440000, 0x35ae962288b440000, 0x163a014c588b440000, 0x160c018ea88b440000, 0x16b10bb0288b440000, 0x1650c150388b440000, 0x173ac1b0288b440000, 0x163a018c288b440000, 0x16a0c1b0388b440000, 0x18576962288b440000, 0x12da018c288b440000, 0x1ad74170288b440000, 0x100b2961a88b440000, 0x12e1414c588b440000, 0x1ac6280e288b440000, 0x14411dac288b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0x16c70e40388b440000, 0x14415d50388b440000, 0x185b4b4c488b440000, 0x12d819c8388b440000, 0x1a515d50388b440000, 0x1a8c1a74488b440000, 0x16060d50388b440000, 0x1a0a1170388b440000, 0x175611b0388b440000, 0x1650118c388b440000, 0x144a0d42388b440000, 0x1707404e588b440000, 0x1408a8ae388b440000, 0x1aea1170388b440000, 0x146b5161c88b440000, 0x128a2950388b440000, 0x2ed4051d88b440000, 0x184c9d62588b440000, 0x16c01831388b440000, 0x2c9402d588b440000, 0x1ac1404e388b440000, 0x1848ed4c588b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 168], checked_leaf (checkRow_sound (codes := [0x1756cc40488b440000, 0x1a568ba0488b440000, 0x3442d70388b440000, 0x1a5a194c488b440000, 0x144a1968488b440000, 0x185a1b50488b440000, 0x1ea9e94488b440000, 0x16502168388b440000, 0x2dd5162388b440000, 0x15502970388b440000, 0x1460118ec88b440000, 0x1686214c488b440000, 0x16861950488b440000, 0x16c61958488b440000, 0x15d0118c488b440000, 0x17058072b88b440000, 0x15e0808ec88b440000, 0x144a9d21c88b440000, 0x2c0a82ec88b440000, 0x1a8d4031388b440000, 0x12d14031388b440000, 0x1ab1404e488b440000, 0x1408ed4c488b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x2550b0c588b440000, 0x361484e588b440000, 0x35acc62588b440000, 0x35ad162588b440000, 0x231414ed88b440000, 0x351510e588b440000, 0x2685854588b440000, 0x359484c588b440000, 0x2d8e14c588b440000, 0x2575950588b440000, 0x359614c588b440000, 0x2bb110c588b440000, 0x36acb50588b440000, 0x34b4b4c588b440000, 0x2bdab50588b440000, 0x23d558c588b440000, 0x180ae162588b440000, 0x100ad942d88b440000, 0x18575162588b440000, 0x185a110e588b440000, 0x18582141d88b440000, 0x18596141d88b440000, 0x100b1161d88b440000, 0x10515111d88b440000, 0x140d8551d88b440000, 0x100b9581d88b440000, 0x105b1321d88b440000, 0x105b102c588b440000, 0x10572b21588b440000, 0x1441052d588b440000, 0x1057054c588b440000, 0x14411d4c588b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322], checked_children (n := 0) [row341, row342, row343, row344, row345, row346, row347, row348, row349] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 259], checked_leaf (checkRow_sound (codes := [0x4b2b93560228b440006, 0x3ce890570228b440000, 0x6b758e460228b440000, 0x5d43901b0268b440000, 0x3d60da42c2a8b440000, 0x27746e440528b440000, 0x4dad8296c288b440001, 0x5d6c62c70228b440000, 0x6b651188c228b440000, 0x6b6511870228b440000, 0x6bad70470228b440000, 0x6b650246c228b440000, 0x2b4612c41b28b440000, 0x392892834268b440000, 0x3b7476460228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 261], checked_leaf (checkRow_sound (codes := [0x4dabb2850328b440000, 0x3cc592850328b440000, 0x6b758e440328b440000, 0x5dab92850328b440000, 0x3b98b2408328b440000, 0x355c15510328b440000, 0x2bac95a80328b440000, 0x294511ab0328b440000, 0x454511570328b440000, 0x2ba877290328b440000, 0x2ba416a8c328b440000, 0x2c24b540c328b440000, 0x3b5c94088328b440000, 0x2b35ac050328b440000, 0x5d6c62c50328b440000, 0x6bad70450328b440000, 0x6b650244c328b440000, 0x4b6c19c08328b440000, 0x2b74b1c40328b440000, 0x2b00b2c41b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 266], checked_leaf (checkRow_sound (codes := [0x2bac95460328b440000, 0x294511570328b440000, 0x454511570328b440000, 0x45a855cb0328b440000, 0x45a81158c328b440000, 0x442ca1570328b440000, 0x6b7494468328b440000, 0x2da516a70328b440000, 0x5c2cae050328b440000, 0x6b651044c328b440000, 0x6b6510350328b440000, 0x6b68b2350328b440000, 0x4b6c1a068328b440000, 0x6b6580350328b440000, 0x2b74b2260328b440000, 0x4505b2a81b28b440000, 0x576870481328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 268], checked_leaf (checkRow_sound (codes := [0x3dae8e850328b440000, 0x3d45ac450328b440000, 0x453456560328b440000, 0x45a456074328b440000, 0x562cd2508328b440000, 0x2774722a0328b440000, 0x262caea10328b440000, 0x27a395580328b440000, 0x270515590328b440000, 0x35460acb0328b440000, 0x27ad154d0328b440000, 0x35a00a5b0328b440000, 0x27a8aec50328b440000, 0x3d750e550328b440000, 0x672d80588328b440000, 0x272d602b0328b440000, 0x67aeb0550328b440000, 0x3c2596b50328b440000, 0x677416550328b440000, 0x5766d2850328b440000, 0x29a4b0274328b440000, 0x2764142b0328b440000, 0x35b4a15b0328b440000, 0x677082581328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273], checked_leaf (checkRow_sound (codes := [0x4dabb2850168b440000, 0x3d5890550168b440000, 0x5c2b92850168b440000, 0x6bad8e440168b440000, 0x3a2bb2408168b440000, 0x2ba072a94168b440000, 0x298312ab0168b440000, 0x2ba572a80168b440000, 0x282b82ab0168b440000, 0x35b015590168b440000, 0x5770bac50168b440006, 0x3ba594088168b440000, 0x382cba850168b440000, 0x3bad16050168b440000, 0x3b35a2088168b440000, 0x3b60b6050168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274], checked_leaf (checkRow_sound (codes := [0x3b6398d40468b440006, 0x34f58a3a0428b440000, 0x5d4380d50468b440000, 0x3d60da14c4a8b440000, 0x3d73121a8468b440000, 0x27746e2a0428b440000, 0x29a5ad560428b440000, 0x550415374428b440000, 0x2badad160488b440000, 0x2a2ca116c488b440000, 0x542ea132c488b440000, 0x542581374428b440000, 0x2c2ea8b0c488b440000, 0x3b35a0188468b440000, 0x652856c6c428b440000, 0x6b650234c428b440000, 0x6bad0e068428b440000, 0x2b4616261c28b440000, 0x57ad82141cc8b440000, 0x3b7476340428b440000, 0x576870381428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289], checked_leaf (checkRow_sound (codes := [0x556392bc0228b440006, 0x64e8933b0228b440006, 0x354390eb0268b440006, 0x27746e4a0228b440000, 0x262cadd10228b440000, 0x29a5b1d60228b440000, 0x2773a19d0288b440000, 0x2badb1960288b440000, 0x2a2ca216c288b440000, 0x442ca1570328b440000, 0x2c2e94b0c288b440000, 0x2b35ac070228b440000, 0x2d6c623b0228b440000, 0x6b6511850328b440000, 0x2b4612c61a28b440000, 0x2b46b9c62228b440000, 0x2b7476460228b440000, 0x2b00b2c61a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290], checked_leaf (checkRow_sound (codes := [0x4b2c9ab40328b440006, 0x6b7592340328b440000, 0x5d4480d50368b440000, 0x3560b26ac228b440000, 0x3574723a0228b440000, 0x262caea10328b440000, 0x29a58d560528b440000, 0x454512b70228b440000, 0x55ad8e960288b440000, 0x542ea232c288b440000, 0x442ca2b70228b440000, 0x2b35a0270328b440000, 0x6bad82350328b440000, 0x65688e3a2228b440000, 0x4585ae562228b440000, 0x4505b2b81a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292], checked_leaf (checkRow_sound (codes := [0x2d748a870328b440000, 0x557452560328b440000, 0x3a2d92108368b440000, 0x2ba5b2260328b440000, 0x263596a10328b440000, 0x2b3515190368b440000, 0x45408abb0328b440000, 0x282c151b0368b440000, 0x262512b50328b440000, 0x2ba8b0270328b440000, 0x676016550328b440000, 0x29a6b0274328b440000, 0x2770942b0328b440000, 0x576882381328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296], checked_leaf (checkRow_sound (codes := [0x459598570328b440000, 0x3c2c94350328b440000, 0x3bacb2340328b440000, 0x453456074328b440000, 0x3b8592068328b440000, 0x2ba5b2260328b440000, 0x263596a10328b440000, 0x35aab2c60328b440000, 0x29a895570328b440000, 0x35b0aac70328b440000, 0x34260a5b0328b440000, 0x35b0aacb0328b440000, 0x3b64a0468328b440000, 0x2b2ea0270328b440000, 0x67b0b0550328b440000, 0x2ba8b0270328b440000, 0x35b5815b0328b440000, 0x6774b6081328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321], checked_leaf (checkRow_sound (codes := [0x4b2b9ab40428b440006, 0x3ce882b50428b440000, 0x6b758e340428b440000, 0x5d4380d50468b440000, 0x3d60da14c4a8b440000, 0x3d73121a8468b440000, 0x27746e2a0428b440000, 0x2a23a6a0446a3440000, 0x4d40b434e428b440000, 0x3b581606a428b440000, 0x2d7411a74428b440000, 0x5d6874342428b440000, 0x6b458184e428b440000, 0x6b4581b42428b440000, 0x65605656c428b440000, 0x6b650234c428b440000, 0x6b2d0586842a3440000, 0x652856561c28b440000, 0x262c1a215c28b440000, 0x17a982541c2ab440000, 0x27ad822a1c28b440000, 0x262dd0215c28b440000, 0x35ac8c2d4428b440000, 0x576870461428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521], checked_children (n := 0) [row329, row330, row331, row332, row333, row334, row335, row336, row337, row338, row339] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 266], checked_leaf (checkRow_sound (codes := [0x3b2eb0c40368b440001, 0x6b30b0c54368b440000, 0x694510d50368b440000, 0x6360b10b0368b440000, 0x6370d2ab0368b440000, 0x55a552980368b440000, 0x550616990368b440000, 0x55a550d80368b440000, 0x442ca1530368b440000, 0x4528a1530368b440000, 0x65aca81b0368b440000, 0x642c56910368b440000, 0x5c2cb0850368b440000, 0x6b6510150368b440000, 0x6b75d0150368b440000, 0x6b6580150368b440000, 0x55358a980368b440000, 0x5305162b0368b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290], checked_leaf (checkRow_sound (codes := [0x355db8890268b440000, 0x3435a7090268b440000, 0x353576980268b440000, 0x342cae910268b440000, 0x33a8b30b0268b440000, 0x65750cd90268b440000, 0x65750cd90268b440000, 0x6360b03b0268b440000, 0x6370d2bb0268b440000, 0x55a58e980268b440000, 0x55a58cd80268b440000, 0x442ca2b30268b440000, 0x4528a2b30268b440000, 0x352ba01b0268b440000, 0x642cae910268b440000, 0x35a396980268b440000, 0x656c0c1b0268b440000, 0x55358e980268b440000, 0x3574a01b0268b440000, 0x3330ac5b0268b440000, 0x5305163b0268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296], checked_leaf (checkRow_sound (codes := [0x56ecb8c40468b440006, 0x3c2380d54468b440000, 0x35ab521a0468b440000, 0x34356a910468b440000, 0x3c34ba154468b440000, 0x3b758cc40468b440001, 0x3b7394c40468b440000, 0x638594350468b440000, 0x2370746b0468b440000, 0x55728e980468b440000, 0x342c76902468b440000, 0x4540a8332c68b440000, 0x642d8ab22468b440000, 0x359d401b0468b440000, 0x642a8e114468b440000, 0x355e521a0468b440000, 0x6b688c150468b440000, 0x4b6cce140468b440000, 0x35b510194468b440000, 0x33a879482c68b440000, 0x422d81382c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545], checked_children (n := 0) [row325, row326, row327] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 1) [row324, row328, row340, row350, row365, row379, row394, row408, row419, row422, row424, row430, row435, row440, row443, row445] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 261, 131], checked_leaf (checkRow_sound (codes := [0x1488a50c1713440000, 0x14ab808c1523440000, 0x252a50c3313440000, 0x1710888c5523440000, 0x2d5022c390b440000, 0x17400a2c4713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 261], checked_children (n := 0) [row322] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 265, 133], checked_leaf (checkRow_sound (codes := [0x19595a80330b440000, 0x1b521ab03313440000, 0x173a11702323440000, 0x156c5a803323440000, 0x34a0a8c3313440000, 0xa8bac4c330b440000, 0x16b4408c2323440000, 0x173a8070230b440000, 0x1aaa2c6c230b440000, 0x2d5026c430b440000, 0x17400a8c3313440000, 0x195a1888330b440000, 0x195a98b0330b440000, 0x15416850330b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 265], checked_children (n := 0) [row320] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 131], checked_leaf (checkRow_sound (codes := [0x16b215704313440000, 0x19dad4a01313440000, 0x19da33b01313440000, 0x19ca55604313440000, 0x35b308c1313440000, 0x1445286c1313440000, 0x1469558c1313440000, 0x158151823313440000, 0x1680d50e1313440000, 0x2b155621313440000, 0x1701506e1313440000, 0x1ac151a1c313440000, 0x16e114a19313440000, 0x16e135419313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 133], checked_leaf (checkRow_sound (codes := [0x2ead1b03313440000, 0x2c0d1b43313440000, 0x2e14bb03313440000, 0x16c111ac3313440000, 0x1a892b343313440000, 0x1445282c3313440000, 0x144ad4343313440000, 0x168ad1103313440000, 0x1a8ad4043313440000, 0x1a8714343313440000, 0x1700d5223313440000, 0xee010363313440000, 0x1701502e3313440000, 0xee821543313440000, 0x16881405b313440000, 0x16c01d443313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 137], checked_leaf (checkRow_sound (codes := [0x16ac25213323440000, 0x15ea15303313440000, 0x15dab0213323440000, 0x19d454a03323440000, 0x2bb48883323440000, 0x2aa98843323440000, 0x173a21a13323440000, 0x143a1092b313440000, 0x142cc8a13323440000, 0x1b2a6c013323440000, 0x1aeac8813323440000, 0x1ad4c8813323440000, 0x29c85823313440000, 0x155204a83323440000, 0x175602843313440000, 0x175a16223313440000, 0x143a10363313440000, 0x98a45423323440000, 0x1a8544283323440000, 0x13356a203323440000, 0x16b084443323440000, 0x12ea98a43323440000, 0x12a148153323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 138], checked_leaf (checkRow_sound (codes := [0x142ae0213323440000, 0x175ae0213323440000, 0x145a80313323440000, 0x15ea84213323440000, 0x2b80d11332b440000, 0x128a13053323440000, 0x1762e0a13323440000, 0x142b08613323440000, 0x16a008713323440000, 0x102b41613323440000, 0x12d0290d3323440000, 0x12840b153323440000, 0x1452ab823313440000, 0x150b48683323440000, 0x168898843313440000, 0x1580ac223313440000, 0x145aa02c3313440000, 0x146a98303313440000, 0x143b02303313440000, 0x1ac02a643313440000, 0x2d82205b313440000, 0x2a60d11332b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 259], checked_leaf (checkRow_sound (codes := [0x62ec214b43313440000, 0x199da11b03313440000, 0x42eeb88b03313440000, 0x199db11a03313440000, 0x621db08943313440000, 0x1d455486c4313440000, 0x33443968c5313440000, 0x1b58151823313440000, 0x19680d10e5313440000, 0x622b155c23313440000, 0x53740556c4313440000, 0x17ac151a1c313440000, 0x536c056a1c313440000, 0x336c18d41c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268], checked_children (n := 0) [row314, row315, row316, row317, row318] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 133], checked_leaf (checkRow_sound (codes := [0x16e70a604313440000, 0x16bc0a704313440000, 0x1b570a604313440000, 0x14a22ac330b440000, 0x34a14ac230b440000, 0x148aa88c3313440000, 0xae500ac430b440000, 0x195b0068430b440000, 0x195aa0ac430b440000, 0x2d2a86c4313440000, 0x1740a88c230b440000, 0x153a284c430b440000, 0x174a08705313440000, 0x174a808c230b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 137], checked_leaf (checkRow_sound (codes := [0x2d60a903313440000, 0x1eb8ab03313440000, 0x17640ca13323440000, 0x158ba4a1330b440000, 0x143968303313440000, 0x2abaa82330b440000, 0x16c2d0a330b440000, 0x174a08b03313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 140], checked_leaf (checkRow_sound (codes := [0x2e0d5901313440000, 0x19cad5801313440000, 0x19db15601313440000, 0x1dba0741313440000, 0x34b60ac1313440000, 0x1439604c1313440000, 0x1acad5601313440000, 0x2b153901313440000, 0x16c1156c1313440000, 0x168da58c1313440000, 0x185163ac1313440000, 0x1455438c1313440000, 0x146ad3941313440000, 0x168ad0701313440000, 0x1a89558c1313440000, 0x158154621313440000, 0x1680d0ae1313440000, 0x16b0108e1313440000, 0x1ac155819313440000, 0x1ad8254c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 268], checked_leaf (checkRow_sound (codes := [0x6b42a60613323440000, 0x2975c58a13323440000, 0x3995b1d40330b440000, 0x69280a9613323440000, 0x2928b410d3323440000, 0x382cb5461330b440000, 0x6773a60a13323440000, 0x3942c58a13323440000, 0x39aa95d01330b440000, 0x4702ac581330b440000, 0x67ae02111332b440000, 0x3d550ea82330b440000, 0x661316a82330b440000, 0x6b688508c3313440000, 0x3b7551380330b440000, 0x6ba8054623313440000, 0x5945468683323440000, 0x5770aaa82330b440000, 0x596850568330b440000, 0x5628a9ca1330b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273], checked_children (n := 0) [row309, row310, row311, row312] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x1a3a54a03313440000, 0x35ac6701313440000, 0x2e8152c3313440000, 0x19db15601313440000, 0x1a5a21ac6313440000, 0x143546621313440000, 0x1701508e1313440000, 0x1ab155223313440000, 0x16e0d3a21313440000, 0x146ad5621313440000, 0x1601516c4313440000, 0x16e0ee421313440000, 0x168110b19313440000, 0x2c155819313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 133], checked_leaf (checkRow_sound (codes := [0xec054b43313440000, 0x1ac0e5343313440000, 0x1acad4203313440000, 0x2c1542c3313440000, 0x2c0e9943313440000, 0x143546223313440000, 0x1700d0363313440000, 0xec01086b313440000, 0x146ad5223313440000, 0x1601518c3313440000, 0x16c01c443313440000, 0x1a8ad0303313440000, 0x1a8755303313440000, 0x168714043313440000, 0x16c01031b313440000, 0x2c01952b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 137], checked_leaf (checkRow_sound (codes := [0x1a3a54605313440000, 0x35ac6303313440000, 0x2e8156c1313440000, 0x1a3b15601313440000, 0x2c760ac1313440000, 0x15cd41505313440000, 0xee155701313440000, 0x16e0e9706313440000, 0x1acad4601313440000, 0x2c1546c1313440000, 0x2d12b8c1313440000, 0x143543c21313440000, 0x1ab155621313440000, 0x146ad3225313440000, 0x1601538c1313440000, 0x1a8ad0701313440000, 0x1a8755701313440000, 0x168110b19313440000, 0x16c010719313440000, 0x1ad61e501313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x1a3aa5601313440000, 0x2bb85701313440000, 0x16c0a56c1313440000, 0x12eb858c1313440000, 0x144744ac1313440000, 0x144b5a701313440000, 0xee0a9705313440000, 0x16e0ee701313440000, 0x1acaa1603313440000, 0x2e1658c1313440000, 0x2d12c2c3313440000, 0x2d8ea8c1313440000, 0x170084ae1313440000, 0x1ab0a9625313440000, 0x16e09d223313440000, 0x146aab223313440000, 0x16e0eac21313440000, 0x1a8a85701313440000, 0x1a86a9705313440000, 0x2c61a129313440000, 0x1ad61ad01313440000, 0x2d82a819313440000, 0x3582a621313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0x2eaa9703313440000, 0x12c29703323440000, 0x16688162b313440000, 0x12d40d613323440000, 0x1441282eb313440000, 0x1440ea32b313440000, 0x1060ea06b313440000, 0x5c8192b313440000, 0x2a629113323440000, 0x102ac1a13323440000, 0x14260ca13323440000, 0x18572d303313440000, 0x2d2ac623313440000, 0x30a81763313440000, 0x5a98863313440000, 0x1aaa2a223323440000, 0x2e4c0463323440000, 0x145881703313440000, 0x144a99b03313440000, 0x144acab03313440000, 0x1860ea32b313440000, 0x1004ed053323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 145], checked_leaf (checkRow_sound (codes := [0x173591604323440000, 0x16a0dd214323440000, 0x170a052d4323440000, 0x15da83214323440000, 0x143b43284323440000, 0x146698444323440000, 0x16acd9014323440000, 0x16b171614323440000, 0x16a0016d4323440000, 0x142ac1614323440000, 0x176ac1614323440000, 0x1704c10d4323440000, 0x195a886c4323440000, 0x190a454c4323440000, 0xe8541684323440000, 0x1aa5452c4323440000, 0x1ab085444323440000, 0x1550c1684323440000, 0x16a602644323440000, 0x155c2941c323440000, 0x17442a21c32b440000, 0x145698054323440000, 0x1721410d4323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a5ac3344313440000, 0x2b0ab344313440000, 0x25aae2c4313440000, 0x25b852c4313440000, 0x2c7452c4313440000, 0x2c75aa44313440000, 0x2e6e9944313440000, 0x2eaa98c4313440000, 0x2c0a96c4313440000, 0x1b0b4d8c4313440000, 0x3515d2c4313440000, 0x2d8caac4313440000, 0x1452ac6c4313440000, 0x1600ab2c4313440000, 0x144ac22c4313440000, 0x16c01a644313440000, 0x168a818c4313440000, 0x1686a0644313440000, 0x146a852c4313440000, 0x146aa02c4313440000, 0x17614205c313440000, 0x14094a15c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 265], checked_leaf (checkRow_sound (codes := [0x2358c74a13323440000, 0x33580b1a13323440000, 0x3b42d60213323440000, 0x399db15203313440000, 0x23ab1a9813323440000, 0x33ab151813323440000, 0x3372066a13323440000, 0x636a0e9c13323440000, 0x2393a54a03323440000, 0x3343b1082b313440000, 0x222d0e9883323440000, 0x3d45544223313440000, 0x3368444a83323440000, 0x6b53142223323440000, 0x3c1db1422b313440000, 0x3355044a83323440000, 0x2315672a03323440000, 0x3b45b10303313440000, 0x33b3b55103313440000, 0x332d081153323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276], checked_children (n := 0) [row300, row301, row302, row303, row304, row305, row306, row307] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 133], checked_leaf (checkRow_sound (codes := [0x19595c20350b440000, 0x16bc09704513440000, 0x195b19a0350b440000, 0x34a0c2c3513440000, 0x1488a82c3913440000, 0xd5a80303b0b440000, 0x195aa02c690b440000, 0x252a86c1913440000, 0x16b8102c290b440000, 0x195a9830670b440000, 0x115a802c4b0b440000, 0x16c0d030270b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 137], checked_leaf (checkRow_sound (codes := [0xeea45701513440000, 0x199b9ca01513440000, 0x2d8446c1513440000, 0x15ea8c601523440000, 0x2cad310150b440000, 0xa8ba34c1b0b440000, 0x153ac0b0150b440000, 0x16a82870150b440000, 0x195a98d0170b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 140], checked_leaf (checkRow_sound (codes := [0x16b22b901513440000, 0x19dae5201513440000, 0x19ca6b801513440000, 0x2cb58641513440000, 0x12bd41ac1513440000, 0x1acacd601513440000, 0x2b14b901513440000, 0x16c10d6c1513440000, 0x14570d701513440000, 0x1445432c1913440000, 0x1a8ad0641913440000, 0x1a89518c1b13440000, 0x2b153221b13440000, 0x2b0118e1b13440000, 0x16e115219913440000, 0x168810659913440000, 0x1856294c1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 145], checked_leaf (checkRow_sound (codes := [0x2d60b901513440000, 0x19ca8394150b440000, 0x2ab056c150b440000, 0x19d3a3a01513440000, 0x103a550c1523440000, 0x148883ac1913440000, 0x16a7408c150b440000, 0x195aa0cc190b440000, 0x154b00ac150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 148], checked_leaf (checkRow_sound (codes := [0x1a3a65601513440000, 0x2e8296c1513440000, 0x19db2b201513440000, 0x15cd41b01513440000, 0x144758841513440000, 0xee169701513440000, 0x1acae1601513440000, 0x2c1616c1513440000, 0x2d8e98c1513440000, 0x14342c221713440000, 0x16e0d5221713440000, 0x168610861713440000, 0x1a8751701b13440000, 0x168710641913440000, 0x2c011719b13440000, 0x2c154219b13440000, 0x35829421713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268], checked_leaf (checkRow_sound (codes := [0x636b22b901513440000, 0x479dae5201513440000, 0x339ca6b801513440000, 0x682cb58641513440000, 0x432bd41ac1513440000, 0x19acacd601513440000, 0x1a2b14b901513440000, 0x196c10d6c1513440000, 0x334570d701513440000, 0x5d445432c1913440000, 0x4ba8ad0641913440000, 0x1da89518c1b13440000, 0x382b153221b13440000, 0x1c2b0118e1b13440000, 0x576e115219913440000, 0x4b68810659913440000, 0x43856294c1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276], checked_leaf (checkRow_sound (codes := [0x43a3a65601513440000, 0x182e8296c1513440000, 0x399db2b201513440000, 0x335cd41b01513440000, 0x4744758841513440000, 0x18ee169701513440000, 0x1bacae1601513440000, 0x1a2c1616c1513440000, 0x422d8e98c1513440000, 0x5d4342c221713440000, 0x596e0d5221713440000, 0x3b68610861713440000, 0x1da8751701b13440000, 0x6b68710641913440000, 0x1c2c011719b13440000, 0x462c154219b13440000, 0x3235829421713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289], checked_children (n := 0) [row292, row293, row294, row295, row296, row297, row298] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x1ab56c20350b440000, 0xe4c5701523440000, 0x1ab511a0390b440000, 0x1a95468c1523440000, 0x1704442c5523440000, 0xe854530350b440000, 0x1ac5452c450b440000, 0x1a80516c4913440000, 0x16c10b445713440000, 0x1ab54530350b440000, 0x1285452c450b440000, 0x16b0e1445913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 133], checked_leaf (checkRow_sound (codes := [0x16e051704713440000, 0x16e08b302723440000, 0x2e0542c3913440000, 0x2e161ac1913440000, 0x170444ac1523440000, 0xec08434350b440000, 0x1a80518c3913440000, 0x169025444713440000, 0x12868334450b440000, 0x168223444713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 137], checked_leaf (checkRow_sound (codes := [0x18dcd4a01713440000, 0x1ab548701523440000, 0x175454601723440000, 0x2d6888c1523440000, 0x2d69850190b440000, 0x1690d5901713440000, 0x16e08b501723440000, 0x2e0546c1913440000, 0x2d10b501713440000, 0x1684c3b0150b440000, 0x1a80538c1913440000, 0x1ab54570150b440000, 0x156baa10170b440000, 0x14562541950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 138], checked_leaf (checkRow_sound (codes := [0x1aba8d601913440000, 0xeb85701713440000, 0x175b818c1913440000, 0x141744ac1913440000, 0x141b5a701913440000, 0x1690ab901713440000, 0x16e1ab301713440000, 0x2e12c341713440000, 0x2d12a641713440000, 0x1450e22c1913440000, 0x148084761713440000, 0x168083a61713440000, 0x16e0b1621713440000, 0x1691aa621713440000, 0x2812a669713440000, 0x2e032329713440000, 0x2d02a661713440000, 0x2d82a221713440000, 0x2d232829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 140], checked_leaf (checkRow_sound (codes := [0x1ad6a5201713440000, 0x1ad19d301713440000, 0x1a52ab801713440000, 0x259852c1b13440000, 0x35b01ac1913440000, 0x2cb02641713440000, 0x12ea0aac1713440000, 0x28a8b901713440000, 0x2886b941713440000, 0x1282ab941713440000, 0x1a8959941713440000, 0x14586a701713440000, 0x140a8c621713440000, 0x28aab221713440000, 0x1680818e1713440000, 0x17089c341713440000, 0x2c10a0e9713440000, 0x1a88a3229713440000, 0x2c0a3069713440000, 0x16886a701713440000, 0x16811a841713440000, 0x14506a621713440000, 0x18514a8c1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 145], checked_leaf (checkRow_sound (codes := [0x1a541394170b440000, 0x1a9d13a01713440000, 0x255a88c150b440000, 0x34aa870150b440000, 0x1052a84c1723440000, 0x16e053901713440000, 0x151156c190b440000, 0x350a54c190b440000, 0x1450e14c1913440000, 0x1705428c190b440000, 0x1ac5458c150b440000, 0x1551428c170b440000, 0x168504ac150b440000, 0x2d82b42150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x16eb81701713440000, 0x1aeaa1601713440000, 0x31b858c1913440000, 0x2d7442c1913440000, 0x2d3628c1713440000, 0x1ae15d301713440000, 0x2c0ab341713440000, 0x2e11c341713440000, 0x2d11a301713440000, 0x14511a841713440000, 0x160099941713440000, 0x1ac12a629713440000, 0x16c0222c1713440000, 0x1ae0a1629713440000, 0x2c0a5629713440000, 0x16912a701713440000, 0x14522a621713440000, 0x2d81aa21713440000, 0x18522a8c1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x19d2a5601913440000, 0x1d635301b13440000, 0x1ad8ab201713440000, 0x1ad10dcc1913440000, 0x2bb052c1913440000, 0x15ea0ab01913440000, 0x145b02841713440000, 0x1686a9901713440000, 0x2ed19941713440000, 0x288a9941713440000, 0x28d0e941713440000, 0x2d74a8c1913440000, 0x140684361713440000, 0x1686b5221713440000, 0x168085861713440000, 0x14089c341713440000, 0x168d5a221713440000, 0x16812a841713440000, 0x2e0b1129713440000, 0x288a5229713440000, 0x2818ad29713440000, 0x2d18aa21713440000, 0x2d18a829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161], checked_leaf (checkRow_sound (codes := [0x1ab561c0350b440000, 0x1ab50d60290b440000, 0x2d69830290b440000, 0x144aa02c270b440000, 0x16e04b902713440000, 0x2e0616c2913440000, 0x2a12b30270b440000, 0x1420e52c290b440000, 0x1684c1b0350b440000, 0x1ac541cc450b440000, 0xec08174450b440000, 0x1ab541d0350b440000, 0x12868194350b440000, 0x168501ac450b440000, 0x1456a016350b440000, 0x2d8980ec50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x18d543303523440000, 0x25581ac450b440000, 0x2d68230390b440000, 0x144a822c470b440000, 0x16e059502723440000, 0x2e10d2c5913440000, 0x2a15a30470b440000, 0x14212a2c390b440000, 0x16c05aa44713440000, 0x16902a844713440000, 0x16b10aa43913440000, 0x16821a844713440000, 0x350a8ae450b440000, 0x1850a8ae350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259], checked_leaf (checkRow_sound (codes := [0x45ab56c20350b440000, 0x640e4c5701523440000, 0x59ab511a0390b440000, 0x35a95468c1523440000, 0x35a84442c5523440000, 0x44e854530350b440000, 0x35ac5452c450b440000, 0x2b601516c450b440000, 0x676c10b445713440000, 0x45ab54530350b440000, 0x35285452c450b440000, 0x676b0e1445913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265], checked_leaf (checkRow_sound (codes := [0x178dcd4a01713440000, 0x65ab548701523440000, 0x6b75454601723440000, 0x542d6888c1523440000, 0x562d69850190b440000, 0x17690d5901713440000, 0x576e08b501723440000, 0x4a2e0546c1913440000, 0x562d10b501713440000, 0x45684c3b0150b440000, 0x6ba80538c1913440000, 0x45ab54570150b440000, 0x2756baa10170b440000, 0x294562541950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266], checked_leaf (checkRow_sound (codes := [0x69aba8d601913440000, 0x420eb85701713440000, 0x3575b818c1913440000, 0x4341744ac1913440000, 0x6341b5a701913440000, 0x33690ab901713440000, 0x356e1ab301713440000, 0x342e12c341713440000, 0x382d12a641713440000, 0x59450e22c1913440000, 0x5348084761713440000, 0x3968083a61713440000, 0x596e0b1621713440000, 0x43691aa621713440000, 0x682812a669713440000, 0x562e032329713440000, 0x3a2d02a661713440000, 0x662d82a221713440000, 0x322d232829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273], checked_leaf (checkRow_sound (codes := [0x3ba541394170b440000, 0x19a9d13a01713440000, 0x34255a88c150b440000, 0x3434aa870150b440000, 0x19052a84c1723440000, 0x3b6e053901713440000, 0x28151156c190b440000, 0x38350a54c190b440000, 0x59450e14c1913440000, 0x3b705428c190b440000, 0x35ac5458c150b440000, 0x2b551428c170b440000, 0x3568504ac150b440000, 0x262d82b42150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292], checked_children (n := 0) [row277, row278, row279, row280, row281, row282, row283, row284, row285, row286, row287, row288, row289, row290] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 133], checked_leaf (checkRow_sound (codes := [0x146355303713440000, 0x1a9155303713440000, 0xb508d303723440000, 0x148355103713440000, 0x148955043713440000, 0x18d855803713440000, 0x171082843723440000, 0x16102c443713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 137], checked_leaf (checkRow_sound (codes := [0x175215701713440000, 0x18da15701713440000, 0x18dca8701723440000, 0x31ba8881723440000, 0x21ba8501713440000, 0xad80568170b440000, 0xad40570170b440000, 0x1b0aa811170b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 140], checked_leaf (checkRow_sound (codes := [0x21aa0629713440000, 0x180a88729713440000, 0x186068729713440000, 0x144c29129713440000, 0x14412a069713440000, 0x185a8d811723440000, 0x6b08751723440000, 0x15b08611723440000, 0x150068711723440000, 0x1b006c151723440000, 0x18206c151723440000, 0x141aa8701713440000, 0x144aa8641713440000, 0x2ccb1629713440000, 0x180a88761713440000, 0x180ab0361713440000, 0x185aa9621713440000, 0x35a8a621723440000, 0x1b012a069713440000, 0x6b0a829713440000, 0x1b006a161713440000, 0x1b0b0aa21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 145], checked_leaf (checkRow_sound (codes := [0x142a60611723440000, 0x1a5ba061170b440000, 0x144d8511170b440000, 0x1a0b54a1170b440000, 0x1a8a50701713440000, 0x186a6a621713440000, 0x1ad51460170b440000, 0x170b5442170b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 148], checked_leaf (checkRow_sound (codes := [0x146b29611723440000, 0x14054d611723440000, 0x1a8d4ca11723440000, 0x1a8a8ca11723440000, 0x128a80a51723440000, 0x1a8aa9701713440000, 0x160d29741713440000, 0x28d2d301713440000, 0x1aa14d811723440000, 0x180a81761713440000, 0x1aab54201723440000, 0xa8a14641723440000, 0x17054a621723440000, 0xa80ad641723440000, 0x301aa329713440000, 0x190a80869723440000, 0x1514d811723440000, 0x1acc0aa21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 161], checked_leaf (checkRow_sound (codes := [0x175229702713440000, 0x13542174270b440000, 0x26aa830270b440000, 0x1a1b44a42713440000, 0x1aaa0170270b440000, 0x1ac204642713440000, 0x176944642713440000, 0x1b5160062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164], checked_leaf (checkRow_sound (codes := [0x12e13154270b440000, 0x1aaa41702723440000, 0x2558530270b440000, 0x2558434270b440000, 0x18d42d842723440000, 0x29b08612723440000, 0x29a45612723440000, 0x18106c152723440000, 0x10506d052723440000, 0x3508176270b440000, 0x2eaac642723440000, 0x35aa962270b440000, 0x2aa45642723440000, 0x35ba262a70b440000, 0x6b8236270b440000, 0x18546d842723440000, 0x6ba282a70b440000, 0x1055aea42723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261], checked_leaf (checkRow_sound (codes := [0x4742d7530270b440000, 0x17a9155304713440000, 0x17a90b5302723440000, 0x1788d51105713440000, 0x6748955044713440000, 0x178dd15204713440000, 0x47a108584272b440000, 0x67a9025444713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296], checked_children (n := 0) [row268, row269, row270, row271, row272, row273, row274, row275] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 133], checked_leaf (checkRow_sound (codes := [0x146a51ac4913440000, 0xb0a552c3923440000, 0xae0ae2c490b440000, 0x148a50ac4913440000, 0x18d795203913440000, 0x148755043913440000, 0x198342644913440000, 0x1a8213443923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 161], checked_leaf (checkRow_sound (codes := [0x561696c2923440000, 0xee40b94290b440000, 0x19d343a42913440000, 0x1d2a82c2923440000, 0x1ab043842913440000, 0x176743842913440000, 0x1aaa018c290b440000, 0x1ab0a80ca923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 164], checked_leaf (checkRow_sound (codes := [0x15e0ce54290b440000, 0x176a094c2923440000, 0xb42d2c2923440000, 0x294ed642923440000, 0x2b58334290b440000, 0xdb41612923440000, 0xd60d612923440000, 0x146608652923440000, 0x174d0d2923440000, 0x2d0a8c5a923440000, 0x35aa961a90b440000, 0x3508195a90b440000, 0x1dc0a642923440000, 0x2eb9a62a90b440000, 0x143a0a05a923440000, 0x6a3235a90b440000, 0x146b820ca923440000, 0x6b9a74290b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x171a31a83923440000, 0x1a9d42a43913440000, 0x18dd42a43913440000, 0x1a9b82a43913440000, 0x18db82a43913440000, 0x1951aaa43923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304], checked_children (n := 0) [row263, row264, row265, row266] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 133], checked_leaf (checkRow_sound (codes := [0x1489282c3513440000, 0x148d2d2c4513440000, 0x169159103513440000, 0x1a915c043513440000, 0x1a90e4343513440000, 0x140b486e450b440000, 0x15062962450b440000, 0x2a0c336450b440000, 0x14855d223523440000, 0x1540298c350b440000, 0x1aac0394350b440000, 0x1a9158303513440000, 0x1a90ed303513440000, 0x1690e4043513440000, 0x16c20031b513440000, 0x2cc0272b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 137], checked_leaf (checkRow_sound (codes := [0x1489332c5513440000, 0x1a91a9d03513440000, 0x1a90ed843513440000, 0x14855b225523440000, 0x1a9158701513440000, 0x12874d843513440000, 0x1a90ed701513440000, 0x14518271950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 140], checked_leaf (checkRow_sound (codes := [0x1449432c1513440000, 0x14696c2c1513440000, 0x168ac8701513440000, 0x1a8ae0641513440000, 0x1a89698c1513440000, 0x15814c621513440000, 0x1680e82e1513440000, 0x2b16b221513440000, 0x16b0018e1513440000, 0x1701432e1513440000, 0x2b8210e9513440000, 0x1ac14d819513440000, 0x16e125219513440000, 0x168820659513440000, 0x16e135219513440000, 0x1ac02b641513440000, 0x2d823059513440000, 0x1ad8252c1513440000, 0x14560d621513440000, 0x1856298c1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x148903ac1513440000, 0x148d2c2c5513440000, 0x169158701513440000, 0xe886d644513440000, 0x1a912d8c1513440000, 0x1691a9cc4513440000, 0x1a90ed644513440000, 0x2dc028e150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x143a33221513440000, 0x1701442e1513440000, 0x1ab169621513440000, 0x16e0dd221513440000, 0xee028661513440000, 0x146aeb221513440000, 0x16014b8c1513440000, 0x16e0ee221513440000, 0x16c01c641513440000, 0x1a8ac1701513440000, 0x1a8769701513440000, 0x168720641513440000, 0x168105319513440000, 0x16c001719513440000, 0x2c16c219513440000, 0x2c619129513440000, 0x1ad61e301513440000, 0x14561c061513440000, 0x2d829819513440000, 0x35829621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 161], checked_leaf (checkRow_sound (codes := [0x1489432c4513440000, 0x1a9158644513440000, 0x16885ca43513440000, 0x1a91298c5513440000, 0x16870ba44513440000, 0x1a90e9705513440000, 0x1690e0644513440000, 0x1458c294350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164], checked_leaf (checkRow_sound (codes := [0x14314c62250b440000, 0x2b16962250b440000, 0x168181ae250b440000, 0x2861996250b440000, 0x16014b8c250b440000, 0x1ac0b562b50b440000, 0x1ae02c8c250b440000, 0x168181b1a50b440000, 0x2c02175a50b440000, 0x2c16981a50b440000, 0x1ab0a662c50b440000, 0x1a8c2b70250b440000, 0x14562521a50b440000, 0x2d82b22250b440000, 0x14561c94250b440000, 0x18501dae250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 168], checked_leaf (checkRow_sound (codes := [0x148368703513440000, 0x148968643513440000, 0x14436c643513440000, 0x148d21743513440000, 0x1710a9623523440000, 0x16c226a43513440000, 0x16c226343513440000, 0x16e026063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x148a458c4513440000, 0x143a6b844513440000, 0x148cd9944513440000, 0x148768644513440000, 0x17108dc1c523440000, 0x16961e344513440000, 0x16961ea44513440000, 0x2a62e644523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268], checked_leaf (checkRow_sound (codes := [0x5d449432c1513440000, 0x3d4696c2c1513440000, 0x1b68ac8701513440000, 0x4ba8ae0641513440000, 0x1da89698c1513440000, 0x1b5814c621513440000, 0x59680e82e1513440000, 0x382b16b221513440000, 0x1b6b0018e1513440000, 0x4b701432e1513440000, 0x522b8210e9513440000, 0x17ac14d819513440000, 0x576e125219513440000, 0x4b68820659513440000, 0x396e135219513440000, 0x69ac02b641513440000, 0x582d823059513440000, 0x19ad8252c1513440000, 0x334560d621513440000, 0x43856298c1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292], checked_leaf (checkRow_sound (codes := [0x237018476350b440000, 0x282e16962350b440000, 0x29ae16962350b440000, 0x2b6e0018e350b440000, 0x3b60059943513440000, 0x67690ab223523440000, 0x6769025843513440000, 0x192818666b513440000, 0x3a2c22306b513440000, 0x662912522b513440000, 0x636910d703513440000, 0x5768223843513440000, 0x2785c2b22350b440000, 0x262d82b22350b440000, 0x19ad0250cb513440000, 0x422d81382b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321], checked_children (n := 0) [row251, row252, row253, row254, row255, row256, row257, row258, row259, row260, row261] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0xec0cd82a50b440000, 0x16e8018c250b440000, 0x16b8042c250b440000, 0x12b12974250b440000, 0x128ac174250b440000, 0x168ac42c250b440000, 0x170ac330250b440000, 0x19cac234450b440000, 0x16e0c162250b440000, 0x1a8a016e250b440000, 0x1eb8316250b440000, 0x16c0c330250b440000, 0x146b01ac250b440000, 0x1a3b0234350b440000, 0x170b042c250b440000, 0x26ba015a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 133], checked_leaf (checkRow_sound (codes := [0x1acad420350b440000, 0x19d15170450b440000, 0x17508b303523440000, 0x1ad8d1a0350b440000, 0x350542c3523440000, 0x1a8ca98c1523440000, 0xec0cd42c50b440000, 0x16e8014c450b440000, 0x1ad80168450b440000, 0xed40530350b440000, 0x1ad5052c450b440000, 0x12b12954350b440000, 0x128ac154350b440000, 0x15d1422c450b440000, 0x16e0c142350b440000, 0x1a8a014e350b440000, 0x18b540ec50b440000, 0x18580529c50b440000, 0x1ad4c530350b440000, 0x12d4052c450b440000, 0x160b4230350b440000, 0x2515312b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 137], checked_leaf (checkRow_sound (codes := [0x1acad460150b440000, 0x19d15190350b440000, 0x17508b701523440000, 0x184ad474150b440000, 0x350546c1523440000, 0x180aab8c150b440000, 0x2b12b50150b440000, 0xec0cc42d50b440000, 0x1ad80188350b440000, 0xed40570150b440000, 0x12b12b54150b440000, 0x168ac44c150b440000, 0x170ac350150b440000, 0x16e0c342150b440000, 0x1a8a034e150b440000, 0x18580589950b440000, 0x16c0c350150b440000, 0x1ad4c570150b440000, 0x145b0150350b440000, 0x1a3b0274150b440000, 0x160b4270150b440000, 0x170b5011950b440000, 0x143b4311150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x1acaa160350b440000, 0x18aa990350b440000, 0x175089703523440000, 0x1ad88d60350b440000, 0x1a8cac2c1523440000, 0x180aac2c350b440000, 0x2b12a30350b440000, 0x1440a334350b440000, 0x2a00b96350b440000, 0x1850216ab50b440000, 0x1ad42970350b440000, 0x2a01996350b440000, 0x128a0b54350b440000, 0x168a214c350b440000, 0x170a1950350b440000, 0x30a1956350b440000, 0x16e00b42350b440000, 0x1eb8056350b440000, 0x1ad02168350b440000, 0x16c01950350b440000, 0x1ad42970350b440000, 0x198b0052b50b440000, 0x2515072b50b440000, 0x1ad14031b50b440000, 0x143b4031350b440000, 0x14394035350b440000, 0x14415076350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x19caa980350b440000, 0x28aa990350b440000, 0x2845d701523440000, 0x128a8d6c1523440000, 0x17046cac1523440000, 0x18052d30350b440000, 0x18472a34350b440000, 0x15c00c54350b440000, 0x16c02988350b440000, 0x16b011b0350b440000, 0x1acc118c550b440000, 0x2d00c56350b440000, 0x18503156350b440000, 0x14501956350b440000, 0x18a118e550b440000, 0x18580c42b50b440000, 0x18aa08ed50b440000, 0x14580d50350b440000, 0x1a581174350b440000, 0x160a11b0350b440000, 0x3578052b50b440000, 0x1a0a80d2b50b440000, 0x36a8032b50b440000, 0x140aa02e550b440000, 0x2cb0035350b440000, 0x143b004e550b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x1acad160450b440000, 0x19d15390150b440000, 0x1ad8d560150b440000, 0x350516c4523440000, 0x310a9ac4523440000, 0x180aab2c450b440000, 0x1440e54c150b440000, 0xec0ec42950b440000, 0x16e8044c150b440000, 0x1ad80388150b440000, 0x16b8044c150b440000, 0x1ad5058c150b440000, 0x12b10b54550b440000, 0x128ac354150b440000, 0x168ac14c450b440000, 0x19cac294150b440000, 0x15d1428c150b440000, 0x14580589950b440000, 0x12d4058c150b440000, 0x146b054c150b440000, 0x170b044c150b440000, 0x1ad1500e150b440000, 0x2cb600d150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x1ad6a960450b440000, 0x175099701523440000, 0x1aba8b80450b440000, 0x350a16c1523440000, 0x1a8c8c2c5523440000, 0x350a970450b440000, 0x2c09b34450b440000, 0x1440ea2c450b440000, 0x16e00c4c450b440000, 0x1ad00b88450b440000, 0x16b0214c450b440000, 0x1ad4298c450b440000, 0x2a00c6ec50b440000, 0x105a0b42c50b440000, 0x1a0ac04ec50b440000, 0x18b508ec50b440000, 0x18500b8ac50b440000, 0x2a02175c50b440000, 0x1ad4298c450b440000, 0x146a0d4c450b440000, 0x30a2155c50b440000, 0x170a214c450b440000, 0x26b8055c50b440000, 0x1ad1402e450b440000, 0x2c74035450b440000, 0x2cb402d450b440000, 0x2b1508ec50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0xf0c8d70550b440000, 0x1a8559701523440000, 0x1a568d60450b440000, 0x28aa16c1523440000, 0x3054cac1523440000, 0x30559ac450b440000, 0x18395a34450b440000, 0x18560b54450b440000, 0x1456294c450b440000, 0x19d61194450b440000, 0x158a11ac450b440000, 0x16060b42c50b440000, 0x2d00b4ec50b440000, 0x1857804ec50b440000, 0x198a80cec50b440000, 0x16860d68450b440000, 0x1abc1170550b440000, 0x16c011ac450b440000, 0x18500e55c50b440000, 0x20a1171d50b440000, 0x14502155c50b440000, 0x20a9872d50b440000, 0x28a9831d50b440000, 0x186a802ec50b440000, 0x143a1835450b440000, 0x2cac04e550b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161], checked_leaf (checkRow_sound (codes := [0x1acae160250b440000, 0x19d14b90250b440000, 0x1ad8cd60250b440000, 0x350616c2523440000, 0x2b12b30250b440000, 0x1440e52c250b440000, 0xec06c62a50b440000, 0xed40170550b440000, 0x16b8014c450b440000, 0x175d018c250b440000, 0x12b14b94250b440000, 0x170ac150350b440000, 0x19cac194250b440000, 0x15d1418c250b440000, 0x16c0c150350b440000, 0x175cc170250b440000, 0x12d4018c550b440000, 0x1a3b0174250b440000, 0x160b4170250b440000, 0x170b014c450b440000, 0x143b600e250b440000, 0x2cb580e250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ad76160250b440000, 0x175059702523440000, 0x1a568d60450b440000, 0x1a8d4c2c2523440000, 0x180b5c2c250b440000, 0x2b15a30450b440000, 0x14412a2c350b440000, 0x16c00ccc250b440000, 0xed02970250b440000, 0x16c0214c350b440000, 0x1ad8298c250b440000, 0x16860bc2250b440000, 0x186a18d6250b440000, 0x15e140ae250b440000, 0x16861950450b440000, 0x1ad62970250b440000, 0x12d0298c250b440000, 0x186b00d5a50b440000, 0x160d40b1a50b440000, 0x170b4031a50b440000, 0x1ad1402e250b440000, 0x183b40ae250b440000, 0x34b40ae250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x1a8a8b90350b440000, 0x554b303523440000, 0x185aa16c450b440000, 0x30529ac450b440000, 0x2895a30350b440000, 0x14072a2c450b440000, 0x14560c54350b440000, 0x14563150350b440000, 0x1a561194350b440000, 0x168a118c350b440000, 0x18500b4e550b440000, 0x35c1856350b440000, 0x170a80ae350b440000, 0x1b581174350b440000, 0x146a11b0350b440000, 0x14582154350b440000, 0x35d0055c50b440000, 0x146a80b1c50b440000, 0x145a1831350b440000, 0x2db002d450b440000, 0x145b004e350b440000, 0x2dac04e450b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 168], checked_leaf (checkRow_sound (codes := [0x34ab174350b440000, 0x170aa970350b440000, 0x1a8469703523440000, 0x3052d30350b440000, 0x3052c34350b440000, 0x18546d843523440000, 0x16c02968350b440000, 0x16a02970350b440000, 0x15402174350b440000, 0x2e01466b523440000, 0x3503156350b440000, 0x3501176350b440000, 0x18501176350b440000, 0x148a14643523440000, 0x18558076350b440000, 0x148a80663523440000, 0x186a8032b50b440000, 0x188a8086b523440000, 0x186b0035350b440000, 0x160b0035350b440000, 0x186a8086b523440000, 0x160b8056350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x3568e74450b440000, 0x1852a96c4523440000, 0x1705718c450b440000, 0x545d2c4523440000, 0x1a874a644523440000, 0x3055b34450b440000, 0x16860d68450b440000, 0x15061994450b440000, 0x16e615644523440000, 0x16a0298c450b440000, 0x18500e55c50b440000, 0x18501195c50b440000, 0x141a15644523440000, 0x3501195c50b440000, 0x3558095c50b440000, 0x181a80a5c523440000, 0x1a98a5c523440000, 0x1b0a802ec50b440000, 0x158a1835450b440000, 0x186a1835450b440000, 0x158b804ec50b440000, 0x145ac04cc523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x1448434c550b440000, 0x142acb82550b440000, 0x1a88c868550b440000, 0x188ad0645523440000, 0x142ad982550b440000, 0x1a8754645523440000, 0x14360c42550b440000, 0x1850cb42550b440000, 0x1ab17142550b440000, 0x2b15942550b440000, 0x19d15162550b440000, 0x1ea110e550b440000, 0x14294c6c550b440000, 0x12810b4c550b440000, 0x15d18b445523440000, 0xe9015645523440000, 0x1a88c168550b440000, 0x14296161d50b440000, 0x305a306d523440000, 0x8d5405d523440000, 0x18d16141d523440000, 0x18516045d523440000, 0x12821065d523440000, 0x2c16141d50b440000, 0x12b0e9445523440000, 0x128213645523440000, 0x135215645523440000, 0x199a15845523440000, 0x143a2321550b440000, 0x2ba2321550b440000, 0x10561d445523440000, 0x2ba1380d523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x17400c4c550b440000, 0x1ac00b88550b440000, 0xea02970550b440000, 0x15c0214c550b440000, 0x1aa8298c550b440000, 0x12860b54550b440000, 0x1686214c550b440000, 0x17061950550b440000, 0x19c61194550b440000, 0x15d0118c550b440000, 0x17060b42550b440000, 0x1a800b4e550b440000, 0x1ec1856550b440000, 0x15e080ae550b440000, 0x18402989d50b440000, 0x16061950550b440000, 0x1aa62970550b440000, 0x12a0298c550b440000, 0x14680d4c550b440000, 0x1a381174550b440000, 0x160a1170550b440000, 0x1708214c550b440000, 0x26d0055d50b440000, 0x160c80b1d50b440000, 0x170a8031d50b440000, 0x1ad0802e550b440000, 0x143a1831550b440000, 0x2cb002d550b440000, 0x143b004e550b440000, 0x2cac04e550b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265], checked_leaf (checkRow_sound (codes := [0x2bacad460150b440000, 0x2b9d15190350b440000, 0x557508b701523440000, 0x2b84ad474150b440000, 0x2a350546c1523440000, 0x4580aab8c150b440000, 0x262b12b50150b440000, 0x3cec0cc42d50b440000, 0x3bad80188350b440000, 0x34ed40570150b440000, 0x4d2b12b54150b440000, 0x4b68ac44c150b440000, 0x4b70ac350150b440000, 0x4b6e0c342150b440000, 0x4ba8a034e150b440000, 0x678580589950b440000, 0x6b6c0c350150b440000, 0x65ad4c570150b440000, 0x3b45b0150350b440000, 0x29a3b0274150b440000, 0x2b60b4270150b440000, 0x3570b5011950b440000, 0x4743b4311150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289], checked_leaf (checkRow_sound (codes := [0x45aaae1c0350b440000, 0x342876990350b440000, 0x55aa8cd80350b440000, 0x542e1296c450b440000, 0x442e0ab30350b440000, 0x35460a52c450b440000, 0x3cec06c42b50b440000, 0x355d401b0350b440000, 0x6b6b8014c450b440000, 0x6575501ac450b440000, 0x4d2b14b54450b440000, 0x6960ac154350b440000, 0x69a6ac154350b440000, 0x455c141ac450b440000, 0x6b6c0c150350b440000, 0x65754c1b0350b440000, 0x4565401ac450b440000, 0x39a3b0154350b440000, 0x3560741b0350b440000, 0x3960b0154350b440000, 0x622b1540ec50b440000, 0x634415316350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324], checked_children (n := 0) [row233, row234, row235, row236, row237, row238, row239, row240, row241, row242, row243, row244, row245, row246, row247, row248, row249] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 259], checked_leaf (checkRow_sound (codes := [0x5d488a50c1713440000, 0x3b4ab808c1523440000, 0x4c2d2ac0c3313440000, 0x33710888c5523440000, 0x68229452c350b440000, 0x6b7400a2c4713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 273], checked_leaf (checkRow_sound (codes := [0x69a855bb0150b440000, 0x282e0f3b0150b440000, 0x69ac55ba0150b440000, 0x262e82cac150b440000, 0x382cc14ac150b440000, 0x6b5a82674150b440000, 0x695a94074150b440000, 0x59ab500ac150b440000, 0x39ab53074150b440000, 0x3d6261d82950b440001, 0x3b740a88c150b440000, 0x4b6b8108c150b440000, 0x596c430ac150b440000, 0x4b6c5808c150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274], checked_leaf (checkRow_sound (codes := [0x69a8755701313440000, 0x442e0deb01313440000, 0x69ac755601313440000, 0x462cc14ac1313440000, 0x342e825ac1313440000, 0x4d58528741313440000, 0x5d58994741313440000, 0x4bab1540c1313440000, 0x3dab113941313440000, 0x3d60753829313440001, 0x57740158c1313440000, 0x596b8044c1313440000, 0x596c190ac1313440000, 0x4b6c1940c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276], checked_leaf (checkRow_sound (codes := [0x32ec054b41713440000, 0x15ac0e5341713440000, 0x1bacad4201713440000, 0x1a2c1542c1713440000, 0x422c0e9941713440000, 0x5943546221713440000, 0x4ba50d4229713440000, 0x3aec010869713440000, 0x4d46ad5221713440000, 0x1b601518c1713440000, 0x596c01c441713440000, 0x1ba8ad0301713440000, 0x1da8755301713440000, 0x6b68714041713440000, 0x1b6c010319713440000, 0x6344b59501713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290], checked_leaf (checkRow_sound (codes := [0x4595aec20270b440000, 0x5773a0b302523440000, 0x2994ad1a0470b440000, 0x342cc21ac5313440000, 0x3b4ac042c5523440000, 0x34d5a0530270b440000, 0x6556b042c2b0b440000, 0x6822a296c450b440000, 0x596b8014c4313440000, 0x6595ac530270b440000, 0x4554a042c2b0b440000, 0x576c0c1503313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292], checked_leaf (checkRow_sound (codes := [0x29ae16970350b440000, 0x576e08b303523440000, 0x4a2e0542c4713440000, 0x342e161ac4313440000, 0x3570444ac2323440000, 0x4b6c0842c350b440000, 0x6ba80518c4713440000, 0x596c0214c3313440000, 0x3b6868330450b440000, 0x5768619504313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304], checked_leaf (checkRow_sound (codes := [0x6742a71ac4523440000, 0x28b0a552c4723440000, 0x19a82ae2c4523440000, 0x1988b902c4b13440000, 0x198dcd5204713440000, 0x6948755044713440000, 0x3958285644523440000, 0x59a8213444723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322], checked_leaf (checkRow_sound (codes := [0x4d5c12974250b440001, 0x695ca0174250b440000, 0x4b6ba042c250b440000, 0x3b6bc0330250b440000, 0x39ab98334250b440000, 0x3d630cd82a50b440001, 0x3b741418c250b440000, 0x4b6b8042c250b440000, 0x4b46a016e250b440000, 0x4b7074162250b440000, 0x436b1850e250b440000, 0x596c181ac250b440000, 0x69ac8c334250b440000, 0x4b6cc042c250b440000, 0x3b6c0c330250b440000, 0x336cc0511a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324], checked_leaf (checkRow_sound (codes := [0x2bacad420270b440000, 0x2830ad530270b440000, 0x557508b302723440000, 0x29ad8d1a0270b440000, 0x2a350542c2723440000, 0x35a8ca98c2323440000, 0x3bac13142a70b440000, 0x642a0c196270b440000, 0x4b850c42aa70b440000, 0x34ed40530270b440000, 0x2945c022e2b0b440000, 0x4d2b12954270b440000, 0x6928ac154270b440000, 0x295c1422c2b0b440000, 0x4b6e0c142270b440000, 0x4ba8a014e270b440000, 0x435e1500e2b0b440000, 0x4bad0c428270b440000, 0x65ad4c530270b440000, 0x29658022c2b0b440000, 0x2b60b4230270b440000, 0x622515312a70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517], checked_children (n := 0) [row223, row224, row225, row226, row227, row228, row229, row230, row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 1) [row222, row232, row250, row262, row267, row276, row291, row299, row308, row313, row319, row321] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 2) [row221, row323] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 261, 131], checked_leaf (checkRow_sound (codes := [0xe4ba9802653440000, 0xf2d64a03253440000, 0x1a415d0c2253440000, 0x1641582428d3440000, 0x1adcc4302653440000, 0x1266ad803253440000, 0xe0c81b03313440000, 0x1746a3805253440000, 0x101b583028d3440000, 0x135762a03253440000, 0x1a5762203853440000, 0x1a51588c2253440000, 0x2e9642426d3440000, 0x1a074212b253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 261], checked_children (n := 0) [row217] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 262, 131], checked_leaf (checkRow_sound (codes := [0xe4d4c602353440000, 0x10aba56018d3440000, 0x1ad1202c2653440000, 0x1ad820642653440000, 0x120ab17442d3440000, 0xe0a81305713440000, 0x1a4aa8644653440000, 0x104ab1744653440000, 0x101b58702853440000, 0x1a4aa82c4653440000, 0x1ac1052c2653440000, 0x1a5105642653440000, 0x1a89542c6313440000, 0x19d831445713440000, 0x120b70444653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 262], checked_children (n := 0) [row215] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265, 131], checked_leaf (checkRow_sound (codes := [0xe4ba9602853440000, 0xe2d4ca03313440000, 0x1641588422d3440000, 0x165624042653440000, 0x101b589022d3440000, 0x104af2344653440000, 0x120aeaa44653440000, 0x104a9e344653440000, 0x101b58902653440000, 0x160a9c305653440000, 0x12e158842653440000, 0x2e9646422d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265, 134], checked_leaf (checkRow_sound (codes := [0x129158883313440000, 0xe4d4b405853440000, 0xe2d65601313440000, 0x12e951803653440000, 0x165620444653440000, 0x135953203853440000, 0x106ab1b03653440000, 0x101b58504653440000, 0x160950303653440000, 0x1a0353944653440000, 0x1589a9615853440000, 0x15e829a13313440000, 0x1a0168853653440000, 0x12e144443653440000, 0x160168463653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265], checked_children (n := 0) [row212, row213] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 259], checked_leaf (checkRow_sound (codes := [0x16e4ba9802653440006, 0x34e2c6ca03313440001, 0x630c15d0c2853440000, 0x5d641582428d3440000, 0x3b98a2c302653440000, 0x15a66ad803313440000, 0x64e0c81b03313440000, 0x1574aa38052d3440000, 0x1d01b583028d3440000, 0x2331762a03853440000, 0x2ba5762203853440000, 0x6b751182c2853440000, 0x67a0b2d2428d3440000, 0x2960772303a53440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 265], checked_leaf (checkRow_sound (codes := [0x3319165084653440000, 0x16e4ba9404653440006, 0x5562c5ca03313440001, 0x2b2e95a203853440000, 0x5d641584418d3440000, 0x233195a604a53440000, 0x1d01b585018d3440000, 0x2331ae2a03853440000, 0x23a0362143853440000, 0x232635a143853440000, 0x3d5e82d214653440000, 0x67589a9611b13440000, 0x432015d193853440000, 0x67a0b2d4418d3440000, 0x29631aa305653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517], checked_children (n := 0) [row209, row210] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 1) [row208, row211, row214, row216, row218] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 131], checked_leaf (checkRow_sound (codes := [0x1a8161702653440000, 0x166565601653440000, 0xe65a8701853440000, 0x1744e1605853440000, 0x2cae08422d3440000, 0x101cc59022d3440000, 0x12ed50701653440000, 0x166854605653440000, 0x25953101653440000, 0x10651cb41653440000, 0x101ac4b022d3440000, 0x1a55038c1a53440000, 0x1a051cb41653440000, 0x254ec0c1853440000, 0x12852c0432d3440000, 0x2eae1a428d3440000, 0x1a0a1032b2d3440000, 0x120b844432d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 133], checked_leaf (checkRow_sound (codes := [0x1a8161503653440000, 0x166565203653440000, 0xe65a8303853440000, 0x2cab0303653440000, 0x1744e1a03853440000, 0x2ca98843853440000, 0x101cc55042d3440000, 0x12ed50303653440000, 0x166854a03653440000, 0x25951103653440000, 0x25b13044653440000, 0x128961013653440000, 0x17094b615853440000, 0x120b44213653440000, 0x1a5021113653440000, 0x145cd1ac4853440000, 0x2dcd1a448d3440000, 0x160b967012d3440000, 0x120b5c4292d3440000, 0x166156b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 134], checked_leaf (checkRow_sound (codes := [0x1a04e5343853440000, 0xe042d303853440000, 0x15cc81b03a53440000, 0x1ac4246452d3440000, 0x12c083a43853440000, 0x1064e5344653440000, 0x101ac55042d3440000, 0x1a55042c3a53440000, 0x160881b05653440000, 0x120aaba44653440000, 0x128908615653440000, 0x17094ba13853440000, 0x120b41614653440000, 0x12500b154653440000, 0x255602c3853440000, 0x1285606442d3440000, 0x120b826442d3440000, 0x120b5a22c2d3440000, 0x12514205c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 137], checked_leaf (checkRow_sound (codes := [0x101cc45052d3440000, 0x106d53305653440000, 0x160850705653440000, 0x1a0953305653440000, 0x1a0954645653440000, 0x10559e305653440000, 0x101ac45052d3440000, 0x160885305653440000, 0x16059e305653440000, 0x120aac645653440000, 0x170969614653440000, 0x17094ba13853440000, 0x1a0160715653440000, 0x160105715653440000, 0x2e96b4442d3440000, 0x1e9542c5853440000, 0x2eae54418d3440000, 0x19d8294c5853440000, 0x16015031d2d3440000, 0x12014445d2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 261], checked_leaf (checkRow_sound (codes := [0x65a015c305653440000, 0x34e656c203853440000, 0x34e65a8303853440000, 0x321ca88943853440000, 0x55ac4e5203853440000, 0x542ca98843853440000, 0x3301cc55042d3440000, 0x2735b15204653440000, 0x17a5b11c04653440000, 0x1626b11144653440000, 0x2a25b13044653440000, 0x1b58961013853440000, 0x637094b615853440000, 0x1760d05214653440000, 0x1b25019154653440000, 0x1d84ae14c5853440000, 0x67a8ae14458d3440000, 0x2960b917052d3440000, 0x232035c5852d3440000, 0x282515111d2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266], checked_children (n := 0) [row201, row202, row203, row204, row205] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515, 266], checked_leaf (checkRow_sound (codes := [0x1ba8161703453440000, 0x1526569603853440000, 0x62e6548b04653440000, 0x15a44e9605853440000, 0x662cae08414d3440000, 0x3301cc59014d3440000, 0x2334a55603853440000, 0x23a4a55603853440000, 0x2226a53143853440000, 0x1534559a03853440000, 0x6301ac4b014d3440000, 0x63a440bac5853440000, 0x1526419b43853440000, 0x1a34ae10c4453440000, 0x3ba0b230414d3440000, 0x662eae1a444d3440000, 0x2960b96301753440000, 0x2720ac64418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515], checked_children (n := 0) [row199] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 1) [row198, row200, row206] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 261, 131], checked_leaf (checkRow_sound (codes := [0x10ea64602ad3440000, 0x18e162b016d3440000, 0x164b442426d3440000, 0x120b8a3446d3440000, 0x16632a1016d3440000, 0x164b442426d3440000, 0x2e74c302ad3440000, 0x1757419022d3440000, 0x2dd8c3026d3440000, 0x2cb642426d3440000, 0x12cd4a6042d3440000, 0x1a4b4a2046d3440000, 0x25c8c7052d3440000, 0x26b326458d3440000, 0x12674aa042d3440000, 0x1609422446d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 261], checked_children (n := 0) [row195] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262, 131], checked_leaf (checkRow_sound (codes := [0x1a51217422d3440000, 0x1641697022d3440000, 0x1641683022d3440000, 0x160b017022d3440000, 0x16e9216022d3440000, 0x257291022d3440000, 0x1a57252022d3440000, 0x1651202c22d3440000, 0x166744b022d3440000, 0x1a5705b022d3440000, 0x1857443022d3440000, 0x2c7283022d3440000, 0x1a0b608c22d3440000, 0x170705b022d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262, 133], checked_leaf (checkRow_sound (codes := [0x12e1052832d3440000, 0x166b214032d3440000, 0x2a9691032d3440000, 0x1acb142032d3440000, 0x12da103032d3440000, 0x1759214032d3440000, 0x160b295032d3440000, 0x1641503032d3440000, 0x160dac5032d3440000, 0x36b15b032d3440000, 0x1a8b202132d3440000, 0x1709442132d3440000, 0x1ad8055032d3440000, 0x1751055032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262], checked_children (n := 0) [row192, row193] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 131], checked_leaf (checkRow_sound (codes := [0x10ea64a026d3440000, 0x164b446422d3440000, 0x1650640426d3440000, 0x160b083026d3440000, 0x126b4a6042d3440000, 0x1a4aa86442d3440000, 0x1a474aa042d3440000, 0x104b8a3446d3440000, 0x120b4aa446d3440000, 0x101b419026d3440000, 0x253443026d3440000, 0x1689042426d3440000, 0x26a8c3056d3440000, 0x26b328456d3440000, 0x16cca400d6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 133], checked_leaf (checkRow_sound (codes := [0x1641482856d3440000, 0x10ea644056d3440000, 0x164b444432d3440000, 0x1665640456d3440000, 0x120b8a9432d3440000, 0x164b444432d3440000, 0x16414a1032d3440000, 0x104b8a9416d3440000, 0x1a094a9416d3440000, 0x24d610116d3440000, 0x144a682146d3440000, 0x144a202546d3440000, 0x26a8cb016d3440000, 0x26b32a446d3440000, 0x144c2214c6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 134], checked_leaf (checkRow_sound (codes := [0x12e1056812d3440000, 0x166b234012d3440000, 0x1641685012d3440000, 0x1acb146012d3440000, 0x160b015016d3440000, 0x125d2b4012d3440000, 0x17472c4012d3440000, 0x1641507012d3440000, 0x1857445012d3440000, 0x2cad0b012d3440000, 0x1a8b206112d3440000, 0x160ae58112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 262], checked_leaf (checkRow_sound (codes := [0x63a59688816d3440000, 0x332e96c4016d3440001, 0x63641685016d3440000, 0x23a59558016d3440000, 0x6b60b015016d3440000, 0x53ae9205416d3440000, 0x2375914a016d3440000, 0x2236b151016d3440000, 0x63859055016d3440000, 0x63b0b15b016d3440000, 0x6336a258116d3440000, 0x6370b258116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265], checked_children (n := 0) [row187, row188, row189, row190] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 131], checked_leaf (checkRow_sound (codes := [0x1351233422d3440000, 0x1641697022d3440000, 0x1a59433022d3440000, 0x1651206422d3440000, 0x2e761b022d3440000, 0x1757443022d3440000, 0x2e7653022d3440000, 0x2c7608422d3440000, 0x1759232022d3440000, 0x1ad9216022d3440000, 0x2c7250422d3440000, 0x16cd202c22d3440000, 0x101b447022d3440000, 0x16c7053022d3440000, 0x160b617022d3440000, 0x1a50233022d3440000, 0x263608c22d3440000, 0x1ae6253022d3440000, 0x12e62c8422d3440000, 0x170b042c22d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 133], checked_leaf (checkRow_sound (codes := [0x1291058832d3440000, 0x16e12b5012d3440000, 0x36b111032d3440000, 0x32d4c1032d3440000, 0x1a9b146052d3440000, 0x2e7615052d3440000, 0x1757445012d3440000, 0x2d7a55012d3440000, 0x24ad0b012d3440000, 0x1759234012d3440000, 0x16e9214032d3440000, 0x16c3907052d3440000, 0x343608132d3440000, 0x1a0ac48112d3440000, 0x1448c4a112d3440000, 0x1a50235012d3440000, 0x1267558012d3440000, 0x1742e85052d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 134], checked_leaf (checkRow_sound (codes := [0x12902c6842d3440000, 0x16e1595042d3440000, 0x2dc8b1042d3440000, 0x1651034442d3440000, 0x1a9aa3a042d3440000, 0x16e681b042d3440000, 0x1287404642d3440000, 0x100ad52242d3440000, 0x101b435042d3440000, 0x1ad681b042d3440000, 0x1a03547442d3440000, 0x1303407142d3440000, 0x1603446142d3440000, 0x1a50c40542d3440000, 0x16c0408d42d3440000, 0x1063404e42d3440000, 0x1307444442d3440000, 0x17036a6242d3440000, 0x16006a8c42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a51042832d3440000, 0x16e1295032d3440000, 0x176b015032d3440000, 0x1651204432d3440000, 0x135b152032d3440000, 0x12da103032d3440000, 0x1759214032d3440000, 0x1a89254432d3440000, 0x1a8b153032d3440000, 0x101b445032d3440000, 0x160b615032d3440000, 0x1a8315b032d3440000, 0x2dd202132d3440000, 0x105b052132d3440000, 0x174a040532d3440000, 0x1a50215032d3440000, 0x12d2055032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 261], checked_leaf (checkRow_sound (codes := [0x6b2d1018832d3440000, 0x434cd6c4032d3440001, 0x2a36b111032d3440000, 0x5daea0c5032d3440000, 0x2329d109432d3440000, 0x6221b6c5032d3440000, 0x63699285032d3440000, 0x6bad9214032d3440000, 0x5224350b032d3440000, 0x53a1b205432d3440000, 0x6b6e9214032d3440000, 0x22343551032d3440000, 0x63ac2258132d3440000, 0x43683058132d3440000, 0x5906b01a132d3440000, 0x53a50255032d3440000, 0x4b289a15432d3440000, 0x23743685032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266], checked_children (n := 0) [row181, row182, row183, row184, row185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 131], checked_leaf (checkRow_sound (codes := [0x1609417022d3440000, 0x126a51a046d3440000, 0x1669507012d3440000, 0x24d610426d3440000, 0x1a4a552046d3440000, 0x2ea61b026d3440000, 0x175a0c3026d3440000, 0x2ea61b026d3440000, 0x2cb088426d3440000, 0x134a552046d3440000, 0x1a4a51a046d3440000, 0x26a550446d3440000, 0x129b843026d3440000, 0x2c9853022d3440000, 0x25a217022d3440000, 0x26a653026d3440000, 0x126a552046d3440000, 0x125d484446d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 133], checked_leaf (checkRow_sound (codes := [0x126a518056d3440000, 0x1669503032d3440000, 0x1645818456d3440000, 0x1640503056d3440000, 0x2ea615056d3440000, 0x175a0c5016d3440000, 0x2cd215432d3440000, 0x2d8a08432d3440000, 0x134a558016d3440000, 0x1a4a518056d3440000, 0x26a551016d3440000, 0x1203550446d3440000, 0x24b08a116d3440000, 0x1a0a0c8116d3440000, 0x144b416142d3440000, 0x26a655016d3440000, 0x253284446d3440000, 0x126a558016d3440000, 0x16600d5016d3440000, 0x1449508456d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a59415016d3440000, 0x13588ca016d3440000, 0x259485016d3440000, 0x1749614016d3440000, 0x24aa91016d3440000, 0x160d655016d3440000, 0x1a582d5016d3440000, 0x1640aeb016d3440000, 0x185a215016d3440000, 0x2c9415016d3440000, 0x2ca853016d3440000, 0x128a853016d3440000, 0x160b018116d3440000, 0x128a218116d3440000, 0x160b2c2116d3440000, 0x17682ab016d3440000, 0x17082d5016d3440000, 0x17402ab016d3440000, 0x12882ab016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 137], checked_leaf (checkRow_sound (codes := [0x1609415032d3440000, 0x126a558016d3440000, 0x24d604416d3440000, 0x1a4a558016d3440000, 0x24a551016d3440000, 0x1ac110a446d3440000, 0x134a518056d3440000, 0x126a508456d3440000, 0x166c503056d3440000, 0x129b845016d3440000, 0x25a215032d3440000, 0x25a848432d3440000, 0x24b082156d3440000, 0x144b418132d3440000, 0x144a0c0556d3440000, 0x26a615056d3440000, 0x253a95056d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 138], checked_leaf (checkRow_sound (codes := [0x26b615016d3440000, 0x175a215016d3440000, 0x2dd295016d3440000, 0x2cb044416d3440000, 0x24a853016d3440000, 0x1a50ad3016d3440000, 0x1ad9614016d3440000, 0x16e90d4016d3440000, 0x2c9284416d3440000, 0x2caa83016d3440000, 0x101a255016d3440000, 0x16c8295016d3440000, 0x160b0d5016d3440000, 0x1602aeb016d3440000, 0x2cb042116d3440000, 0x1a0a242116d3440000, 0x1448252116d3440000, 0x25b040516d3440000, 0x26b295016d3440000, 0x1a522ab016d3440000, 0x126aa98016d3440000, 0x125d428416d3440000, 0x16c02a3016d3440000, 0x120b423016d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259], checked_leaf (checkRow_sound (codes := [0x1b609417022d3440000, 0x2726a51a046d3440000, 0x26219551016d3440000, 0x4624d610426d3440000, 0x27a4a552046d3440000, 0x662ea61b026d3440000, 0x6775a0c3026d3440000, 0x662ea61b026d3440000, 0x662cb088426d3440000, 0x2734a552046d3440000, 0x27a4a51a046d3440000, 0x2626a550446d3440000, 0x1729b843026d3440000, 0x622c845b022d3440000, 0x1a25a217022d3440000, 0x6626a653026d3440000, 0x2726a552046d3440000, 0x2725d484446d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268], checked_children (n := 0) [row174, row175, row176, row177, row178, row179] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 131], checked_leaf (checkRow_sound (codes := [0x16414d7022d3440000, 0x1653057022d3440000, 0x160b087022d3440000, 0x2570d1022d3440000, 0x2532b1022d3440000, 0x16510c0c22d3440000, 0x1a8d4c7022d3440000, 0x2e74cb022d3440000, 0x2cb646422d3440000, 0x1ad90c6022d3440000, 0x16cd0c0c22d3440000, 0x2c7283022d3440000, 0x253447022d3440000, 0x1689046422d3440000, 0x16e2347022d3440000, 0x16e0246422d3440000, 0x170b088c22d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 137], checked_leaf (checkRow_sound (codes := [0x12d1088832d3440000, 0x2d2a51032d3440000, 0x12da0a1032d3440000, 0x160b085032d3440000, 0x253285032d3440000, 0x12d06a1032d3440000, 0x253445032d3440000, 0x1689044432d3440000, 0x105a608132d3440000, 0x160b040532d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 138], checked_leaf (checkRow_sound (codes := [0x12d1046812d3440000, 0x36b131012d3440000, 0x1aea235012d3440000, 0x12da107012d3440000, 0x1a0b6b5012d3440000, 0x2e7655012d3440000, 0x1a50d5b012d3440000, 0x2dd13b012d3440000, 0x25b2c4c12d3440000, 0x16c7055012d3440000, 0x160b635012d3440000, 0x1a6ae08112d3440000, 0x1069446112d3440000, 0x16c1050d12d3440000, 0x126b538012d3440000, 0x120ae85012d3440000, 0x1448a88c12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 140], checked_leaf (checkRow_sound (codes := [0x1609435012d3440000, 0x258685032d3440000, 0x259585012d3440000, 0x12d1507012d3440000, 0x1a516b5012d3440000, 0x2ea655032d3440000, 0x1a50a9b032d3440000, 0x3596b5012d3440000, 0x1a89557012d3440000, 0x2c9855012d3440000, 0x25a235012d3440000, 0x128a81b032d3440000, 0x1a6b088132d3440000, 0x1b59206112d3440000, 0x126b938012d3440000, 0x120b415032d3440000, 0x1059507012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273], checked_children (n := 0) [row169, row170, row171, row172] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 131], checked_leaf (checkRow_sound (codes := [0x12dd232022d3440000, 0x1aeb283022d3440000, 0x1ae9683022d3440000, 0x1287453022d3440000, 0x128d233422d3440000, 0x1667683022d3440000, 0x1a57252022d3440000, 0x12d120a422d3440000, 0x2576c3022d3440000, 0x1657603022d3440000, 0x25328b022d3440000, 0x1ae1653022d3440000, 0x144d233422d3440000, 0x1ac7252022d3440000, 0x1667683022d3440000, 0x128b250422d3440000, 0x12d7443022d3440000, 0x2c305b022d3440000, 0x1b0b6c3022d3440000, 0x1adc233022d3440000, 0x1a5c2c8422d3440000, 0x17032eb022d3440000, 0x12e0253022d3440000, 0x130a253022d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 137], checked_leaf (checkRow_sound (codes := [0x25b2c6812d3440000, 0x1aab2b1012d3440000, 0x329751012d3440000, 0x16656e1012d3440000, 0x1287455012d3440000, 0x168d13b012d3440000, 0x1a57254012d3440000, 0x12d0d0b012d3440000, 0x1467355012d3440000, 0x1667685012d3440000, 0x12d7445012d3440000, 0x1b0b6c5012d3440000, 0x358e82142d3440000, 0x160aec8112d3440000, 0x25b256112d3440000, 0x12d9938012d3440000, 0x128ae85012d3440000, 0x185ab4b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 138], checked_leaf (checkRow_sound (codes := [0x2cb2b2842d3440000, 0x1a2b0b1442d3440000, 0x32ba11442d3440000, 0x32ba91042d3440000, 0x12e5303442d3440000, 0x2c7295442d3440000, 0x1657415042d3440000, 0x2c3445442d3440000, 0x2cc569442d3440000, 0x145c99b042d3440000, 0x1ac7294042d3440000, 0x1a87a95042d3440000, 0x128b284442d3440000, 0x2d7414242d3440000, 0x12822d4242d3440000, 0x2d9832142d3440000, 0x16c0ec2142d3440000, 0x185ac03142d3440000, 0x5b04a542d3440000, 0x184b404642d3440000, 0x2caea2242d3440000, 0x16e22ad042d3440000, 0x16c0429442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 140], checked_leaf (checkRow_sound (codes := [0x128a2b5012d3440000, 0x1a89ab5012d3440000, 0x166b435012d3440000, 0x1a592b4012d3440000, 0x12d0857012d3440000, 0x25b635012d3440000, 0x165b035012d3440000, 0x259455012d3440000, 0x25caeb012d3440000, 0x14699d5012d3440000, 0x1ac92b4012d3440000, 0x166b435012d3440000, 0x128aa87012d3440000, 0x12da235012d3440000, 0x2c82d5012d3440000, 0x358aeb012d3440000, 0x359446112d3440000, 0x1651646112d3440000, 0x160b646112d3440000, 0x2cb427012d3440000, 0x128b427012d3440000, 0x1709755012d3440000, 0x12502ab012d3440000, 0x12882ab012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274], checked_children (n := 0) [row164, row165, row166, row167] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 131], checked_leaf (checkRow_sound (codes := [0x14520d6228d3440000, 0x1409aa6218d3440000, 0x144a096228d3440000, 0x14520d6228d3440000, 0x14626d6228d3440000, 0x14086d0628d3440000, 0x2e749b028d3440000, 0x2e749b028d3440000, 0x2c7610428d3440000, 0x2cb616428d3440000, 0x17066d2228d3440000, 0x16032a0c18d3440000, 0x253417028d3440000, 0x1689016428d3440000, 0x160c2d0ca8d3440000, 0x1708227418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 134], checked_leaf (checkRow_sound (codes := [0x14094ba218d3440000, 0x1409694218d3440000, 0x1465696218d3440000, 0x1405017618d3440000, 0x144a0b4218d3440000, 0x1467a94218d3440000, 0x1409516218d3440000, 0x1458014e18d3440000, 0x2d7a94448d3440000, 0x2e8546458d3440000, 0x25a506448d3440000, 0x252d4a458d3440000, 0x160acd2148d3440000, 0x16810c0558d3440000, 0x1688c44458d3440000, 0x1680614c58d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 138], checked_leaf (checkRow_sound (codes := [0x141803aa18d3440000, 0x14506b4218d3440000, 0x14096b4218d3440000, 0x14656b2218d3440000, 0x146b116218d3440000, 0x2e74d5018d3440000, 0x2d7a95018d3440000, 0x2c7604418d3440000, 0x2d8d03418d3440000, 0x2ccd43418d3440000, 0x1706694258d3440000, 0x168393a218d3440000, 0x1603102c58d3440000, 0x160b4b5018d3440000, 0x1688556448d3440000, 0x1680c1a548d3440000, 0x1688cd2148d3440000, 0x16810d0548d3440000, 0x168810acc8d3440000, 0x1680654c18d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 140], checked_leaf (checkRow_sound (codes := [0x14414b4218d3440000, 0x14506b4218d3440000, 0x14636b4218d3440000, 0x140851a238d3440000, 0x1408507618d3440000, 0x2ea4d5038d3440000, 0x2ea4d5038d3440000, 0x2cb084438d3440000, 0x2d8a06418d3440000, 0x2d8b4a438d3440000, 0x17036b4218d3440000, 0x168391a238d3440000, 0x1683106448d3440000, 0x25a0b5018d3440000, 0x25a846418d3440000, 0x252a5a438d3440000, 0x1701416548d3440000, 0x160a6c6118d3440000, 0x160150a638d3440000, 0x1688254438d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 146], checked_leaf (checkRow_sound (codes := [0x1448032a98d3440000, 0x140d694218d3440000, 0x146c103618d3440000, 0x1461903618d3440000, 0x2c7694218d3440000, 0x14636b4218d3440000, 0x1409684618d3440000, 0x1408d03618d3440000, 0x2e64d5058d3440000, 0x2c7484448d3440000, 0x2cb4b4448d3440000, 0x2ccd6a448d3440000, 0x1707694218d3440000, 0x1609684418d3440000, 0x1608d03418d3440000, 0x25b4b4448d3440000, 0x252d5a448d3440000, 0x160aec2118d3440000, 0x1601033518d3440000, 0x160b280518d3440000, 0x170a11b018d3440000, 0x160a445418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289], checked_children (n := 0) [row158, row159, row160, row161, row162] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 259], checked_leaf (checkRow_sound (codes := [0x3d350647422d3440001, 0x6764c6d1022d3440001, 0x3da53287022d3440001, 0x572e664a022d3440000, 0x476666d1022d3440000, 0x1765730b022d3440000, 0x662566d9022d3440000, 0x67757419022d3440000, 0x662670d9422d3440000, 0x67ae14cb022d3440000, 0x6b7590c6022d3440000, 0x57ac664a022d3440000, 0x6ba500c7022d3440000, 0x6badc0c7022d3440000, 0x47a660d9422d3440000, 0x572e00cb022d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 262], checked_leaf (checkRow_sound (codes := [0x69a53686842d3440000, 0x3b2e3634042d3440001, 0x67ae3685042d3440001, 0x2935a556042d3440000, 0x65664661442d3440000, 0x57a86755042d3440000, 0x57a86755042d3440000, 0x172d0d09442d3440000, 0x65686b1b042d3440001, 0x5500ad1a242d3440000, 0x65050e9b042d3440000, 0x65a50e99442d3440000, 0x2728ae94242d3440000, 0x2720ae942c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 265], checked_leaf (checkRow_sound (codes := [0x69a53650832d3440000, 0x3b2e3644032d3440001, 0x5d763605032d3440000, 0x2935a62a032d3440000, 0x5d30a645432d3440000, 0x1da6b285032d3440000, 0x1bae12a1032d3440000, 0x6b7590c4032d3440000, 0x2da8b0ab032d3440000, 0x68269690132d3440000, 0x4b449488132d3440000, 0x4c25b0ca132d3440000, 0x6ba500c5032d3440000, 0x2b2d98a8032d3440000, 0x1528154b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 266], checked_leaf (checkRow_sound (codes := [0x6ba51046812d3440000, 0x5d6e12b5012d3440000, 0x47769685012d3440001, 0x5d76b035012d3440000, 0x2935b156012d3440000, 0x662676c5012d3440000, 0x67757445012d3440000, 0x662672c5412d3440000, 0x5424ad0b012d3440000, 0x6b759234012d3440000, 0x27ad710b012d3440000, 0x262cad51012d3440000, 0x562cae08112d3440000, 0x5760cc48112d3440000, 0x4b449446112d3440000, 0x6ba50235012d3440000, 0x2775714a012d3440000, 0x276c0c55012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268], checked_leaf (checkRow_sound (codes := [0x476636c4032d3440000, 0x47663685032d3440000, 0x17659855032d3440000, 0x1764150b032d3440000, 0x662536c5032d3440000, 0x6775a0c5032d3440000, 0x662686c5432d3440000, 0x5424a88b032d3440000, 0x27acc54a032d3440000, 0x47743685032d3440000, 0x262ca551032d3440000, 0x2728a551032d3440000, 0x562cb088132d3440000, 0x676506c8132d3440000, 0x4744844a132d3440000, 0x6626a655032d3440000, 0x262cb485032d3440000, 0x2775854a032d3440000, 0x276c00d5032d3440000, 0x1705950b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273], checked_leaf (checkRow_sound (codes := [0x6b602206ac2d3440000, 0x47403ad4242d3440000, 0x2d64283a2c2d3440000, 0x27a0c62a2c2d3440000, 0x677066d4242d3440000, 0x1b64d8342c2d3440000, 0x662566d5042d3440000, 0x662670d5442d3440000, 0x67a610d5442d3440000, 0x677066d4242d3440000, 0x262cacaa242d3440000, 0x67650cd8142d3440000, 0x4b449486142d3440000, 0x4b448087542d3440000, 0x277570aa042d3440000, 0x277500ab042d3440000, 0x1744ae21442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274], checked_leaf (checkRow_sound (codes := [0x3c25b2c6812d3440001, 0x65aab2b1012d3440000, 0x6432b351012d3440000, 0x652e56e1012d3440000, 0x57a87355012d3440000, 0x47667685012d3440000, 0x662576c5012d3440000, 0x67657605012d3440000, 0x642dcb4b012d3440000, 0x2775710b012d3440000, 0x57ac7254012d3440000, 0x2728ad51012d3440000, 0x46358e88112d3440000, 0x67650ec8112d3440000, 0x4c25b256112d3440000, 0x2b2d9938012d3440000, 0x262cae85012d3440000, 0x65a8ab4b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289], checked_leaf (checkRow_sound (codes := [0x6b443006ac2d3440000, 0x2d40283b2c2d3440000, 0x2b7486a6042d3440000, 0x27a8c6aa242d3440000, 0x1b40d8352c2d3440000, 0x17408eaa242d3440000, 0x662c6655442d3440000, 0x662e74d5042d3440000, 0x442d8d11442d3440000, 0x67ae14d5042d3440000, 0x27608caa2c2d3440000, 0x26258caa2c2d3440000, 0x6b601487142d3440000, 0x4b601087542d3440000, 0x16250eaa242d3440000, 0x15601157442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517], checked_children (n := 0) [row149, row150, row151, row152, row153, row154, row155, row156] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 259], checked_leaf (checkRow_sound (codes := [0x5da510c7422d3440001, 0x4d2d9056422d3440001, 0x676414d1022d3440000, 0x17a172d1022d3440000, 0x6b6e90c6022d3440000, 0x46257350422d3440000, 0x57a570ca022d3440000, 0x5774664a022d3440000, 0x476666d1022d3440000, 0x67767283022d3440000, 0x562c7058422d3440000, 0x17b03459022d3440000, 0x6bad0246422d3440000, 0x1bad22c7022d3440000, 0x5730a0cb022d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 261], checked_leaf (checkRow_sound (codes := [0x1929128a832d3440000, 0x6b65d0c4032d3440001, 0x4d2d9054432d3440001, 0x2bacb0a8032d3440000, 0x2d6898ab032d3440000, 0x4d2d9054432d3440000, 0x2b6414a1032d3440000, 0x2d86a62b032d3440000, 0x1db032ab032d3440000, 0x69a09682132d3440000, 0x6b701640532d3440000, 0x4b6c9888132d3440000, 0x29a0b02a432d3440000, 0x2b64b8a8032d3440000, 0x1b680729032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 262], checked_leaf (checkRow_sound (codes := [0x592e1056812d3440000, 0x6b66b234012d3440001, 0x67641685012d3440000, 0x2bacb146012d3440000, 0x57a57285012d3440000, 0x5925d2b4012d3440000, 0x577472c4012d3440000, 0x2b641507012d3440000, 0x67857445012d3440000, 0x542cad0b012d3440000, 0x59a8b206112d3440000, 0x6760ae58112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 266], checked_leaf (checkRow_sound (codes := [0x19291456842d3440000, 0x6b65c634042d3440001, 0x4d2d82b4442d3440001, 0x57ae0685042d3440000, 0x2baca546042d3440000, 0x652e4661442d3440000, 0x17417755042d3440000, 0x57a86755042d3440000, 0x172e2d09442d3440000, 0x6545681b042d3440000, 0x65686b4a442d3440000, 0x5528ad1a242d3440000, 0x65440e9b042d3440000, 0x55688f4a442d3440000, 0x55a88ce9442d3440000, 0x2744610a642d3440000, 0x262cae94242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268], checked_leaf (checkRow_sound (codes := [0x17a19685032d3440000, 0x4766a685032d3440000, 0x4624d604432d3440000, 0x57ac86c4032d3440000, 0x2624a551032d3440000, 0x17a53551032d3440000, 0x473536c4032d3440000, 0x47663685032d3440000, 0x1774350b032d3440000, 0x67769415032d3440000, 0x562c82c4432d3440000, 0x542ca81b032d3440000, 0x162d3608132d3440000, 0x462c82c0532d3440000, 0x67688658132d3440000, 0x57a082c4432d3440000, 0x2728b485032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273], checked_leaf (checkRow_sound (codes := [0x1b611606842d3440000, 0x4d64b434442d3440001, 0x2626872a2c2d3440000, 0x662566542c2d3440000, 0x4d64b434442d3440000, 0x2624acaa2c2d3440000, 0x562c7054442d3440000, 0x6634d0d5442d3440000, 0x17448e8a142d3440000, 0x4b6c9886142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274], checked_leaf (checkRow_sound (codes := [0x1c25b2c6812d3440001, 0x65aab2b1012d3440000, 0x64329751012d3440000, 0x656656e1012d3440000, 0x47287455012d3440000, 0x276e710b012d3440000, 0x57a57254012d3440000, 0x272d0d0b012d3440000, 0x57467355012d3440000, 0x47667685012d3440000, 0x672d7445012d3440000, 0x67b0b6c5012d3440000, 0x58369606112d3440000, 0x6760aec8112d3440000, 0x4c25b256112d3440000, 0x2b2d9938012d3440000, 0x2728ae85012d3440000, 0x6585ab4b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289], checked_leaf (checkRow_sound (codes := [0x1b419406a42d3440000, 0x4d40b434642d3440000, 0x674094d4242d3440000, 0x454654d6242d3440000, 0x262ea72a242d3440000, 0x662c66d4242d3440000, 0x5d40b434642d3440000, 0x674666d4242d3440000, 0x2b4094a6242d3440000, 0x262d8caa242d3440000, 0x677066d4242d3440000, 0x17702eaa242d3440000, 0x46257454442d3440000, 0x44258d03442d3440000, 0x6635d4d5042d3440000, 0x6b701606542d3440000, 0x67688cca142d3440000, 0x6b681887142d3440000, 0x2770a0ab042d3440000, 0x1b680727042d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521], checked_children (n := 0) [row140, row141, row142, row143, row144, row145, row146, row147] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 259], checked_leaf (checkRow_sound (codes := [0x65a09457012d3440000, 0x2da8b157012d3440000, 0x2b669507012d3440000, 0x1c2594b1022d3440000, 0x23ad3146052d3440000, 0x622536c7022d3440000, 0x6365a607022d3440000, 0x1a2cd217422d3440000, 0x6225868b022d3440000, 0x2d46b13b012d3440000, 0x23ad3146052d3440000, 0x43743687022d3440000, 0x632da447022d3440000, 0x162c9853022d3440000, 0x1a25a217022d3440000, 0x2ba8a147012d3440000, 0x552e5256012d3440000, 0x2768c255012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 261], checked_leaf (checkRow_sound (codes := [0x2b6eb142032d3440000, 0x2b669503032d3440000, 0x1dad40cb032d3440000, 0x2b2d1108432d3440000, 0x622536c5032d3440000, 0x6365a605032d3440000, 0x1a2cd215432d3440000, 0x542d8a08432d3440000, 0x2375310b032d3440000, 0x23ad314a032d3440000, 0x2a2e9140432d3440000, 0x2328a551032d3440000, 0x53a8a448132d3440000, 0x53aca608132d3440000, 0x1bb59210132d3440000, 0x2ba8a143032d3440000, 0x222cb485032d3440000, 0x552e5252032d3440000, 0x292c0254432d3440000, 0x1b059503032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 262], checked_leaf (checkRow_sound (codes := [0x65a0a233442d3440000, 0x2da8aab3042d3440000, 0x1d68c8bb042d3440000, 0x23ad2a3a042d3440000, 0x2b2d0846442d3440000, 0x6345a434242d3440000, 0x630506d4242d3440000, 0x552d0806642d3440000, 0x632da435042d3440000, 0x15b5429d042d3440000, 0x5425a846442d3440000, 0x15a0a843442d3440000, 0x53350457142d3440000, 0x53a8a407142d3440000, 0x6360a6c6142d3440000, 0x2328b4a6242d3440000, 0x27751aa2242d3440000, 0x556e0806642d3440000, 0x2360a0a9442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 265], checked_leaf (checkRow_sound (codes := [0x65a09453032d3440000, 0x236e310b032d3440000, 0x1c259485032d3440000, 0x23ad314a032d3440000, 0x2a2dd140432d3440000, 0x1b2d1503032d3440000, 0x2ba59542032d3440000, 0x43743685032d3440000, 0x2b35b108432d3440000, 0x632da445032d3440000, 0x1a25a215032d3440000, 0x5425a848432d3440000, 0x522ea608132d3440000, 0x1b05b018132d3440000, 0x6360a6c8132d3440000, 0x2928a153032d3440000, 0x2328b485032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266], checked_leaf (checkRow_sound (codes := [0x622c32b5442d3440000, 0x6365a435042d3440000, 0x1a2cd0b5442d3440000, 0x622ca445442d3440000, 0x542d8846442d3440000, 0x15ae8843442d3440000, 0x2d46a9d3042d3440000, 0x23ad2a3a042d3440000, 0x2da8aab3042d3440000, 0x2d28aab8442d3440000, 0x622da434242d3440000, 0x17281a94242d3440000, 0x1b05a0b4242d3440000, 0x5505a806642d3440000, 0x52358456142d3440000, 0x53aca446142d3440000, 0x1bb59086142d3440000, 0x5385a407142d3440000, 0x2baca832242d3440000, 0x222cb4a6242d3440000, 0x552e52b2042d3440000, 0x276e1aa3042d3440000, 0x292c02a6442d3440000, 0x15688843442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273], checked_leaf (checkRow_sound (codes := [0x1b609435012d3440000, 0x1d6096b5012d3440000, 0x1c259585012d3440000, 0x1b2d1507012d3440000, 0x19a516b5012d3440000, 0x1a2cd235412d3440000, 0x15a6a85b012d3440000, 0x1bacb234012d3440000, 0x1da89557012d3440000, 0x162c9855012d3440000, 0x1a25a235012d3440000, 0x15a8885b012d3440000, 0x19ae9606112d3440000, 0x1bb59206112d3440000, 0x152e523a012d3440000, 0x1520a85b012d3440000, 0x1b059507012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274], checked_leaf (checkRow_sound (codes := [0x4328a2b5012d3440000, 0x53a89ab5012d3440000, 0x4366b435012d3440000, 0x53a592b4012d3440000, 0x232d0857012d3440000, 0x6225b635012d3440000, 0x6365b035012d3440000, 0x62259455012d3440000, 0x6225caeb012d3440000, 0x534699d5012d3440000, 0x53ac92b4012d3440000, 0x4366b435012d3440000, 0x2328aa87012d3440000, 0x632da235012d3440000, 0x622c82d5012d3440000, 0x62358aeb012d3440000, 0x43a882c6112d3440000, 0x63651646112d3440000, 0x6360b646112d3440000, 0x222cb427012d3440000, 0x2328b427012d3440000, 0x33709755012d3440001, 0x232502ab012d3440000, 0x232882ab012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289], checked_leaf (checkRow_sound (codes := [0x658416b2242d3440000, 0x1d4506b4242d3440000, 0x2b46d532242d3440000, 0x23409556242d3440000, 0x1b459916242d3440000, 0x622c32b5442d3440000, 0x1a2cd0b5442d3440000, 0x622ca605442d3440000, 0x542d8a06442d3440000, 0x142e8b43442d3440000, 0x637036b4242d3440000, 0x2370253c24ad3440000, 0x2b683106448d3440000, 0x1a25a0b5042d3440000, 0x5425a846442d3440000, 0x64352a5a448d3440000, 0x4b701416548d3440000, 0x6360a6c6142d3440000, 0x2b60150664ad3440000, 0x2768c254448d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524], checked_children (n := 0) [row131, row132, row133, row134, row135, row136, row137, row138] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 259], checked_leaf (checkRow_sound (codes := [0x5d6414d7022d3440001, 0x1d653057022d3440001, 0x6b60b087022d3440000, 0x562570d1022d3440000, 0x1c2532b1022d3440000, 0x6b6510c0c22d3440000, 0x6ba8d4c7022d3440000, 0x662e74cb022d3440000, 0x6a2cb646422d3440000, 0x6bad90c6022d3440000, 0x6b6cd0c0c22d3440000, 0x662c7283022d3440000, 0x1a253447022d3440000, 0x6b689046422d3440000, 0x1b6e2347022d3440000, 0x6b6e0246422d3440000, 0x6b70b088c22d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 265], checked_leaf (checkRow_sound (codes := [0x6b2d1088832d3440000, 0x2c2d2a51032d3440000, 0x2b2da0a1032d3440000, 0x6b60b085032d3440000, 0x1c253285032d3440000, 0x1b2d06a1032d3440000, 0x1a253445032d3440000, 0x6b689044432d3440000, 0x1b05a608132d3440000, 0x4b60b040532d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266], checked_leaf (checkRow_sound (codes := [0x6b2d1046812d3440000, 0x2a36b131012d3440000, 0x5daea235012d3440000, 0x2b2da107012d3440000, 0x69a0b6b5012d3440000, 0x662e7655012d3440000, 0x65a50d5b012d3440000, 0x2c2dd13b012d3440000, 0x5c25b2c4c12d3440000, 0x676c7055012d3440000, 0x6b60b635012d3440000, 0x57a6ae08112d3440000, 0x4b069446112d3440000, 0x696c1050d12d3440000, 0x2b26b538012d3440000, 0x2720ae85012d3440000, 0x55448a88c12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268], checked_leaf (checkRow_sound (codes := [0x1b609435012d3440000, 0x56258685032d3440000, 0x1c259585012d3440000, 0x1b2d1507012d3440000, 0x19a516b5012d3440000, 0x662ea655032d3440000, 0x65a50a9b032d3440000, 0x1c3596b5012d3440000, 0x1da89557012d3440000, 0x162c9855012d3440000, 0x1a25a235012d3440000, 0x5528a81b032d3440000, 0x57a6b088132d3440000, 0x1bb59206112d3440000, 0x1b26b938012d3440000, 0x2720b415032d3440000, 0x1b059507012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289], checked_leaf (checkRow_sound (codes := [0x654086d6242d3440000, 0x4d4522b4242d3440000, 0x2a2db0a6242d3440000, 0x2a2db0a6242d3440000, 0x6b44a0b4242d3440000, 0x1d4522b4242d3440000, 0x6b458084e42d3440000, 0x1a2d86a6242d3440000, 0x662e74d5042d3440000, 0x662e74d5042d3440000, 0x6a2cb634442d3440000, 0x65ac0d43442d3440000, 0x4b608084ec2d3440000, 0x1ba506262c2d3440000, 0x1a253435042d3440000, 0x6b689034442d3440000, 0x45608d03442d3440000, 0x4d60b8d6142d3440000, 0x4b60b030542d3440000, 0x6b681042d42d3440000, 0x6b70b084c42d3440000, 0x1a2506a6242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529], checked_children (n := 0) [row125, row126, row127, row128, row129] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 1) [row124, row130, row139, row148, row157, row163, row168, row173, row180, row186, row191, row194, row196] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262, 131], checked_leaf (checkRow_sound (codes := [0x125d296022d3440000, 0x134a652026d3440000, 0x1350508438d3440000, 0x185b053022d3440000, 0x105a0c7022d3440000, 0x1748652026d3440000, 0x16e8503056d3440000, 0x1608688426d3440000, 0x1749616022d3440000, 0x105a0c3026d3440000, 0x165a218426d3440000, 0x1a5b252022d3440000, 0x18d4343056d3440000, 0x105a540438d3440000, 0x1ac9542032d3440000, 0x184b088426d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262, 133], checked_leaf (checkRow_sound (codes := [0x1603202856d3440000, 0x125d294032d3440000, 0x134a654016d3440000, 0x132b21a032d3440000, 0x1a2b2c2032d3440000, 0x10c1550446d3440000, 0x105a0c5032d3440000, 0x1748654016d3440000, 0x1b4b503032d3440000, 0x168310a446d3440000, 0x1749614032d3440000, 0x105a0c5016d3440000, 0x1b58853032d3440000, 0x1682858438d3440000, 0x184b210132d3440000, 0x184b088116d3440000, 0x129084a438d3440000, 0x1290254446d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262], checked_children (n := 0) [row120, row121] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 131], checked_leaf (checkRow_sound (codes := [0x16ec0c7022d3440000, 0x126aec2022d3440000, 0x195c0cb032d3440000, 0x1351108432d3440000, 0x18516c3022d3440000, 0x1a58e52022d3440000, 0x1749433022d3440000, 0x175a217022d3440000, 0x165a238422d3440000, 0x18d4347052d3440000, 0x18db2c6022d3440000, 0x25b2c0422d3440000, 0x1adb103032d3440000, 0x1a58e98022d3440000, 0x18c943b022d3440000, 0x1b54299032d3440000, 0x105b140432d3440000, 0x135b142032d3440000, 0x1a81653022d3440000, 0x299a85032d3440000, 0x1059503032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 133], checked_leaf (checkRow_sound (codes := [0x12d1018832d3440000, 0x16ec0c5032d3440000, 0x126aec4012d3440000, 0x136b118032d3440000, 0x195c0c7052d3440000, 0x1a58d58012d3440000, 0x18516c5012d3440000, 0x1a58e54012d3440000, 0x1749435012d3440000, 0x34aa83032d3440000, 0x175a215032d3440000, 0x1a8883b012d3440000, 0x18d434b032d3440000, 0x18db2c4032d3440000, 0x24b511032d3440000, 0x1b1950b032d3440000, 0x106b210132d3440000, 0x21b608132d3440000, 0x144b018132d3440000, 0x1a81655012d3440000, 0x170b519032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 134], checked_leaf (checkRow_sound (codes := [0x130b442832d3440000, 0x126b614032d3440000, 0x1a4a8ca032d3440000, 0x1251444432d3440000, 0x1a58ac2032d3440000, 0x1a59294032d3440000, 0x1ac9415032d3440000, 0x1b4a853032d3440000, 0x165a244432d3440000, 0x1a88853032d3440000, 0x1a594c4032d3440000, 0x18c9455032d3440000, 0x1b5881b032d3440000, 0x171886b032d3440000, 0x104b282132d3440000, 0x1651642132d3440000, 0x1688240532d3440000, 0x16cc242132d3440000, 0x1849604432d3440000, 0x1ac8a1a032d3440000, 0x1819ad5032d3440000, 0x144b628432d3440000, 0x1b0b623032d3440000, 0x1b0362b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 137], checked_leaf (checkRow_sound (codes := [0x12d1016842d3440000, 0x16ec0b5042d3440000, 0x126ae94042d3440000, 0x136b116042d3440000, 0x195c0d7042d3440000, 0x1351106442d3440000, 0x1a58d52042d3440000, 0x1658102c42d3440000, 0x18d433b042d3440000, 0x1b5b116042d3440000, 0x100b516242d3440000, 0x17081066c2d3440000, 0x1b111562c2d3440000, 0x1a58e94042d3440000, 0x18d9835442d3440000, 0x1b4a833442d3440000, 0x1b54297042d3440000, 0x131a83d442d3440000, 0x26a017142d3440000, 0x21b606142d3440000, 0x144b016142d3440000, 0x16c1030542d3440000, 0x25a106642d3440000, 0x1650102e42d3440000, 0x1a81517042d3440000, 0x16102c4c42d3440000, 0x170b517042d3440000, 0x144b634442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 261], checked_leaf (checkRow_sound (codes := [0x3b2d1018832d3440000, 0x3db5a0c5032d3440000, 0x32569741432d3440000, 0x2b36b118032d3440000, 0x3db5a0c5032d3440000, 0x238e9558032d3440000, 0x3b851615032d3440000, 0x338db254032d3440000, 0x334ed445032d3440000, 0x3434aa83032d3440000, 0x3b75a215032d3440000, 0x33b0885b032d3440000, 0x3db5a0c5032d3440000, 0x338db2c4032d3440000, 0x2a24b511032d3440000, 0x23b1950b032d3440000, 0x3b06b210132d3440000, 0x3221b608132d3440000, 0x3b44b018132d3440000, 0x33a81655032d3440000, 0x2b70b519032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266], checked_children (n := 0) [row114, row115, row116, row117, row118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 131], checked_leaf (checkRow_sound (codes := [0x1858c1b022d3440000, 0x10542c7012d3440000, 0x176b146012d3440000, 0x2d50d1032d3440000, 0x1a43558032d3440000, 0x12d5489032d3440000, 0x175310b032d3440000, 0x243551032d3440000, 0x1858d51012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 134], checked_leaf (checkRow_sound (codes := [0x18580d5032d3440000, 0x1a4aa52032d3440000, 0x2ca8d1032d3440000, 0x1a4aac2032d3440000, 0x2c8ac0432d3440000, 0x174b4c4032d3440000, 0x1021653032d3440000, 0x174429b032d3440000, 0x2e86d5032d3440000, 0x1284258432d3440000, 0x16e14c5032d3440000, 0x12ea455032d3440000, 0x24541b032d3440000, 0x2c5058432d3440000, 0x1ac42d3032d3440000, 0x2c90d0132d3440000, 0x1058458132d3440000, 0x10406d8132d3440000, 0x1858a83032d3440000, 0x25aa91032d3440000, 0x17414ab032d3440000, 0x170a62b032d3440000, 0x104a0ab032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 138], checked_leaf (checkRow_sound (codes := [0x1803635442d3440000, 0x1a2b2b2042d3440000, 0x12ea435042d3440000, 0x254447442d3440000, 0x1a2b0d6042d3440000, 0x1ae05d5042d3440000, 0x2c5446442d3440000, 0x1ac5442c42d3440000, 0x1752857042d3440000, 0x2d2a07442d3440000, 0x2d2a07442d3440000, 0x2caa06442d3440000, 0x172b486242d3440000, 0x1420687642d3440000, 0x100559a242d3440000, 0x102a0d6242d3440000, 0x12841d0642d3440000, 0x144b086142d3440000, 0x165a407142d3440000, 0x104a0d6142d3440000, 0x1a805d1142d3440000, 0x1856a83042d3440000, 0x1445290c42d3440000, 0x1a2b432242d3440000, 0x16014a0e42d3440000, 0x13050d7442d3440000, 0x170a5ab042d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 259], checked_leaf (checkRow_sound (codes := [0x17858c1b022d3440000, 0x1d05a0c7022d3440000, 0x333436c6022d3440000, 0x1c2d50d1032d3440000, 0x23a43558032d3440000, 0x1d2d5489032d3440000, 0x2375310b032d3440000, 0x22243551032d3440000, 0x23469551032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268], checked_children (n := 0) [row109, row110, row111, row112] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 131], checked_leaf (checkRow_sound (codes := [0x12e8e1a022d3440000, 0x174ae83022d3440000, 0x105ac53022d3440000, 0x1748e52022d3440000, 0x16e8d03052d3440000, 0x1609508432d3440000, 0x18116c7022d3440000, 0x105a233022d3440000, 0x29528b032d3440000, 0x1a842c3032d3440000, 0x171b10b032d3440000, 0x1669683022d3440000, 0x1acb20a422d3440000, 0x16c9433022d3440000, 0x1ad42c3032d3440000, 0x1ac5252032d3440000, 0x184b038422d3440000, 0x1054253032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 133], checked_leaf (checkRow_sound (codes := [0x1288e82842d3440000, 0x1758e94042d3440000, 0x1aa9ac2032d3440000, 0x12d0d51012d3440000, 0x1748e54012d3440000, 0x1b09553032d3440000, 0x18116c5032d3440000, 0x105a235012d3440000, 0x2c2a8b032d3440000, 0x1a842c7012d3440000, 0x171b107052d3440000, 0x243551032d3440000, 0x1ac350b032d3440000, 0x184b038112d3440000, 0x16cd042132d3440000, 0x1ac5256012d3440000, 0x16502b5012d3440000, 0x1451943032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 134], checked_leaf (checkRow_sound (codes := [0x1289418832d3440000, 0x17594c4032d3440000, 0x1358a98032d3440000, 0x174b415032d3440000, 0x12d0a83032d3440000, 0x105a295032d3440000, 0x1749294032d3440000, 0x34aa91032d3440000, 0x1759415032d3440000, 0x1609444432d3440000, 0x105a215032d3440000, 0x1a88ad3032d3440000, 0x1a982d5032d3440000, 0x16c9415032d3440000, 0x24a853032d3440000, 0x12e286b032d3440000, 0x184b042132d3440000, 0x144a242132d3440000, 0x1688240532d3440000, 0x184b044432d3440000, 0x16502a3032d3440000, 0x170b623032d3440000, 0x1441628432d3440000, 0x104342b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 137], checked_leaf (checkRow_sound (codes := [0x1288e88812d3440000, 0x1758ec4012d3440000, 0x1aa9ac6012d3440000, 0x174ae85012d3440000, 0x1651140c12d3440000, 0x105ac55012d3440000, 0x1748e05412d3440000, 0x34ad51012d3440000, 0x1758d0b012d3440000, 0x1689108c12d3440000, 0x1a5b234012d3440000, 0x1b59507012d3440000, 0x1b5b107012d3440000, 0x16c9435012d3440000, 0x24a83b012d3440000, 0x1ad42c7012d3440000, 0x106b038112d3440000, 0x144a238112d3440000, 0x16cd046112d3440000, 0x13552c6012d3440000, 0x1458a08c12d3440000, 0x170b635012d3440000, 0x1451947012d3440000, 0x1054257012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 138], checked_leaf (checkRow_sound (codes := [0x1287418842d3440000, 0x17574c4042d3440000, 0x1aad616042d3440000, 0x1b57415042d3440000, 0x1650a02c42d3440000, 0x1811635442d3440000, 0x105a195042d3440000, 0x252847442d3440000, 0x1a9c1d5042d3440000, 0x1a02858c42d3440000, 0x171a857042d3440000, 0x2d2a07442d3440000, 0x29aa07442d3440000, 0x1acb054442d3440000, 0x1a9a1d5042d3440000, 0x100a9d2242d3440000, 0x1a0a183142d3440000, 0x144a1c2142d3440000, 0x16881c0542d3440000, 0x1a0a184642d3440000, 0x1650802e42d3440000, 0x170b5a3042d3440000, 0x14415a8442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 140], checked_leaf (checkRow_sound (codes := [0x1747855012d3440000, 0x134b634012d3440000, 0x174a857012d3440000, 0x1a4aac6012d3440000, 0x1ac8a88c12d3440000, 0x180b635012d3440000, 0x12dd035012d3440000, 0x2c5457012d3440000, 0x2a9457012d3440000, 0x2552d8c12d3440000, 0x1758857012d3440000, 0x24aa87012d3440000, 0x24aa87012d3440000, 0x1aca857012d3440000, 0x12aa257012d3440000, 0x2441eb012d3440000, 0x12e41eb012d3440000, 0x145a246112d3440000, 0x10415d8112d3440000, 0x255457012d3440000, 0x1449428c12d3440000, 0x170b1ab012d3440000, 0x104a1ab012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 145], checked_leaf (checkRow_sound (codes := [0x1441416a42d3440000, 0x146ad1a242d3440000, 0x2d8d52242d3440000, 0x1458102e42d3440000, 0x2c8e942c2d3440000, 0x168cd52242d3440000, 0x1609506442d3440000, 0x1689102c42d3440000, 0x349a95442d3440000, 0x252a07442d3440000, 0x265297442d3440000, 0x252a5ac42d3440000, 0x140d516242d3440000, 0x16081066c2d3440000, 0x1a031562c2d3440000, 0x2d8833442d3440000, 0x1ad4297042d3440000, 0x166283d442d3440000, 0x1441017542d3440000, 0x16c1030542d3440000, 0x1451953042d3440000, 0x1441634442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261], checked_leaf (checkRow_sound (codes := [0x3928b282832d3440000, 0x3db0b215432d3440000, 0x35aab2c2032d3440000, 0x23a61551032d3440000, 0x3371b254032d3440000, 0x2366350b032d3440000, 0x338116c5032d3440000, 0x3329ba05032d3440000, 0x322c2a8b032d3440000, 0x3368434b032d3440000, 0x3b66b214032d3440000, 0x22243551032d3440000, 0x23ac350b032d3440000, 0x38359282132d3440000, 0x3b6cd042132d3440000, 0x35ac521a032d3440000, 0x32252a8b032d3440000, 0x2b451943032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265], checked_leaf (checkRow_sound (codes := [0x4728ae82842d3440000, 0x5734ae94042d3440001, 0x27a4ad52042d3440000, 0x4326af05442d3440001, 0x232c1550c42d3440000, 0x53618f05442d3440000, 0x27a58d1a042d3440000, 0x23353107442d3440000, 0x23a19556042d3440000, 0x23ac3150c42d3440000, 0x2bb5a116242d3440000, 0x23003556242d3440000, 0x23011556242d3440000, 0x63615057442d3440000, 0x422c283d442d3440000, 0x33368355442d3440000, 0x33453446142d3440000, 0x430422ba142d3440000, 0x57acb282142d3440000, 0x2b749516042d3440000, 0x23443284c42d3440000, 0x233032b5442d3440000, 0x27b09153442d3440000, 0x23b41157442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268], checked_leaf (checkRow_sound (codes := [0x57446215442d3440000, 0x47457a95042d3440000, 0x27686b53042d3440000, 0x276e6a1a042d3440000, 0x2b688842c42d3440000, 0x4780d615442d3440000, 0x67441595042d3440000, 0x65a855d3042d3440000, 0x3234d445442d3440000, 0x43a842d8c42d3440000, 0x29b4a817442d3440000, 0x2636aa83042d3440000, 0x2236aa07442d3440000, 0x27b58843442d3440000, 0x676ca195042d3440000, 0x442d41c3442d3440000, 0x437641e9442d3440000, 0x39458316142d3440000, 0x474515c2142d3440000, 0x274595a2242d3440000, 0x29459422c42d3440000, 0x2745d5a2242d3440000, 0x234581a9442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274], checked_children (n := 0) [row98, row99, row100, row101, row102, row103, row104, row105, row106, row107] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 131], checked_leaf (checkRow_sound (codes := [0x135d616022d3440000, 0x1acae83022d3440000, 0x1a59417022d3440000, 0x1758d58012d3440000, 0x1acad51012d3440000, 0x1a59417022d3440000, 0x1ad86c6022d3440000, 0x1aca551032d3440000, 0x355611032d3440000, 0x1a58d58012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 138], checked_leaf (checkRow_sound (codes := [0x1059446812d3440000, 0x1357a54012d3440000, 0x1b4aac6012d3440000, 0x1b4aac6012d3440000, 0x120aa88c12d3440000, 0x1a8b635012d3440000, 0x1ad9634012d3440000, 0x176a235012d3440000, 0x1b442d7012d3440000, 0x1b442d7012d3440000, 0x2c52d8c12d3440000, 0x1ad9634012d3440000, 0x1b4a857012d3440000, 0x1b4a857012d3440000, 0x1acaa87012d3440000, 0x1ac7ac4012d3440000, 0x1a4a1d5012d3440000, 0x17441eb012d3440000, 0x17441eb012d3440000, 0x1059606112d3440000, 0x25b046112d3440000, 0x2c95d8112d3440000, 0x1358ac6012d3440000, 0x1448ac0c12d3440000, 0x2cd427012d3440000, 0x1601628c12d3440000, 0x1b0b1ab012d3440000, 0x1b0b1ab012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 140], checked_leaf (checkRow_sound (codes := [0x1ac7015442d3440000, 0x1756a83042d3440000, 0x2e6a91042d3440000, 0x2e6a91042d3440000, 0x2d8a52c42d3440000, 0x1752857042d3440000, 0x2e2a87042d3440000, 0x2e2a87042d3440000, 0x2d8a56442d3440000, 0x141b606142d3440000, 0x146ab56242d3440000, 0x1442ac0c42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276], checked_children (n := 0) [row94, row95, row96] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 131], checked_leaf (checkRow_sound (codes := [0x1690f52228d3440000, 0x155c21a238d3440000, 0x1683908438d3440000, 0x18dae83028d3440000, 0x1742e52028d3440000, 0x165a216428d3440000, 0x16e2d03058d3440000, 0x1603508438d3440000, 0x165c416228d3440000, 0x25a432228d3440000, 0x16e4416258d3440000, 0x145a0b0628d3440000, 0x144a016628d3440000, 0x1a5a6c2028d3440000, 0x1663683028d3440000, 0x1663688428d3440000, 0x18d5832258d3440000, 0x146a41a228d3440000, 0x146a01a628d3440000, 0x1054298438d3440000, 0x1ac4652038d3440000, 0x184a438428d3440000, 0x145c503038d3440000, 0x14442894b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 133], checked_leaf (checkRow_sound (codes := [0x160a418838d3440000, 0x1690f54218d3440000, 0x155c216258d3440000, 0x162d688438d3440000, 0x14a1688438d3440000, 0x1742e54018d3440000, 0x165a214438d3440000, 0x1603508438d3440000, 0x165c414238d3440000, 0x25a434218d3440000, 0x16e441a238d3440000, 0x16c2a80638d3440000, 0x144a014638d3440000, 0x1a5a6c4018d3440000, 0x243550438d3440000, 0x299558438d3440000, 0x184a438118d3440000, 0x144a418138d3440000, 0x1688018538d3440000, 0x1054296448d3440000, 0x1ac4656018d3440000, 0x298a88438d3440000, 0x144b508438d3440000, 0x1758a0a0b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 134], checked_leaf (checkRow_sound (codes := [0x160a0c6818d3440000, 0x131b0d4038d3440000, 0x1683054438d3440000, 0x175c858438d3440000, 0x14d084a438d3440000, 0x18db415038d3440000, 0x1743294038d3440000, 0x16e281b038d3440000, 0x2c2ac0438d3440000, 0x1603444438d3440000, 0x25a414238d3440000, 0x145a084638d3440000, 0x144280a638d3440000, 0x18d581a238d3440000, 0x170280a638d3440000, 0x1760803618d3440000, 0x184a442138d3440000, 0x16c0088538d3440000, 0x1608083538d3440000, 0x184a444438d3440000, 0x12902a8438d3440000, 0x14588414b8d3440000, 0x17502a10b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 137], checked_leaf (checkRow_sound (codes := [0x160a416848d3440000, 0x1690f14258d3440000, 0x155c256218d3440000, 0x1683906448d3440000, 0x166ad0a448d3440000, 0x1650502c48d3440000, 0x18dae85018d3440000, 0x1742e14058d3440000, 0x165a234418d3440000, 0x16e2d0b018d3440000, 0x1603506448d3440000, 0x1688508c18d3440000, 0x1a5a516048d3440000, 0x1663685018d3440000, 0x1743506448d3440000, 0x18d583a218d3440000, 0x146a414258d3440000, 0x1442a806c8d3440000, 0x146a014658d3440000, 0x184a432148d3440000, 0x144a416148d3440000, 0x16c00b0548d3440000, 0x1688016548d3440000, 0x10542c6418d3440000, 0x1ac4666018d3440000, 0x1458888c18d3440000, 0x14442874c8d3440000, 0x16cd9060c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 138], checked_leaf (checkRow_sound (codes := [0x160a0c6818d3440000, 0x1857a94218d3440000, 0x168c846418d3440000, 0x1a56ac2018d3440000, 0x1650818c18d3440000, 0x25b4b4218d3440000, 0x1601594218d3440000, 0x17540ba218d3440000, 0x145a184618d3440000, 0x1ac09d2218d3440000, 0x16c0802e18d3440000, 0x1a5b614018d3440000, 0x2cb284418d3440000, 0x1b1a847418d3440000, 0x2eaa97018d3440000, 0x18815d4218d3440000, 0x146a0d4218d3440000, 0x1a909dc218d3440000, 0x21b446118d3440000, 0x144a0c6118d3440000, 0x16c0188518d3440000, 0x168c183118d3440000, 0x1a01615418d3440000, 0x315457018d3440000, 0x16102a8c18d3440000, 0x145c817018d3440000, 0x1b035ab018d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 140], checked_leaf (checkRow_sound (codes := [0x18560d5018d3440000, 0x1717294048d3440000, 0x169c857018d3440000, 0x160a846418d3440000, 0x1682842c48d3440000, 0x1a1b434218d3440000, 0x1663434218d3440000, 0x16ea0b4218d3440000, 0x1450584658d3440000, 0x16c5406618d3440000, 0x1444282e18d3440000, 0x1b52a96048d3440000, 0x161b465018d3440000, 0x24aa86418d3440000, 0x29aac6448d3440000, 0x1aac1d2218d3440000, 0x145c0d4218d3440000, 0x170418a618d3440000, 0x1464183618d3440000, 0x14421ca118d3440000, 0x144a0c6118d3440000, 0x145058a548d3440000, 0x18510b4448d3440000, 0x295446448d3440000, 0x1454442c48d3440000, 0x145c846448d3440000, 0x14541c14c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 145], checked_leaf (checkRow_sound (codes := [0x160a446818d3440000, 0x169c2b4218d3440000, 0x1620607418d3440000, 0x1650508c18d3440000, 0x181ac55018d3440000, 0x165a0b4448d3440000, 0x1603506448d3440000, 0x1688502c48d3440000, 0x25a6b4218d3440000, 0x16e443a218d3440000, 0x144a034618d3440000, 0x16c0810e18d3440000, 0x1663684448d3440000, 0x299556448d3440000, 0x146a454218d3440000, 0x1444046698d3440000, 0x1760811618d3440000, 0x144a446118d3440000, 0x1688046518d3440000, 0x16080b1518d3440000, 0x145c507018d3440000, 0x1452a07418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 146], checked_leaf (checkRow_sound (codes := [0x140a216a18d3440000, 0x1687a94218d3440000, 0x1757415018d3440000, 0x2d6ac2218d3440000, 0x1450842e18d3440000, 0x1856295018d3440000, 0x1747294018d3440000, 0x16e681b018d3440000, 0x160a846418d3440000, 0x1688842c18d3440000, 0x1a1b434218d3440000, 0x25a194218d3440000, 0x1414287298d3440000, 0x1ac5416218d3440000, 0x1602808e98d3440000, 0x131a847418d3440000, 0x21aa87018d3440000, 0x1a5b444418d3440000, 0x1a52847418d3440000, 0x1a81594218d3440000, 0x1ad5416218d3440000, 0x2d29dc218d3440000, 0x184a1c2118d3440000, 0x160a183118d3440000, 0x16cc216118d3440000, 0x16c0188518d3440000, 0x1ac5296018d3440000, 0x184a1c4418d3440000, 0x12c01a3418d3440000, 0x1458842c18d3440000, 0x254296218d3440000, 0x2035aa218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 148], checked_leaf (checkRow_sound (codes := [0x141a256818d3440000, 0x18d70d4048d3440000, 0x175684a448d3440000, 0x150b446418d3440000, 0x150b442c18d3440000, 0x1ad7415018d3440000, 0x1716a1a048d3440000, 0x296ac0448d3440000, 0x169c866448d3440000, 0x1692868c48d3440000, 0x16e20b4248d3440000, 0x2d2194248d3440000, 0x1695406648d3440000, 0x162c232298d3440000, 0x1604088e98d3440000, 0x1ad3634018d3440000, 0x21aa86448d3440000, 0x171b064448d3440000, 0x2caac6418d3440000, 0x176a194218d3440000, 0x14154086c8d3440000, 0x162c262298d3440000, 0x1604188698d3440000, 0x18521c2148d3440000, 0x1600217518d3440000, 0x1600589518d3440000, 0x1aa30ba048d3440000, 0x18521c4448d3440000, 0x2c5446418d3440000, 0x1464442c48d3440000, 0x17550560c8d3440000, 0x160a1a14c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 161], checked_leaf (checkRow_sound (codes := [0x2ea616258d3440000, 0x285086658d3440000, 0x352106658d3440000, 0x2ea106658d3440000, 0x2d2d42258d3440000, 0x26a518c58d3440000, 0x2e2f15058d3440000, 0x2c5086458d3440000, 0x26d546458d3440000, 0x2c2d40458d3440000, 0x263546458d3440000, 0x34b568458d3440000, 0x26c4b5458d3440000, 0x2cd634458d3440000, 0x2c5486458d3440000, 0x2c2a86458d3440000, 0x2e54c6458d3440000, 0x358b58458d3440000, 0x2ca604458d3440000, 0x243506458d3440000, 0x253546458d3440000, 0x299546458d3440000, 0x25a214458d3440000, 0x2c2838458d3440000, 0x2c54c6458d3440000, 0x298ab8458d3440000, 0x251616458d3440000, 0x2c14b8458d3440000, 0x3594c6458d3440000, 0x34a6b8458d3440000, 0x2515460d8d3440000, 0x20b5460d8d3440000, 0x2c54460d8d3440000, 0x288ab80d8d3440000, 0x2ca8460d8d3440000, 0x2582b40d8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261], checked_leaf (checkRow_sound (codes := [0x3b60a418838d3440000, 0x67690f54218d3440000, 0x1555c216258d3440000, 0x3562d688438d3440000, 0x354a1688438d3440000, 0x57a52ec4018d3440000, 0x3d65a214438d3440000, 0x2b603508438d3440000, 0x3b65c414238d3440000, 0x6625a434218d3440000, 0x356e441a238d3440000, 0x356c2a80638d3440000, 0x3b44a014638d3440000, 0x67a5a6c4018d3440000, 0x28243550438d3440000, 0x2c299558438d3440000, 0x5784a438118d3440000, 0x3b44a418138d3440000, 0x3b688018538d3440000, 0x3b84a214438d3440000, 0x55a546c6018d3440000, 0x34298a88438d3440000, 0x2b44b508438d3440000, 0x35758a0a0b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265], checked_leaf (checkRow_sound (codes := [0x3b411446a18d3440000, 0x39b506b4218d3440000, 0x1555c256218d3440000, 0x6550a687018d3440000, 0x35a2a656018d3440000, 0x2b452108e18d3440000, 0x178dae85018d3440000, 0x3b74a634018d3440000, 0x3d65a234418d3440000, 0x27752d0b018d3440000, 0x29a88507418d3440000, 0x2b688508c18d3440000, 0x3bac3634018d3440000, 0x29b43507418d3440000, 0x19a99907418d3440000, 0x158d583a218d3440000, 0x15445446298d3440000, 0x15b10aba218d3440000, 0x55ad4686218d3440000, 0x5706a438118d3440000, 0x1b459446118d3440000, 0x5760a431118d3440000, 0x3b6cc446118d3440000, 0x550542c6418d3440000, 0x553546c6018d3440000, 0x55458888c18d3440000, 0x54254456218d3440000, 0x15b02a57418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268], checked_leaf (checkRow_sound (codes := [0x178560d5018d3440000, 0x33a1b634018d3440000, 0x23a1aac6018d3440000, 0x2b60a846418d3440000, 0x1b60c818c18d3440000, 0x33a1b434218d3440000, 0x33663434218d3440000, 0x1572a0d6218d3440000, 0x63422287298d3440000, 0x356c5406618d3440000, 0x15444282e18d3440000, 0x2331a847418d3440000, 0x2221aa87018d3440000, 0x2824aa86418d3440000, 0x23a52847418d3440000, 0x55aac1d2218d3440000, 0x1542a0c6298d3440000, 0x5570418a618d3440000, 0x15a855d2218d3440000, 0x322c3446118d3440000, 0x1b44a0c6118d3440000, 0x5360218b118d3440000, 0x35821633418d3440000, 0x322c4447418d3440000, 0x2384a428c18d3440000, 0x15455017418d3440000, 0x2220a5aa218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273], checked_leaf (checkRow_sound (codes := [0x3b60a446818d3440000, 0x3969c2b4218d3440000, 0x3422a656298d3440000, 0x2b650508c18d3440000, 0x6635a6e5018d3440000, 0x1c215607418d3440000, 0x2c2ea557018d3440000, 0x1c2c3558c18d3440000, 0x3c25a6b4218d3440000, 0x356e443a218d3440000, 0x3b44a034618d3440000, 0x556c0810e18d3440000, 0x29a4a507418d3440000, 0x19643907418d3440000, 0x6746a454218d3440000, 0x55444046698d3440000, 0x15a82aba218d3440000, 0x3b44a446118d3440000, 0x3b688046518d3440000, 0x576080b1518d3440000, 0x2b45c507018d3440000, 0x15452a07418d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290], checked_children (n := 0) [row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91, row92] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 262], checked_leaf (checkRow_sound (codes := [0x5725d296014d3440006, 0x5734a652034d3440001, 0x67250688434d3440000, 0x6785b053014d3440000, 0x3d05a0c7014d3440000, 0x57748652034d3440000, 0x276e850303ad3440000, 0x57608688434d3440000, 0x3b749616014d3440000, 0x6705a0c3034d3440000, 0x6765a218434d3440000, 0x67a5b252014d3440000, 0x67b5a0c3034d3440000, 0x578486c0434d3440000, 0x4734b843414d3440000, 0x6784b088434d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266], checked_leaf (checkRow_sound (codes := [0x3d26a0c7414d3440000, 0x5726aec2014d3440001, 0x3d6e80d7014d3440000, 0x67250e88414d3440000, 0x678516c3014d3440000, 0x57a58e52014d3440000, 0x67749433014d3440000, 0x3b75a217014d3440000, 0x6765a238414d3440000, 0x3db5a0c7014d3440000, 0x334cd207414d3440000, 0x662c9650414d3440000, 0x67b5b283014d3440000, 0x57a58e98014d3440000, 0x638c943b014d3440000, 0x67b5a299014d3440000, 0x57848ec0414d3440000, 0x4734ac43414d3440000, 0x67a81653014d3440000, 0x53819abb014d3440001, 0x57359853014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 268], checked_leaf (checkRow_sound (codes := [0x17858c1b014d3440000, 0x2d0542c7012d3440000, 0x2b76b146012d3440000, 0x162dd0d1014d3440000, 0x27a4ad58012d3440000, 0x192dd487014d3440000, 0x336d3307014d3440000, 0x262eb151012d3440000, 0x27858d51012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274], checked_leaf (checkRow_sound (codes := [0x67288e63414d3440000, 0x1766ae83014d3440001, 0x4705ac53014d3440000, 0x57668e52014d3440000, 0x57ac8e52014d3440000, 0x57ac8e50414d3440000, 0x338116c7014d3440000, 0x6705a233014d3440000, 0x63a982bb014d3440000, 0x67b0a2c3014d3440000, 0x3b66b216014d3440000, 0x67b5b283014d3440000, 0x67acb20a414d3440000, 0x676c9433014d3440000, 0x67b5a2c3014d3440000, 0x3b751617014d3440000, 0x6784b038414d3440000, 0x5705c253014d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276], checked_leaf (checkRow_sound (codes := [0x4335d616014d3440006, 0x17acae83014d3440000, 0x2d355447012d3440000, 0x27758d58012d3440000, 0x27acad51012d3440000, 0x1da59417014d3440000, 0x33ad86c6014d3440000, 0x236cc56101ad3440000, 0x2d855607012d3440000, 0x27a58d58012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290], checked_leaf (checkRow_sound (codes := [0x1731ae1a044d3440001, 0x1d75a216244d3440000, 0x67682e0a444d3440000, 0x178dae83044d3440000, 0x57742e52044d3440000, 0x3d65a216444d3440000, 0x276e2d0304ad3440000, 0x57602e88444d3440000, 0x3b65c416244d3440000, 0x6625a432244d3440000, 0x356e441624ad3440000, 0x6745a0b0644d3440000, 0x3b44a016644d3440000, 0x67a5a6c2044d3440000, 0x67663683044d3440000, 0x67663688444d3440000, 0x67b5a432244d3440000, 0x6746a41a244d3440000, 0x6746a01a644d3440000, 0x3b84a216444d3440000, 0x673406e3444d3440000, 0x6784a438444d3440000, 0x6746a603444d3440000, 0x1744c2894c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515], checked_children (n := 0) [row72, row73, row74, row75, row76, row77] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 259], checked_leaf (checkRow_sound (codes := [0x476cd616022d3440006, 0x6595131b032d3440000, 0x65541683032d3440000, 0x6785b053022d3440000, 0x3d05a0c7022d3440000, 0x3bacb216022d3440000, 0x2c34b143432d3440000, 0x2ba8b103032d3440000, 0x3ba5b216022d3440000, 0x3335b847022d3440000, 0x63b542cb032d3440000, 0x55a55252032d3440000, 0x656e5443032d3440000, 0x67a89453022d3440000, 0x2ba5b142032d3440000, 0x6385560b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 261], checked_leaf (checkRow_sound (codes := [0x39351052832d3440000, 0x572c9714032d3440006, 0x3d751295032d3440000, 0x35a2b21a032d3440000, 0x35a2b2c2032d3440000, 0x352aa283032d3440000, 0x3d05a0c5032d3440000, 0x3bacb214032d3440000, 0x2c2e951b032d3440000, 0x2ba89503032d3440000, 0x3ba5b214032d3440000, 0x3335b845032d3440000, 0x35b58853032d3440000, 0x33a8885b032d3440000, 0x3b84b210132d3440000, 0x39459602132d3440000, 0x35650853032d3440000, 0x23ac0355032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 265], checked_leaf (checkRow_sound (codes := [0x39351056812d3440000, 0x476cd634012d3440006, 0x65951357012d3440000, 0x2dae1147412d3440000, 0x65541687012d3440000, 0x35a2b2c6012d3440000, 0x6785b055012d3440000, 0x3dac9435012d3440000, 0x3bacb234012d3440000, 0x2bb4b507012d3440000, 0x2c34b147412d3440000, 0x2ba89507012d3440000, 0x45ac56c6012d3440000, 0x656e5447012d3440000, 0x35a4c85b012d3440000, 0x35b5885b012d3440000, 0x463596c0112d3440000, 0x39459606112d3440000, 0x67458258112d3440000, 0x67a89455012d3440000, 0x35b0aacb012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266], checked_leaf (checkRow_sound (codes := [0x39350296842d3440000, 0x659518d7042d3440000, 0x35a2b0d6042d3440000, 0x65951417042d3440000, 0x35a2b616042d3440000, 0x3b05d0b5442d3440000, 0x3305c2b5042d3440000, 0x35b4a817442d3440000, 0x63b542d7042d3440000, 0x33a0a847442d3440000, 0x55a55296042d3440000, 0x656e5417042d3440000, 0x35360a9a242d3440000, 0x35b40ac22c2d3440000, 0x3b84b086142d3440000, 0x3b651417142d3440000, 0x672c1403542d3440000, 0x67acb442142d3440000, 0x2385aa87042d3440000, 0x55745296042d3440000, 0x23661aa6242d3440000, 0x35b0aad3042d3440000, 0x35b08ac3442d3440000, 0x23709729442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268], checked_leaf (checkRow_sound (codes := [0x6784a215442d3440000, 0x3b46b8b5042d3440000, 0x2da8a8d7042d3440000, 0x2bad8a16042d3440000, 0x2ba8a817042d3440000, 0x3946b4b5042d3440000, 0x334612b5442d3440000, 0x35b54297042d3440000, 0x63b212c7442d3440000, 0x33a842d7042d3440000, 0x576cd614042d3440000, 0x67acc295042d3440001, 0x342d5843442d3440000, 0x35b542d3042d3440000, 0x35b54243442d3440000, 0x39451417142d3440000, 0x3945b016142d3440000, 0x674512c2142d3440000, 0x642ab296242d3440000, 0x35455296242d3440000, 0x23459726242d3440000, 0x35455ae2242d3440000, 0x2345c229442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273], checked_leaf (checkRow_sound (codes := [0x3b641446812d3440000, 0x5725d634012d3440006, 0x35aa96c6012d3440000, 0x352aa287012d3440000, 0x6786b055012d3440000, 0x3d05a235012d3440000, 0x2da89557012d3440000, 0x2ba8b107012d3440000, 0x3ba5b234012d3440000, 0x35b58857012d3440000, 0x55b542c7012d3440000, 0x34368a8b012d3440000, 0x35b4a85b012d3440000, 0x3b84b206112d3440000, 0x67acb448112d3440000, 0x2ba5b146012d3440000, 0x2634b551012d3440000, 0x35b0aa5b012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274], checked_leaf (checkRow_sound (codes := [0x662d10d0a42d3440000, 0x655514e6242d3440000, 0x3572b4c6042d3440000, 0x6550b616242d3440000, 0x342ab616242d3440000, 0x6634b0e5442d3440000, 0x3bacb0b4042d3440000, 0x2626a8c1442d3440000, 0x2c34aa17442d3440000, 0x2c26aa17442d3440000, 0x622e54462c2d3440000, 0x35b50a96242d3440000, 0x537458462c2d3440000, 0x656e5416242d3440000, 0x35760a982c2d3440000, 0x35b08ac22c2d3440000, 0x39459416142d3440000, 0x674582c2142d3440000, 0x6620d443542d3440000, 0x63855457042d3440000, 0x23a50327442d3440000, 0x35b08ac3442d3440000, 0x35b0aad3042d3440000, 0x23459829442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276], checked_leaf (checkRow_sound (codes := [0x3b859016842d3440000, 0x34b590d6042d3440001, 0x359590d6042d3440000, 0x35569616042d3440000, 0x35951417042d3440000, 0x67ad1294242d3440000, 0x3bacb0b4042d3440000, 0x2b4608872c2d3440000, 0x2b68ca16242d3440000, 0x2bad0a16242d3440000, 0x35aa90ba042d3440000, 0x62329456242d3440000, 0x356e4297042d3440000, 0x33705a462c2d3440000, 0x472dd294042d3440000, 0x65328297442d3440000, 0x34255853042d3440000, 0x35b54243442d3440000, 0x35b542d3042d3440000, 0x3b859086142d3440000, 0x39059416142d3440000, 0x67a582d2142d3440000, 0x2b2eaa16042d3440000, 0x2635aa91042d3440000, 0x63829447442d3440000, 0x23a81aa7042d3440000, 0x2765c2a2242d3440000, 0x2370ba29442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289], checked_leaf (checkRow_sound (codes := [0x3b60301684ad3440000, 0x3d75a434242d3440000, 0x65509696242d3440000, 0x2b761566448d3440000, 0x354a128644ad3440000, 0x67a5a294242d3440000, 0x3c25a434242d3440000, 0x2371055624ad3440000, 0x2b7021066c8d3440000, 0x6744068464ad3440000, 0x3b7494b4042d3440000, 0x65b55416448d3440000, 0x35682856448d3440000, 0x67a5b294042d3440000, 0x34252a8a448d3440000, 0x34298b4a44ad3440000, 0x3b84b086142d3440000, 0x6744c0c214ad3440000, 0x676880c054ad3440000, 0x2b05a506448d3440000, 0x2bac9516042d3440000, 0x2631b550448d3440000, 0x3546884a44ad3440000, 0x2765d8540c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290], checked_leaf (checkRow_sound (codes := [0x3b60a0c6842d3440000, 0x651510e62c2d3440000, 0x6550b417042d3440000, 0x35a2b296042d3440000, 0x3422b2962c2d3440000, 0x6635b4e5042d3440000, 0x3ba5b0b4042d3440000, 0x2c35aa97042d3440000, 0x29a88817442d3440000, 0x2c2eaa97042d3440000, 0x62265456242d3440000, 0x534658072c2d3440000, 0x33ac0ad6242d3440000, 0x652654162c2d3440000, 0x35b50ad2242d3440000, 0x35b0aad2242d3440000, 0x3904b416142d3440000, 0x67650283142d3440000, 0x6770c283142d3440000, 0x63845447442d3440000, 0x232c0327442d3440000, 0x2220baaa242d3440000, 0x2386b72b042d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518], checked_children (n := 0) [row61, row62, row63, row64, row65, row66, row67, row68, row69, row70] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 261], checked_leaf (checkRow_sound (codes := [0x57288e82842d3440000, 0x17758e94042d3440001, 0x35aa9ac2032d3440000, 0x272d0d51012d3440000, 0x57748e54012d3440000, 0x2db09553032d3440000, 0x338116c5032d3440000, 0x6705a235012d3440000, 0x322c2a8b032d3440000, 0x55a842c7012d3440000, 0x2371b107052d3440000, 0x22243551032d3440000, 0x23ac350b032d3440000, 0x5784b038112d3440000, 0x3b6cd042132d3440000, 0x55ac5256012d3440000, 0x276502b5012d3440000, 0x2b451943032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 262], checked_leaf (checkRow_sound (codes := [0x57289418832d3440000, 0x177594c4032d3440001, 0x27358a98032d3440000, 0x1774b415032d3440001, 0x272d0a83032d3440000, 0x4705a295032d3440000, 0x57749294032d3440000, 0x2634aa91032d3440000, 0x57759415032d3440000, 0x57609444432d3440000, 0x6705a215032d3440000, 0x65a88ad3032d3440000, 0x63a982d5032d3440000, 0x676c9415032d3440000, 0x5424a853032d3440000, 0x532e286b032d3440000, 0x5784b042132d3440000, 0x5744a242132d3440000, 0x57688240532d3440000, 0x6784b044432d3440000, 0x276502a3032d3440000, 0x2770b623032d3440000, 0x27441628432d3440000, 0x2304342b032d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289], checked_leaf (checkRow_sound (codes := [0x3b609416842d3440000, 0x4770ae94242d3440000, 0x27640d03442d3440000, 0x2b651102c42d3440000, 0x6625ae94242d3440000, 0x276e0d1a242d3440000, 0x2b441506642d3440000, 0x2b6c0102e42d3440000, 0x338116b5042d3440000, 0x6765a0b4448d3440000, 0x3b60a0b4448d3440000, 0x55688812c48d3440000, 0x67461694242d3440000, 0x2b4411066c2d3440000, 0x27760103642d3440000, 0x642e5697042d3440000, 0x64298aba448d3440000, 0x5744a232142d3440000, 0x3b608017542d3440000, 0x57688230542d3440000, 0x2b45c117042d3440000, 0x23453035442d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290], checked_leaf (checkRow_sound (codes := [0x3b40a216a42d3440000, 0x67687a94242d3440000, 0x17757415042d3440001, 0x262d6ac2242d3440000, 0x2b450842e42d3440000, 0x57856295042d3440000, 0x57747294042d3440000, 0x276e681b042d3440000, 0x2b60a846442d3440000, 0x2b688842c42d3440000, 0x33a1b434242d3440000, 0x6625a194242d3440000, 0x634142872c2d3440000, 0x55ac5416242d3440000, 0x53602808ec2d3440000, 0x2331a847442d3440000, 0x2221aa87042d3440000, 0x67a5b444442d3440000, 0x23a52847442d3440000, 0x67a81594242d3440000, 0x55ad5416242d3440000, 0x522d29dc242d3440000, 0x5784a1c2142d3440000, 0x5760a183142d3440000, 0x3b6cc216142d3440000, 0x576c0188542d3440000, 0x55ac5296042d3440000, 0x6784a1c4442d3440000, 0x272c01a3442d3440000, 0x55458842c42d3440000, 0x54254296242d3440000, 0x222035aa242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530], checked_children (n := 0) [row56, row57, row58, row59] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 259], checked_leaf (checkRow_sound (codes := [0x4335d616022d3440006, 0x17acae83022d3440000, 0x1da59417022d3440000, 0x27758d58012d3440000, 0x27acad51012d3440000, 0x1da59417022d3440000, 0x33ad86c6022d3440000, 0x23aca551032d3440000, 0x1c355611032d3440000, 0x27a58d58012d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290], checked_leaf (checkRow_sound (codes := [0x3341a256842d3440000, 0x178d70d4048d3440001, 0x2775684a448d3440000, 0x3550b446442d3440000, 0x1550b442c42d3440000, 0x17ad7415042d3440000, 0x27716a1a048d3440000, 0x26296ac0448d3440000, 0x2969c866448d3440000, 0x23692868c48d3440000, 0x3b6e20b4248d3440000, 0x662d2194248d3440000, 0x35695406648d3440000, 0x3562c2322c2d3440000, 0x53604088ec2d3440000, 0x33ad3634042d3440000, 0x2821aa86448d3440000, 0x6771b064448d3440000, 0x2c2caac6442d3440000, 0x1776a194242d3440000, 0x354154086c8d3440000, 0x3562c2622c2d3440000, 0x556041886c2d3440000, 0x578521c2148d3440000, 0x1b600217542d3440000, 0x53600589542d3440000, 0x35aa30ba048d3440000, 0x678521c4448d3440000, 0x342c5446442d3440000, 0x55464442c48d3440000, 0x357550560c8d3440000, 0x2760a1a14c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532], checked_children (n := 0) [row53, row54] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 1) [row52, row55, row60, row71, row78, row93, row97, row108, row113, row119, row122] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 131], checked_leaf (checkRow_sound (codes := [0x1682e02c2913440000, 0x160ac1842713440000, 0x16b120642313440000, 0xc5169702313440000, 0x1ab959802313440000, 0x16c82b642313440000, 0x1a9a688c2913440000, 0x12e768642313440000, 0x145a63042713440000, 0x16c9432c2313440000, 0x12ea1d242713440000, 0x163cd1a04313440000, 0x183ac4842313440000, 0x2cad02c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 133], checked_leaf (checkRow_sound (codes := [0x148ad8284913440000, 0x1682e04c1913440000, 0x14eb108c5313440000, 0x160ac1444713440000, 0x18cad3805313440000, 0xc5169503313440000, 0x16e6a82c4313440000, 0x1ab959404313440000, 0x170285644713440000, 0x1a9a684c4913440000, 0x1456502c4913440000, 0x175350843713440000, 0x145941213713440000, 0x2e8c1615313440000, 0x163cd1805313440000, 0x16021d443913440000, 0x2d915243713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 134], checked_leaf (checkRow_sound (codes := [0x188b43883313440000, 0x1683014c3913440000, 0x14ea84ac4313440000, 0x16b103444313440000, 0x18ca9ca03313440000, 0x16e6852c4313440000, 0x16c82b443313440000, 0x170283a44713440000, 0x16c9414c3313440000, 0x185681ac1913440000, 0x175285643913440000, 0x145941611713440000, 0x2d20b814713440000, 0x2ca0b053913440000, 0x183ac4444313440000, 0x16021a645913440000, 0x2d8ac643313440000, 0x2d0ac2c4313440000, 0x140aac644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 137], checked_leaf (checkRow_sound (codes := [0x148b18a81713440000, 0x14eb10ac4313440000, 0x160ac4441713440000, 0x16b120443313440000, 0x18cad3a04313440000, 0xcc1550c4313440000, 0x1456508c1913440000, 0x12e768443313440000, 0x175350644713440000, 0x1456842c4313440000, 0x12ea1d441713440000, 0x1452ac644713440000, 0x2e8c1a13313440000, 0x2e80d611713440000, 0x2d915641713440000, 0x2d8ab843313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 261], checked_leaf (checkRow_sound (codes := [0x1b48b98284713440000, 0x6b682e04c1913440000, 0x234eb108c5313440000, 0x5d60ac1444713440000, 0x238cad3805313440000, 0x38c5169503313440000, 0x456e6a82c4313440000, 0x3bab959404313440000, 0x4570285644713440000, 0x3b6ea604c1913440000, 0x2985650ac1913440000, 0x29752d5043913440000, 0x69858c1213b13440000, 0x582e8c1615313440000, 0x2763cd1805313440000, 0x296021d443913440000, 0x281cb55243913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266], checked_children (n := 0) [row45, row46, row47, row48, row49] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 131], checked_leaf (checkRow_sound (codes := [0x1ad2d8b02313440000, 0x12d2e8cc2313440000, 0x1b5ac1842713440000, 0x1ad323202713440000, 0x1b5a0c6c2313440000, 0x1ad3288c2313440000, 0x12ba68c42713440000, 0x184ac1842713440000, 0x166353204713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 138], checked_leaf (checkRow_sound (codes := [0xc0b4b501b13440000, 0x16e5418c1713440000, 0x1acacc401713440000, 0x16e163441713440000, 0x17042b843313440000, 0x16842b303313440000, 0x1ad3444c4313440000, 0x1452818c4713440000, 0x12bb46441713440000, 0x175a84643313440000, 0x16ea194c4313440000, 0x1454218c1713440000, 0x12d0e9446713440000, 0x145563843313440000, 0x105a21613313440000, 0x2c60ca11713440000, 0x2d063813313440000, 0x16668d801713440000, 0x185624441713440000, 0x1600ea644313440000, 0x1455442c4313440000, 0x2d8a9643913440000, 0x2d95a641913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 259], checked_leaf (checkRow_sound (codes := [0x43ad2d8b02313440000, 0x432d2e8cc2313440000, 0x3db5ac1842713440000, 0x3bad323202713440000, 0x1db5a0c6c2313440000, 0x33ad3288c2313440000, 0x472ba68c42713440000, 0x3d84ac1842713440000, 0x2b66353204713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268], checked_children (n := 0) [row41, row42, row43] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 131], checked_leaf (checkRow_sound (codes := [0x1b5211624713440000, 0x16c829642713440000, 0x168320642713440000, 0x143345302713440000, 0x2b069822713440000, 0x16c829642713440000, 0x173b28842713440000, 0x168a602c2713440000, 0x173a41a22713440000, 0x173a41a22713440000, 0x143d44062713440000, 0x169585621713440000, 0x1a9169622713440000, 0x1a8050665713440000, 0x2d0682e2713440000, 0x143161222713440000, 0x2bb05222713440000, 0x2da01662713440000, 0x163c51a04713440000, 0x183a0c842713440000, 0x105a11644713440000, 0x2ca502c4713440000, 0x12e56860c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 133], checked_leaf (checkRow_sound (codes := [0x168301883713440000, 0x1b5211823713440000, 0x16c829443713440000, 0x172968644713440000, 0x14d110a43713440000, 0x2b069424713440000, 0x16c829443713440000, 0x170350644713440000, 0x173a41425713440000, 0x16e441a23713440000, 0x168284063713440000, 0x169585223713440000, 0x1a9169423713440000, 0x1ad310644713440000, 0x1a9010a63713440000, 0x185829213713440000, 0x2d301614713440000, 0x12dd41614713440000, 0x163c51805713440000, 0x160225443713440000, 0x105a11843713440000, 0x2d910a43713440000, 0x1acb5080b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 134], checked_leaf (checkRow_sound (codes := [0x16880b881713440000, 0x150b4b821713440000, 0x168303444713440000, 0x172906645713440000, 0x14d085644713440000, 0x146a0b501713440000, 0x2b14c421713440000, 0x173b44444713440000, 0x168284644713440000, 0x168b014c1713440000, 0x143d40464713440000, 0x168280664713440000, 0x143161421713440000, 0x286a0361713440000, 0x29680a65713440000, 0x185829611713440000, 0x12d008654713440000, 0x2ca202d1713440000, 0x17314c444713440000, 0x12822a644713440000, 0x2c68510d713440000, 0x128b420cc713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 137], checked_leaf (checkRow_sound (codes := [0x168841883713440000, 0x16c82b441713440000, 0x168320443713440000, 0x172968843713440000, 0x16d050303713440000, 0x143345501713440000, 0x16c82b441713440000, 0x173b28444713440000, 0x170350843713440000, 0x168350303713440000, 0x1a8050a63713440000, 0x1ad310843713440000, 0x2bb05421713440000, 0x296a0161713440000, 0x2da01463713440000, 0x2d301813713440000, 0x12d00c053713440000, 0x12dd41813713440000, 0x12e56880b713440000, 0x12eb5080b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 138], checked_leaf (checkRow_sound (codes := [0x168c0b881713440000, 0x1b508b821713440000, 0x168903441713440000, 0x172903341713440000, 0x16d081701713440000, 0x173a0d421713440000, 0x16bc29421713440000, 0x143a20461713440000, 0x168620361713440000, 0x146680361713440000, 0x1a914b425713440000, 0x1a8083a61713440000, 0x129c83941713440000, 0x2d1414e1713440000, 0x1431a9421713440000, 0x1a800b561713440000, 0x29c80761713440000, 0x185809615713440000, 0x2d82b211713440000, 0x12d020651713440000, 0x128a202d1713440000, 0x163c8d801713440000, 0x183a24441713440000, 0x16022a644713440000, 0x105742301713440000, 0x2ca818c1713440000, 0x2d3020e9713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 140], checked_leaf (checkRow_sound (codes := [0x141a2b501713440000, 0x2834c423713440000, 0x175944443713440000, 0x170a83841713440000, 0x168a81701713440000, 0x14102b561713440000, 0x14600b561713440000, 0x145220561713440000, 0x168420661713440000, 0x170580361713440000, 0x1a8b4b421713440000, 0x28344463713440000, 0x1ad883841713440000, 0x2908586b713440000, 0x140d29421713440000, 0x2d80b421713440000, 0x2d500661713440000, 0x29428a63713440000, 0x105161611713440000, 0x2d80b811713440000, 0x2d060853713440000, 0x16628d803713440000, 0x185064443713440000, 0x16012a641713440000, 0x105a0a303713440000, 0x2d885843713440000, 0x2cb8210b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 145], checked_leaf (checkRow_sound (codes := [0x168304681713440000, 0x1b5213821713440000, 0x1a9543821713440000, 0x16d050701713440000, 0x16d050701713440000, 0x146a43501713440000, 0x2b06c421713440000, 0x2915c421713440000, 0x168a604c1713440000, 0x168350701713440000, 0x173a45421713440000, 0x173a45421713440000, 0x16ed43421713440000, 0x146681161713440000, 0x1a916b421713440000, 0x2d0684e1713440000, 0x2e210729713440000, 0x143161421713440000, 0x29b03421713440000, 0x2da03461713440000, 0x286a9129713440000, 0x185829611713440000, 0x2d303811713440000, 0x12dd43811713440000, 0x2ca210d1713440000, 0x163c55801713440000, 0x105a13841713440000, 0x105741501713440000, 0x2ca508c1713440000, 0x2c350701713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 146], checked_leaf (checkRow_sound (codes := [0x2d1432a1713440000, 0x6aa9821713440000, 0x6aa9821713440000, 0x1adca8301713440000, 0x1aeaa8301713440000, 0x2b141529713440000, 0x141dab421713440000, 0x2bda9421713440000, 0x5da8461713440000, 0x56a8329713440000, 0x2bb41421713440000, 0x29165421713440000, 0x1b5b41421713440000, 0x1852851a1713440000, 0x143da9421713440000, 0x141dab421713440000, 0x145928441713440000, 0x1456a8301713440000, 0x14112d421713440000, 0x175d41421713440000, 0x1452851a1713440000, 0x128765211713440000, 0x105765211713440000, 0x140b43311713440000, 0x144b05051713440000, 0x181b34541713440000, 0x1a8129501713440000, 0x12822ab01713440000, 0x185129501713440000, 0x14422ab01713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 161], checked_leaf (checkRow_sound (codes := [0x634e625713440000, 0x540b865713440000, 0x6a51825713440000, 0x2dc51625713440000, 0xea10665713440000, 0x36a51625713440000, 0x2e04b425713440000, 0x5c0b465713440000, 0x31d53225713440000, 0x6a51625713440000, 0x53b0465713440000, 0x2e351625713440000, 0x29d43225713440000, 0x2e143465713440000, 0x291ac225713440000, 0x568c225713440000, 0x2854b065713440000, 0x2e6a9225713440000, 0x181d53225713440000, 0x145654225713440000, 0x141b102c5713440000, 0x141950645713440000, 0x14484b545713440000, 0x1052ac645713440000, 0x14580b445713440000, 0x145681305713440000, 0x180b01655713440000, 0x10566c215713440000, 0x140a43315713440000, 0x144a60055713440000, 0x1461204cd713440000, 0x14091066d713440000, 0x185153305713440000, 0x10562c445713440000, 0x140b14645713440000, 0x14030d4c5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261], checked_leaf (checkRow_sound (codes := [0x6b68841684713440000, 0x2606355821713440000, 0x676cc29444713440000, 0x6572968644713440000, 0x274c150a44713440000, 0x562b069424713440000, 0x476bc29444713440000, 0x2b70350644713440000, 0x4743205561713440000, 0x4773a45421713440000, 0x1568684161713440000, 0x476ec45421713440000, 0x4733a69404713440000, 0x2bad310644713440000, 0x2729010a6c713440000, 0x5745621214713440000, 0x1a2d301614713440000, 0x1b2dd41614713440000, 0x27ab851a04713440000, 0x2775330444713440000, 0x5785829444713440000, 0x262d710a44713440000, 0x2b2eb5060c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265], checked_leaf (checkRow_sound (codes := [0x1948945681713440000, 0x4d6c82b441713440001, 0x6768860541713440000, 0x6572860741713440000, 0x174d190b01713440000, 0x4743345501713440000, 0x4d6c82b441713440000, 0x5773320541713440000, 0x2968850741713440000, 0x2768650b01713440000, 0x57ab320541713440000, 0x17a9710941713440000, 0x162bb05421713440000, 0x14296a0161713440000, 0x47aea45421713440000, 0x162d705811713440000, 0x5728644151713440000, 0x59acc45611713440000, 0x27aca50829713440000, 0x192d390629713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268], checked_leaf (checkRow_sound (codes := [0x4341a2b501713440000, 0x1830b4b421713440000, 0x2976883341713440000, 0x2b70a83841713440000, 0x1b68a81701713440000, 0x434102b561713440000, 0x1b4600b561713440000, 0x6345220561713440000, 0x5568420661713440000, 0x1570580361713440000, 0x19a8b4b421713440000, 0x29ae883341713440000, 0x2bad883841713440000, 0x2228285729713440000, 0x1740d29421713440000, 0x1a2d80b421713440000, 0x542d500661713440000, 0x142e540329713440000, 0x1905161611713440000, 0x1a2d80b811713440000, 0x522c300751713440000, 0x196688ba01713440000, 0x474606c444713440000, 0x296012a641713440000, 0x150542d301713440000, 0x1a2ca81701713440000, 0x222ca42129713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273], checked_leaf (checkRow_sound (codes := [0x6b68304681713440000, 0x2bb5213821713440000, 0x2da9543821713440000, 0x2b6d050701713440000, 0x2b6d050701713440000, 0x4b46a43501713440000, 0x562b06c421713440000, 0x1c2915c421713440000, 0x4b68a604c1713440000, 0x1b68350701713440000, 0x4773a45421713440000, 0x4773a45421713440000, 0x1b6ed43421713440000, 0x4546681161713440000, 0x19a916b421713440000, 0x582d0684e1713440000, 0x1a2e210729713440000, 0x6743161421713440000, 0x1a29b03421713440000, 0x4a2da03461713440000, 0x64286a9129713440000, 0x6985829611713440000, 0x1a2d303811713440000, 0x1b2dd43811713440000, 0x582ca210d1713440000, 0x2763c55801713440000, 0x2b05a13841713440000, 0x2705741501713440000, 0x2a2ca508c1713440000, 0x1a2c350701713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290], checked_children (n := 0) [row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 131], checked_leaf (checkRow_sound (codes := [0x1a940d624713440000, 0x2d2c5302713440000, 0x165829642713440000, 0x1352d0344713440000, 0x145310a43713440000, 0x175320342713440000, 0x175320a42713440000, 0x2ca50303713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 134], checked_leaf (checkRow_sound (codes := [0x16880d681713440000, 0x15d8d621713440000, 0x128344443713440000, 0x175885843713440000, 0x65085843713440000, 0x2d229503713440000, 0x1852a9823713440000, 0x135281943713440000, 0x141a85843713440000, 0x145305443713440000, 0x185549624713440000, 0x142a08664713440000, 0x181540a63713440000, 0x5465223713440000, 0x1560a63713440000, 0x148540a63713440000, 0x160a08853713440000, 0x145a08313713440000, 0x1a894a843713440000, 0x2894a303713440000, 0x2554510b713440000, 0x14594210b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 138], checked_leaf (checkRow_sound (codes := [0x16880c681713440000, 0x15d8d621713440000, 0x128744441713440000, 0x175685844713440000, 0x1650818c1713440000, 0x14500b529713440000, 0x185561621713440000, 0x1aaa29621713440000, 0x142a20661713440000, 0x12954066c713440000, 0x1a85402e1713440000, 0x5a8c621713440000, 0x2d144461713440000, 0x1a9a85644713440000, 0x35081761713440000, 0x545d224713440000, 0x32a0d621713440000, 0x29540a64713440000, 0x25a2c211713440000, 0x160a18851713440000, 0x145a18311713440000, 0x25aa9644713440000, 0x1a895a841713440000, 0x2895a301713440000, 0x2ca81701713440000, 0x1a015a14c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 140], checked_leaf (checkRow_sound (codes := [0x29629505713440000, 0x14568d821713440000, 0x129c84741713440000, 0x145884641713440000, 0x1452852c4713440000, 0x1aac621713440000, 0x169906541713440000, 0x1ad885641713440000, 0x175285701713440000, 0x2520c615713440000, 0x2caa9644713440000, 0x2ca85644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 146], checked_leaf (checkRow_sound (codes := [0x145941681713440000, 0x16ba9621713440000, 0x1856a9821713440000, 0x1686a8301713440000, 0x1688a82c1713440000, 0x140741529713440000, 0x1856a9821713440000, 0x1a86a9c21713440000, 0x28ca8661713440000, 0x1a80a82e1713440000, 0x180d41561713440000, 0x141565621713440000, 0x14a165621713440000, 0x32141761713440000, 0x2942d0e1713440000, 0x1aac621713440000, 0x8aac621713440000, 0x28aa8661713440000, 0x1b00a8329713440000, 0x551d221713440000, 0x32141761713440000, 0x16841d1a1713440000, 0x2511d211713440000, 0x145141711713440000, 0x14511d051713440000, 0x1a0b1a341713440000, 0x28529701713440000, 0x20b1aa41713440000, 0x2a129701713440000, 0x21a1ab01713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 148], checked_leaf (checkRow_sound (codes := [0x29944681713440000, 0x1718ac601713440000, 0x1718ac601713440000, 0x85928641713440000, 0x859282c1713440000, 0x175741501713440000, 0x1466a9821713440000, 0x1466a9821713440000, 0x1756a8301713440000, 0x140aa82e1713440000, 0x1462ac621713440000, 0x1462ac621713440000, 0x1752a8701713440000, 0x140aa8661713440000, 0x140b41711713440000, 0x142d29701713440000, 0x142d29701713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162], checked_leaf (checkRow_sound (codes := [0x14180c685713440000, 0x101744445713440000, 0x3088466d713440000, 0x50905645713440000, 0x1602818c5713440000, 0x29629505713440000, 0x131681945713440000, 0x141884645713440000, 0x141885645713440000, 0x1442852c5713440000, 0x17620b425713440000, 0x1aa229625713440000, 0x142060665713440000, 0x141420665713440000, 0x172229625713440000, 0x185580a65713440000, 0x171901545713440000, 0x1a9885645713440000, 0x171905445713440000, 0x1b5285305713440000, 0xa835225713440000, 0x29500a65713440000, 0x172229625713440000, 0x148418a65713440000, 0x2520c615713440000, 0x160058855713440000, 0x14500c655713440000, 0x145058315713440000, 0x2c281705713440000, 0x2c885645713440000, 0x2a10570d713440000, 0x2541d10d713440000, 0x1a554460d713440000, 0x14581a10d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259], checked_leaf (checkRow_sound (codes := [0x2da940d624713440000, 0x462d2c5302713440000, 0x3d65829642713440000, 0x27352d0344713440000, 0x47452e0a42713440000, 0x6775320342713440000, 0x6775320a42713440000, 0x6634a68302713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262], checked_leaf (checkRow_sound (codes := [0x396880d681713440000, 0x283588e629713440000, 0x64a8901741713440000, 0x2a3508466c713440000, 0x3555141701713440000, 0x678500e561713440000, 0x2970a8d621713440000, 0x2985081761713440000, 0x2b41a84644713440000, 0x2835081761713440000, 0x3585549624713440000, 0x4232b80761713440000, 0x3541540664713440000, 0x35b0561a21713440000, 0x358154086c713440000, 0x35b0540329713440000, 0x6760a20351713440000, 0x6786a20351713440000, 0x358554d844713440000, 0x3430564341713440000, 0x2360d42129713440000, 0x358654414c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274], checked_leaf (checkRow_sound (codes := [0x3945941681713440000, 0x3416ba9621713440000, 0x27856a9821713440000, 0x27686a8301713440000, 0x29688a82c1713440000, 0x4740741529713440000, 0x27856a9821713440000, 0x27a86a9c21713440000, 0x2828ca8661713440000, 0x29a80a82e1713440000, 0x4780d41561713440000, 0x3341565621713440000, 0x634a165621713440000, 0x4432141761713440000, 0x422942d0e1713440000, 0x2201aac621713440000, 0x2208aac621713440000, 0x2828aa8661713440000, 0x27b00a8329713440000, 0x540551d221713440000, 0x4432141761713440000, 0x436841d1a1713440000, 0x562511d211713440000, 0x3945141711713440000, 0x574511d051713440000, 0x27a0b1a341713440000, 0x3428529701713440000, 0x2620b1aa41713440000, 0x542a129701713440000, 0x2221a1ab01713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 276], checked_leaf (checkRow_sound (codes := [0x3229944681713440000, 0x23718ac601713440000, 0x23718ac601713440000, 0x3485928641713440000, 0x14859282c1713440000, 0x1775741501713440000, 0x17466a9821713440000, 0x17466a9821713440000, 0x27756a8301713440000, 0x1940aa82e1713440000, 0x23462ac621713440000, 0x23462ac621713440000, 0x23752a8701713440000, 0x2940aa8661713440000, 0x1940b41711713440000, 0x1542d29701713440000, 0x1542d29701713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296], checked_children (n := 0) [row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266], checked_leaf (checkRow_sound (codes := [0x6b682e02c4513440000, 0x5d60ac1843513440000, 0x6b6b120641513440000, 0x38c5169701513440000, 0x3bab959801513440000, 0x696c82b641513440000, 0x33a9a688c4513440000, 0x692e768641513440000, 0x4b45a63043513440000, 0x696c9432c1513440000, 0x692ea1d243513440000, 0x29ac8d1601b13440000, 0x6783ac4841513440000, 0x4a2eae02c1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 268], checked_leaf (checkRow_sound (codes := [0x43ad2d8b01513440000, 0x432d2e8cc1513440000, 0x3db5ac1843513440000, 0x3bad323203513440000, 0x1db5a0c6c1513440000, 0x33ad3288c1513440000, 0x472ba68c43513440000, 0x3d84ac1843513440000, 0x3d85323343513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290], checked_leaf (checkRow_sound (codes := [0x5805c69623513440001, 0x4d6c829643513440001, 0x6b68320643513440000, 0x4743345303513440000, 0x562b069823513440000, 0x4d6c829643513440000, 0x1773b28843513440000, 0x4b68a602c3513440000, 0x4773a41a23513440000, 0x4773a41a23513440000, 0x1743d44063513440000, 0x4569585623313440000, 0x1b71b21603513440000, 0x4a2c06066b513440000, 0x4a2e0602eb513440000, 0x6743161223513440000, 0x162bb05223513440000, 0x4a2da01663513440000, 0x1b71121743513440000, 0x677314c843513440000, 0x4b70161643513440000, 0x4a2ea602c3513440000, 0x1a2ea2070b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296], checked_leaf (checkRow_sound (codes := [0x29a940dc23713440000, 0x462d2c5303513440000, 0x3d65829643513440000, 0x230d390943713440000, 0x47452e0a43513440000, 0x6775320343513440000, 0x6775320a43513440000, 0x6634a68303513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515], checked_children (n := 0) [row10, row11, row12, row13] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 1) [row9, row14, row26, row40, row44, row50] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 2) [row8, row51, row123, row197, row207, row219] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 3) [row6, row7, row220, row446, row447, row448, row449, row450] ?_⟩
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
  refine ⟨[3968, 2144, 2072], checked_children (n := 4) [row2, row5, row451, row461] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 6 := by
  refine ⟨[3968, 2144], checked_children (n := 5) [row1, row463, row478] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthEight

open OMA.Erdos19Branch2144LengthEight
open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand (prefixKey ((root ++ tail).drop 2)) = true := by
    change inBand (prefixKey tail) = true
    exact decide_eq_true hp.2
  exact route (m := 6) (pre := root) hs hm rfl (by decide) hp.1.2 hsorted hp.1.1 hband row0.property
