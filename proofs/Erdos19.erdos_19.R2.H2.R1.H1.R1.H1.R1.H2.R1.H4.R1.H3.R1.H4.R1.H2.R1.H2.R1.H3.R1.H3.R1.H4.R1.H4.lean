import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

/-! Seven-color certificates for the length-nine tails with two outside triples. -/

namespace OMA.Erdos19Branch2144LengthNine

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

open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1

private def inBand (xs : List Nat) : Bool :=
  decide ((583292035833037124 < prefixKey xs) ∧ xs[1]?.getD 0 ≠ 2054)

private def root : List Nat := [3968, 2144]

private def insideRoots : Nat → List Nat → List (List Nat)
  | 0, pre => [pre]
  | n+1, pre =>
    (nextBlocks pre).flatMap fun a =>
      let p := pre ++ [a]
      if (decide (p.length ≠ 7) || inBand (p.drop 2)) &&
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
    (hband : inBand ((pre ++ tail).drop 2) = true)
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
      have hnBand : inBand (((pre ++ [a]) ++ as).drop 2) = true := by
        simpa only [List.append_assoc, List.singleton_append] using hband
      have hgate : (decide ((pre ++ [a]).length ≠ 7) ||
          inBand ((pre ++ [a]).drop 2)) = true := by
        by_cases hlen : (pre ++ [a]).length = 7
        · rw [List.drop_append_of_le_length (by omega : 2 ≤ (pre ++ [a]).length)] at hnBand
          unfold inBand at hnBand ⊢
          have hdrop : ((pre ++ [a]).drop 2).length = 5 := by simp only [List.length_drop, hlen]
          rw [List.getElem?_append_left (l₁ := (pre ++ [a]).drop 2) (l₂ := as)
            (i := 1) (by simpa only [hdrop] using (show 1 < 5 by decide))] at hnBand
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
private def row1078 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1077 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row1078] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1076 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1075 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1074 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row1075, row1076] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1073 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1072 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row1073] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1071 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1070 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1069 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1068 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row1069, row1070, row1071] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1067 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1066 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row1067] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1065 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row1066, row1068, row1072] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1064 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1063 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1062 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row1063, row1064] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1061 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row1062] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1060 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1059 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row1060] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1058 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1057 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1056 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1055 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1054 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1053 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row1054, row1055, row1056, row1057, row1058] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1052 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1051 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1050 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1049 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1048 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row1049, row1050, row1051, row1052] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1047 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1046 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1045 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1044 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1043 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row1044, row1045, row1046, row1047] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1042 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row1043, row1048, row1053, row1059] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1041 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row1042, row1061, row1065, row1074] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1040 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1039 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row1040] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1038 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row1039] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1037 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1036 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1035 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1034 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row1035, row1036] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1033 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1032 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1031 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row1032, row1033] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1030 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1029 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1028 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row1029, row1030] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1027 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1026 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1025 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1024 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1023 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row1024, row1025, row1026, row1027] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1022 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1021 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1020 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1019 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1018 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row1019, row1020, row1021, row1022] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1017 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1016 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1015 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1014 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1013 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1012 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1011 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1010 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row1011, row1012, row1013, row1014, row1015, row1016, row1017] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1009 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1008 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1007 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1006 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row1007, row1008, row1009] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1005 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1004 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1003 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1002 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1001 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row1002, row1003, row1004, row1005] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1000 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row1001, row1006, row1010, row1018, row1023, row1028, row1031, row1034, row1037] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row999 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row998 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row999] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row997 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row996 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row995 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row994 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row993 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row992 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row991 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row990 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row991, row992, row993, row994, row995, row996, row997] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row989 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row988 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row989] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row987 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row986 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row985 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row984 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row983 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row982 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row981 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row980 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row979 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row978 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row977 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row976 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row975 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row974 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row975, row976, row977, row978, row979, row980, row981, row982, row983, row984, row985, row986, row987] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row973 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row972 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row971 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row970 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row969 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row968 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row969, row970, row971, row972, row973] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row967 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row966 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row965 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row964 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row963 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row962 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row961 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row960 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row961, row962, row963, row964, row965, row966, row967] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row959 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row958 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row957 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row956 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row955 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row954 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row953 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row952 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 262, 133], checked_leaf (checkRow_sound (codes := [0x29a10723313440000, 0xdb13163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row951 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 262], checked_children (n := 0) [row952] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row950 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0xe4c5823313440000, 0x171d5081b313440000, 0x18d95401b313440000, 0x29b14a1b313440000, 0x181a1095b313440000, 0x181a1095b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row949 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0x1a94e5023313440000, 0xe4c3825313440000, 0x165b01619513440000, 0x29aa3a23313440000, 0x141a98a23313440000, 0x181a9ca23313440000, 0x1b82b23313440000, 0x101b82a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row948 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0xe4c482b313440000, 0x31d5382b313440000, 0x18195382b313440000, 0x1a951c02b313440000, 0xe4c481d313440000, 0x18151ca2b313440000, 0x181b9382b313440000, 0x181b13c2b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row947 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266, 261], checked_leaf (checkRow_sound (codes := [0x2c0e4c5823313440000, 0x27b1955023313440000, 0x278db15023313440000, 0x2631b14c2b313440000, 0x2741b9682b313440000, 0x2741b9682b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row946 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266], checked_children (n := 0) [row947, row948, row949, row950] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row945 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 268, 134], checked_leaf (checkRow_sound (codes := [0x1aab63019313440000, 0x14ad41823713440000, 0x1a212ba19313440000, 0x2d844619513440000, 0x2d084719313440000, 0x145083b19313440000, 0xd89c15d313440000, 0x1858a3a19313440000, 0x5d02ad9313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row944 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0x14ad4480b713440000, 0x176a83819313440000, 0x1a4a83a19313440000, 0x2ca98819313440000, 0x1aa8e5019313440000, 0xaa2580b713440000, 0x1aa81c629313440000, 0x1828e5a19313440000, 0x2d8a3a19313440000, 0x145898a19313440000, 0x185083959313440000, 0x185083959313440000, 0x105c22a19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row943 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 268], checked_children (n := 0) [row944, row945] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row942 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 133], checked_leaf (checkRow_sound (codes := [0x1a9753024313440000, 0xd52861c313440000, 0x171d50624313440000, 0xdad3164313440000, 0x181a10764313440000, 0x181a10764313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row941 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 134], checked_leaf (checkRow_sound (codes := [0xe9b85819513440000, 0x18d52b01c313440000, 0xd54561c313440000, 0xda9c15c313440000, 0xc1b82a1c313440000, 0x181aa3a1c313440000, 0x141a98a1c313440000, 0x1b82adc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row940 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 137], checked_leaf (checkRow_sound (codes := [0x1a975401c313440000, 0x165b03609513440000, 0x181754a1c313440000, 0xe9b83829513440000, 0x18d4e501c313440000, 0x1814e5a1c313440000, 0xdad415c313440000, 0x141b94634313440000, 0x181ad4a1c313440000, 0x1a8a14d5c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row939 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 138], checked_leaf (checkRow_sound (codes := [0x1a9aab01c313440000, 0x18daab01c313440000, 0x31a98a1c313440000, 0x181a98a1c313440000, 0x1a9a25819513440000, 0x18da1d60c513440000, 0xc1a1abb4313440000, 0x181a1aaf4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row938 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 140], checked_leaf (checkRow_sound (codes := [0x1aba9c00c313440000, 0x2d84360c513440000, 0x176a8460c313440000, 0x35698a0c313440000, 0x16d623809513440000, 0x18a72b02c313440000, 0x2d81c609513440000, 0xd69c16c313440000, 0x1856a3a0c313440000, 0x5c1aacc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row937 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 145], checked_leaf (checkRow_sound (codes := [0xd50362c313440000, 0xed5462c313440000, 0x18175462c313440000, 0x18d4e302c313440000, 0xd54362c313440000, 0x1814e3a2c313440000, 0x181b9462c313440000, 0x181ad3c2c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row936 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 261], checked_leaf (checkRow_sound (codes := [0x29a9ad501c313440000, 0x2c0d52861c313440000, 0x298e75501c313440000, 0x2831ad3c2c313440000, 0x2741b9662c313440000, 0x2741b9662c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row935 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 265], checked_leaf (checkRow_sound (codes := [0x2ba975401c313440000, 0x1d4db0360c513440000, 0x2d81754a1c313440000, 0x6369ac4819513440000, 0x558d4e501c313440000, 0x65814e5a1c313440000, 0x2c0dad415c313440000, 0x2741b94634313440000, 0x2d81ad4a1c313440000, 0x2da8a14d5c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row934 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274, 268], checked_leaf (checkRow_sound (codes := [0x2baba9c00c313440000, 0x1c2d84360c513440000, 0x2b76a8460c313440000, 0x2835698a0c313440000, 0x676d621819513440000, 0x558a72b02c313440000, 0x182ea1960c513440000, 0x2c0d69c16c313440000, 0x2d856a3a0c313440000, 0x2805c1aacc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row933 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274], checked_children (n := 0) [row934, row935, row936, row937, row938, row939, row940, row941, row942] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row932 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276, 134], checked_leaf (checkRow_sound (codes := [0x18ab6301d313440000, 0x2d60b821513440000, 0x1aab63019313440000, 0x2a944619313440000, 0x2d084719313440000, 0x185098b19313440000, 0x2d89c159313440000, 0xc5d02a19313440000, 0x145898a19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row931 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276, 138], checked_leaf (checkRow_sound (codes := [0x2d60c819513440000, 0x176a83819313440000, 0x1acaa3019313440000, 0x185898a19313440000, 0x18a8e501d313440000, 0x2d623809513440000, 0x16d81c609513440000, 0xd8a3a1d313440000, 0x18589ca19313440000, 0x5c22b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row930 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276, 140], checked_leaf (checkRow_sound (codes := [0x2d60c819513440000, 0x1a56ab00c313440000, 0x2d84360c513440000, 0x1a5683a0c313440000, 0x2b8a3a0d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row929 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276, 146], checked_leaf (checkRow_sound (codes := [0x19ba84a21313440000, 0x2a943621313440000, 0x176a84621313440000, 0x143aa0621313440000, 0x1aa623829313440000, 0x1aa72b021313440000, 0x2aa1d621313440000, 0x18272ba21313440000, 0x2d69c161313440000, 0x185084761313440000, 0xc5c1aa21313440000, 0x145698a21313440000, 0x185084761313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row928 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276, 266], checked_leaf (checkRow_sound (codes := [0x1c2d60c819513440000, 0x2b76a83819313440000, 0x2bacaa3019313440000, 0x2985898a19313440000, 0x558a8e501d313440000, 0x162ea21819513440000, 0x696d81960c513440000, 0x2c0d8a3a1d313440000, 0x2d8589ca19313440000, 0x2605c22b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row927 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276], checked_children (n := 0) [row928, row929, row930, row931, row932] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row926 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 133], checked_leaf (checkRow_sound (codes := [0x1a1ad501c313440000, 0x31ad4a1c313440000, 0x141a1382b313440000, 0x181a10764313440000, 0x181a1095b313440000, 0x141a1462c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row925 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 134], checked_leaf (checkRow_sound (codes := [0x18d543823313440000, 0xd54461c313440000, 0x141b82623313440000, 0x101a32a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row924 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 137], checked_leaf (checkRow_sound (codes := [0x1a995401b313440000, 0x181954a1b313440000, 0x18d54481b313440000, 0x2942581b313440000, 0x18142ca1b313440000, 0x141a1581b313440000, 0x181b9462c313440000, 0x140a1372c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row923 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 138], checked_leaf (checkRow_sound (codes := [0x1a1aab01c313440000, 0x31aa3a1c313440000, 0x29a9881c313440000, 0x181a98a1c313440000, 0xda2380b513440000, 0x165a1960c513440000, 0x1814e5a1c313440000, 0x181aabc1c313440000, 0x1a32b9c313440000, 0x1aa3d5c313440000, 0x141a3281c313440000, 0x140a98b9c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row922 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 140], checked_leaf (checkRow_sound (codes := [0x1a56ab00c313440000, 0x356a3a0c313440000, 0x2d69880c313440000, 0x2a16380b313440000, 0x2d21c60c513440000, 0x2a12b80b313440000, 0x14509d80b313440000, 0x18508394b313440000, 0x1051a2a0b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row921 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 145], checked_leaf (checkRow_sound (codes := [0x18dad3024313440000, 0x181ad3a24313440000, 0xd543624313440000, 0x3142ba23313440000, 0x14141d624313440000, 0x181b9382b313440000, 0x141a15624313440000, 0x28a1472b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row920 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 146], checked_leaf (checkRow_sound (codes := [0x31a9ca23313440000, 0x18baac023313440000, 0x31aa0a23313440000, 0x141aa0623313440000, 0x16ba2180b513440000, 0x29a1c60c513440000, 0x18152ba23313440000, 0x1a9cd63313440000, 0x141a32623313440000, 0x1a32ba3313440000, 0x181aabc23313440000, 0x28aa0d63313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row919 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 148], checked_leaf (checkRow_sound (codes := [0x18d6ab024313440000, 0x356a3a0c313440000, 0x144aa060b313440000, 0x2d06380b513440000, 0x2aa1c60c313440000, 0x1420e560c313440000, 0x18508474c313440000, 0x145c2260b313440000, 0x1450a560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row918 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 161], checked_leaf (checkRow_sound (codes := [0x29ad081c313440000, 0x141950623313440000, 0x2942b823313440000, 0x14142561c313440000, 0x28a15723313440000, 0x140a1571c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row917 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 261], checked_leaf (checkRow_sound (codes := [0x29a1ad501c313440000, 0x2c31ad4a1c313440000, 0x2941a1382b313440000, 0x2741b9662c313440000, 0x2741b9682b313440000, 0x2741a1462c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row916 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 265], checked_leaf (checkRow_sound (codes := [0x29a1d5501c313440000, 0x2b41d5681c313440000, 0x676ba4480b513440000, 0x343142ca1c313440000, 0x358142ca1c313440000, 0x2981a1382b313440000, 0x2781b9462c313440000, 0x2d40a1372c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row915 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 268], checked_leaf (checkRow_sound (codes := [0x29a56ab00c313440000, 0x2c356a3a0c313440000, 0x2a2d69880c313440000, 0x636d22380b513440000, 0x622d21c60c513440000, 0x542a12b80b313440000, 0x294509d80b313440000, 0x298508394b313440000, 0x27051a2a0b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row914 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 273], checked_leaf (checkRow_sound (codes := [0x278bb95023313440000, 0x2d81b95623313440000, 0x6965a0b60c513440000, 0x443142ba23313440000, 0x458142ba23313440000, 0x2981b9382b313440000, 0x2781a1462c313440000, 0x2c28a1472b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row913 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290, 276], checked_leaf (checkRow_sound (codes := [0x2975683c0c313440000, 0x2bad6a300c313440000, 0x2b44aa060b313440000, 0x622d06380b513440000, 0x642aa1c60c313440000, 0x55420e560c313440000, 0x278508474c313440000, 0x2945c2260b313440000, 0x27450a560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row912 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290], checked_children (n := 0) [row913, row914, row915, row916, row917, row918, row919, row920, row921, row922, row923, row924, row925, row926] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row911 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 134], checked_leaf (checkRow_sound (codes := [0x6d1a981b513440000, 0x1aea4181b513440000, 0xd086b1b313440000, 0x2dcac223713440000, 0x2dc42223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row910 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 138], checked_leaf (checkRow_sound (codes := [0x1aea4380b513440000, 0x6eb4380b513440000, 0x2d96020b513440000, 0x2d95108b723440000, 0x6dd6008b723440000, 0x6d500a8b723440000, 0x1ad54808b723440000, 0x2d8a020b713440000, 0x1708a114b713440000, 0x2d08194b713440000, 0x148d6210b713440000, 0x28aa110b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row909 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 140], checked_leaf (checkRow_sound (codes := [0x16aa4480b713440000, 0x191b4280b72b440000, 0x21aa880b713440000, 0x1575080b32b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row908 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 146], checked_leaf (checkRow_sound (codes := [0x6e284a23713440000, 0x2d2a0223713440000, 0x1acb4420b513440000, 0x14aa2580b713440000, 0x1ad10d223513440000, 0x2eaac223713440000, 0x2dc2220b713440000, 0x1850a0363713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row907 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 148], checked_leaf (checkRow_sound (codes := [0x14ad4480b713440000, 0x174284a0b713440000, 0x1a1b4422b513440000, 0x35843223513440000, 0x2e7a5223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row906 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 162], checked_leaf (checkRow_sound (codes := [0x131b4b023513440000, 0x171b41823513440000, 0x1a9b44223513440000, 0x12d219a23513440000, 0x2d161223513440000, 0x18a161a23713440000, 0x2d08c223713440000, 0x17628c023713440000, 0x166342223713440000, 0x16ea84223713440000, 0x175c85063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row905 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 262], checked_leaf (checkRow_sound (codes := [0x472e131a0b513440000, 0x65aaa41823713440000, 0x260dca0a23313440000, 0x1c2eaac223713440000, 0x642aa45223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row904 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296, 276], checked_leaf (checkRow_sound (codes := [0x234ad4480b713440000, 0x2374284a0b713440000, 0x67a1b4422b513440000, 0x3c35843223513440000, 0x162e7a5223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row903 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296], checked_children (n := 0) [row904, row905, row906, row907, row908, row909, row910, row911] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row902 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 134], checked_leaf (checkRow_sound (codes := [0x14d18d624513440000, 0x176a0961c513440000, 0x1dcb5224713440000, 0xd086ae4313440000, 0x1dc0a224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row901 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 138], checked_leaf (checkRow_sound (codes := [0x15e2b102c713440000, 0x1abb4320c513440000, 0x2e2a822c713440000, 0x6ea1d60c513440000, 0x1ad0e921c513440000, 0x2ddab21c513440000, 0x1dc2220c713440000, 0x185198a5c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row900 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 140], checked_leaf (checkRow_sound (codes := [0x172c2b60c313440000, 0x171ab101c713440000, 0x19d34322c513440000, 0x3560c21c513440000, 0x2e99d21c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row899 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 146], checked_leaf (checkRow_sound (codes := [0x176a0b60c513440000, 0x14eb4460c513440000, 0xf6a81a0c713440000, 0x2d75820c513440000, 0x1ad6e900c513440000, 0x18dc1d60c513440000, 0x1750e960c513440000, 0x1588b114c713440000, 0x2e75820c513440000, 0x14ea2218c713440000, 0x2d18174c513440000, 0x16e09960cb13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row898 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 148], checked_leaf (checkRow_sound (codes := [0x16ea0b60c513440000, 0xddc84a0c313440000, 0x1dca860c313440000, 0x1597060c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row897 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 162], checked_leaf (checkRow_sound (codes := [0x1ad34b01c513440000, 0x1ad34321c513440000, 0x17534161c513440000, 0x15d061a1c513440000, 0x18e14ba1c513440000, 0x2d14b21c513440000, 0x188d4ba1c513440000, 0x198a6521c513440000, 0x180b4b21c513440000, 0x14518539c513440000, 0x172b4305cd13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row896 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304, 168], checked_leaf (checkRow_sound (codes := [0x1ae38521c513440000, 0x16e341c1c513440000, 0x175281c1c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row895 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304], checked_children (n := 0) [row896, row897, row898, row899, row900, row901, row902] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row894 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 133], checked_leaf (checkRow_sound (codes := [0x148ac5622313440000, 0xe91a515a313440000, 0x14330510a713440000, 0x2ba4510a713440000, 0x16804670ab13440000, 0x1691a5c1a313440000, 0x1a99450e2313440000, 0x29b050e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row893 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 134], checked_leaf (checkRow_sound (codes := [0x1a9b6301a313440000, 0xe62b822313440000, 0x18db6301a313440000, 0xd94461a313440000, 0x148a2c61a313440000, 0xe8225222713440000, 0xe8034362713440000, 0x143229122713440000, 0xe8a40322713440000, 0x1aba25222713440000, 0x1a822c222713440000, 0x299408da313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row892 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 137], checked_leaf (checkRow_sound (codes := [0x1a9aec01a313440000, 0xe62c81a313440000, 0x18daec01a313440000, 0x2962581a313440000, 0x18162ca1a313440000, 0xe830422a713440000, 0x1691ac11a313440000, 0x14330112a713440000, 0x2ba4112a713440000, 0x168041732b13440000, 0x1291ac15a313440000, 0x1abb0422a713440000, 0x1db0406a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row891 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 138], checked_leaf (checkRow_sound (codes := [0x1a98e501a313440000, 0xe62382a313440000, 0x1a981c62a313440000, 0x1818e5a1a313440000, 0x14862c62a313440000, 0xe882520a713440000, 0xee82c22a713440000, 0x2ba2910a713440000, 0xe806032a713440000, 0x1a982c0ea313440000, 0x1688188ea313440000, 0x18582c22a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row890 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 140], checked_leaf (checkRow_sound (codes := [0x1ad76300a313440000, 0x14ea2181a713440000, 0x1a072ba0a313440000, 0x1ac15c60a313440000, 0x2b12b80a313440000, 0x14062c70a313440000, 0x1ad62b80a313440000, 0x14582b10a313440000, 0x2d62b10a313440000, 0x168d2b0ca313440000, 0x1ad62b80a313440000, 0x1aca2c0ca313440000, 0x2cd408ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row889 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 145], checked_leaf (checkRow_sound (codes := [0x1a9aeb022313440000, 0x18daeb022313440000, 0xd943622313440000, 0x3162ba22313440000, 0x14181d622313440000, 0x148ac462a313440000, 0xe91ab162313440000, 0xeeb05222713440000, 0x1691ab0e2313440000, 0x1a8305222713440000, 0x1a99440ea313440000, 0x29b040ea313440000, 0x185945222713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row888 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 146], checked_leaf (checkRow_sound (codes := [0x1aba2180a713440000, 0x18d72b022313440000, 0xda1d622313440000, 0x18172ba22313440000, 0x14382910a713440000, 0x16803170ab13440000, 0xe8a2030a713440000, 0x1ab82522a713440000, 0x1a882c20a713440000, 0x298188ea313440000, 0x29a2c0e2313440000, 0x1da25062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row887 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 148], checked_leaf (checkRow_sound (codes := [0x18d76302a313440000, 0x3316380a313440000, 0x1ad76300a313440000, 0x2ca1c60a313440000, 0x1440e560a313440000, 0x14562c60a313440000, 0x16877410a313440000, 0x1ad82c60a313440000, 0x14082b70a313440000, 0x1aba2b10a313440000, 0x2bd4070a313440000, 0x1ad82c60a313440000, 0x2d82c0ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row886 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 161], checked_leaf (checkRow_sound (codes := [0x1a1aeb022313440000, 0x318eba22313440000, 0x2962b822313440000, 0x14182561a313440000, 0xe8305222713440000, 0x16917411a313440000, 0xeeb05222713440000, 0x1691ab0e2313440000, 0x1abb05222713440000, 0x2c205362713440000, 0x1da05322713440000, 0x1db05062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row885 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 162], checked_leaf (checkRow_sound (codes := [0x18da2381a313440000, 0xda1c622313440000, 0x2912b81a313440000, 0x1410e5622313440000, 0x29c2b11a313440000, 0x1a9a2b11a313440000, 0x29d4071a313440000, 0x1a9a2c0e2313440000, 0x29d408e2313440000, 0x2982c0ea313440000, 0x185a2c222713440000, 0x1d82506a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row884 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 168], checked_leaf (checkRow_sound (codes := [0x1a83a981a713440000, 0x1ad22181a713440000, 0x2c16121a713440000, 0x2d88d21a723440000, 0x14182521a713440000, 0x148b8c11a713440000, 0x17582c21a713440000, 0x17522911a713440000, 0x17522911a713440000, 0x14522031a713440000, 0x1aca2c21a713440000, 0x2d82505a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row883 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 176], checked_leaf (checkRow_sound (codes := [0x15e38d022713440000, 0x18e15d622313440000, 0xf0ba9222713440000, 0x2d18d222713440000, 0x148774162313440000, 0x15d835222713440000, 0x141835222713440000, 0x14ea2c0e2313440000, 0x140a60362713440000, 0x14dc2c0e2313440000, 0x2dc35222713440000, 0xedc35062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row882 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 193], checked_leaf (checkRow_sound (codes := [0xd72316a313440000, 0x14175882a313440000, 0x14170262a323440000, 0x18119072a32b440000, 0x298dca2a313440000, 0x14161ca2a313440000, 0x18171ca2a313440000, 0x14174462a313440000, 0x18181a82a32b440000, 0x1810d896a313440000, 0x14195062a323440000, 0x1818e3a2a313440000, 0x14182b82a313440000, 0x141623a2a313440000, 0x14076072a313440000, 0x2895872a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row881 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 261], checked_leaf (checkRow_sound (codes := [0x4548ac5622313440000, 0x34e91a515a313440000, 0x554330510a713440000, 0x442ba4510a713440000, 0x456804670ab13440000, 0x35691a5c1a313440000, 0x35a99450e2313440000, 0x3429b050e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row880 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 268], checked_leaf (checkRow_sound (codes := [0x45ad76300a313440000, 0x154ea2181a713440000, 0x45a072ba0a313440000, 0x65ac15c60a313440000, 0x542b12b80a313440000, 0x554062c70a313440000, 0x45ad62b80a313440000, 0x354582b10a313440000, 0x442d62b10a313440000, 0x4568d2b0ca313440000, 0x45ad62b80a313440000, 0x35aca2c0ca313440000, 0x342cd408ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row879 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 273], checked_leaf (checkRow_sound (codes := [0x45a9aeb022313440000, 0x458daeb022313440000, 0x640d943622313440000, 0x443162ba22313440000, 0x554181d622313440000, 0x4548ac462a313440000, 0x34e91ab162313440000, 0x14eeb05222713440000, 0x45691ab0e2313440000, 0x55a8305222713440000, 0x35a99440ea313440000, 0x3429b040ea313440000, 0x1585945222713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row878 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 276], checked_leaf (checkRow_sound (codes := [0x458d76302a313440000, 0x643316380a313440000, 0x45ad76300a313440000, 0x642ca1c60a313440000, 0x55440e560a313440000, 0x454562c60a313440000, 0x356877410a313440000, 0x35ad82c60a313440000, 0x554082b70a313440000, 0x45aba2b10a313440000, 0x442bd4070a313440000, 0x35ad82c60a313440000, 0x342d82c0ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row877 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 289], checked_leaf (checkRow_sound (codes := [0x45a1aeb022313440000, 0x64318eba22313440000, 0x542962b822313440000, 0x554182561a313440000, 0x54e8305222713440000, 0x356917411a313440000, 0x14eeb05222713440000, 0x45691ab0e2313440000, 0x15abb05222713440000, 0x442c205362713440000, 0x141da05322713440000, 0x141db05062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row876 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322, 304], checked_leaf (checkRow_sound (codes := [0x455e38d022713440000, 0x458e15d622313440000, 0x44f0ba9222713440000, 0x442d18d222713440000, 0x3548774162313440000, 0x155d835222713440000, 0x5541835222713440000, 0x354ea2c0e2313440000, 0x6540a60362713440000, 0x354dc2c0e2313440000, 0x142dc35222713440000, 0x14edc35062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row875 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322], checked_children (n := 0) [row876, row877, row878, row879, row880, row881, row882, row883, row884, row885, row886, row887, row888, row889, row890, row891, row892, row893, row894] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row874 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 134], checked_leaf (checkRow_sound (codes := [0x14560ba0a523440000, 0x145619a0a523440000, 0x1b5619a0a523440000, 0x14094b60a523440000, 0xe8c6d21a523440000, 0x5831aca523440000, 0x145819a0a523440000, 0x35d00aca523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row873 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 138], checked_leaf (checkRow_sound (codes := [0x14562160a523440000, 0x18562b20a523440000, 0x18d61ca0a523440000, 0x180b4b21a523440000, 0xe8c5d22a523440000, 0x16dc210ca523440000, 0x1451182ca523440000, 0x145c19a0a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row872 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 140], checked_leaf (checkRow_sound (codes := [0x1a962162a523440000, 0x1a962b22a523440000, 0x16870d21a523440000, 0x16c63322a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row871 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 146], checked_leaf (checkRow_sound (codes := [0x14034b622523440000, 0x1b0759a0a523440000, 0xe8d5d20a523440000, 0x35031aca523440000, 0x14561c20a523440000, 0xdc18aca523440000, 0x2dc210ca523440000, 0x2dc1914a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row870 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 148], checked_leaf (checkRow_sound (codes := [0x2962560a523440000, 0x16870d60a523440000, 0x1a961ca0a523440000, 0x16e614a0a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row869 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 162], checked_leaf (checkRow_sound (codes := [0x180b4b21a523440000, 0x1b0359a1a523440000, 0xe839d22a523440000, 0x18d623152323440000, 0xd818ad2323440000, 0xdc250d2323440000, 0x14561ca12323440000, 0x2d833152323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row868 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 168], checked_leaf (checkRow_sound (codes := [0x29c1521a723440000, 0x168c6b21a523440000, 0x69c14a1a723440000, 0x16e211a1a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row867 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 176], checked_leaf (checkRow_sound (codes := [0xe870d22a523440000, 0x1ac61d22a523440000, 0x2c219a2a523440000, 0x2e219a2a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row866 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324, 194], checked_leaf (checkRow_sound (codes := [0x14162162a523440000, 0x18162b22a523440000, 0xe8c6b22a523440000, 0x1b3219a2a523440000, 0x2961916a523440000, 0x2b21916a523440000, 0x1b321916a523440000, 0xc621836a523440000, 0x15870d22a523440000, 0x17461d22a523440000, 0x144219a2a523440000, 0x14ac250ea323440000, 0xa818aea323440000, 0xac250ea323440000, 0x146219a2a523440000, 0x3382b06a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row865 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324], checked_children (n := 0) [row866, row867, row868, row869, row870, row871, row872, row873, row874] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row864 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515], checked_children (n := 1) [row865, row875, row895, row903, row912, row927, row933, row943, row946, row951] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row863 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row862 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 261, 131], checked_leaf (checkRow_sound (codes := [0x2ba10b1c313440000, 0x33b1115c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row861 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 261], checked_children (n := 0) [row862] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row860 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 265, 131], checked_leaf (checkRow_sound (codes := [0x1ab56c019313440000, 0xd58182b713440000, 0x1a3425a19313440000, 0x143a10b19313440000, 0x33b14159313440000, 0x183b14a19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row859 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 265, 133], checked_leaf (checkRow_sound (codes := [0x1456188a1313440000, 0x1456e00a1313440000, 0x1857180a1313440000, 0x35b16159313440000, 0x185d55819313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row858 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 265], checked_children (n := 0) [row859, row860] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row857 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266, 131], checked_leaf (checkRow_sound (codes := [0x1a54e9023313440000, 0xd583829713440000, 0x1a5541621713440000, 0x26a8ba23313440000, 0x146a98a23313440000, 0x184a99a23313440000, 0x4b82d63313440000, 0x106b82a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row856 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266, 133], checked_leaf (checkRow_sound (codes := [0x4b01a9b313440000, 0x4b01a9b313440000, 0x144b0109b313440000, 0x35a8e11b313440000, 0x146b7281b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row855 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a54ec00b313440000, 0xd585819713440000, 0x184a8580b313440000, 0x184aa3a0b313440000, 0x4b03a8b313440000, 0x4b03a8b313440000, 0x140b0388b313440000, 0x185a9e80b313440000, 0x170b7280b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row854 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266, 261], checked_leaf (checkRow_sound (codes := [0x6a06ac18a3313440000, 0x6786b610a3313440000, 0x4706b410a3313440000, 0x2635a8e123313440000, 0x2346b621a3313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row853 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266], checked_children (n := 0) [row854, row855, row856, row857] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row852 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268, 131], checked_leaf (checkRow_sound (codes := [0x1aab6101b313440000, 0x18ab8380d713440000, 0x17290d01b313440000, 0x2d844611713440000, 0x2d084b1b313440000, 0x145081b1b313440000, 0x3588c15b313440000, 0x1858a1a1b313440000, 0x598295b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row851 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268, 133], checked_leaf (checkRow_sound (codes := [0x185ac80a3313440000, 0x1457010a3313440000, 0x1858c10a3313440000, 0x1056290a3313440000, 0x2d083b23313440000, 0x145a99123313440000, 0x3588b163313440000, 0x186ae2163313440000, 0x146a9982b313440000, 0x5ac2d63313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row850 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268, 137], checked_leaf (checkRow_sound (codes := [0x1aab6300b313440000, 0xac0d81d713440000, 0x1a212ba0b313440000, 0x18542c60b313440000, 0x2d58380b313440000, 0x1450c488b313440000, 0x14570408b313440000, 0x1858c408b313440000, 0x2894388b313440000, 0x145083b0b313440000, 0x358a314b313440000, 0x1858a3a0b313440000, 0x146a9d80b313440000, 0x28b02acb313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row849 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268, 138], checked_leaf (checkRow_sound (codes := [0x32d4b82b313440000, 0xac1d80d713440000, 0x1aa821629713440000, 0x18542162b313440000, 0x1854e982b313440000, 0x560c8ab313440000, 0x660d8ab313440000, 0x10560c0ab313440000, 0x1408198ab313440000, 0x3545e11d313440000, 0x1854c681d313440000, 0x14581681d313440000, 0x146b9381d313440000, 0x170b9181d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row848 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268, 259], checked_leaf (checkRow_sound (codes := [0x35a2ae9023313440000, 0x458ab8380d713440000, 0x35a2acd023313440000, 0x622d844611713440000, 0x2625c8ea23313440000, 0x2345c98a23313440000, 0x2625c8e163313440000, 0x2d05c99a23313440000, 0x2305632a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row847 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268], checked_children (n := 0) [row848, row849, row850, row851, row852] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row846 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 131], checked_leaf (checkRow_sound (codes := [0x1ab56901c313440000, 0x173525019313440000, 0x3152860c713440000, 0x2ba14b19313440000, 0xc6a10b19313440000, 0x146b14a19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row845 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 133], checked_leaf (checkRow_sound (codes := [0x1857580a1313440000, 0x18571d0a1313440000, 0x1056c50a1313440000, 0x26ad4a19313440000, 0x186b55621313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row844 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 137], checked_leaf (checkRow_sound (codes := [0x1ab56b00c313440000, 0x1ab41ea0c313440000, 0x18568560c313440000, 0x18675d08c313440000, 0x146605c8c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row843 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a54cc01d313440000, 0x1a5544609713440000, 0x184a8181d313440000, 0x4b33a99313440000, 0x144b03099313440000, 0x140903a99313440000, 0x35a9e119313440000, 0x184a9ca19313440000, 0x140942b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row842 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 140], checked_leaf (checkRow_sound (codes := [0x1aab4b01c313440000, 0x17292b019313440000, 0x2d84260c713440000, 0x18542961c313440000, 0x144503a19313440000, 0x185ac4099313440000, 0x1858ec099313440000, 0x10562c099313440000, 0x2d0a3b19313440000, 0x145a9c119313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row841 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 266], checked_leaf (checkRow_sound (codes := [0x55a54cc01d313440000, 0x634db0260c713440000, 0x5584a8181d313440000, 0x4a04b33a99313440000, 0x5944b03099313440000, 0x5940903a99313440000, 0x2835a9e119313440000, 0x2d84a9ca19313440000, 0x2740942b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row840 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273, 268], checked_leaf (checkRow_sound (codes := [0x45aab4b01c313440000, 0x557292b019313440000, 0x622d84260c713440000, 0x458542961c313440000, 0x3544503a19313440000, 0x3b85ac4099313440000, 0x3d858ec099313440000, 0x470562c099313440000, 0x2c2d0a3b19313440000, 0x2b45a9c119313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row839 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273], checked_children (n := 0) [row840, row841, row842, row843, row844, row845, row846] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row838 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 131], checked_leaf (checkRow_sound (codes := [0xe9b85811713440000, 0x1ab50d01c313440000, 0x29504629713440000, 0x33a8c15c313440000, 0xc6b82a1c313440000, 0x183aa1a1c313440000, 0x146aa0a1c313440000, 0x3b82d5c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row837 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 133], checked_leaf (checkRow_sound (codes := [0x1456c10a4313440000, 0x56c8aa4313440000, 0x56c1aa4313440000, 0x2ea8e61c313440000, 0x145d72624313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row836 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 137], checked_leaf (checkRow_sound (codes := [0x169b82819713440000, 0x1ab50b02c313440000, 0x3568162c313440000, 0x1456c408c313440000, 0x56f4a8c313440000, 0x286c4a8c313440000, 0x2ea9e60c313440000, 0x183aa3a0c313440000, 0x28742acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row835 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 138], checked_leaf (checkRow_sound (codes := [0x1a9c1a829713440000, 0x18da2a60c713440000, 0x18568e62c313440000, 0x1856cc0ac313440000, 0x1856cc0ac313440000, 0x1806e1aac313440000, 0x180ae06ac313440000, 0x6ad0774313440000, 0x3ad0d74313440000, 0x1a8d51a1c313440000, 0x170d51a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row834 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 140], checked_leaf (checkRow_sound (codes := [0xedc2a809713440000, 0x1aa86b01c313440000, 0x2d822609713440000, 0x3540d61c313440000, 0x1854e1a1c313440000, 0x14560c09c313440000, 0x5644a9c313440000, 0x560ca9c313440000, 0x28621a9c313440000, 0x2d463c1c313440000, 0x145ad4c1c313440000, 0x18550ba1c313440000, 0x5790d5c313440000, 0x28a11adc313440000, 0x28ad415c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row833 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 145], checked_leaf (checkRow_sound (codes := [0x1ab52b00c313440000, 0x29505621713440000, 0x3568560c313440000, 0x18569ca0c313440000, 0x56c4a8c313440000, 0x56c4a8c313440000, 0x28ac468c313440000, 0x185aa660c313440000, 0x1a8b7260c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row832 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 261], checked_leaf (checkRow_sound (codes := [0x38c5d4109c313440000, 0x6a05d0869c313440000, 0x6985d5909c313440000, 0x282ea8e61c313440000, 0x2345d5a19c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row831 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 265], checked_leaf (checkRow_sound (codes := [0x4369b82819713440000, 0x55ab50b02c313440000, 0x543568162c313440000, 0x57456c408c313440000, 0x3a056f4a8c313440000, 0x56286c4a8c313440000, 0x282ea9e60c313440000, 0x2d83aa3a0c313440000, 0x2828742acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row830 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274, 268], checked_leaf (checkRow_sound (codes := [0x46eea0a831713440000, 0x55aa86b01c313440000, 0x182ea0a60c713440000, 0x543540d61c313440000, 0x65854e1a1c313440000, 0x574560c09c313440000, 0x3a05644a9c313440000, 0x560560ca9c313440000, 0x5628621a9c313440000, 0x2a2d463c1c313440000, 0x2345ad4c1c313440000, 0x2d8550ba1c313440000, 0x2205790d5c313440000, 0x2828a11adc313440000, 0x2228ad415c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row829 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274], checked_children (n := 0) [row830, row831, row832, row833, row834, row835, row836, row837, row838] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row828 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 131], checked_leaf (checkRow_sound (codes := [0x19ab2901c313440000, 0x2ea0b811713440000, 0x1aab4b024313440000, 0xad41624713440000, 0x3568ba24313440000, 0x185699a24313440000, 0x2d083764313440000, 0x5632764313440000, 0x145081ae4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row827 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 133], checked_leaf (checkRow_sound (codes := [0x18570809c313440000, 0xc594109c313440000, 0x185b0109c313440000, 0x14581909c313440000, 0x3568ca1c313440000, 0x146aa162c313440000, 0x2d08475c313440000, 0x5ac2d5c313440000, 0x145aa10dc313440000, 0x186b1a15c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row826 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 137], checked_leaf (checkRow_sound (codes := [0x19ab2b00c313440000, 0x2ea0a819713440000, 0x1aab4c01c313440000, 0x3554181c313440000, 0x2b503a0c313440000, 0x18572b08c313440000, 0xc594308c313440000, 0x185b0308c313440000, 0x2d09c74c313440000, 0x145aa30cc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row825 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 138], checked_leaf (checkRow_sound (codes := [0x1aa74c01c313440000, 0x2ea1a809713440000, 0x16d822609713440000, 0x18542981c313440000, 0x185519a1c313440000, 0x580ba9c313440000, 0x580ba9c313440000, 0x14580b09c313440000, 0x140819a9c313440000, 0x2d45cc1c313440000, 0x1854cca1c313440000, 0x5990d5c313440000, 0x145b13c1c313440000, 0x140a11b1c313440000, 0x140b13a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row824 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 140], checked_leaf (checkRow_sound (codes := [0x19574c01c313440000, 0x3505a829713440000, 0x19566c01c313440000, 0x34a0a60c713440000, 0x18216961c313440000, 0x2a819a1c313440000, 0x142819a1c313440000, 0x18564509c313440000, 0x143a0d09c313440000, 0x18560d09c313440000, 0x14314d09c313440000, 0x2b45cc2c313440000, 0x18550e62c313440000, 0x2841c76c313440000, 0x581676c313440000, 0x14550b0ec313440000, 0x1458d31ac313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row823 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 145], checked_leaf (checkRow_sound (codes := [0x19a12ba0c313440000, 0x1aab5c00c313440000, 0xad4460c713440000, 0x3554380c313440000, 0x14558460c313440000, 0x18570308c313440000, 0x14510368c313440000, 0x14581b08c313440000, 0x2874468c313440000, 0x3569ca0c313440000, 0x18569ca0c313440000, 0x146aa560c313440000, 0x145084acc313440000, 0x140a1ab0c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row822 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 146], checked_leaf (checkRow_sound (codes := [0x1ae05a829713440000, 0x32c6c62c313440000, 0xaa2c60c713440000, 0x3340d62c313440000, 0x18552962c313440000, 0xc580b0ac313440000, 0x58436ac313440000, 0x680d6ac313440000, 0x286216ac313440000, 0x3545e625313440000, 0x145616625313440000, 0x146b94625313440000, 0x185506625313440000, 0x1a8b91625313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row821 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 259], checked_leaf (checkRow_sound (codes := [0x459ab2901c313440000, 0x422dc0b811713440000, 0x459ab0d01c313440000, 0x658a82d60c713440000, 0x281dc8ea1c313440000, 0x2cc5ca1a1c313440000, 0x281dc8e15c313440000, 0x22c5982a1c313440000, 0x2345ca0a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row820 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 265], checked_leaf (checkRow_sound (codes := [0x459ab2b00c313440000, 0x422ea0a819713440000, 0x35aab4c01c313440000, 0x343554181c313440000, 0x342b503a0c313440000, 0x4d8572b08c313440000, 0x38c594308c313440000, 0x3b85b0308c313440000, 0x2c2d09c74c313440000, 0x2b45aa30cc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row819 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276, 266], checked_leaf (checkRow_sound (codes := [0x55aa74c01c313440000, 0x4432c19829713440000, 0x696d80a60c713440000, 0x558542981c313440000, 0x6585519a1c313440000, 0x4a0580ba9c313440000, 0x580580ba9c313440000, 0x594580b09c313440000, 0x5940819a9c313440000, 0x2a2d45cc1c313440000, 0x2d854cca1c313440000, 0x2205990d5c313440000, 0x2345b13c1c313440000, 0x2740a11b1c313440000, 0x2340b13a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row818 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276], checked_children (n := 0) [row819, row820, row821, row822, row823, row824, row825, row826, row827, row828] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row817 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 131], checked_leaf (checkRow_sound (codes := [0x1ab561033313440000, 0x1a354d023313440000, 0x183a11d1d313440000, 0xc4b91a1c313440000, 0x183b11a1c313440000, 0x146b10a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row816 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 133], checked_leaf (checkRow_sound (codes := [0x1857480a3313440000, 0x1857010a3313440000, 0x184b51634313440000, 0x185751833313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row815 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 137], checked_leaf (checkRow_sound (codes := [0x1ab56600b313440000, 0x1a342ca0b313440000, 0x2d6b080b313440000, 0x14560488b313440000, 0x18570408b313440000, 0x140b0388b313440000, 0x146ad4a0b313440000, 0x183b16a0b313440000, 0x18575680b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row814 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 138], checked_leaf (checkRow_sound (codes := [0x1a554c01b313440000, 0x184aa1a1b313440000, 0x4a0ba9c313440000, 0x140b0189b313440000, 0x140901a9b313440000, 0x185a8681b313440000, 0x184a8ca1b313440000, 0x140962a1b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row813 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 140], checked_leaf (checkRow_sound (codes := [0x1aab0e01b313440000, 0x1a2a6c01b313440000, 0x2d58181b313440000, 0x144501a1b313440000, 0x185a4409b313440000, 0x18580c09b313440000, 0x2894189b313440000, 0x14508eb1b313440000, 0x145a8c11b313440000, 0x18588ea1b313440000, 0x146a8d81b313440000, 0x28ae215c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row812 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 145], checked_leaf (checkRow_sound (codes := [0x1ab54e023313440000, 0x1a356c00b313440000, 0x144ab060c313440000, 0x18574408b313440000, 0x18572c08b313440000, 0x28ae068c313440000, 0x184ad4a0b313440000, 0x184b5660c313440000, 0x146b13a0c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row811 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 146], checked_leaf (checkRow_sound (codes := [0x1ab46e023313440000, 0x185699a24313440000, 0x5644aa3313440000, 0x286c1aa4313440000, 0x28ac16a4313440000, 0x183a8ea23313440000, 0x185a86624313440000, 0x2875a164313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row810 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 148], checked_leaf (checkRow_sound (codes := [0x17274c023313440000, 0x1aaa5e024313440000, 0x2b501a23313440000, 0x145581624313440000, 0x1856430a4313440000, 0x185a0b0a4313440000, 0x287416a4313440000, 0x18568ca23313440000, 0x146a8d624313440000, 0x145a8b0e4313440000, 0x14508eae4313440000, 0x140b1aa23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row809 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 266], checked_leaf (checkRow_sound (codes := [0x45a554e01c313440000, 0x4574a81c1c313440000, 0x4a04a0ba9c313440000, 0x5780b0189d313440000, 0x4780941a9c313440000, 0x2385a8681d313440000, 0x2784a8ea1c313440000, 0x2340972a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row808 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 268], checked_leaf (checkRow_sound (codes := [0x45a2b4b01c313440000, 0x557286b01c313440000, 0x442c4c1a1c313440000, 0x45444c1a1c313440000, 0x4784a4509c313440000, 0x4784a0d09c313440000, 0x5628701a9c313440000, 0x298508bd1d313440000, 0x2785a8c11d313440000, 0x2d8588ba1c313440000, 0x2785a8e81d313440000, 0x2228ae215c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row807 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 274], checked_leaf (checkRow_sound (codes := [0x35ab46e023313440000, 0x35ad681c23313440000, 0x3a05644aa3313440000, 0x3830741aa3313440000, 0x6380ae86a5313440000, 0x2983a8ea23313440000, 0x2385a86625313440000, 0x2228772163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row806 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289, 276], checked_leaf (checkRow_sound (codes := [0x557274c023313440000, 0x359aa6c023313440000, 0x342b501a23313440000, 0x3543501a23313440000, 0x3983a450a3313440000, 0x3983a0d0a3313440000, 0x5940819aa3313440000, 0x2d8568ca23313440000, 0x2985a8e625313440000, 0x2985a8b0e5313440000, 0x278508cce5313440000, 0x2340b1aa23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row805 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289], checked_children (n := 0) [row806, row807, row808, row809, row810, row811, row812, row813, row814, row815, row816, row817] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row804 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 131], checked_leaf (checkRow_sound (codes := [0x2bc29813313440000, 0xd54460c713440000, 0x144b82623313440000, 0x103a32a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row803 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 133], checked_leaf (checkRow_sound (codes := [0x1457010a3313440000, 0x1056290a3313440000, 0x186b6215b313440000, 0x5d4295b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row802 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 137], checked_leaf (checkRow_sound (codes := [0x2bc2a80b313440000, 0x2d68680b313440000, 0x14570408b313440000, 0x17062888b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row801 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 138], checked_leaf (checkRow_sound (codes := [0x2bc0a82b313440000, 0x165a0a60c713440000, 0x184a99a1c313440000, 0x4a0ba9c313440000, 0x144a0b09c313440000, 0x140a1989c313440000, 0x140819a9c313440000, 0x4b90d5c313440000, 0x6b9095c313440000, 0x184d5315c313440000, 0x140953a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row800 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 140], checked_leaf (checkRow_sound (codes := [0x2e14a81b313440000, 0x2d22260c713440000, 0x2d43181b313440000, 0x144421a1b313440000, 0x14580c09b313440000, 0x10514c09b313440000, 0x28a1989c313440000, 0x186b1415b313440000, 0x5c14b9b313440000, 0x5a1695b313440000, 0x28b1415b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row799 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 145], checked_leaf (checkRow_sound (codes := [0xd541624713440000, 0x144a8660c313440000, 0x10562c08b313440000, 0x128d4068b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row798 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 146], checked_leaf (checkRow_sound (codes := [0x173c0a82b313440000, 0x29a2260c713440000, 0x1856a1a23313440000, 0x14560c0a3313440000, 0x560caa3313440000, 0x28621aa3313440000, 0x28a216a3313440000, 0x6b90763313440000, 0x186b53163313440000, 0x3b90d63313440000, 0x28754163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row797 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 148], checked_leaf (checkRow_sound (codes := [0x1e14a82b313440000, 0x2aa2160c713440000, 0x2b421a23313440000, 0x145431624313440000, 0x143a0d0a3313440000, 0x1450cb0a4313440000, 0x28a216a3313440000, 0x145c14623313440000, 0x146b131ab313440000, 0x6a1396b313440000, 0x1a8a1072b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row796 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 161], checked_leaf (checkRow_sound (codes := [0x2d681833313440000, 0x144a81634313440000, 0x140a1989c313440000, 0x28b016a3313440000, 0x28762163313440000, 0x30b4272b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row795 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 261], checked_leaf (checkRow_sound (codes := [0x57457010a3313440000, 0x47056290a3313440000, 0x2386762163313440000, 0x2205742d63313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 265], checked_leaf (checkRow_sound (codes := [0x462bc2a80b313440000, 0x542d68680b313440000, 0x574570408b313440000, 0x477062888b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 268], checked_leaf (checkRow_sound (codes := [0x47b6a0a82b313440000, 0x622d22260c713440000, 0x342c419a1c313440000, 0x3544419a1c313440000, 0x6744a0d09c313440000, 0x674414d09c313440000, 0x3a28a1989c313440000, 0x2386b1316b313440000, 0x2305194c2b313440000, 0x2346b9382b313440000, 0x2230b9512b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 273], checked_leaf (checkRow_sound (codes := [0x6965a0a60c713440000, 0x5544a8660c313440000, 0x470562c08b313440000, 0x6928d4068b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290, 276], checked_leaf (checkRow_sound (codes := [0x461e14a82b313440000, 0x642aa2160c713440000, 0x442b421a23313440000, 0x4543421a23313440000, 0x4743a0d0a3313440000, 0x474314d0a3313440000, 0x4a28a216a3313440000, 0x2345c14623313440000, 0x2346b131ab313440000, 0x2206a1396b313440000, 0x23a8a1072b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290], checked_children (n := 0) [row791, row792, row793, row794, row795, row796, row797, row798, row799, row800, row801, row802, row803, row804] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 131], checked_leaf (checkRow_sound (codes := [0x12e131a13313440000, 0x1aea41813713440000, 0x35081b1b313440000, 0x25cb5223713440000, 0x25c42223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 133], checked_leaf (checkRow_sound (codes := [0x29b480a3713440000, 0x298450a3713440000, 0x35aa911b313440000, 0x35ba215b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 137], checked_leaf (checkRow_sound (codes := [0x12e132a0b313440000, 0x12d982a0b313440000, 0x2558580b313440000, 0x25584a0b313440000, 0x25103a8b313440000, 0x2594308b313440000, 0x594588b313440000, 0x2a14394b313440000, 0x5c4294b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 138], checked_leaf (checkRow_sound (codes := [0x1ada4408b723440000, 0x6d404a8b723440000, 0x185108a8b723440000, 0xd0a888b723440000, 0x2594108b713440000, 0x35a0188b713440000, 0x14512028b713440000, 0x1aca2108b713440000, 0x2eb0220b713440000, 0x17058d10b713440000, 0x148d7210b713440000, 0x145a1030b713440000, 0x2c15110b713440000, 0x1116a10b723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 140], checked_leaf (checkRow_sound (codes := [0x1b544314b523440000, 0x30343d4b523440000, 0x140948d4b523440000, 0x14615034b523440000, 0x2d52908b723440000, 0x2da4408b713440000, 0x18034588b713440000, 0x436888b713440000, 0x185a8198b52b440000, 0x2d54c10b713440000, 0x36a5510b713440000, 0x6350d0b52b440000, 0x585510b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 145], checked_leaf (checkRow_sound (codes := [0x12d10ac2b313440000, 0x2154580b713440000, 0xd52d223713440000, 0x29b4408b713440000, 0x58452a3713440000, 0x2ddaa223713440000, 0x35aab10b313440000, 0x5c42363713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 146], checked_leaf (checkRow_sound (codes := [0x14ea2a80b713440000, 0x2542980b713440000, 0xd565223713440000, 0x2982c08b713440000, 0x196888b713440000, 0x14680428b713440000, 0x25c1420b713440000, 0x35b93163313440000, 0x145b91c23313440000, 0x144a1030b713440000, 0x6b94163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 148], checked_leaf (checkRow_sound (codes := [0x17098aa23313440000, 0x156a3180b713440000, 0x2a229823713440000, 0x2ac21a23313440000, 0x2a96c20b713440000, 0xd8450a3713440000, 0xc2350a3713440000, 0x1403602a3713440000, 0x2ed2a223713440000, 0x3554b12b313440000, 0x2e214223713440000, 0x2dd13173313440000, 0x145210323713440000, 0x186955223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 161], checked_leaf (checkRow_sound (codes := [0x132b4b023313440000, 0x21545223713440000, 0xd565223713440000, 0x26a430a3313440000, 0x1690750a3713440000, 0x1440682a3713440000, 0x18522a223713440000, 0x166a8b023313440000, 0x18daa8223713440000, 0x16ec22a23313440000, 0x17442d063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 162], checked_leaf (checkRow_sound (codes := [0x12d20aa23713440000, 0x2142e223713440000, 0xd56c223713440000, 0x25a0b0a3313440000, 0x1680452a3713440000, 0x1682042a3713440000, 0x1a036a223713440000, 0x148154223713440000, 0x168c10a63713440000, 0x144a10a63713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 259], checked_leaf (checkRow_sound (codes := [0x472e131a13313440000, 0x47aea41813713440000, 0x222dca8c23313440000, 0x1625cb5223713440000, 0x2625c42223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 261], checked_leaf (checkRow_sound (codes := [0x1629b480a3713440000, 0x52298450a3713440000, 0x2635aa9123313440000, 0x2235ba2163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 273], checked_leaf (checkRow_sound (codes := [0x472d10ac2b313440000, 0x142154580b713440000, 0x640d52d223713440000, 0x1629b4408b713440000, 0x56058452a3713440000, 0x162ddaa223713440000, 0x2835aab10b313440000, 0x2605c42363713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 274], checked_leaf (checkRow_sound (codes := [0x434ea2a80b713440000, 0x542542980b713440000, 0x640d565223713440000, 0x522982c08b713440000, 0x620196888b713440000, 0x574680428b713440000, 0x2625c1420b713440000, 0x2235b93163313440000, 0x2745b91c23313440000, 0x2744a1030b713440000, 0x2206b94163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296, 276], checked_leaf (checkRow_sound (codes := [0x477098aa23313440000, 0x4556a3180b713440000, 0x542a229823713440000, 0x342ac21a23313440000, 0x642a96c20b713440000, 0x160d8450a3713440000, 0x520c2350a3713440000, 0x47403602a3713440000, 0x162ed2a223713440000, 0x283554b12b313440000, 0x262e214223713440000, 0x222dd13173313440000, 0x2745210323713440000, 0x1786955223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296], checked_children (n := 0) [row775, row776, row777, row778, row779, row780, row781, row782, row783, row784, row785, row786, row787, row788, row789] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 131], checked_leaf (checkRow_sound (codes := [0x15e0cea14313440000, 0x172a09624713440000, 0x2eaab224713440000, 0x35081ae4313440000, 0x2aa0d224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 133], checked_leaf (checkRow_sound (codes := [0xdac10a4713440000, 0xda0d0a4713440000, 0x35aa90dc313440000, 0x2eb9a15c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 137], checked_leaf (checkRow_sound (codes := [0x15d0cac2c313440000, 0x1ab58162c313440000, 0x1a942d21c713440000, 0xdac408c713440000, 0x5c0d29c713440000, 0x2eaac21c713440000, 0x35aab0cc313440000, 0x5c0a35c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 138], checked_leaf (checkRow_sound (codes := [0x6aa2c60c713440000, 0x3342962c313440000, 0x1a942b22c713440000, 0xda2c08c713440000, 0xc516828c713440000, 0x181158a8c713440000, 0x2aa2c20c713440000, 0x2eb9315c313440000, 0x18556b20c713440000, 0x145b91c1c313440000, 0x6b93a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 140], checked_leaf (checkRow_sound (codes := [0x170672a1c313440000, 0x15614c60c713440000, 0x1aac0d61c313440000, 0x1aa16b20c713440000, 0x2ac19a1c313440000, 0xd60c0ac713440000, 0xd06c0ac713440000, 0xc0a682ac713440000, 0x3555c22c713440000, 0x3554b0ec313440000, 0x1506c22c713440000, 0x2dcd3174313440000, 0x182a6b22c713440000, 0xc2d7506c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 145], checked_leaf (checkRow_sound (codes := [0x15e0f2a0c313440000, 0x15d632a0c313440000, 0x2b43560c313440000, 0x2b583a0c313440000, 0x2b0c4a8c313440000, 0x2b62c08c313440000, 0x562d68c313440000, 0x2a14474c313440000, 0x543674c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 146], checked_leaf (checkRow_sound (codes := [0x1ad74a00c713440000, 0x18dc2a60c713440000, 0xee431a0c713440000, 0x1a941ea0c713440000, 0x29a1c08c713440000, 0x29a0468c713440000, 0x1a916b08c713440000, 0x185a1828c713440000, 0x14e55c00c713440000, 0x2d4c420c713440000, 0x148d540cc713440000, 0x181d53a0c713440000, 0xe8d5520c713440000, 0x1a9c13a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 148], checked_leaf (checkRow_sound (codes := [0x19074ca0c713440000, 0x15506c60c713440000, 0x2a1b1a0c713440000, 0x172c19a0c713440000, 0x2aa1d20c713440000, 0x2d60c08c713440000, 0x140a4468c713440000, 0x1ad05d08c713440000, 0x1aa0cca0c713440000, 0x354c1a0c713440000, 0x2aa6c0cc713440000, 0xc6a56a0c713440000, 0x6a53a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 161], checked_leaf (checkRow_sound (codes := [0x1ad34a01c713440000, 0x1a954521c713440000, 0xd54521c713440000, 0x2e20c09c713440000, 0x14614829c713440000, 0x16918d09c713440000, 0x15ea8c01c313440000, 0x1a9aa821c713440000, 0x2d28421c713440000, 0x16ec2a21c713440000, 0x17543505c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 162], checked_leaf (checkRow_sound (codes := [0x19aa0ca1c313440000, 0x173431a1c313440000, 0x2b431a1c313440000, 0x2b14c09c313440000, 0x1aba2909c313440000, 0x168a0169c313440000, 0x1e154a1c313440000, 0x143194a1c313440000, 0x2b196a1c313440000, 0x5d5561c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 168], checked_leaf (checkRow_sound (codes := [0x172231a1c713440000, 0x14ac2e21c713440000, 0x6ac2e21c713440000, 0x35c01a9c313440000, 0x185c01a9c313440000, 0x146a5521c713440000, 0x14635521c713440000, 0x36a1035c713440000, 0x36a10a5c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304, 259], checked_leaf (checkRow_sound (codes := [0x395e0cea14313440000, 0x1976a09614713440001, 0x182ddab214713440000, 0x222dca8c1c313440000, 0x462ea0d214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304], checked_children (n := 0) [row762, row763, row764, row765, row766, row767, row768, row769, row770, row771, row772, row773] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 131], checked_leaf (checkRow_sound (codes := [0x14314c11a313440000, 0x2b16911a313440000, 0x16818172a313440000, 0x16014b622313440000, 0xec13515a313440000, 0x1681818ea313440000, 0x2c1690e2313440000, 0x1ab12e15a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 133], checked_leaf (checkRow_sound (codes := [0x1700c6b1a313440000, 0xee001b1a313440000, 0x16014c61a313440000, 0x1ae01ca1a313440000, 0x2c021ada313440000, 0x2e03395a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 137], checked_leaf (checkRow_sound (codes := [0x2b16b10a313440000, 0x16015c60a313440000, 0x1681858ca313440000, 0x2c023aca313440000, 0x1456250ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 138], checked_leaf (checkRow_sound (codes := [0x17001eb1a313440000, 0x1a800e95a313440000, 0x1ac0cc15a313440000, 0x16c1acc1a313440000, 0x2812e95a313440000, 0x2e03395a313440000, 0x3503195a313440000, 0x2d82911a313440000, 0x2d82315a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 140], checked_leaf (checkRow_sound (codes := [0x140a6311a313440000, 0x28b4b11a313440000, 0x280ccb1a313440000, 0x170863a1a313440000, 0x1ae0e4a1a313440000, 0x1a890b15a313440000, 0x2e0c895a313440000, 0x1689ab81a313440000, 0x1680ee81a313440000, 0x1451290da313440000, 0x1450e4a1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 145], checked_leaf (checkRow_sound (codes := [0x14316310a313440000, 0x16818570a313440000, 0x2861cb0a313440000, 0x2c16c0ca313440000, 0x2d82b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 146], checked_leaf (checkRow_sound (codes := [0x14601e762313440000, 0x280ee762313440000, 0x28c34762313440000, 0x1ab10b162313440000, 0x1a800e762313440000, 0x16b1abc22313440000, 0x1456290e2313440000, 0x185031762313440000, 0x14561ca22313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 148], checked_leaf (checkRow_sound (codes := [0x17065c162313440000, 0x1a86cc162313440000, 0x2e108762313440000, 0x140a5c622313440000, 0x168774622313440000, 0x16812e622313440000, 0x2810bae2313440000, 0x28b4c0e2313440000, 0x1ae11ba22313440000, 0x2d159122313440000, 0x2d11b162313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 161], checked_leaf (checkRow_sound (codes := [0x2b14b12a313440000, 0x2814e72a313440000, 0x2860cb1a313440000, 0x2814e8ea313440000, 0x2c00bae2313440000, 0x2c14c0ea313440000, 0x14561ca22313440000, 0x18501d72a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 162], checked_leaf (checkRow_sound (codes := [0x1ac1ac15a313440000, 0x1ae02462a313440000, 0x12b17415a313440000, 0x1a8c1b82a313440000, 0x145624a1a313440000, 0x18502d71a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 168], checked_leaf (checkRow_sound (codes := [0x170b4b11a313440000, 0x170b4b11a313440000, 0x17000bb1a313440000, 0x170d2b15a313440000, 0x1701a3a1a313440000, 0x16e1a911a313440000, 0x2c1a911a313440000, 0x16e1a4a1a313440000, 0x2e1ad11a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 176], checked_leaf (checkRow_sound (codes := [0x170b4c0e2313440000, 0x17000bae2313440000, 0x170b4c0e2313440000, 0x170d5c162313440000, 0x14619ba22313440000, 0x2b1710e2313440000, 0x16e1710e2313440000, 0x2e1ad622313440000, 0x16e19b162313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 266], checked_leaf (checkRow_sound (codes := [0x237001eb1a313440000, 0x27a800e95a313440000, 0x2bac0cc15a313440000, 0x236c1acc1a313440000, 0x222812e95a313440000, 0x222e03395a313440000, 0x263503195a313440000, 0x262d82911a313440000, 0x222d82315a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 268], checked_leaf (checkRow_sound (codes := [0x2b40a6311a313440000, 0x2828b4b11a313440000, 0x2c280ccb1a313440000, 0x2b70863a1a313440000, 0x23ae0e4a1a313440000, 0x2ba890b15a313440000, 0x2a2e0c895a313440000, 0x23689ab81a313440000, 0x23680ee81a313440000, 0x29451290da313440000, 0x23450e4a1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 274], checked_leaf (checkRow_sound (codes := [0x234601e762313440000, 0x22280ee762313440000, 0x2228c34762313440000, 0x2bab10b162313440000, 0x29a800e762313440000, 0x236b1abc22313440000, 0x29456290e2313440000, 0x2985031762313440000, 0x234561ca22313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 276], checked_leaf (checkRow_sound (codes := [0x2b7065c162313440000, 0x2ba86cc162313440000, 0x2a2e108762313440000, 0x2b40a5c622313440000, 0x2368774622313440000, 0x236812e622313440000, 0x2c2810bae2313440000, 0x2628b4c0e2313440000, 0x23ae11ba22313440000, 0x262d159122313440000, 0x222d11b162313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 290], checked_leaf (checkRow_sound (codes := [0x23ac1ac15a313440000, 0x23ae02462a313440000, 0x232b17415a313440000, 0x23a8c1b82a313440000, 0x2345624a1a313440000, 0x238502d71a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 296], checked_leaf (checkRow_sound (codes := [0x2970b4b11a313440000, 0x2970b4b11a313440000, 0x297000bb1a313440000, 0x2370d2b15a313440000, 0x23701a3a1a313440000, 0x276e1a911a313440000, 0x262c1a911a313440000, 0x236e1a4a1a313440000, 0x222e1ad11a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321, 304], checked_leaf (checkRow_sound (codes := [0x2770b4c0e2313440000, 0x297000bae2313440000, 0x2770b4c0e2313440000, 0x2370d5c162313440000, 0x234619ba22313440000, 0x282b1710e2313440000, 0x296e1710e2313440000, 0x222e1ad622313440000, 0x236e19b162313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321], checked_children (n := 0) [row742, row743, row744, row745, row746, row747, row748, row749, row750, row751, row752, row753, row754, row755, row756, row757, row758, row759, row760] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 131], checked_leaf (checkRow_sound (codes := [0x1abb6101a313440000, 0x18db8380a713440000, 0x17390d01a313440000, 0x3194460a713440000, 0x14600c72a313440000, 0xe8a2981a313440000, 0x1aca29622313440000, 0x17000b72a313440000, 0x2c628762313440000, 0x1aba2981a313440000, 0x128a29622313440000, 0x2b94095a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 133], checked_leaf (checkRow_sound (codes := [0x16060ca1a313440000, 0xec021a1a313440000, 0x16000c75a313440000, 0x1ae0c0b1a313440000, 0x2c021ada313440000, 0x2e19895a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 137], checked_leaf (checkRow_sound (codes := [0x1abb6300a313440000, 0xdc0d81a713440000, 0x1a312ba0a313440000, 0x18562c60a313440000, 0x2d78380a313440000, 0xe8a2b80a313440000, 0x17001d70a313440000, 0x1aba2b80a313440000, 0x2e02b8ca313440000, 0x2d7408ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 138], checked_leaf (checkRow_sound (codes := [0x1a574c01a313440000, 0xdc1d80a713440000, 0x1a5a0c60a713440000, 0x184a2981a313440000, 0x184b19a1a313440000, 0x16005ca1a313440000, 0x1680cd81a313440000, 0x1ac14c62a313440000, 0x2c60476a313440000, 0x1a880695a313440000, 0x1a8c0395a313440000, 0x185c0195a313440000, 0x14580172a313440000, 0x1850c572a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 140], checked_leaf (checkRow_sound (codes := [0x1adb0b01a313440000, 0x18dc1982a713440000, 0x17486b01a313440000, 0x34a2160a713440000, 0x18516161a313440000, 0x2dc1981a313440000, 0x144819a1a313440000, 0x140063b1a313440000, 0x1ad14b81a313440000, 0x280ccb1a313440000, 0x14406315a313440000, 0x1a8186b1a313440000, 0x1ad14b81a313440000, 0x1280cca1a313440000, 0x2ca0395a313440000, 0x1a860695a313440000, 0x2da018da313440000, 0x145803b1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 145], checked_leaf (checkRow_sound (codes := [0x1abb4b022313440000, 0x17392b00a313440000, 0x31941622713440000, 0x185629622313440000, 0x144b8460a313440000, 0x14602570a313440000, 0x1aca2c60a313440000, 0x1ae02c60a313440000, 0x128a2c60a313440000, 0x2d94070a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 146], checked_leaf (checkRow_sound (codes := [0x169c1d80a713440000, 0x1ab86b022313440000, 0x2982560a713440000, 0x3560d622313440000, 0x1856e1a22313440000, 0x143063162313440000, 0x1a8606762313440000, 0x1ae004762313440000, 0x1ab14b82a313440000, 0x16810d622313440000, 0x2b80396a313440000, 0x2d6018ea313440000, 0x35c01762313440000, 0x3510572a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 148], checked_leaf (checkRow_sound (codes := [0x19d94b022313440000, 0x1adc1980a713440000, 0x1ada5c022313440000, 0xea0c622713440000, 0x35a0b822313440000, 0x2b819a22313440000, 0x145c21622313440000, 0x14305ca22313440000, 0x1ad14c622313440000, 0xe810ba22313440000, 0x14005c762313440000, 0x2b144762313440000, 0x1a8806762313440000, 0x2810bae2313440000, 0x1ad14c622313440000, 0x1a8186ae2313440000, 0x2da01722313440000, 0x2d604762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 161], checked_leaf (checkRow_sound (codes := [0x1abb0e01a313440000, 0x1a3a6c01a313440000, 0x2d78181a313440000, 0x144b81622313440000, 0x16860d81a313440000, 0x16cc0d622313440000, 0x1ae00c62a313440000, 0x16bc0d81a313440000, 0x2e00b8ea313440000, 0x16880d622313440000, 0x145700b1a313440000, 0x2d8c0762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 162], checked_leaf (checkRow_sound (codes := [0x16bc0d81a313440000, 0xda21622713440000, 0x2d63181a313440000, 0x144a31622313440000, 0x168c0571a313440000, 0x1ae003b1a313440000, 0x2ec058e2313440000, 0x1a8c04ae2313440000, 0x35145722313440000, 0x18514571a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 168], checked_leaf (checkRow_sound (codes := [0x12898ba1a313440000, 0x1ad20e81a713440000, 0x2522981a713440000, 0x25c21a1a313440000, 0xd96c21a713440000, 0x14514b81a313440000, 0x1651ac21a713440000, 0x16010ba1a313440000, 0x14620531a713440000, 0x170c03b1a313440000, 0x2ec0195a313440000, 0x2c20531a713440000, 0x168806b1a313440000, 0x1a814531a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 176], checked_leaf (checkRow_sound (codes := [0x158674a22313440000, 0x17504c622713440000, 0x1abc0d622313440000, 0x1a916b222713440000, 0x2bc19a22313440000, 0x14019c362713440000, 0x1430cca22313440000, 0x14514c622313440000, 0x1450442e2713440000, 0x146c04ae2313440000, 0x1a8043362713440000, 0x1a8c01762313440000, 0x2ec03a62713440000, 0x168606762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 193], checked_leaf (checkRow_sound (codes := [0x2ba6312a313440000, 0x531836a713440000, 0x6ce036a713440000, 0x1456cc12a313440000, 0x25a5c62a313440000, 0xc4a4422a713440000, 0xc1b6422a713440000, 0x185a9c22a723440000, 0x144b0b0ea313440000, 0x18528422a723440000, 0x105a0c22a713440000, 0x14632c22a713440000, 0x130b4b22a713440000, 0x198a6c22a713440000, 0x18b6406a713440000, 0x14092b22a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 261], checked_leaf (checkRow_sound (codes := [0x556060ca1a313440000, 0x34ec021a1a313440000, 0x556000c75a313440000, 0x43ae0c0b1a313440000, 0x442c021ada313440000, 0x522e19895a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 265], checked_leaf (checkRow_sound (codes := [0x45abb6300a313440000, 0x420dc0d81a713440000, 0x45a312ba0a313440000, 0x458562c60a313440000, 0x342d78380a313440000, 0x44e8a2b80a313440000, 0x457001d70a313440000, 0x45aba2b80a313440000, 0x542e02b8ca313440000, 0x442d7408ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 273], checked_leaf (checkRow_sound (codes := [0x45abb4b022313440000, 0x557392b00a313440000, 0x6431941622713440000, 0x4585629622313440000, 0x4544b8460a313440000, 0x354602570a313440000, 0x35aca2c60a313440000, 0x45ae02c60a313440000, 0x3528a2c60a313440000, 0x342d94070a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 276], checked_leaf (checkRow_sound (codes := [0x459d94b022313440000, 0x45adc1980a713440000, 0x35ada5c022313440000, 0x140ea0c622713440000, 0x3435a0b822313440000, 0x342b819a22313440000, 0x4545c21622313440000, 0x554305ca22313440000, 0x35ad14c622313440000, 0x34e810ba22313440000, 0x554005c762313440000, 0x622b144762313440000, 0x53a8806762313440000, 0x442810bae2313440000, 0x35ad14c622313440000, 0x33a8186ae2313440000, 0x342da01722313440000, 0x422d604762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 289], checked_leaf (checkRow_sound (codes := [0x35abb0e01a313440000, 0x35a3a6c01a313440000, 0x342d78181a313440000, 0x4544b81622313440000, 0x456860d81a313440000, 0x356cc0d622313440000, 0x45ae00c62a313440000, 0x356bc0d81a313440000, 0x542e00b8ea313440000, 0x356880d622313440000, 0x3345700b1a313440000, 0x422d8c0762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322, 304], checked_leaf (checkRow_sound (codes := [0x3558674a22313440000, 0x657504c622713440000, 0x45abc0d622313440000, 0x45a916b222713440000, 0x342bc19a22313440000, 0x154019c362713440000, 0x35430cca22313440000, 0x354514c622313440000, 0x65450442e2713440000, 0x3346c04ae2313440000, 0x45a8043362713440000, 0x35a8c01762313440000, 0x142ec03a62713440000, 0x4368606762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322], checked_children (n := 0) [row722, row723, row724, row725, row726, row727, row728, row729, row730, row731, row732, row733, row734, row735, row736, row737, row738, row739, row740] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 131], checked_leaf (checkRow_sound (codes := [0x14560ba12323440000, 0x145619a12323440000, 0x1b5611a22323440000, 0x14094b612323440000, 0xe846d222723440000, 0x5c11ae2323440000, 0x145819a12323440000, 0x35d00ad2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 133], checked_leaf (checkRow_sound (codes := [0x56a1a1a323440000, 0x550ba0a723440000, 0x185aa161a323440000, 0x18554c60a723440000, 0x14560aa1a323440000, 0x170a1162a323440000, 0x14035aa0a723440000, 0x17008d60ab23440000, 0x145a1181a323440000, 0x28a9895a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 137], checked_leaf (checkRow_sound (codes := [0x56a3a0a323440000, 0x551ba0a323440000, 0x185aa360a323440000, 0x185b0a21a723440000, 0x14561aa0a323440000, 0x14095a60a323440000, 0x5c14aca323440000, 0x145a1380a323440000, 0x2bb00a8a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 138], checked_leaf (checkRow_sound (codes := [0x550ba1a323440000, 0x5519a0a723440000, 0x18556160a723440000, 0x185b1320a723440000, 0x3155ca0a723440000, 0x14505aa1a323440000, 0x1450caa1a323440000, 0x1b508ca1a323440000, 0xe846c22a723440000, 0x5d02d5a323440000, 0x28a8395a323440000, 0x28b01a9a323440000, 0x140b01a9a323440000, 0x140a83b1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 140], checked_leaf (checkRow_sound (codes := [0x350ba2a323440000, 0x2859a2a723440000, 0x14650b62a323440000, 0x14294d60a723440000, 0x14685322a723440000, 0x1ab05ac2a323440000, 0x16e0caa1a323440000, 0x17508dc1a323440000, 0x184a5a62a323440000, 0xc852b232b23440000, 0x1ac08ba1a323440000, 0x14508d81a323440000, 0x2b802b9a323440000, 0x18540695a323440000, 0x2d801a9a323440000, 0x185602d5a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 145], checked_leaf (checkRow_sound (codes := [0x568ba22323440000, 0x185a8b622323440000, 0x185549622723440000, 0x3154ba22723440000, 0x14561aa0a323440000, 0x1b5614a0a323440000, 0x170a1560a323440000, 0x14583260a323440000, 0x2db0068a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 146], checked_leaf (checkRow_sound (codes := [0x6559a0a723440000, 0x18554b622323440000, 0x2856160a723440000, 0x185a53222723440000, 0x3145ca2a723440000, 0x140a5a622323440000, 0xe856c20a723440000, 0xc80ab222b23440000, 0x518aae2323440000, 0x14518a622323440000, 0x35c02ae2323440000, 0x2ba01aa2323440000, 0x2da016a2323440000, 0x1a8a02762323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 148], checked_leaf (checkRow_sound (codes := [0x18151da0a723440000, 0xc294ea0a723440000, 0x650da0a723440000, 0x2a6560a723440000, 0x182a5ca0a723440000, 0x2912a60a723440000, 0x1a90e2a0a723440000, 0xc50a520a723440000, 0x4c6aa0a723440000, 0xc5872a0a723440000, 0xc053520a723440000, 0x17508d80a723440000, 0x1b50a1a0a723440000, 0x284688ca723440000, 0x18a6c08a723440000, 0x18a6a10a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 161], checked_leaf (checkRow_sound (codes := [0x570ba12323440000, 0x185b0b612323440000, 0x185b0b212723440000, 0x3154ca1a723440000, 0x14560ca12323440000, 0x1b560ca12323440000, 0x170a0d612323440000, 0x5c0cad2323440000, 0x145a0b812323440000, 0x14580ba12323440000, 0x1a8a20752323440000, 0x2dac0712323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 162], checked_leaf (checkRow_sound (codes := [0x5859a12723440000, 0x185a61612723440000, 0x18586b212723440000, 0x31a5ca12723440000, 0xe836c212723440000, 0xc812b212b23440000, 0x35c04ad2323440000, 0x146a058d2323440000, 0x28b06752323440000, 0x35a05712323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 168], checked_leaf (checkRow_sound (codes := [0x181529a1a723440000, 0x18294ba1a323440000, 0x585521a723440000, 0x2a36c21a723440000, 0x290ac21a723440000, 0x1a908ca1a723440000, 0x450a521a723440000, 0x14236c21a723440000, 0x4052b21ab23440000, 0x35801a9a323440000, 0x145801a9a323440000, 0x18510235a723440000, 0x145c02b1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 176], checked_leaf (checkRow_sound (codes := [0x18446b62a323440000, 0x18236162a723440000, 0x18285d22a723440000, 0x395162a323440000, 0x1ac0ea22a723440000, 0x2d08b82a323440000, 0x2c18a62a323440000, 0x14686a22a723440000, 0x84eb22ab23440000, 0x288e90aa323440000, 0x1858016aa323440000, 0x2852b22a723440000, 0x18560272a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 193], checked_leaf (checkRow_sound (codes := [0x2865a16a323440000, 0x286ca16a323440000, 0x1b068c16a323440000, 0x3508876a323440000, 0x14085a62a323440000, 0xe846c22a723440000, 0xc80a322ab23440000, 0x1a8a8c0ea323440000, 0x350888ea323440000, 0x30a8c0ea323440000, 0x168d0a22a723440000, 0x14109b22ab23440000, 0x1451190aa323440000, 0x2d1190aa323440000, 0x1450a322a723440000, 0x350ab06a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 194], checked_leaf (checkRow_sound (codes := [0x14305aa2a323440000, 0x1430caa2a323440000, 0x1b308ca2a323440000, 0x17008d62a323440000, 0x2c05a16a323440000, 0x18380276a323440000, 0x550676a323440000, 0x608caea323440000, 0x14508b82a323440000, 0x14418a62a323440000, 0x36802aea323440000, 0x1464058ea323440000, 0x2b801aaa323440000, 0x2d8016aa323440000, 0x1a810276a323440000, 0x2d60272a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 259], checked_leaf (checkRow_sound (codes := [0x654560ba22323440000, 0x2745611a22323440000, 0x27b5611a22323440000, 0x6580b4b622323440000, 0x64e846d222723440000, 0x2605c11ae2323440000, 0x2945811a1a323440000, 0x3235580ae2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324, 265], checked_leaf (checkRow_sound (codes := [0x2a056a3a0a323440000, 0x540551ba0a323440000, 0x2b85aa360a323440000, 0x2985b0a21a723440000, 0x694561aa0a323440000, 0x594095a60a323440000, 0x2605c14aca323440000, 0x2b45a1380a323440000, 0x662bb00a8a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324], checked_children (n := 0) [row705, row706, row707, row708, row709, row710, row711, row712, row713, row714, row715, row716, row717, row718, row719, row720] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518], checked_children (n := 1) [row704, row721, row741, row761, row774, row790, row805, row818, row829, row839, row847, row853, row858, row861, row863] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a5ad1023313440000, 0x1a5541623313440000, 0x1a5ad5021313440000, 0x2bb15119313440000, 0x184a10761313440000, 0x185d2c611313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 261], checked_children (n := 0) [row701] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 262, 131], checked_leaf (checkRow_sound (codes := [0xe9b85813313440000, 0x2ece1a13313440000, 0x29b04613313440000, 0x25a99163313440000, 0xc4b82223313440000, 0x145d59813313440000, 0x144a98223313440000, 0x1d058d3313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 262, 133], checked_leaf (checkRow_sound (codes := [0x184b0308b313440000, 0x144b0308b313440000, 0x144b0068b313440000, 0x25a9c14b313440000, 0xc4b6214b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 262], checked_children (n := 0) [row698, row699] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265, 131], checked_leaf (checkRow_sound (codes := [0x25cd3a21313440000, 0x165b03611313440000, 0x183955819313440000, 0x169b83813313440000, 0x2eb2c611313440000, 0x2db1c611313440000, 0x2bb1111d313440000, 0x145d2c611313440000, 0x183b95819313440000, 0x1a8d28711313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265, 133], checked_leaf (checkRow_sound (codes := [0x25cd4a19313440000, 0x165b02619313440000, 0x144ad0819313440000, 0x184b0308b313440000, 0x144cd80a9313440000, 0x128a186a1313440000, 0x2bb1310d313440000, 0x145d2a621313440000, 0x100b90761313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265, 134], checked_leaf (checkRow_sound (codes := [0x169b8281b313440000, 0x2ece2a19313440000, 0x35284a1b313440000, 0x184b0109b313440000, 0x144b0109b313440000, 0x1a830089b313440000, 0x25a8c15b313440000, 0x145d5a819313440000, 0x1702ad81b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265, 262], checked_leaf (checkRow_sound (codes := [0x42e9d4281d313440000, 0x4a2ece2a19313440000, 0x441dc84a19313440000, 0x56c4d05099313440000, 0x5944cc5099313440000, 0x5758b00899313440000, 0x2625ab4159313440000, 0x4d45d5a819313440000, 0x2618b82959313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265], checked_children (n := 0) [row693, row694, row695, row696] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266, 131], checked_leaf (checkRow_sound (codes := [0x35b4b813313440000, 0x1469a1153313440000, 0x145959813313440000, 0x105b58213313440000, 0x6161953313440000, 0x171c840ab323440000, 0x30165313313440000, 0x17112d813313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266, 133], checked_leaf (checkRow_sound (codes := [0x35b4a81b313440000, 0x1469a214b313440000, 0x144a8181b313440000, 0x2836581b313440000, 0x17032c09b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266, 134], checked_leaf (checkRow_sound (codes := [0x29d6a823313440000, 0x1810ac0ab323440000, 0x146aa1c23313440000, 0x2836b823313440000, 0x12836b0a3313440000, 0x106b590a3313440000, 0x10515d223313440000, 0x5568323313440000, 0x17112a82b313440000, 0x106a11163313440000, 0x106a10363313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266, 137], checked_leaf (checkRow_sound (codes := [0x160c9c14b313440000, 0x2c02b94b313440000, 0x2889894b313440000, 0x1701a214b313440000, 0x12e020d4b313440000, 0x16e1a308b313440000, 0x2d13380b313440000, 0x16e03280b313440000, 0x1ad0b680b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266, 261], checked_leaf (checkRow_sound (codes := [0x4635b7280b313440000, 0x67469a214b313440000, 0x2706a81a23313440000, 0x6428d6580b313440000, 0x5768da408b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266], checked_children (n := 0) [row687, row688, row689, row690, row691] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a56ab021313440000, 0x2eb03611313440000, 0x1a56ab021313440000, 0x1caa8819313440000, 0x16d623811313440000, 0x2d9a5611313440000, 0x2d81c611313440000, 0x2d8a911b313440000, 0x185ca981b313440000, 0x5832959313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 133], checked_leaf (checkRow_sound (codes := [0x1a56ac019313440000, 0x2eb02619313440000, 0x1a56ac019313440000, 0x2c6a8819313440000, 0x1858a8621313440000, 0x14481b0a9313440000, 0x144ac508b313440000, 0x1448186a9313440000, 0x2d8ab10b313440000, 0x145ae2119313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 134], checked_leaf (checkRow_sound (codes := [0xedc2a819313440000, 0x2ed1aa19313440000, 0x2d822619313440000, 0x35423a19313440000, 0x35566621313440000, 0x14481d099313440000, 0x14481d099313440000, 0x144805699313440000, 0x1a8803899313440000, 0x254cc15d313440000, 0xc4b1115d313440000, 0x145cea819313440000, 0x59908d9313440000, 0x17056b819313440000, 0x28b13119313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 137], checked_leaf (checkRow_sound (codes := [0x1a569c029313440000, 0x12ac1c629313440000, 0x144683829313440000, 0x184aab80b313440000, 0x16d622819313440000, 0x2e7a2a19313440000, 0x3541ca19313440000, 0x14481d099313440000, 0x144cc508b313440000, 0x1a8818899313440000, 0x2d88b12b313440000, 0xc4b02629313440000, 0x14569e80d313440000, 0x144aa0629313440000, 0x1a8b9a819313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 138], checked_leaf (checkRow_sound (codes := [0x140c1a959313440000, 0x144d1a159313440000, 0x2c543819313440000, 0x2cac2819313440000, 0x146102959313440000, 0x176425099323440000, 0x2c430959313440000, 0x168103899313440000, 0x170963099313440000, 0x2d818899313440000, 0x146c10b19313440000, 0x17096a819313440000, 0x170114a19313440000, 0x2ea10b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268, 259], checked_leaf (checkRow_sound (codes := [0x23a56ab021313440000, 0x422eb03611313440000, 0x23a56ab021313440000, 0x221caa8819313440000, 0x636d623811313440000, 0x622d9a5611313440000, 0x622d81c611313440000, 0x222d8ae119313440000, 0x2345cb5819313440000, 0x2205832959313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268], checked_children (n := 0) [row680, row681, row682, row683, row684, row685] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 131], checked_leaf (checkRow_sound (codes := [0x1430e9154313440000, 0x146801754313440000, 0x1408c3354313440000, 0x146101754313440000, 0x14112b154313440000, 0x140119754313440000, 0x1684c322c313440000, 0x16811162c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 133], checked_leaf (checkRow_sound (codes := [0x1430ea14c313440000, 0x1437b214c313440000, 0x17060574c313440000, 0x17071314c313440000, 0x16871d08c313440000, 0x1686ec08c313440000, 0x14511d60c313440000, 0x16811560c313440000, 0x17519560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 134], checked_leaf (checkRow_sound (codes := [0x146cca15c313440000, 0x14112a15c313440000, 0x1702ab15c313440000, 0x1702a315c313440000, 0x168d9909c313440000, 0x168d2909c313440000, 0x14512b21c313440000, 0x16841d21c313440000, 0x15d1aa21c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 137], checked_leaf (checkRow_sound (codes := [0x1430ca16c313440000, 0x1702d316c313440000, 0x143d1a14c313440000, 0x14062c74c313440000, 0x14051874c313440000, 0x168d3360c313440000, 0x14511962c313440000, 0x168c8660c313440000, 0x17519660c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 138], checked_leaf (checkRow_sound (codes := [0x14698a15c313440000, 0x14022b55c323440000, 0x14089835c313440000, 0x1411a215c313440000, 0x14023655c323440000, 0x17032b09c313440000, 0x14612b21c313440000, 0x170222a1c313440000, 0x14202d29c323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 140], checked_leaf (checkRow_sound (codes := [0x14615a74c313440000, 0x14479a14c313440000, 0x1706ab14c313440000, 0x1588b314c313440000, 0x14679a14c313440000, 0x14095a14c313440000, 0x17055b14c313440000, 0x17051b14c313440000, 0x16882b68c313440000, 0x16876308c313440000, 0x16843560c313440000, 0x16812a60c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 262], checked_leaf (checkRow_sound (codes := [0x4d46cca15c313440000, 0x634112a15c313440000, 0x43702ab15c313440000, 0x53702a315c313440000, 0x4b68d9909c313440000, 0x6768d2909c313440000, 0x654512b21c313440000, 0x456841d21c313440000, 0x275d1aa21c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273, 268], checked_leaf (checkRow_sound (codes := [0x434615a74c313440000, 0x634479a14c313440000, 0x23706ab14c313440000, 0x23588b314c313440000, 0x434679a14c313440000, 0x634095a14c313440000, 0x437055b14c313440000, 0x537051b14c313440000, 0x536882b68c313440000, 0x636876308c313440000, 0x436843560c313440000, 0x236812a60c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273], checked_children (n := 0) [row671, row672, row673, row674, row675, row676, row677, row678] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 131], checked_leaf (checkRow_sound (codes := [0x17468b02c313440000, 0x16d80b614313440000, 0x174b41614313440000, 0x144758214313440000, 0xed819a14313440000, 0x36b29614313440000, 0xd81d614313440000, 0x2d8e9614313440000, 0x1ad08b624313440000, 0x1a8aa9624313440000, 0xe8d5a224313440000, 0x145698224313440000, 0x16e8810ec313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 133], checked_leaf (checkRow_sound (codes := [0x17468d01c313440000, 0x16d80a61c313440000, 0x174b4260c313440000, 0x143a8162c313440000, 0x145ca060c313440000, 0x18581b08c313440000, 0x143ac508c313440000, 0x14581868c313440000, 0x1408c568c313440000, 0x1ad08c61c313440000, 0x1a8aac60c313440000, 0x17012a60c313440000, 0x16e8850cc313440000, 0x146086acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 134], checked_leaf (checkRow_sound (codes := [0xed80aa1c313440000, 0x3274ca1c313440000, 0xd82a61c313440000, 0x1d42981c313440000, 0x14151ea1c313440000, 0x14681909c313440000, 0x14581909c313440000, 0x14580169c313440000, 0x14095829c313440000, 0x180acaa1c313440000, 0xc6a1421c313440000, 0xe8111a1c313440000, 0x1454c421c313440000, 0x158a1031c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 137], checked_leaf (checkRow_sound (codes := [0x17469d00c313440000, 0x16d81a60c313440000, 0x143a8560c313440000, 0xed81aa0c313440000, 0x36b2a60c313440000, 0x2b42d60c313440000, 0x2d8ea60c313440000, 0x18581909c313440000, 0x1466c508c313440000, 0x1408c568c313440000, 0x1ad09c60c313440000, 0x1a8a8c62c313440000, 0xc5b0260c313440000, 0x145aa060c313440000, 0x140c86acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 138], checked_leaf (checkRow_sound (codes := [0x174a5a01c313440000, 0x1ad54c01c313440000, 0x14540b81c313440000, 0x144ac221c313440000, 0x3694aa1c313440000, 0xe972a1c313440000, 0x18656981c313440000, 0x17094b09c313440000, 0x1b582909c313440000, 0x14581829c313440000, 0x17096a21c313440000, 0x170111a1c313440000, 0x171116a1c313440000, 0x146a1031c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 140], checked_leaf (checkRow_sound (codes := [0x17359c00c313440000, 0x17542c60c313440000, 0x14540d61c313440000, 0x18550560c313440000, 0x19314ca1c313440000, 0x2e94a62c313440000, 0x2c0ea60c313440000, 0x2a16961c313440000, 0x1aa16560c313440000, 0x1440dd08c313440000, 0x14562909c313440000, 0x1440c568c313440000, 0x1a855c60c313440000, 0x17581560c313440000, 0xc581560c313440000, 0x14550560c313440000, 0x146810acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 145], checked_leaf (checkRow_sound (codes := [0x2ac0c62c313440000, 0x36a8c62c313440000, 0x33a8162c313440000, 0x1eaa322c313440000, 0x35aa162c313440000, 0x36b0a62c313440000, 0xd81a62c313440000, 0x2b42962c313440000, 0x2d8ca62c313440000, 0x295ac62c313440000, 0x28719a2c313440000, 0x2895962c313440000, 0x2d8f162c313440000, 0x3595b22c313440000, 0x28da20ec313440000, 0x35aa10ec313440000, 0x2aa0c0ec313440000, 0x29d2a0ec313440000, 0x2d4310ec313440000, 0x2e4282ec313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 259], checked_leaf (checkRow_sound (codes := [0x299ca8d01c313440000, 0x4d6d80b614313440000, 0x3974b41614313440000, 0x5944758214313440000, 0x66ed819a14313440000, 0x462dd29614313440000, 0x620d81d614313440000, 0x682d8e9614313440000, 0x6980b4b614313440000, 0x28f58a901c313440000, 0x28ee94221c313440000, 0x5946758214313440000, 0x3970941ad4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276, 265], checked_leaf (checkRow_sound (codes := [0x297469d00c313440000, 0x4d6d81a60c313440000, 0x2943a8560c313440000, 0x66ed81aa0c313440000, 0x4636b2a60c313440000, 0x442b42d60c313440000, 0x682d8ea60c313440000, 0x598581909c313440000, 0x59466c508c313440000, 0x59408c568c313440000, 0x2bad09c60c313440000, 0x27a8a8c62c313440000, 0x28c5b0260c313440000, 0x2b45aa060c313440000, 0x2940c86acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276], checked_children (n := 0) [row661, row662, row663, row664, row665, row666, row667, row668, row669] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 131], checked_leaf (checkRow_sound (codes := [0x165a0b614313440000, 0x298e8813313440000, 0x105ad0223313440000, 0x2ece1a13313440000, 0x2db21613313440000, 0x145ce9813313440000, 0x105b1021d313440000, 0x1a8c28713313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 133], checked_leaf (checkRow_sound (codes := [0x165a0a61c313440000, 0x184b5060c313440000, 0x14474508b313440000, 0x2892868b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 134], checked_leaf (checkRow_sound (codes := [0x2ed0aa1b313440000, 0x1ac28562c313440000, 0x144c2909b313440000, 0x28d0189b313440000, 0x14092829b313440000, 0x145d4a81b313440000, 0x144a8421b313440000, 0x2836211b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 137], checked_leaf (checkRow_sound (codes := [0x165a1a60c313440000, 0x1458ea80b313440000, 0x2ece2a0b313440000, 0x2db2260b313440000, 0x144cc508b313440000, 0x30b0388b313440000, 0x128a0468b313440000, 0x145cea80b313440000, 0x144b5060c313440000, 0x140b1070b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 138], checked_leaf (checkRow_sound (codes := [0x14594a81b313440000, 0x105b4221b313440000, 0x140b3189b313440000, 0x10516521b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 140], checked_leaf (checkRow_sound (codes := [0x25c1a60c313440000, 0x2c74280b313440000, 0x184a8560c313440000, 0x2e90aa1b313440000, 0x1ac42d60c313440000, 0x144a2909b313440000, 0x17015888b313440000, 0x14674a82b313440000, 0x144a8560c313440000, 0x28b1a10b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 145], checked_leaf (checkRow_sound (codes := [0x14314a163313440000, 0x1408d0363313440000, 0x170711163313440000, 0x146cca163313440000, 0x140508763313440000, 0x1702a3163313440000, 0x1687290a3313440000, 0x145129623313440000, 0x14512b223313440000, 0x1684c5223313440000, 0x170681a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 148], checked_leaf (checkRow_sound (codes := [0x16d05a624313440000, 0x144742223313440000, 0x185a81624313440000, 0x3274ca23313440000, 0x2d94a623313440000, 0x1a942d624313440000, 0x143a290a3313440000, 0x1408296a3313440000, 0x1458c02a3313440000, 0x145684223313440000, 0x143c81a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 262], checked_leaf (checkRow_sound (codes := [0x3a2bd0aa23313440000, 0x43ac28562c313440000, 0x4b44a1909c313440000, 0x3a287018ab313440000, 0x475882829c313440000, 0x3d43d4a82b313440000, 0x2705a8421d313440000, 0x32282a512b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 266], checked_leaf (checkRow_sound (codes := [0x578598a81d313440000, 0x4705d8221d313440000, 0x5780b3189d313440000, 0x55051a621d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 268], checked_leaf (checkRow_sound (codes := [0x4225c1a60c313440000, 0x522c74280b313440000, 0x2384a8560c313440000, 0x422e732a0b313440000, 0x43ac42d60c313440000, 0x434463508b313440000, 0x62288e888b313440000, 0x43457aa80b313440000, 0x2344a8560c313440000, 0x2228b1a10b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289, 276], checked_leaf (checkRow_sound (codes := [0x2c1aa0ca23313440000, 0x5944742223313440000, 0x2943881a23313440000, 0x643274ca23313440000, 0x682d94a623313440000, 0x634151ea23313440000, 0x3943a290a3313440000, 0x59408296a3313440000, 0x59458c02a3313440000, 0x2b45684223313440000, 0x2943c81a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289], checked_children (n := 0) [row648, row649, row650, row651, row652, row653, row654, row655, row656, row657, row658, row659] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 131], checked_leaf (checkRow_sound (codes := [0x1a568b02c313440000, 0x1a96a302c313440000, 0x19aa881c313440000, 0x14469822c313440000, 0x16ba21813313440000, 0x29a1c614313440000, 0x2dae1614313440000, 0x145d4c614313440000, 0x144a32223313440000, 0x1a3295c313440000, 0x185d61614313440000, 0x28d58714313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 133], checked_leaf (checkRow_sound (codes := [0x1a568d01c313440000, 0x1a96a501c313440000, 0x1adc8460c313440000, 0x184a1b08c313440000, 0x144a1868c313440000, 0x288e868c313440000, 0x145d4a624313440000, 0x14576210b313440000, 0x146d6260c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 134], checked_leaf (checkRow_sound (codes := [0x16ba0a823313440000, 0x29a2261c313440000, 0x362ac62c313440000, 0x184a1909c313440000, 0x144a0169c313440000, 0x1a820389c313440000, 0x14095829c313440000, 0x5b90323313440000, 0x145751123313440000, 0x1b908dc313440000, 0x2835311c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 137], checked_leaf (checkRow_sound (codes := [0x1a569d00c313440000, 0x183aab80c313440000, 0x16ba2280b313440000, 0x2dae260c313440000, 0x184a1909c313440000, 0x1a821889c313440000, 0x180ac468c313440000, 0x145d6260c313440000, 0x14574280b313440000, 0x140a9870c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 138], checked_leaf (checkRow_sound (codes := [0x35a5a81d313440000, 0x146d0a15c313440000, 0x145aca81c313440000, 0x105ac221d313440000, 0x29d2a81d313440000, 0x171c2509a323440000, 0x2832b81d313440000, 0x17036309c313440000, 0x140b9989c313440000, 0x10511d21d313440000, 0x552831d313440000, 0x352ae11d313440000, 0x17116a81c313440000, 0x170214a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 140], checked_leaf (checkRow_sound (codes := [0x1a345d02c313440000, 0x1ab51d00c313440000, 0x1d54380c313440000, 0x18554460c313440000, 0x16d11a80b313440000, 0x2d0e260c313440000, 0x3656c60c313440000, 0x1440dd08c313440000, 0x1440c568c313440000, 0x1a80c388c313440000, 0x145b1310b313440000, 0x145a1380b313440000, 0x5cd08cc313440000, 0x105a1094b313440000, 0x28ad310c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 145], checked_leaf (checkRow_sound (codes := [0x143d8a163313440000, 0x170182363313440000, 0x170699164313440000, 0x141162163313440000, 0x1404c8764313440000, 0x17029b164313440000, 0x1687610a3313440000, 0x1450e9624313440000, 0x1750202a3313440000, 0x16808d624313440000, 0x16822a624313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 148], checked_leaf (checkRow_sound (codes := [0x17345d024313440000, 0x175a0a624313440000, 0x145b02223313440000, 0x185541624313440000, 0x19a14ca23313440000, 0xd0ea624313440000, 0x2d74a624313440000, 0x1815a5625313440000, 0x1850d90a4313440000, 0x1450c16a4313440000, 0x140819aa3313440000, 0x145a202a3313440000, 0x1a854e624313440000, 0xe8ad6224313440000, 0x170151624313440000, 0xc5a11624313440000, 0x16e40d0e4313440000, 0x141c10ae4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 161], checked_leaf (checkRow_sound (codes := [0x2974281c313440000, 0x14468521c313440000, 0x184a8162c313440000, 0x2db0a61c313440000, 0x362ac62c313440000, 0x28c1989c313440000, 0x2894169c313440000, 0x1708282a3313440000, 0x140a8871c313440000, 0x2835a11c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 261], checked_leaf (checkRow_sound (codes := [0x29a568d01c313440000, 0x23a96a501c313440000, 0x2984aa860c313440000, 0x5984a1b08c313440000, 0x5944a1868c313440000, 0x6a28ae068c313440000, 0x6784baa60c313440000, 0x274576210b313440000, 0x5746d6260c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 265], checked_leaf (checkRow_sound (codes := [0x29a569d00c313440000, 0x2d83aab80c313440000, 0x676ba2280b313440000, 0x6a2dae260c313440000, 0x5984a1909c313440000, 0x53a821889c313440000, 0x6b80ac468c313440000, 0x5745d6260c313440000, 0x274574280b313440000, 0x2b40a9870c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 268], checked_leaf (checkRow_sound (codes := [0x29a345d02c313440000, 0x23ab51d00c313440000, 0x221d54380c313440000, 0x238554460c313440000, 0x636d11a80b313440000, 0x622d0e260c313440000, 0x623656c60c313440000, 0x53440dd08c313440000, 0x53440c568c313440000, 0x53a80c388c313440000, 0x2345b1310b313440000, 0x2345a1380b313440000, 0x2205cd08cc313440000, 0x2305a1094b313440000, 0x2228ad310c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 273], checked_leaf (checkRow_sound (codes := [0x4743d8a163313440000, 0x4770182363313440000, 0x2770681ba3313440000, 0x6341162163313440000, 0x4540588d63313440000, 0x2370220ba3313440000, 0x67687610a3313440000, 0x4546199a23313440000, 0x57750202a3313440000, 0x477014aa23313440000, 0x2370232a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290, 276], checked_leaf (checkRow_sound (codes := [0x2c354cca23313440000, 0x279d54c023313440000, 0x4745b02223313440000, 0x2743501a23313440000, 0x659a14ca23313440000, 0x420e172a23313440000, 0x478694aa23313440000, 0x43415a6a23313440000, 0x69461590a3313440000, 0x47aba290a3313440000, 0x4c2d9590a3313440000, 0x4745a202a3313440000, 0x2b6e4cc023313440000, 0x654216c223313440000, 0x23a9c13a23313440000, 0x2743c11a23313440000, 0x27b054ca23313440000, 0x2371196a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290], checked_children (n := 0) [row633, row634, row635, row636, row637, row638, row639, row640, row641, row642, row643, row644, row645, row646] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 131], checked_leaf (checkRow_sound (codes := [0x1ad14b0a3323440000, 0x35011a9b323440000, 0x2d01429b323440000, 0x12d819a13313440000, 0x2d56109b323440000, 0x162c0b163313440000, 0x142a2031b313440000, 0x2a82911b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 133], checked_leaf (checkRow_sound (codes := [0x1ad14c09b323440000, 0x185021a9b323440000, 0x29b5409b323440000, 0x2583109b313440000, 0x1acb0508b313440000, 0x162c0c15b313440000, 0x2956511b313440000, 0x2c42911b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 134], checked_leaf (checkRow_sound (codes := [0x12d80aa1b313440000, 0x2542981b313440000, 0x29aac09b323440000, 0x2580e09b313440000, 0x14580189b313440000, 0x16880429b313440000, 0x142c0531b313440000, 0x2956b123313440000, 0x5c1195b313440000, 0x14442831b313440000, 0x1b1511b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 137], checked_leaf (checkRow_sound (codes := [0x1ad15c08b323440000, 0x185023a8b323440000, 0x1ad15308b323440000, 0x12d81aa0b313440000, 0x2541d80b313440000, 0x2d56308b323440000, 0x2583308b313440000, 0x14581888b313440000, 0x16cd0308b313440000, 0x162c1c14b313440000, 0x25b0260b313440000, 0x5c1a94b313440000, 0x2c42b10b313440000, 0x2a82b10b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 138], checked_leaf (checkRow_sound (codes := [0x18aa1382b32b440000, 0x29b0342b323440000, 0xc54382b313440000, 0x2a56322b323440000, 0x84c4aab323440000, 0x210e88ab32b440000, 0xb050b82b32b440000, 0x288e982b313440000, 0x1908d422b32b440000, 0x1a8d1312b313440000, 0x2942872b313440000, 0x110e88ab32b440000, 0x150ec0ab323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 140], checked_leaf (checkRow_sound (codes := [0x195a1380b32b440000, 0x2db0340b323440000, 0x2554380b313440000, 0x2daa308b323440000, 0x2ac4a8b323440000, 0x20ae888b32b440000, 0x2d4ec08b323440000, 0x140b0388b313440000, 0x2ca2888b313440000, 0x2ab2b10b313440000, 0x2a16870b313440000, 0x10ae888b32b440000, 0x58d510b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 145], checked_leaf (checkRow_sound (codes := [0x18500baa3323440000, 0x2d0132a3323440000, 0x29b530a3323440000, 0x29a1d423323440000, 0x2d54b0a3323440000, 0x29a9d0a3323440000, 0x19540b163323440000, 0x1688182a3313440000, 0x15a290a3323440000, 0x150a182a3323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 148], checked_leaf (checkRow_sound (codes := [0x65c1aa23313440000, 0xd543823313440000, 0x165b82223313440000, 0x14e503a23313440000, 0x16c0caa23313440000, 0x2a0e9823313440000, 0x19094ba23313440000, 0x14a0e6a23313440000, 0x174a0b0a3313440000, 0x1ad8290a3313440000, 0x140ae02a3313440000, 0x17454b023313440000, 0x2e0d4223313440000, 0x1408d1a23313440000, 0x2d811623313440000, 0x2a14b123313440000, 0x1450d0323313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 161], checked_leaf (checkRow_sound (codes := [0x3500ba93323440000, 0x2d023293323440000, 0x29b63093323440000, 0x2d50b0ab323440000, 0x29a9c0ab323440000, 0x6a19aa3313440000, 0x2cb4b0a3313440000, 0x4a1d2a3313440000, 0x2a80b12b313440000, 0x1b1a12b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 162], checked_leaf (checkRow_sound (codes := [0x1a8a5c0ab323440000, 0x3008baab323440000, 0x280a32ab323440000, 0x29aa30ab323440000, 0x12d0caa23313440000, 0x2db0b093323440000, 0x29aec093323440000, 0x350cc0a3313440000, 0x1450c18a3313440000, 0x16cc290a3313440000, 0x1680c42a3313440000, 0x162073163313440000, 0x2216b223313440000, 0x2952b12b313440000, 0x25a11623313440000, 0x2a14b123313440000, 0x1ad5123313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 259], checked_leaf (checkRow_sound (codes := [0x35ad14b0a3323440000, 0x6635011aa3323440000, 0x66350152a3323440000, 0x672d819a13313440000, 0x67ad5410a3323440000, 0x3562c0b163313440000, 0x6422a1d223313440000, 0x356a98112b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 261], checked_leaf (checkRow_sound (codes := [0x45ad17308b323440000, 0x3585026a8b323440000, 0x4785b5408b323440000, 0x5785819aa3313440000, 0x47acb0508b313440000, 0x556280b173313440000, 0x458555d10b313440000, 0x342c429133313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296, 262], checked_leaf (checkRow_sound (codes := [0x65aaa0b823313440000, 0x3435421a23313440000, 0x3381aa50a332b440000, 0x3229a2b0a3313440000, 0x33a9a250a3313440000, 0x6728a052a3313440000, 0x642aa2b223313440000, 0x322956b123313440000, 0x2605c11d63313440000, 0x35a8404363313440000, 0x2201d1512b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296], checked_children (n := 0) [row619, row620, row621, row622, row623, row624, row625, row626, row627, row628, row629, row630, row631] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 131], checked_leaf (checkRow_sound (codes := [0x172a0b624313440000, 0x14eb44614313440000, 0xf6a81a1c313440000, 0x2d758214313440000, 0x19d8e9014313440000, 0x18dc1d614313440000, 0x1750e9614313440000, 0x148cae0e4313440000, 0x2d698224313440000, 0x148d5a0e4313440000, 0x2d081764313440000, 0x28a99624313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 133], checked_leaf (checkRow_sound (codes := [0x172a0c61c313440000, 0x14eb42624313440000, 0x2ba81624313440000, 0x29ca8624313440000, 0x2b8c508c313440000, 0x29a186a4313440000, 0x5ac568c313440000, 0x2d08474c313440000, 0x5c81764313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 134], checked_leaf (checkRow_sound (codes := [0x19d74a024313440000, 0x18dc2a61c313440000, 0x173429624313440000, 0x171435624313440000, 0x29a1c09c313440000, 0x29a0469c313440000, 0x1a916b09c313440000, 0x185a1829c313440000, 0x1704cc15c313440000, 0x2d4c421c313440000, 0x148d540dc313440000, 0x2919315c313440000, 0xc5c1035c313440000, 0x29193a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 137], checked_leaf (checkRow_sound (codes := [0x172a1c60c313440000, 0x2ba8460c313440000, 0x19ba84a0c313440000, 0x19d8ea00c313440000, 0x17342560c313440000, 0x1750ea60c313440000, 0x2e6c408c313440000, 0x1aba2308c313440000, 0x1450c468c313440000, 0x1708ae0cc313440000, 0x2eaa860c313440000, 0x2b1620cc313440000, 0x5c8474c313440000, 0x28a9c60c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 138], checked_leaf (checkRow_sound (codes := [0x1ad54c01c313440000, 0x3540ba1c313440000, 0x18d4c4a1c313440000, 0x2dac221c313440000, 0x14d132a1c313440000, 0x2e531a1c313440000, 0x141b2b09c313440000, 0x29b1d09c313440000, 0x14511829c313440000, 0x18dc14a1c313440000, 0x14115581c313440000, 0x170b11a1c313440000, 0x170b1521c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 140], checked_leaf (checkRow_sound (codes := [0x175a2260c313440000, 0x2e42c60c313440000, 0xee583a0c313440000, 0x2e54460c313440000, 0x1ac74a01c313440000, 0x1ae0ea60c313440000, 0x17212961c313440000, 0x17213560c313440000, 0x2cc2b08c313440000, 0x2d0c468c313440000, 0x2bb2b08c313440000, 0x1465ac0cc313440000, 0x2d58560c313440000, 0x146ad40cc313440000, 0x2dc108cc313440000, 0x28d150cc313440000, 0x28d1560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 145], checked_leaf (checkRow_sound (codes := [0x1866216c313440000, 0xe69c16c313440000, 0x14668b16c313440000, 0x14308436c313440000, 0x143c9916c313440000, 0x356cc0ac32b440000, 0x85630ac32b440000, 0x181d5b0ac32b440000, 0x54c86ac32b440000, 0x181a9b0ac32b440000, 0x1466cca2c313440000, 0x141d5c62c313440000, 0x28acc62c313440000, 0x28ae322c313440000, 0x140c842ec313440000, 0x14608176c313440000, 0x140a8c62c313440000, 0x1411aa62c313440000, 0x168c8c62c313440000, 0xe8d5a22c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 148], checked_leaf (checkRow_sound (codes := [0x75a2262c313440000, 0x1d40c62c313440000, 0x2bac222c313440000, 0xe54462c313440000, 0xec78a02c313440000, 0x6e0f262c313440000, 0x15a13162c313440000, 0x16878a62c313440000, 0x18a12e62c313440000, 0x1c6290ac313440000, 0xd0c46ac313440000, 0x56296ac313440000, 0x1850d82ac313440000, 0x2b4c422c313440000, 0x3554162c313440000, 0x2840c76c313440000, 0xdc108ec313440000, 0x640c76c313440000, 0x1451102ec313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 161], checked_leaf (checkRow_sound (codes := [0x15d062a1c313440000, 0x18d684a1c313440000, 0x2d74221c313440000, 0x2bc81a1c313440000, 0x19d94a01c313440000, 0x17514a61c313440000, 0x1a941ea1c313440000, 0x2e60c09c313440000, 0x1aba2109c313440000, 0x5a2969c313440000, 0x185a1829c313440000, 0x14e6ac01c313440000, 0x2d68421c313440000, 0x2ba8181c313440000, 0x28a8c61c313440000, 0x1a9c1aa1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 162], checked_leaf (checkRow_sound (codes := [0x19d54c01c313440000, 0x19d40ca1c313440000, 0x2d54421c313440000, 0x2b581a1c313440000, 0x14d132a1c313440000, 0x36d4aa1c313440000, 0x3153562c313440000, 0x143b2909c313440000, 0x2bb2909c313440000, 0x1b5a0b09c313440000, 0x5b2829c313440000, 0x18dc14a1c313440000, 0x18054ca1c313440000, 0x14115581c313440000, 0x3054ca1c313440000, 0x29116a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 168], checked_leaf (checkRow_sound (codes := [0x14e583a1c313440000, 0x1b540ba1c313440000, 0x1b542b21c313440000, 0x14e433a1c313440000, 0x1720f1a1c313440000, 0x190d4ba1c313440000, 0x18a13562c313440000, 0x170ae909c313440000, 0x17514b09c313440000, 0x28ae829c313440000, 0x36ad1a1c313440000, 0x3654ba1c313440000, 0x146ad521c313440000, 0x18654ba1c313440000, 0x14e0d6a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 259], checked_leaf (checkRow_sound (codes := [0x5976a0b614313440000, 0x334eb44614313440000, 0x28f6a81a1c313440000, 0x682d758214313440000, 0x69ad6e9014313440000, 0x438dc1d614313440000, 0x69750e9614313440000, 0x29588b115c313440000, 0x582e758214313440000, 0x234ea2219c313440000, 0x462d181754313440000, 0x296e09962c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 261], checked_leaf (checkRow_sound (codes := [0x395d632a0c313440000, 0x475bd82a0c313440000, 0x282bc8560c313440000, 0x282bc98a0c313440000, 0x382b8c508c313440000, 0x562b620a8c313440000, 0x6805ac568c313440000, 0x262d08474c313440000, 0x2605c8674c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304, 262], checked_leaf (checkRow_sound (codes := [0x69ad74a01c313440000, 0x438dc2a61c313440000, 0x44ee431a1c313440000, 0x43a941ea1c313440000, 0x4229a1c09c313440000, 0x4229a0469c313440000, 0x43a916b09c313440000, 0x6985a1829c313440000, 0x234e55c01c313440000, 0x2a2d4c421c313440000, 0x2348d540dc313440000, 0x2381d53a1c313440000, 0x26e8d5521c313440000, 0x23a9c13a1c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304], checked_children (n := 0) [row604, row605, row606, row607, row608, row609, row610, row611, row612, row613, row614, row615, row616, row617] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 131], checked_leaf (checkRow_sound (codes := [0x166ccb022313440000, 0x1a5a0b622313440000, 0x1a5ae9022313440000, 0x1996881a313440000, 0x1854d8222323440000, 0x14110372a313440000, 0x1ac169622313440000, 0xec1ab222313440000, 0x16e1210ea313440000, 0x1681042ea313440000, 0x1291ab0e2313440000, 0x128169622313440000, 0x105159622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 133], checked_leaf (checkRow_sound (codes := [0x166ccc01a313440000, 0x1a5a0c61a313440000, 0x1a5aec00a313440000, 0x144ac181a313440000, 0x185328622313440000, 0x14110571a313440000, 0x1ac16c60a313440000, 0x1ae02c60a313440000, 0x12816c60a313440000, 0x2d82870a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 134], checked_leaf (checkRow_sound (codes := [0x1600cca1a313440000, 0xec1ac21a313440000, 0xec021a1a313440000, 0x12e0cc15a313440000, 0x2c0ec15a313440000, 0x1291acc1a313440000, 0x14522b11a313440000, 0x1d82d11a313440000, 0x145223a1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 137], checked_leaf (checkRow_sound (codes := [0x25cdca0a313440000, 0x1a5a1c60a313440000, 0x144ac380a313440000, 0x18396b80a313440000, 0x17011d60a313440000, 0x2c18474a313440000, 0xec02560a313440000, 0x16e1250ca313440000, 0x128c058ca313440000, 0x14522b11a313440000, 0x2d82870a313440000, 0x10515c60a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 138], checked_leaf (checkRow_sound (codes := [0x166c5c01a313440000, 0x1a5b4c01a313440000, 0x144a0b81a313440000, 0x298c581a313440000, 0x1854c421a323440000, 0x16e1a521a313440000, 0x1ae02981a313440000, 0x1b111581a32b440000, 0x12822d81a313440000, 0x105c2115a313440000, 0x18502435a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 140], checked_leaf (checkRow_sound (codes := [0x1aa75c00a323440000, 0x26a1c60a313440000, 0x1a575c00a313440000, 0x2c74380a313440000, 0x1cb4380a313440000, 0x18594460a313440000, 0x14081d70a313440000, 0x2e16070a313440000, 0xe812874a313440000, 0x1689350ca313440000, 0x1281a88ca313440000, 0x128d5c0ca313440000, 0x16812c60a313440000, 0x14515b10a313440000, 0x18516460a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 145], checked_leaf (checkRow_sound (codes := [0x2ec0d622313440000, 0x299b5622313440000, 0x35741622313440000, 0x1d96b222313440000, 0x2dd31622313440000, 0x1681052e2313440000, 0x1a8c01762313440000, 0x16810d622313440000, 0x168225622313440000, 0x185031762313440000, 0x14502c2e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 148], checked_leaf (checkRow_sound (codes := [0x17465d022313440000, 0x1ad05c622313440000, 0x14ea2c622313440000, 0x143a0d622313440000, 0x1446c5222313440000, 0x145d01622313440000, 0x1ad05c622313440000, 0x1a8b4c622313440000, 0xe8d5c222313440000, 0x170129622313440000, 0xc5b01622313440000, 0x1456c4222313440000, 0x145b01622313440000, 0x16e80d0e2313440000, 0x141d00ae2313440000, 0x146031ae2313440000, 0x145d402e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 161], checked_leaf (checkRow_sound (codes := [0x16505d622313440000, 0x298c581a313440000, 0x1854c421a323440000, 0x184b41622313440000, 0x16e10d0e2313440000, 0x16e1052e2313440000, 0x12e0018ea313440000, 0x10514c61a313440000, 0x18522c622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 162], checked_leaf (checkRow_sound (codes := [0x1a975c012323440000, 0x1a574c02a313440000, 0x19b43822313440000, 0x1856c4212323440000, 0x185344622313440000, 0x16e065622313440000, 0xec15e222313440000, 0x28c2172a313440000, 0xec029622313440000, 0x16915e0e2313440000, 0x16810d622313440000, 0x16822c622313440000, 0x1450cd622313440000, 0x18522462a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 168], checked_leaf (checkRow_sound (codes := [0x18ea2b81a313440000, 0x21b4381a313440000, 0xcb4381a313440000, 0x2ab6321a323440000, 0x1a1503a1a32b440000, 0x1a594b01a313440000, 0x2581321a32b440000, 0x31aa311a32b440000, 0x25b0161a313440000, 0x6a19b1a313440000, 0x174a2911a313440000, 0x144a1831a313440000, 0x17580b11a313440000, 0x1b1d11a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 176], checked_leaf (checkRow_sound (codes := [0x17505c622313440000, 0x176a0c622313440000, 0x2ba0c622313440000, 0xf6a0ba22313440000, 0x2d6c4222313440000, 0x29d44622313440000, 0x148d740e2313440000, 0x2d943222313440000, 0x2eb41622313440000, 0x148d5c0e2313440000, 0x2d00c762313440000, 0x29b808e2313440000, 0x2b1610e2313440000, 0x5c0c762313440000, 0x145a202e2313440000, 0x28acc622313440000, 0x291a5622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 262], checked_leaf (checkRow_sound (codes := [0x2b600cca1a313440000, 0x26ec1ac21a313440000, 0x26ec021a1a313440000, 0x2b2e0cc15a313440000, 0x222c0ec15a313440000, 0x23291acc1a313440000, 0x234522b11a313440000, 0x221d82d11a313440000, 0x2345223a1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 268], checked_leaf (checkRow_sound (codes := [0x53aa75c00a323440000, 0x2226a1c60a313440000, 0x23a575c00a313440000, 0x222c74380a313440000, 0x221cb4380a313440000, 0x238594460a313440000, 0x234081d70a313440000, 0x222e16070a313440000, 0x22e812874a313440000, 0x23689350ca313440000, 0x23281a88ca313440000, 0x2328d5c0ca313440000, 0x236812c60a313440000, 0x234515b10a313440000, 0x238516460a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 276], checked_leaf (checkRow_sound (codes := [0x297465d022313440000, 0x2dad05c622313440000, 0x234ea2c622313440000, 0x2943a0d622313440000, 0x29446c5222313440000, 0x2b45d01622313440000, 0x2bad05c622313440000, 0x27a8b4c622313440000, 0x26e8d5c222313440000, 0x2970129622313440000, 0x28c5b01622313440000, 0x2b456c4222313440000, 0x2b45b01622313440000, 0x296e80d0e2313440000, 0x2341d00ae2313440000, 0x2946031ae2313440000, 0x2945d402e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 290], checked_leaf (checkRow_sound (codes := [0x29a565d022313440000, 0x23a971d022313440000, 0x2219b43822313440000, 0x29446c5222313440000, 0x2badc21622313440000, 0x276e065622313440000, 0x26ec15e222313440000, 0x2a28c2172a313440000, 0x28ec029622313440000, 0x236915e0e2313440000, 0x276810d622313440000, 0x236822c622313440000, 0x29450cd622313440000, 0x238522462a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 296], checked_leaf (checkRow_sound (codes := [0x238ea2b81a313440000, 0x2221b4381a313440000, 0x220cb4381a313440000, 0x4c2ab6321a323440000, 0x33a1503a1a32b440000, 0x29a594b01a313440000, 0x682581321a32b440000, 0x3231aa311a32b440000, 0x2825b0161a313440000, 0x2606a19b1a313440000, 0x2774a2911a313440000, 0x2744a1831a313440000, 0x2b7580b11a313440000, 0x2201b1d11a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321, 304], checked_leaf (checkRow_sound (codes := [0x2d7505c622313440000, 0x2b76a0c622313440000, 0x2a2ba0c622313440000, 0x28f6a0ba22313440000, 0x2a2d6c4222313440000, 0x2229d44622313440000, 0x2348d740e2313440000, 0x282d943222313440000, 0x282eb41622313440000, 0x2348d5c0e2313440000, 0x262d00c762313440000, 0x2229b808e2313440000, 0x282b1610e2313440000, 0x2605c0c762313440000, 0x2945a202e2313440000, 0x2a28acc622313440000, 0x22291a5622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321], checked_children (n := 0) [row585, row586, row587, row588, row589, row590, row591, row592, row593, row594, row595, row596, row597, row598, row599, row600, row601, row602] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 131], checked_leaf (checkRow_sound (codes := [0x1aba2181a313440000, 0x2b9a1a1a313440000, 0x21a1d622313440000, 0x34ae9622313440000, 0x14382911a313440000, 0x16803172a313440000, 0xe8a2031a313440000, 0x1abc2981a313440000, 0x16861c22a313440000, 0x2998095a313440000, 0x2ca290e2313440000, 0x1d82911a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 133], checked_leaf (checkRow_sound (codes := [0x14382b10a313440000, 0x16803570a313440000, 0x286e0b0a313440000, 0x2ca2c0ca313440000, 0x2d82b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 134], checked_leaf (checkRow_sound (codes := [0x169c1d81a313440000, 0x2e70ea1a313440000, 0x21a2c61a313440000, 0x35223a1a313440000, 0x35366622313440000, 0x1460cd11a313440000, 0xe8c0531a313440000, 0xee001b1a313440000, 0x16e0cd81a313440000, 0x1280ec21a313440000, 0x298058da313440000, 0x3520395a313440000, 0x1d80531a313440000, 0x145303b1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 137], checked_leaf (checkRow_sound (codes := [0x1aba2380a313440000, 0x2e9a560a313440000, 0x2d62460a313440000, 0x34aec60a313440000, 0x14380b12a313440000, 0x16803570a313440000, 0xe834072a313440000, 0x1abc2b80a313440000, 0x2c02574a313440000, 0x1457408ca313440000, 0x1d82b10a313440000, 0x1d82b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 138], checked_leaf (checkRow_sound (codes := [0x1b510d81a313440000, 0x21d74a1a313440000, 0x184d6981a313440000, 0x16810531a313440000, 0x1ae00195a313440000, 0x17182e81a313440000, 0x13036e81a313440000, 0x185c0195a313440000, 0x2d80531a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 140], checked_leaf (checkRow_sound (codes := [0xed12b80a313440000, 0x2cd0ba1a313440000, 0x250ec60a313440000, 0x3512560a313440000, 0x1859ac60a313440000, 0x14419d10a313440000, 0xe8103b0a313440000, 0xe8a0570a313440000, 0x16e1ab80a313440000, 0x1681a560a313440000, 0x2c0c58ca313440000, 0x128a058ca313440000, 0x145c058ca313440000, 0x18580570a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 145], checked_leaf (checkRow_sound (codes := [0x2e98d622313440000, 0x2981d622313440000, 0x2d621622313440000, 0x2d8cd622313440000, 0x35335622313440000, 0x16861d222313440000, 0x168215622323440000, 0x1a800e762313440000, 0x1a8300762313440000, 0x185031762313440000, 0x1451602e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 148], checked_leaf (checkRow_sound (codes := [0x19c14ba22313440000, 0x35d4c622313440000, 0xd0ec622313440000, 0x2b169622313440000, 0x3574c622313440000, 0x1a9165622313440000, 0x35a5c622313440000, 0x146b8c622313440000, 0xc416b222313440000, 0x146969622313440000, 0xc5829622313440000, 0x145b03222313440000, 0x145b01622313440000, 0x140a0cae2313440000, 0x141828ce2313440000, 0x140a31ae2313440000, 0x1701682e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 161], checked_leaf (checkRow_sound (codes := [0x2e70ea1a313440000, 0x34b4c61a313440000, 0x18533462a313440000, 0x16e60d81a313440000, 0x16862521a313440000, 0x2c029762313440000, 0x2d80d11a313440000, 0x145300b1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 162], checked_leaf (checkRow_sound (codes := [0x16b10d81a313440000, 0x290e5622313440000, 0x2d70d622313440000, 0x3636c622313440000, 0x2814e72a313440000, 0x16810531a313440000, 0x28701b1a313440000, 0xe820572a313440000, 0x290c58e2313440000, 0x2c14c0ea313440000, 0x1282058ea313440000, 0x1d14b122313440000, 0x185205722313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 168], checked_leaf (checkRow_sound (codes := [0x14d12b81a313440000, 0x250e981a313440000, 0x1a094ba1a313440000, 0x1a90d4a1a323440000, 0x16605c15a313440000, 0x14510331a313440000, 0x29b2b11a313440000, 0x141a0571a313440000, 0x2e0c195a313440000, 0x2c14b11a313440000, 0x2ca0531a313440000, 0x2c14b11a313440000, 0x18ea11a32b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 176], checked_leaf (checkRow_sound (codes := [0x1ab74c022313440000, 0x18d0ec622313440000, 0x173129622313440000, 0x17074c622313440000, 0x171135622313440000, 0x1abacc022313440000, 0x2bac4222313440000, 0x2bac1822313440000, 0x18d0ec0e2313440000, 0x1ada0c0e2313440000, 0x29a288e2313440000, 0x1731290e2313440000, 0x175a0c0e2313440000, 0x1451282e2313440000, 0x170acc622313440000, 0x17112e622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 193], checked_leaf (checkRow_sound (codes := [0x26a5c62a313440000, 0x185a5462a323440000, 0xc5a2322a313440000, 0x14632c62a313440000, 0xc4b0162a313440000, 0x66c896a313440000, 0x146a8322a323440000, 0x144b0162a313440000, 0x1419ab82a313440000, 0x14690ba2a313440000, 0x18532c62a313440000, 0x158d5982a313440000, 0x1a8b0a62a323440000, 0x128a202ea313440000, 0x1408c872a313440000, 0x2831b12a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 261], checked_leaf (checkRow_sound (codes := [0x554382b10a313440000, 0x456803570a313440000, 0x64286e0b0a313440000, 0x342ca2c0ca313440000, 0x342d82b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 265], checked_leaf (checkRow_sound (codes := [0x65aba2380a313440000, 0x642e9a560a313440000, 0x542d62460a313440000, 0x6434aec60a313440000, 0x554380b12a313440000, 0x456803570a313440000, 0x42e834072a313440000, 0x45abc2b80a313440000, 0x442c02574a313440000, 0x45457408ca313440000, 0x341d82b10a313440000, 0x541d82b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 268], checked_leaf (checkRow_sound (codes := [0x62ed12b80a313440000, 0x642cd0ba1a313440000, 0x62250ec60a313440000, 0x523512560a313440000, 0x53859ac60a313440000, 0x334419d10a313440000, 0x32e8103b0a313440000, 0x42e8a0570a313440000, 0x436e1ab80a313440000, 0x43681a560a313440000, 0x622c0c58ca313440000, 0x3328a058ca313440000, 0x4345c058ca313440000, 0x538580570a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 273], checked_leaf (checkRow_sound (codes := [0x642e98d622313440000, 0x622981d622313440000, 0x542d621622313440000, 0x642d8cd622313440000, 0x5235335622313440000, 0x456861d222313440000, 0x4368215622323440000, 0x45a800e762313440000, 0x53a8300762313440000, 0x4585031762313440000, 0x65451602e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 276], checked_leaf (checkRow_sound (codes := [0x659c14ba22313440000, 0x6435d4c622313440000, 0x620d0ec622313440000, 0x442b169622313440000, 0x643574c622313440000, 0x43a9165622313440000, 0x6435a5c622313440000, 0x5546b8c622313440000, 0x64c416b222313440000, 0x6546969622313440000, 0x54c5829622313440000, 0x4545b03222313440000, 0x4545b01622313440000, 0x3540a0cae2313440000, 0x3341828ce2313440000, 0x4540a31ae2313440000, 0x45701682e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 289], checked_leaf (checkRow_sound (codes := [0x442e70ea1a313440000, 0x6434b4c61a313440000, 0x43ac22d622313440000, 0x456e60d81a313440000, 0x456862521a313440000, 0x442c029762313440000, 0x342d80d11a313440000, 0x3345300b1a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322, 304], checked_leaf (checkRow_sound (codes := [0x55ab74c022313440000, 0x638d0ec622313440000, 0x5573129622313440000, 0x557074c622313440000, 0x5371135622313440000, 0x55abacc022313440000, 0x542bac4222313440000, 0x342bac1822313440000, 0x638d0ec0e2313440000, 0x35ada0c0e2313440000, 0x3229a288e2313440000, 0x55731290e2313440000, 0x4575a0c0e2313440000, 0x55451282e2313440000, 0x5570acc622313440000, 0x537112e622313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322], checked_children (n := 0) [row564, row565, row566, row567, row568, row569, row570, row571, row572, row573, row574, row575, row576, row577, row578, row579, row580, row581, row582, row583] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 131], checked_leaf (checkRow_sound (codes := [0x140759a12323440000, 0x168d71612323440000, 0xe855d222323440000, 0x170b510e2323440000, 0x14561c212323440000, 0x14855d0e2323440000, 0x354290e2323440000, 0x140559622323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 133], checked_leaf (checkRow_sound (codes := [0x655ba0a323440000, 0x141aa561a323440000, 0x2855c60a323440000, 0x1404e560a323440000, 0x14075aa0a323440000, 0x168d7260a323440000, 0x1700ad60a323440000, 0x3542c0ca323440000, 0x2da2308a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 134], checked_leaf (checkRow_sound (codes := [0x1b0559a1a323440000, 0x28519a1a323440000, 0x2856161a323440000, 0x30559a1a323440000, 0x14055c21a323440000, 0x140acaa1a323440000, 0xe856c21a323440000, 0xe80b1a1a323440000, 0x18d09ca1a323440000, 0x1450e221a323440000, 0x14856c0da323440000, 0x14116b09a323440000, 0x158a0429a323440000, 0x1411b2a1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 137], checked_leaf (checkRow_sound (codes := [0x64eba0a323440000, 0x141aa362a323440000, 0x3055ba0a323440000, 0x1404e560a323440000, 0x14074aa1a323440000, 0x1a8b7260a323440000, 0xe80ad60a323440000, 0x170b540ca323440000, 0x145a1460a323440000, 0x14615d08a323440000, 0x2da2109a323440000, 0x14055c60a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 138], checked_leaf (checkRow_sound (codes := [0x1b054ba1a323440000, 0x181563a1a323440000, 0x28599a1a323440000, 0x14055c21a323440000, 0x17056c21a323440000, 0x1700b1a1a323440000, 0x188bb2a1a323440000, 0x1410b4a1a323440000, 0x14616909a323440000, 0x2da0429a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 140], checked_leaf (checkRow_sound (codes := [0x2cd9a2a323440000, 0x14552b60a323440000, 0x142ae560a323440000, 0x185cd3a0a323440000, 0x143af2a0a323440000, 0x1b642962a323440000, 0xf642962a323440000, 0x146b8a0ea323440000, 0x1450a560a323440000, 0x142aec0ca323440000, 0x2d40474a323440000, 0x140d6909a323440000, 0x1ae16a60a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 145], checked_leaf (checkRow_sound (codes := [0x141aab622323440000, 0x28559622323440000, 0x1404e9622323440000, 0x14055b222323440000, 0x14561a222323440000, 0x145a11622323440000, 0x2dc0a0e2323440000, 0x29a80762323440000, 0x2da190a2323440000, 0x2dac02a2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 148], checked_leaf (checkRow_sound (codes := [0x1720d916a323440000, 0x3519a2a323440000, 0x2ae162a323440000, 0x3552962a323440000, 0x1aaec22a323440000, 0x3acaa2a323440000, 0x146b8a62a323440000, 0xc2aec22a323440000, 0x17642962a323440000, 0xc056962a323440000, 0x281622ea323440000, 0x36aa10ea323440000, 0x2e10a0ea323440000, 0xe56c0ea323440000, 0x2d1190aa323440000, 0x2d6042aa323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 161], checked_leaf (checkRow_sound (codes := [0x141b2b612323440000, 0x30559a1a323440000, 0x14052961a323440000, 0x14055c21a323440000, 0x170b4c0d2323440000, 0x14562221a323440000, 0x145a21612323440000, 0x14074ca12323440000, 0x1a9c2d612323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 162], checked_leaf (checkRow_sound (codes := [0x6ad9a12323440000, 0x28ae1612323440000, 0x30ad9a12323440000, 0x140729612323440000, 0x140adc212323440000, 0x168b8c612323440000, 0xe8aec212323440000, 0x170169612323440000, 0xe8169612323440000, 0x148aec0d2323440000, 0x3514c0d2323440000, 0x29a04752323440000, 0x140acc612323440000, 0x1811aa62a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 168], checked_leaf (checkRow_sound (codes := [0x182d4ba1a323440000, 0x6ad1a1a323440000, 0x182b0ba1a323440000, 0x2aaec21a323440000, 0x182a5ca1a323440000, 0x142aec21a323440000, 0x1404f1a1a323440000, 0x14056961a323440000, 0x170ae909a323440000, 0x2d12909a323440000, 0x1450c429a323440000, 0x170a8ba1a323440000, 0x148cf2a1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 176], checked_leaf (checkRow_sound (codes := [0xd52b62a323440000, 0xaae562a323440000, 0x1aa0d916a323440000, 0x272962a323440000, 0x3d5422a323440000, 0x185a8c0ea323440000, 0x2b0e222a323440000, 0x2d0a162a323440000, 0x42aec0ea323440000, 0x6b0a62a323440000, 0x856c62a323440000, 0x30ae90aa323440000, 0x51296aa323440000, 0xc50c42aa323440000, 0x2acc62a323440000, 0x18e16a62a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 193], checked_leaf (checkRow_sound (codes := [0x1406caa2a323440000, 0x168d8a62a323440000, 0xe855c22a323440000, 0x1700a962a323440000, 0xe80a962a323440000, 0x170a8c0ea323440000, 0x140a222ea323440000, 0x290a076a323440000, 0x14855c0ea323440000, 0x140d0a62a323440000, 0x1410ac62a323440000, 0x1461590aa323440000, 0x2d1086aa323440000, 0x1851582aa323440000, 0x1404cc62a323440000, 0x1411aa62a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 194], checked_leaf (checkRow_sound (codes := [0x2b0ca16a323440000, 0x618a76a323440000, 0xc20c436a323440000, 0x3540176a323440000, 0xc540176a323440000, 0x3008caea323440000, 0x1430e222a323440000, 0x1450a162a323440000, 0xa0c4aea323440000, 0x3214c0ea323440000, 0x2940476a323440000, 0x2e601aaa323440000, 0x2d1190aa323440000, 0x2d6042aa323440000, 0x2b08c16a323440000, 0x29c0276a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 259], checked_leaf (checkRow_sound (codes := [0x6540759a22323440000, 0x5568571622323440000, 0x64e855d222323440000, 0x2770b510e2323440000, 0x2b45c1421a323440000, 0x634855d0e2323440000, 0x442d42115a323440000, 0x2940d51a1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 265], checked_leaf (checkRow_sound (codes := [0x44064eba0a323440000, 0x2341aa362a323440000, 0x443055ba0a323440000, 0x45404e560a323440000, 0x694074aa1a323440000, 0x47a8b7260a323440000, 0x44e80ad60a323440000, 0x2770b540ca323440000, 0x2b45a1460a323440000, 0x474615d08a323440000, 0x3a2da2109a323440000, 0x554055c60a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 289], checked_leaf (checkRow_sound (codes := [0x443070da1a323440000, 0x4430559a1a323440000, 0x454052961a323440000, 0x454055c21a323440000, 0x69b560aa1a323440000, 0x4b4562221a323440000, 0x3543c21a1a323440000, 0x554054c61a323440000, 0x434109ea1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324, 290], checked_leaf (checkRow_sound (codes := [0x4403d4ea1a323440000, 0x2381d63a1a323440000, 0x2381b93a1a323440000, 0x2b40519a1a323440000, 0x2740d5421a323440000, 0x69b0acaa1a323440000, 0x4770d6a21a323440000, 0x45a81b1a1a323440000, 0x45701b1a1a323440000, 0x438dc32a1a323440000, 0x4740b0aa1a323440000, 0x23411b4a1a323440000, 0x2740a8ca1a323440000, 0x23411b2a1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324], checked_children (n := 0) [row545, row546, row547, row548, row549, row550, row551, row552, row553, row554, row555, row556, row557, row558, row559, row560, row561, row562] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530], checked_children (n := 1) [row544, row563, row584, row603, row618, row632, row647, row660, row670, row679, row686, row692, row697, row700, row702] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 266, 131], checked_leaf (checkRow_sound (codes := [0x2d60c813313440000, 0x17389c029313440000, 0x16e884629313440000, 0x103aa8621313440000, 0x1758e1013313440000, 0x2d623811313440000, 0x16d81c611313440000, 0x1d8a6a19313440000, 0x145cb5621313440000, 0x5632761313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 266, 137], checked_leaf (checkRow_sound (codes := [0x2d62280b313440000, 0x1738a5019313440000, 0x143884629313440000, 0x1856ab80e313440000, 0x1758e200b313440000, 0x2d622819313440000, 0x143424629313440000, 0x1ae42b80b313440000, 0x3ac48a9313440000, 0x18372c0a9313440000, 0x146ab5819313440000, 0x5ac2959313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 266], checked_children (n := 0) [row540, row541] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 131], checked_leaf (checkRow_sound (codes := [0x19ca84a0b313440000, 0x19caac00b313440000, 0x1052a8623313440000, 0x2d063813313440000, 0x2aa1c60c313440000, 0x1450e1614313440000, 0x182bac60c313440000, 0x145c2260b313440000, 0x1450a560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 133], checked_leaf (checkRow_sound (codes := [0x17429d023313440000, 0x19caa9023313440000, 0x352a881b313440000, 0x1458a021b313440000, 0x1438290a3313440000, 0x10306d0a3313440000, 0x180ac16a4313440000, 0x182ba9624313440000, 0x5a2231b313440000, 0x106a6215b313440000, 0x1850a9624313440000, 0x140a99624313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 134], checked_leaf (checkRow_sound (codes := [0x2d05a823313440000, 0x2aa2161c313440000, 0x3342982b313440000, 0x14541c21c313440000, 0x143a0d0a3313440000, 0x1430650a3313440000, 0x1700446a3313440000, 0x5191723313440000, 0x5a13323313440000, 0x106a53163313440000, 0x140a54623313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 137], checked_leaf (checkRow_sound (codes := [0x1742a501b313440000, 0x185cab80b313440000, 0x2d06281b313440000, 0x3342d80b313440000, 0x1450e260c313440000, 0x14382c08b313440000, 0x180ac468c313440000, 0x146b6260c313440000, 0x5a0a95b313440000, 0x140a9c60c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 138], checked_leaf (checkRow_sound (codes := [0x1ac4e500b313440000, 0x16c59d00b313440000, 0x3554380b313440000, 0x10554460b313440000, 0x2d11a80b313440000, 0x16d0e260c313440000, 0x18656b80b313440000, 0x18396c08b313440000, 0x10316c08b313440000, 0x17010468b313440000, 0x5d1070b313440000, 0x5a1394b313440000, 0x106b1314b313440000, 0x103a1580b313440000, 0x140b1460b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 161], checked_leaf (checkRow_sound (codes := [0x3528382b313440000, 0x144a81623313440000, 0x145883223313440000, 0x3342982b313440000, 0x14510a61c313440000, 0x14541c21c313440000, 0x180a0c69c313440000, 0x1408686a3313440000, 0x140a8c61c313440000, 0x140a62623313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 261], checked_leaf (checkRow_sound (codes := [0x237429d023313440000, 0x279caa9023313440000, 0x1773a8182b313440000, 0x27838a8223313440000, 0x17438290a3313440000, 0x430306d0a3313440000, 0x6228ae06ac313440000, 0x1745d8a62c313440000, 0x2603a2232b313440000, 0x2303a62c2b313440000, 0x27450a162c313440000, 0x1940a9962c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290, 265], checked_leaf (checkRow_sound (codes := [0x175cca500b313440000, 0x1773a8580b313440000, 0x175dc2280b313440000, 0x143342d80b313440000, 0x1b450e260c313440000, 0x174382c08b313440000, 0x1b80ac468c313440000, 0x1746b6260c313440000, 0x1603a3294b313440000, 0x1b40a9c60c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290], checked_children (n := 0) [row531, row532, row533, row534, row535, row536, row537, row538] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 131], checked_leaf (checkRow_sound (codes := [0x2854b0a3323440000, 0x34b7308b323440000, 0x170b5408b323440000, 0x150d4c11b313440000, 0x19575400b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 134], checked_leaf (checkRow_sound (codes := [0x35b8c09b323440000, 0x2d4c09b323440000, 0x145c6509b323440000, 0x14054189b323440000, 0x14540429b323440000, 0x8554c81b32b440000, 0x14294aa1b323440000, 0x2ca6c09b313440000, 0x195aa101b323440000, 0x850a521b323440000, 0x146a53123313440000, 0x8053521b323440000, 0x10a6c09b323440000, 0x10a6a11b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 138], checked_leaf (checkRow_sound (codes := [0x175a1a80b313440000, 0x2e54380b313440000, 0x2e54380b313440000, 0x1a8aa308b323440000, 0x16eb0308b323440000, 0x16a803a8b323440000, 0x1ae0e0a8b323440000, 0x2d42888b323440000, 0x2cb0308b313440000, 0x2d10388b313440000, 0x2caec08b313440000, 0x195aa300b323440000, 0x2d56060b313440000, 0x146b1310b313440000, 0x2dc1070b313440000, 0x10aec08b323440000, 0x10aea10b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 140], checked_leaf (checkRow_sound (codes := [0x1a9a1a82b313440000, 0x3154382b313440000, 0x3154382b313440000, 0x2c52b22b313440000, 0xcb030ab313440000, 0x2e5ab12b313440000, 0x2956062b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 162], checked_leaf (checkRow_sound (codes := [0x31b9c0ab323440000, 0x10ab8ab323440000, 0x181aa30ab323440000, 0x40ab2ab323440000, 0x6acc093323440000, 0x140ac1893323440000, 0x16cc29093323440000, 0x1450c4293323440000, 0x144acaa13323440000, 0x2db0b0a3313440000, 0x2d2ec0a3313440000, 0xac073153323440000, 0x19032b12b313440000, 0x8096b213323440000, 0x140951613323440000, 0x1514b113323440000, 0x282d5113323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 259], checked_leaf (checkRow_sound (codes := [0x1c2854b0a3323440000, 0x3434b7308b323440000, 0x67a0b5408b32b440000, 0x1970d4b113313440000, 0x479575400b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296, 262], checked_leaf (checkRow_sound (codes := [0x2231d2b0ab323440000, 0x620286b0ab323440000, 0x23468750ab323440000, 0x33404458ab323440000, 0x67805282ab323440000, 0x198554b81332b440000, 0x154694ba13323440000, 0x33a8a6c0a3313440000, 0x4391aa302b323440000, 0x2a860a322b323440000, 0x2346a53123313440000, 0x348052b22b323440000, 0x3210a6c0a332b440000, 0x33ae055113323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296], checked_children (n := 0) [row523, row524, row525, row526, row527, row528, row529] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 131], checked_leaf (checkRow_sound (codes := [0x15eaa101a323440000, 0x3316380a313440000, 0x170aa560a323440000, 0x2ca1c60a313440000, 0x1050e9622313440000, 0x14562c60a313440000, 0x16877410a313440000, 0x1ad82c60a313440000, 0x14082b70a313440000, 0x1aba2b10a313440000, 0x2bd4070a313440000, 0x1ad82c60a313440000, 0x2d82c0ca313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 133], checked_leaf (checkRow_sound (codes := [0x143821a1a313440000, 0xe8d2915a313440000, 0xe882c21a313440000, 0x14082971a313440000, 0x1aba2911a313440000, 0x16862031a313440000, 0x28821ada313440000, 0x2e64095a313440000, 0x2ba2115a313440000, 0x1dc2911a313440000, 0x3562911a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 134], checked_leaf (checkRow_sound (codes := [0x15ed0b022313440000, 0x33159822313440000, 0x17052962a323440000, 0x2ca2161a313440000, 0x2ba21622313440000, 0x35a1981a313440000, 0x14581c21a313440000, 0x14516161a313440000, 0x16e129622313440000, 0x1680ec21a313440000, 0x1740e115a313440000, 0x16ba01722313440000, 0xe880435a313440000, 0x12e0cca1a313440000, 0x1ad161622313440000, 0x128044ada313440000, 0x185044762313440000, 0x2d604762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 137], checked_leaf (checkRow_sound (codes := [0x15eaa300a323440000, 0x3316181a313440000, 0x170aa660a323440000, 0x2ba2460a313440000, 0x35a1b80a313440000, 0x1050ec60a313440000, 0x16876610a313440000, 0xe8a2c60a313440000, 0x14081d70a313440000, 0x1aba1912a313440000, 0xe8c2870a313440000, 0x2e02b8ca313440000, 0x2882574a313440000, 0x1dc2b10a313440000, 0x3562b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 138], checked_leaf (checkRow_sound (codes := [0x15d53300a323440000, 0x2b11d80a313440000, 0x12d0ec60a313440000, 0x14312560a313440000, 0x185ad380a323440000, 0x14316162a313440000, 0x16e1ac60a313440000, 0xe81a560a313440000, 0x2b10570a313440000, 0xe8a0570a313440000, 0x1280c4aca313440000, 0x128a058ca313440000, 0x2dc0570a313440000, 0x18560570a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 140], checked_leaf (checkRow_sound (codes := [0x1ae50b01a323440000, 0x17510b81a313440000, 0x1ae50b01a323440000, 0x1d121a1a313440000, 0x2d12161a313440000, 0x3316981a313440000, 0x18511c21a313440000, 0x188b1315a323440000, 0x280ec31a313440000, 0x1ad0e981a313440000, 0x16cd4111a313440000, 0x2b80435a313440000, 0x2b14195a313440000, 0x145aca81a323440000, 0x105ac181a313440000, 0x14336a81a323440000, 0x10306e81a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 145], checked_leaf (checkRow_sound (codes := [0x15ea8b022323440000, 0x170aa9622323440000, 0x2ca19622313440000, 0x2ba21622313440000, 0x1440e9622313440000, 0x14581b222313440000, 0x145611622323440000, 0x146629622313440000, 0x1ad829622313440000, 0xe882b222313440000, 0xe8a11622323440000, 0x1ad829622313440000, 0x1a8011762323440000, 0x2ba19162313440000, 0x28948762313440000, 0x1dc0b162313440000, 0x185060762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 146], checked_leaf (checkRow_sound (codes := [0x1ab199a22313440000, 0x2e971622313440000, 0x2d0e9622313440000, 0x2b169622313440000, 0x2e771622313440000, 0x1dae5222313440000, 0x2eb99622313440000, 0x146ba1622313440000, 0x143169622313440000, 0xc5aec222313440000, 0xc5a29622313440000, 0x145b01622313440000, 0x145b01622313440000, 0x140a21ae2313440000, 0x185a28ce2313440000, 0x140a0cae2313440000, 0x1a8168ce2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 161], checked_leaf (checkRow_sound (codes := [0x15eb0b012323440000, 0x170b29612323440000, 0x35a1981a313440000, 0x10514c61a313440000, 0x14581c21a313440000, 0x168ba111a313440000, 0x1ad829622313440000, 0xe882b222313440000, 0xe8a29622313440000, 0x2e00b8ea313440000, 0x2c029762313440000, 0x28829762313440000, 0x3560b12a313440000, 0x2d640762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 162], checked_leaf (checkRow_sound (codes := [0x1ad11981a313440000, 0x2d0e1622313440000, 0x3316981a313440000, 0x140729622313440000, 0x1450dc222313440000, 0x1ad15911a313440000, 0x2ea0171a313440000, 0x16810331a313440000, 0xe804572a313440000, 0x282c4ae2313440000, 0x2c1610ea313440000, 0x1280458ea313440000, 0x3514b11a313440000, 0x18520571a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 168], checked_leaf (checkRow_sound (codes := [0x146d4b81a313440000, 0x17510b81a313440000, 0x2e0e981a313440000, 0x2e0e981a313440000, 0x1a0b0ba1a313440000, 0x2caec21a313440000, 0x1abaa101a323440000, 0x14416321a313440000, 0x14516161a313440000, 0x17515911a313440000, 0x1b0ae911a313440000, 0x14510331a313440000, 0x14614171a313440000, 0x2e14b11a313440000, 0x1702ee11a313440000, 0x2e14b11a313440000, 0x1702ea11a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 193], checked_leaf (checkRow_sound (codes := [0x2b91916a313440000, 0x14381162a323440000, 0x180c8172a32b440000, 0x56c432a313440000, 0xc53a062a313440000, 0x36a5c62a313440000, 0x146a5462a323440000, 0x143a2162a313440000, 0xc5b1c22a313440000, 0xc5b0162a313440000, 0x14590b0ea313440000, 0x144a8162a323440000, 0x14590162a313440000, 0x14366a82a323440000, 0x143119a2a313440000, 0x14580c62a313440000, 0x1a8b0a62a323440000, 0x1a8a6462a313440000, 0x180aca62a323440000, 0x14066a62a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 261], checked_leaf (checkRow_sound (codes := [0x5543821a1a313440000, 0x34e8d2915a313440000, 0x34e882c21a313440000, 0x554082971a313440000, 0x45aba2911a313440000, 0x556862031a313440000, 0x1428821ada313440000, 0x522e64095a313440000, 0x442ba2115a313440000, 0x141dc2911a313440000, 0x143562911a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 265], checked_leaf (checkRow_sound (codes := [0x1b5eaa300a323440000, 0x643316181a313440000, 0x1770aa660a323440000, 0x142ba2460a313440000, 0x1435a1b80a313440000, 0x15050ec60a313440000, 0x156876610a313440000, 0x14e8a2c60a313440000, 0x154081d70a313440000, 0x45aba1912a313440000, 0x14e8c2870a313440000, 0x142e02b8ca313440000, 0x142882574a313440000, 0x141dc2b10a313440000, 0x143562b10a313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 273], checked_leaf (checkRow_sound (codes := [0x1b5ea8b022323440000, 0x4770aa9622323440000, 0x642ca19622313440000, 0x142ba21622313440000, 0x55440e9622313440000, 0x554581b222313440000, 0x4b45611622323440000, 0x4546629622313440000, 0x35ad829622313440000, 0x34e882b222313440000, 0x1ae8a11622323440000, 0x35ad829622313440000, 0x1ba8011762323440000, 0x442ba19162313440000, 0x6228948762313440000, 0x141dc0b162313440000, 0x3385060762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 289], checked_leaf (checkRow_sound (codes := [0x157390d01a313440000, 0x359d92901a313440000, 0x1435a1981a313440000, 0x150514c61a313440000, 0x554581c21a313440000, 0x3568ba111a313440000, 0x35ad829622313440000, 0x34e882b222313440000, 0x14e8a29622313440000, 0x142e00b8ea313440000, 0x342c029762313440000, 0x1428829762313440000, 0x143560b12a313440000, 0x422d640762313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322, 296], checked_leaf (checkRow_sound (codes := [0x1546d4b81a313440000, 0x157510b81a313440000, 0x142e0e981a313440000, 0x142e0e981a313440000, 0x15a0b0ba1a313440000, 0x642caec21a313440000, 0x47abaa101a323440000, 0x354416321a313440000, 0x154516161a313440000, 0x357515911a313440000, 0x45b0ae911a313440000, 0x354510331a313440000, 0x154614171a313440000, 0x142e14b11a313440000, 0x53702ee11a313440000, 0x142e14b11a313440000, 0x53702ea11a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322], checked_children (n := 0) [row505, row506, row507, row508, row509, row510, row511, row512, row513, row514, row515, row516, row517, row518, row519, row520, row521] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 131], checked_leaf (checkRow_sound (codes := [0x29625612323440000, 0x16870d612323440000, 0x1a961ca12323440000, 0x16e614a0a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 134], checked_leaf (checkRow_sound (codes := [0x18151da1a323440000, 0xc294ea1a323440000, 0x650da1a323440000, 0x2a6561a323440000, 0x182a5ca1a323440000, 0x2912a61a323440000, 0x1a90e2a1a323440000, 0xc50a521a323440000, 0x4c6aa1a323440000, 0xc5872a1a323440000, 0xc053521a323440000, 0x17508d81a323440000, 0x1b50a1a1a323440000, 0x284688da323440000, 0x18a6c09a323440000, 0x18a6a11a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 138], checked_leaf (checkRow_sound (codes := [0x18351da0a323440000, 0x18294ba1a323440000, 0x2ae560a323440000, 0x2b95560a323440000, 0x2b12a60a323440000, 0x1ab0e2a0a323440000, 0xc50a560a323440000, 0x14396a60a323440000, 0xc052962a323440000, 0x1450c58ca323440000, 0x18540474a323440000, 0x2d80568a323440000, 0x14560270a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 140], checked_leaf (checkRow_sound (codes := [0xe535a1a323440000, 0x2658da1a323440000, 0x14ed02a1a323440000, 0x175aa021a323440000, 0x1710a6a1a323440000, 0x175a8881a323440000, 0x1740b1a1a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 146], checked_leaf (checkRow_sound (codes := [0x18274ba22323440000, 0x554b622323440000, 0x22ee622323440000, 0x18354ba22323440000, 0x2b355622323440000, 0x5a5a622323440000, 0x183a5aa22323440000, 0x14336a622323440000, 0xc056b222323440000, 0xc0569622323440000, 0x186a81762323440000, 0x180a81762323440000, 0x172a310e2323440000, 0x140468ce2323440000, 0x140a0baa2323440000, 0x1403686a2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 162], checked_leaf (checkRow_sound (codes := [0x18474ba12323440000, 0x52e5612323440000, 0x2d70d612323440000, 0x2c35561a323440000, 0x184a5aa1a323440000, 0x14436a61a323440000, 0xc096b212323440000, 0xc0969612323440000, 0x52c58d2323440000, 0x2e1290d2323440000, 0x185044752323440000, 0x1d14b112323440000, 0x185205712323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 168], checked_leaf (checkRow_sound (codes := [0x3350da1a323440000, 0x3454ba1a323440000, 0x1730a1a1a323440000, 0x2b0a521a323440000, 0x290a561a323440000, 0x2c14b09a323440000, 0x2a14b11a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 176], checked_leaf (checkRow_sound (codes := [0x3550b62a323440000, 0x1670d62a323440000, 0x1ab08d82a323440000, 0x1a5a8162a323440000, 0x174a8162a323440000, 0x4a0baaa323440000, 0x32ace62a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 194], checked_leaf (checkRow_sound (codes := [0xb12a62a323440000, 0x18b0e2a2a323440000, 0xc30a522a323440000, 0xc10a562a323440000, 0x16005a76a323440000, 0x19c05a16a323440000, 0x1c20276a323440000, 0x2a80336a323440000, 0xea80176a323440000, 0x17308d82a323440000, 0x1730a1a2a323440000, 0x1ac0a962a323440000, 0x1402c58ea323440000, 0x161290ea323440000, 0x18204476a323440000, 0x1c14b0aa323440000, 0x2c2056aa323440000, 0x2b08b12a323440000, 0x14320272a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 259], checked_leaf (checkRow_sound (codes := [0x442e62560a323440000, 0x176858d622323440000, 0x26ee614a0a323440000, 0x276e614a0a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 266], checked_leaf (checkRow_sound (codes := [0x238351da0a323440000, 0x158294ba1a323440000, 0x4202ae560a323440000, 0x222b95560a323440000, 0x422b12a60a323440000, 0x43ab0e2a0a323440000, 0x22c50a560a323440000, 0x634396a60a323440000, 0x14c052962a323440000, 0x23450c58ca323440000, 0x438540474a323440000, 0x322d80568a323440000, 0x234560270a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 290], checked_leaf (checkRow_sound (codes := [0x1584b8ba1a323440000, 0x2206363a1a323440000, 0x198454ba1a323440000, 0x222c35561a323440000, 0x1984a5aa1a323440000, 0x634436a61a323440000, 0x654096b21a323440000, 0x15409b1a1a323440000, 0x237036b81a323440000, 0x4570b19a1a323440000, 0x2358c74a1a323440000, 0x1a2d08b11a323440000, 0x234520271a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324, 296], checked_leaf (checkRow_sound (codes := [0x163350da1a323440000, 0x183454ba1a323440000, 0x27730a1a1a323440000, 0x262b0a521a323440000, 0x22290a561a323440000, 0x182c14b09a323440000, 0x142a14b11a323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324], checked_children (n := 0) [row491, row492, row493, row494, row495, row496, row497, row498, row499, row500, row501, row502, row503] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532], checked_children (n := 1) [row490, row504, row522, row530, row539, row542] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 261, 131], checked_leaf (checkRow_sound (codes := [0x166a53021713440000, 0x1a5a51023713440000, 0x141a1380d713440000, 0x184a10363713440000, 0x133a55021713440000, 0x144a11223713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 261], checked_children (n := 0) [row488] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 262, 133], checked_leaf (checkRow_sound (codes := [0x6a0b88c713440000, 0x18560c08c713440000, 0x186b62159713440000, 0x12860aa0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 262], checked_children (n := 0) [row486] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a5a53021713440000, 0x34a55621713440000, 0x2bb01a11713440000, 0x29a23811713440000, 0x144a23211713440000, 0x135a53021713440000, 0x144a13221713440000, 0x28a1470d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273, 133], checked_leaf (checkRow_sound (codes := [0x1a5a54019713440000, 0x31b5521c713440000, 0x18560c08c713440000, 0x140c65899713440000, 0x28960299713440000, 0x135a54019713440000, 0x144a14219713440000, 0x28d5405d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273, 134], checked_leaf (checkRow_sound (codes := [0x2bb02a09713440000, 0x181685224713440000, 0x1856090a4713440000, 0x14082c689713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273, 137], checked_leaf (checkRow_sound (codes := [0x29a22819713440000, 0x144a22219713440000, 0x140365899713440000, 0x128a04299713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273, 262], checked_leaf (checkRow_sound (codes := [0x672ba0aa21713440000, 0x458168522c713440000, 0x6930b4b0a1713440000, 0x4b4080c6a9713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273], checked_children (n := 0) [row480, row481, row482, row483, row484] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 131], checked_leaf (checkRow_sound (codes := [0x18d29c02c713440000, 0x1ab28c02c713440000, 0x2b2a022c713440000, 0x1412a062c713440000, 0x16ba21811713440000, 0x2ba09a14713440000, 0x2db0b214713440000, 0x145d5c214713440000, 0x144a32221713440000, 0x16bc4222c713440000, 0x16808b22c713440000, 0x28ba0354713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 133], checked_leaf (checkRow_sound (codes := [0x18d29d024713440000, 0x1ab28d024713440000, 0x141aa021c713440000, 0x5d63889713440000, 0x1706690a4713440000, 0x28b0829c713440000, 0x145d5a224713440000, 0x145762109713440000, 0x16808d21c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 134], checked_leaf (checkRow_sound (codes := [0x16ba0a821713440000, 0x2ba0aa0c713440000, 0x296a522c713440000, 0x5d598a1713440000, 0x18166c0ac713440000, 0x1406652ac713440000, 0x140d602a1713440000, 0x5b90321713440000, 0x145751121713440000, 0x17305622c713440000, 0x28354161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 137], checked_leaf (checkRow_sound (codes := [0x18d2a501c713440000, 0x1452a521c713440000, 0x16ba22809713440000, 0x2db0a21c713440000, 0x5d63889713440000, 0x14066c2ac713440000, 0x28b8c29c713440000, 0x145d6221c713440000, 0x145742809713440000, 0x28aa035c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 140], checked_leaf (checkRow_sound (codes := [0x1894e502c713440000, 0x1a946501c713440000, 0x2950521c713440000, 0x18154421c713440000, 0x16d11a809713440000, 0x3614aa0c713440000, 0x2956521c713440000, 0x5b33889713440000, 0x17034c09c713440000, 0x14036529c713440000, 0x145b13109713440000, 0x145a13809713440000, 0x16e21521c713440000, 0x170051a1c713440000, 0x28b14149713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 145], checked_leaf (checkRow_sound (codes := [0x1ab2a500c713440000, 0x2d2a560c713440000, 0x31aa322c713440000, 0x2ba0aa0c713440000, 0x2db1a20c713440000, 0x296ac22c713440000, 0x17066c08c713440000, 0x28b0328c713440000, 0x140d4c68c713440000, 0x16809d20c713440000, 0x17060aa0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 261], checked_leaf (checkRow_sound (codes := [0x29b529d00c713440000, 0x297528d01c713440000, 0x2b41aa021c713440000, 0x6a05d61899713440000, 0x677066e08c713440000, 0x6a28b0829c713440000, 0x6385baa21c713440000, 0x2345362119713440000, 0x296808d21c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 265], checked_leaf (checkRow_sound (codes := [0x238d2a501c713440000, 0x2d452a521c713440000, 0x6369a22819713440000, 0x6a2db0a21c713440000, 0x6206365899713440000, 0x674066c2ac713440000, 0x6a28b8c29c713440000, 0x5345d6221c713440000, 0x2345342819713440000, 0x2228aa035c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274, 268], checked_leaf (checkRow_sound (codes := [0x23894e502c713440000, 0x27a946501c713440000, 0x262950521c713440000, 0x278154421c713440000, 0x676d10a819713440000, 0x163614aa0c713440000, 0x642956521c713440000, 0x6606b0d899713440000, 0x677034c09c713440000, 0x674036529c713440000, 0x2745b11119713440000, 0x2745a11819713440000, 0x276e21521c713440000, 0x2770051a1c713440000, 0x2228b14159713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274], checked_children (n := 0) [row470, row471, row472, row473, row474, row475, row476, row477, row478] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 131], checked_leaf (checkRow_sound (codes := [0x17529d021713440000, 0x1ad28b024713440000, 0x1052a8621713440000, 0x2d063811713440000, 0x1aa09a24713440000, 0x14510b214713440000, 0x142b73224713440000, 0x145c22609713440000, 0x14508b224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 133], checked_leaf (checkRow_sound (codes := [0x17529c029713440000, 0x1ad28c01c713440000, 0x352a8819713440000, 0x1458a0219713440000, 0x51a1899713440000, 0x1430640a9713440000, 0x28b0829c713440000, 0x186aac21c713440000, 0x143a6210d713440000, 0x175a42819713440000, 0x14508c21c713440000, 0x140aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 134], checked_leaf (checkRow_sound (codes := [0x2d05a821713440000, 0x1aa0ca0c713440000, 0x2942322c713440000, 0x18342c221713440000, 0x518b8a1713440000, 0x1450630a1713440000, 0x1408606a9713440000, 0x145c1460c713440000, 0x146b1318d713440000, 0x135053a21713440000, 0x1a8a1070d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 137], checked_leaf (checkRow_sound (codes := [0x2c2a6a19713440000, 0x1052b4a19713440000, 0x2d062819713440000, 0x2942c21c713440000, 0x14510a21c713440000, 0x51a3889713440000, 0x180b0529c713440000, 0x146aac21c713440000, 0x183b0222d713440000, 0x140aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 138], checked_leaf (checkRow_sound (codes := [0x1754ec009713440000, 0x1ad45c00c713440000, 0x35543809713440000, 0x105544609713440000, 0x2d11a809713440000, 0x11d10aa0d713440000, 0x18656b809713440000, 0x185103889713440000, 0x143125089713440000, 0x170104689713440000, 0x5d10709713440000, 0x18556b809713440000, 0x175a13809713440000, 0x103a15809713440000, 0x140b14609713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 140], checked_leaf (checkRow_sound (codes := [0x1a954c01c713440000, 0x1a946c01c713440000, 0x29585819713440000, 0x105544219713440000, 0x16e10a819713440000, 0x1614ca0c713440000, 0x2a16320c713440000, 0x18212c219713440000, 0xb0d899713440000, 0x140325099713440000, 0x14531310d713440000, 0x18581521d713440000, 0x175215819713440000, 0x105055819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 145], checked_leaf (checkRow_sound (codes := [0x1ad29c00c713440000, 0x352ac60c713440000, 0x35aab221713440000, 0x1aa0ca0c713440000, 0x14511a20c713440000, 0x183425221713440000, 0x1430650a1713440000, 0x28b0328c713440000, 0x14014c68c713440000, 0x14509c20c713440000, 0x103a0a829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a94e5021713440000, 0x199465025713440000, 0x141505621713440000, 0x145503221713440000, 0x172119829713440000, 0x1a04ca2c713440000, 0x182a5c22c713440000, 0x2b565221713440000, 0x632b8a9713440000, 0x1752330a1713440000, 0x288432ac713440000, 0x1403606a1713440000, 0x142b9c22c713440000, 0x5d1030d713440000, 0x143b1110d713440000, 0x143a1180d713440000, 0x1b0a5a22c713440000, 0x173056a21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 259], checked_leaf (checkRow_sound (codes := [0x237529d021713440000, 0x232d2b3021713440000, 0x23052a8621713440000, 0x622d063811713440000, 0x461dc09a14713440000, 0x4b4510b214713440000, 0x4346b73214713440000, 0x2945c2260d713440000, 0x594614b214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 265], checked_leaf (checkRow_sound (codes := [0x222c2a6a19713440000, 0x23052b4a19713440000, 0x622d062819713440000, 0x442942c21c713440000, 0x4b4510a21c713440000, 0x5206065899713440000, 0x4380b0529c713440000, 0x2346aac21c713440000, 0x2946b0221d713440000, 0x2340aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276, 266], checked_leaf (checkRow_sound (codes := [0x6975aca00c713440000, 0x2c3545ca0c713440000, 0x262b501a0c713440000, 0x4c2db0a60c713440000, 0x623215ca0c713440000, 0x659a14ca0c713440000, 0x43855a3a0c713440000, 0x47aba2908c713440000, 0x694614b08c713440000, 0x4a2da2168c713440000, 0x6372a2c60c713440000, 0x2370193a0c713440000, 0x27abc11a0c713440000, 0x2743c11a0c713440000, 0x434056c60c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276], checked_children (n := 0) [row458, row459, row460, row461, row462, row463, row464, row465, row466, row467, row468] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 133], checked_leaf (checkRow_sound (codes := [0x14435322c713440000, 0x141b1021c713440000, 0x1407412ac713440000, 0x28b0829c713440000, 0x30b5505c713440000, 0x14095521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 134], checked_leaf (checkRow_sound (codes := [0x2d283224713440000, 0x296a522c713440000, 0x140a0b2a4713440000, 0x1403086ac713440000, 0x286ad064713440000, 0x14097260c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 145], checked_leaf (checkRow_sound (codes := [0x2d86a60c713440000, 0x185313a0c713440000, 0x29a1a80c713440000, 0x144a1a20c713440000, 0x144681a0c713440000, 0x28c4388c713440000, 0x28b0328c713440000, 0x2894168c713440000, 0x140a5070c713440000, 0x2835310c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 146], checked_leaf (checkRow_sound (codes := [0x2b342224713440000, 0x141a81624713440000, 0x141a83224713440000, 0x2da5a224713440000, 0x296ad224713440000, 0x286682a4713440000, 0x28a432a4713440000, 0x140d6028c713440000, 0x140558a64713440000, 0x286ad064713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 148], checked_leaf (checkRow_sound (codes := [0x141a9d224713440000, 0x144a8160c713440000, 0x14588320c713440000, 0x2942b224713440000, 0x14505a224713440000, 0x2b52d20c713440000, 0x28a432a4713440000, 0x14086868c713440000, 0x140aab224713440000, 0x140a6260c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 262], checked_leaf (checkRow_sound (codes := [0x442c681a0c713440000, 0x4544681a0c713440000, 0x674572908c713440000, 0x6a28b0168c713440000, 0x2345622a0c713440000, 0x43408ad60c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 274], checked_leaf (checkRow_sound (codes := [0x4783b8aa0c713440000, 0x4744b4220c713440000, 0x2744681a0c713440000, 0x4784d4aa0c713440000, 0x62352a6a0c713440000, 0x674576108c713440000, 0x4c2d95908c713440000, 0x474594028c713440000, 0x474614aa0c713440000, 0x2345222a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289, 276], checked_leaf (checkRow_sound (codes := [0x2235283a0c713440000, 0x2b44a8160c713440000, 0x2b4588320c713440000, 0x142b421a0c713440000, 0x4582159a0c713440000, 0x642b52d20c713440000, 0x1c2d94b08c713440000, 0x534584068c713440000, 0x154054ba0c713440000, 0x2340a6260c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289], checked_children (n := 0) [row449, row450, row451, row452, row453, row454, row455, row456] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 131], checked_leaf (checkRow_sound (codes := [0x19d34c014713440000, 0x1ad343214713440000, 0x175341614713440000, 0x15d061a14713440000, 0x18a14ba24713440000, 0x2d14b214713440000, 0x17628b024713440000, 0x15ea42224713440000, 0x2d08b224713440000, 0x175c85224713440000, 0x172b43064713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 133], checked_leaf (checkRow_sound (codes := [0x19d34a024713440000, 0x29aab224713440000, 0xdaa821c713440000, 0x2e06109c713440000, 0x1430292a4713440000, 0x169c2909c713440000, 0x17628c01c713440000, 0x14116221c713440000, 0x2d08c21c713440000, 0x173a85224713440000, 0x175a83064713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 134], checked_leaf (checkRow_sound (codes := [0x15d04aa24713440000, 0x2956b224713440000, 0xb42e224713440000, 0x185a4b0a4713440000, 0x1680432a4713440000, 0x1682052a4713440000, 0x198a6a224713440000, 0x141153224713440000, 0x143a10364713440000, 0x145a10664713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 137], checked_leaf (checkRow_sound (codes := [0x2d2ac21c713440000, 0x29aac21c713440000, 0x18a14ca1c713440000, 0x2956521c713440000, 0x2d14a21c713440000, 0x14302c28c713440000, 0x143220a8c713440000, 0x16e22b08c713440000, 0x17528414c713440000, 0x169c8314c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 138], checked_leaf (checkRow_sound (codes := [0x7541ca0c713440000, 0x1ada1a20c713440000, 0x18d41ca0c713440000, 0xd54460c713440000, 0x15d10aa0c713440000, 0x32a5ca0c713440000, 0xd533a0c713440000, 0x2e10b08c713440000, 0x16bd4108c713440000, 0x16810328c713440000, 0x14510168c713440000, 0x15e54c00c713440000, 0x15ea1420c713440000, 0x143111a0c713440000, 0x2ba1180c713440000, 0x2a14c60c713440000, 0x1b1560c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 140], checked_leaf (checkRow_sound (codes := [0x1a9a6201c713440000, 0x169b8221c713440000, 0x2d55c20c713440000, 0xd54421c713440000, 0x16830aa1c713440000, 0x190a5ca0c713440000, 0x2ab2b20c713440000, 0xa12e21c713440000, 0x17520c09c713440000, 0x14005ca8c713440000, 0x141103a8c713440000, 0x17545c00c713440000, 0x17521421c713440000, 0x140b1320c713440000, 0x2d05181c713440000, 0x17542c21c713440000, 0x14511035c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 145], checked_leaf (checkRow_sound (codes := [0x19d36200c713440000, 0x17534260c713440000, 0x1a9c83a0c713440000, 0x15d062a0c713440000, 0x18a15ca0c713440000, 0x2d15a20c713440000, 0x2b40ea0c713440000, 0x2e06308c713440000, 0x1a9b4308c713440000, 0x16ea1c08c713440000, 0x168a0868c713440000, 0x17629c00c713440000, 0x2d09c20c713440000, 0x2ba0a80c713440000, 0x2a22c60c713440000, 0x1a9c83a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 146], checked_leaf (checkRow_sound (codes := [0x19d54c00c713440000, 0x19d40ca0c713440000, 0x2d54420c713440000, 0x2b581a0c713440000, 0x14d132a0c713440000, 0x36d4aa0c713440000, 0xb52e22c713440000, 0x143b2908c713440000, 0x2bb2908c713440000, 0x1b5a0b08c713440000, 0x5b2828c713440000, 0x18dc14a0c713440000, 0x18054ca0c713440000, 0x14115580c713440000, 0x3054ca0c713440000, 0x29116a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 148], checked_leaf (checkRow_sound (codes := [0x1a941ca0c713440000, 0x1a941ca0c713440000, 0x2954460c713440000, 0x2d54320c713440000, 0xe8332a0c713440000, 0x15a131a0c713440000, 0x30d4aa0c713440000, 0x1a13520c713440000, 0x2832b08c713440000, 0x1ada0b08c713440000, 0x2d22868c713440000, 0x1a8313a0c713440000, 0x30559a0c713440000, 0x1d05580c713440000, 0x654ba0c713440000, 0x531560c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 161], checked_leaf (checkRow_sound (codes := [0x2d29c22c713440000, 0x29a9c22c713440000, 0x29a8422c713440000, 0xda8322c713440000, 0x18a05ca2c713440000, 0x2956322c713440000, 0x2d05a22c713440000, 0xb42622c713440000, 0x31c5ca2c713440000, 0x35a6322c713440000, 0x28a5c22c713440000, 0x28a6162c713440000, 0x30c8436c713440000, 0x3308436c713440000, 0x28a9c22c713440000, 0x2b16222c713440000, 0x5a9c22c713440000, 0x1a6262c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 168], checked_leaf (checkRow_sound (codes := [0x1a9a1a22c713440000, 0x7141ca2c713440000, 0x1a9a0a62c713440000, 0x4042b36c713440000, 0x19105c16c713440000, 0xa10336c713440000, 0x505a36c713440000, 0x4210636c713440000, 0x1814c2ac713440000, 0x1403032ac713440000, 0x14e14b0ac713440000, 0x1411052ac713440000, 0x1ae42c22c713440000, 0x19d42c22c713440000, 0x195a1c06c713440000, 0x1d11036c713440000, 0x1ad41c06c713440000, 0x2d11066c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 259], checked_leaf (checkRow_sound (codes := [0x69ad34b014713440000, 0x69ad343214713440000, 0x6975341614713440000, 0x675d061a14713440000, 0x198e14ba14713440000, 0x682d14b214713440000, 0x1988d4ba14713440000, 0x6798a65214713440000, 0x6980b4b214713440000, 0x1745185394713440000, 0x1572b43074713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 261], checked_leaf (checkRow_sound (codes := [0x69ad34a01c713440000, 0x29a9aa821c713440000, 0x280daa821c713440000, 0x6985a6109c713440000, 0x594602929c713440000, 0x1969c2909c713440000, 0x2b7628c01c713440000, 0x294116221c713440000, 0x2a2d08c21c713440000, 0x296ec8521c713440000, 0x2975a8605c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 262], checked_leaf (checkRow_sound (codes := [0x659aa0ca0c713440000, 0x4573431a0c713440000, 0x442b431a0c713440000, 0x462b14c08c713440000, 0x47aba2908c713440000, 0x6968a0168c713440000, 0x221e154a0c713440000, 0x2343194a0c713440000, 0x222b196a0c713440000, 0x2205d5560c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 265], checked_leaf (checkRow_sound (codes := [0x2c2d2ac21c713440000, 0x2c29aac21c713440000, 0x158a14ca1c713440000, 0x642956521c713440000, 0x682d14a21c713440000, 0x474302c28c713440000, 0x5743220a8c713440000, 0x596e22b08c713440000, 0x277528414c713440000, 0x1969c8314c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 266], checked_leaf (checkRow_sound (codes := [0x227541ca0c713440000, 0x69ada1a20c713440000, 0x238d41ca0c713440000, 0x220d54460c713440000, 0x675d10aa0c713440000, 0x6432a5ca0c713440000, 0x620d533a0c713440000, 0x582e10b08c713440000, 0x476bd4108c713440000, 0x596810328c713440000, 0x594510168c713440000, 0x275e54c00c713440000, 0x275ea1420c713440000, 0x2743111a0c713440000, 0x262ba1180c713440000, 0x542a14c60c713440000, 0x2201b1560c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304, 268], checked_leaf (checkRow_sound (codes := [0x47a9a6201c713440000, 0x4769b8221c713440000, 0x2c2d55c20c713440000, 0x260d54421c713440000, 0x676830aa1c713440000, 0x1590a5ca0c713440000, 0x642ab2b20c713440000, 0x540a12e21c713440000, 0x477520c09c713440000, 0x1b4005ca8c713440000, 0x5341103a8c713440000, 0x1b7545c00c713440000, 0x277521421c713440000, 0x2940b1320c713440000, 0x262d05181c713440000, 0x277542c21c713440000, 0x274511035c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304], checked_children (n := 0) [row431, row432, row433, row434, row435, row436, row437, row438, row439, row440, row441, row442, row443, row444, row445, row446, row447] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 133], checked_leaf (checkRow_sound (codes := [0x166a5c00a713440000, 0x1a5a4c01a713440000, 0x1adc4380a713440000, 0x141b2021a713440000, 0x1a814c21a713440000, 0x1ac16c21a713440000, 0x16902c21a713440000, 0x12e16c21a713440000, 0x168c2981a713440000, 0x12814c21a713440000, 0x145c20a5a713440000, 0x17500531a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 134], checked_leaf (checkRow_sound (codes := [0x1ac1ac60a713440000, 0x1ae023a0a713440000, 0x12b1ac18a713440000, 0x168c2b80a713440000, 0x145624a0a713440000, 0x18502d70a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 145], checked_leaf (checkRow_sound (codes := [0x1a5a5c00a713440000, 0x34a6c60a713440000, 0x31b6b222713440000, 0x12e15c22a713440000, 0x12815c20a713440000, 0x1a862522a713440000, 0x13514466a713440000, 0x175003a62713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 146], checked_leaf (checkRow_sound (codes := [0x18d2e5022713440000, 0x1ab265022713440000, 0x2b305222713440000, 0x141305622713440000, 0x141b03222713440000, 0x16e19d222713440000, 0x1ae14e622713440000, 0x16902322a713440000, 0x1a8628362713440000, 0x12b06622a713440000, 0x16805d222713440000, 0x1a862d222713440000, 0x14511d222713440000, 0x10562522a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 148], checked_leaf (checkRow_sound (codes := [0x1752ec00a713440000, 0x1ad25c022713440000, 0x3534380a713440000, 0x10534460a713440000, 0x14590320a713440000, 0x1a8b5c222713440000, 0x168ba110a713440000, 0x16816320a713440000, 0x16814b80a713440000, 0x12e063a0a713440000, 0x28a44362713440000, 0x12814894a713440000, 0x2d118362713440000, 0x2d06414a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 161], checked_leaf (checkRow_sound (codes := [0x2b845222713440000, 0x14435d222713440000, 0x141941622713440000, 0x141b03222713440000, 0x2d1b5062713440000, 0x175003a62713440000, 0x14511d222713440000, 0x145634222713440000, 0x2d818362713440000, 0x14502c662713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 176], checked_leaf (checkRow_sound (codes := [0x1ad25c022713440000, 0x17521c222713440000, 0x29b5c222713440000, 0x17520c622713440000, 0xdb43222713440000, 0x1ad25c022713440000, 0x15ea44222713440000, 0x141163222713440000, 0x2d05c222713440000, 0x2ba09822713440000, 0x175c2c222713440000, 0x173a2c222713440000, 0x16ea1c062713440000, 0x143a20362713440000, 0x175a1c062713440000, 0x145a20662713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 262], checked_leaf (checkRow_sound (codes := [0x23ac1ac60a713440000, 0x23ae023a0a713440000, 0x232b1ac18a713440000, 0x2368c2b80a713440000, 0x2345624a0a713440000, 0x238502d70a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 274], checked_leaf (checkRow_sound (codes := [0x238d2e5022713440000, 0x27ab265022713440000, 0x262b305222713440000, 0x2341305622713440000, 0x2b41b03222713440000, 0x236e19d222713440000, 0x23ae14e622713440000, 0x296902322a713440000, 0x27a8628362713440000, 0x272b06622a713440000, 0x296805d222713440000, 0x27a862d222713440000, 0x234511d222713440000, 0x270562522a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 276], checked_leaf (checkRow_sound (codes := [0x23752ec00a713440000, 0x2bad25c022713440000, 0x223534380a713440000, 0x230534460a713440000, 0x2b4590320a713440000, 0x23a8b5c222713440000, 0x2768ba110a713440000, 0x296816320a713440000, 0x236814b80a713440000, 0x232e063a0a713440000, 0x2628a44362713440000, 0x232814894a713440000, 0x222d118362713440000, 0x222d06414a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321, 304], checked_leaf (checkRow_sound (codes := [0x2bad25c022713440000, 0x2b7521c222713440000, 0x2c29b5c222713440000, 0x2b7520c622713440000, 0x280db43222713440000, 0x2bad25c022713440000, 0x275ea44222713440000, 0x2941163222713440000, 0x2a2d05c222713440000, 0x262ba09822713440000, 0x1775c2c222713440000, 0x2773a2c222713440000, 0x1b6ea1c062713440000, 0x2743a20362713440000, 0x2b75a1c062713440000, 0x2945a20662713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321], checked_children (n := 0) [row419, row420, row421, row422, row423, row424, row425, row426, row427, row428, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 131], checked_leaf (checkRow_sound (codes := [0x180b4b212723440000, 0x1b0359a22523440000, 0xe835d222523440000, 0x14dc250ca523440000, 0xd818aca523440000, 0xdc250ca523440000, 0x14561ca0a523440000, 0x1d83505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 133], checked_leaf (checkRow_sound (codes := [0x585ba0a523440000, 0x185a5c60a523440000, 0x30aa121a723440000, 0x318a9a1a723440000, 0x14035ca0a523440000, 0x1b035ca0a523440000, 0x17006d60a523440000, 0x1ad22c0ca523440000, 0x35a408ca523440000, 0x3522c0ca523440000, 0x143a1c22a523440000, 0x1da3505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 134], checked_leaf (checkRow_sound (codes := [0x5859a1a523440000, 0x185a6161a523440000, 0x18586b21a523440000, 0x31a5ca1a523440000, 0xe836c21a523440000, 0xc812b22a523440000, 0x35c04aca523440000, 0x146a058ca523440000, 0x28b0674a523440000, 0x35a0570a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 137], checked_leaf (checkRow_sound (codes := [0x58cba0a523440000, 0x30aa320a723440000, 0x2886a21a723440000, 0x29ae560a523440000, 0x180b5a20a723440000, 0x18895aa0a723440000, 0xe806d60a523440000, 0x35c2c05a523440000, 0x2ea3505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 138], checked_leaf (checkRow_sound (codes := [0x58d9a0a523440000, 0x185ae160a523440000, 0x185b0b21a523440000, 0x2895320a723440000, 0x2995560a723440000, 0x140a5c21a523440000, 0xe82ec22a523440000, 0x1a812b22a523440000, 0x17506c0ca523440000, 0x1450c42ca523440000, 0x35a018ca523440000, 0x28b0174a523440000, 0x1450cca0a523440000, 0x181a0570a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 140], checked_leaf (checkRow_sound (codes := [0x42d9a2a523440000, 0x144acd60a523440000, 0x14570d21a523440000, 0x14435d21a523440000, 0x183a5c22a523440000, 0xc89ab22a523440000, 0xc89a962a523440000, 0x16e1290ca523440000, 0x2c0c1aca523440000, 0x1450c52ca523440000, 0x1858052ea523440000, 0x1450e521a523440000, 0x18580566a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 145], checked_leaf (checkRow_sound (codes := [0x185a59622523440000, 0x30a8b222723440000, 0x29acd622523440000, 0x31a5ba22523440000, 0x1ad20c0ea523440000, 0xdc290e2523440000, 0x185b002ea523440000, 0x14521ca0a523440000, 0x143a1d222523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 146], checked_leaf (checkRow_sound (codes := [0x6ad9a0a523440000, 0x28ae160a523440000, 0x28353222723440000, 0x3154ba22723440000, 0x29355622723440000, 0x1b0acca0a523440000, 0xe8aec20a523440000, 0xc816b222523440000, 0x1a816b222523440000, 0xd0c4aca523440000, 0x3514c0ca523440000, 0x29a0474a523440000, 0x2d0cc14a523440000, 0x29a0674a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 148], checked_leaf (checkRow_sound (codes := [0x18474ba0a523440000, 0x52e560a523440000, 0x2d70d60a523440000, 0x2c35560a723440000, 0x184a5aa0a723440000, 0x14436a60a723440000, 0xc096b20a523440000, 0xc096960a523440000, 0x52c58ca523440000, 0x2e1290ca523440000, 0x18504474a523440000, 0x1d14b10a523440000, 0x18520570a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 161], checked_leaf (checkRow_sound (codes := [0x30b0b212723440000, 0x2886b212723440000, 0x29b0d61a523440000, 0x2986d612723440000, 0x14563421a523440000, 0x143a2521a523440000, 0x14502c65a523440000, 0x2bb0035a523440000, 0x2ea3505a523440000, 0x170a18a5a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 168], checked_leaf (checkRow_sound (codes := [0x184a4ba1a523440000, 0x5b0b21a523440000, 0x42ee21a523440000, 0x181b0ba1a523440000, 0x29aec21a523440000, 0x5a5c21a523440000, 0x181a5ca1a523440000, 0x141aec21a523440000, 0x4096b21a523440000, 0x14036961a523440000, 0x186a2335a523440000, 0x180a2335a523440000, 0x174a3305a523440000, 0x1408e8c5a523440000, 0x140a0bb1a523440000, 0x140ae831a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 176], checked_leaf (checkRow_sound (codes := [0x181ae162a523440000, 0x1d70d22a523440000, 0x1c35d22a523440000, 0x172962a523440000, 0x1adc22a523440000, 0x143b9c22a523440000, 0xc436b22a523440000, 0x876b22a523440000, 0x1b0ba2a523440000, 0x28cec22a523440000, 0x2b0f422a523440000, 0x1d0e522a523440000, 0x1acc62a523440000, 0x288eb22a523440000, 0xc0a0bb2a523440000, 0xc0ae832a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 193], checked_leaf (checkRow_sound (codes := [0x180a5a22a723440000, 0x1b02cca2a523440000, 0xe835c22a523440000, 0xc812b22a523440000, 0x1a812b22a523440000, 0x170b1a22a723440000, 0x15886b22a523440000, 0x1410eb22a523440000, 0x14030ba2a523440000, 0x14519c22a523440000, 0x306e206ab23440000, 0x1850a066ab23440000, 0x1402cc62a523440000, 0x14511b22a523440000, 0x1850b066ab23440000, 0x3515b06a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 194], checked_leaf (checkRow_sound (codes := [0x290cc16a523440000, 0x1b10cc16a523440000, 0xc10c436a523440000, 0xd80336a523440000, 0x18580336a523440000, 0x1a914c0ea523440000, 0x1402c42ea523440000, 0x1410c52ea523440000, 0xe1290ea523440000, 0x1858052ea523440000, 0x1430f422a523440000, 0x1430e522a523440000, 0x1c1ab06a523440000, 0x18580566a523440000, 0x1d1ab06a523440000, 0x185c0566a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 259], checked_leaf (checkRow_sound (codes := [0x554074b222523440000, 0x35b0359a22523440000, 0x64e835d222523440000, 0x354dc250ca523440000, 0x640d818aca523440000, 0x340dc250ca523440000, 0x454561ca0a523440000, 0x141d83505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 265], checked_leaf (checkRow_sound (codes := [0x54058cba0a523440000, 0x2a30aa320a723440000, 0x282886a21a723440000, 0x1429ae560a523440000, 0x6980b5a20a723440000, 0x198895aa0a723440000, 0x44e806d60a523440000, 0x1435c2c05a523440000, 0x342ea3505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 266], checked_leaf (checkRow_sound (codes := [0x54058d9a0a523440000, 0x4585ae160a523440000, 0x4585b0b21a523440000, 0x282895320a723440000, 0x222995560a723440000, 0x5540a5c21a523440000, 0x64e82ec22a523440000, 0x35a812b22a523440000, 0x357506c0ca523440000, 0x65450c42ca523440000, 0x3435a018ca523440000, 0x6428b0174a523440000, 0x35450cca0a523440000, 0x3381a0570a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 273], checked_leaf (checkRow_sound (codes := [0x4585a59622523440000, 0x2a30a8b222723440000, 0x1429acd622523440000, 0x4231a5ba22523440000, 0x35ad20c0ea523440000, 0x340dc290e2523440000, 0x3585b002ea523440000, 0x354521ca0a523440000, 0x3543a1d222523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 274], checked_leaf (checkRow_sound (codes := [0x4406ad9a0a523440000, 0x4428ae160a523440000, 0x2828353222723440000, 0x183154ba22723440000, 0x2229355622723440000, 0x35b0acca0a523440000, 0x64e8aec20a523440000, 0x34c816b222523440000, 0x35a816b222523440000, 0x620d0c4aca523440000, 0x343514c0ca523440000, 0x4229a0474a523440000, 0x342d0cc14a523440000, 0x4229a0674a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 289], checked_leaf (checkRow_sound (codes := [0x442870d21a523440000, 0x354386d21a523440000, 0x454032961a523440000, 0x454035c21a523440000, 0x154563421a523440000, 0x3543a2521a523440000, 0x154502c65a523440000, 0x342bb0035a523440000, 0x342ea3505a523440000, 0x4570a18a5a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324, 296], checked_leaf (checkRow_sound (codes := [0x3584a4ba1a523440000, 0x3405b0b21a523440000, 0x54042ee21a523440000, 0x3581b0ba1a523440000, 0x4429aec21a523440000, 0x3405a5c21a523440000, 0x3581a5ca1a523440000, 0x6541aec21a523440000, 0x344096b21a523440000, 0x454036961a523440000, 0x1586a2335a523440000, 0x3580a2335a523440000, 0x1574a3305a523440000, 0x15408e8c5a523440000, 0x1540a0bb1a523440000, 0x1540ae831a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324], checked_children (n := 0) [row397, row398, row399, row400, row401, row402, row403, row404, row405, row406, row407, row408, row409, row410, row411, row412, row413, row414, row415, row416, row417] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546], checked_children (n := 1) [row396, row418, row430, row448, row457, row469, row479, row485, row487] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [row395, row489, row543, row703, row864] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row394, row953, row954, row955, row956, row957, row958, row959] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518, 261], checked_children (n := 1) [row392] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [row391] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262], checked_children (n := 1) [row387, row388] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266], checked_children (n := 1) [row384, row385] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268], checked_children (n := 1) [row381, row382] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290], checked_children (n := 1) [row376, row377, row378, row379] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292], checked_children (n := 1) [row371, row372, row373, row374] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 193], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322], checked_children (n := 1) [row363, row364, row365, row366, row367, row368, row369] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 262, 133], checked_leaf (checkRow_sound (codes := [0xec88e0296a3440000, 0x21883a2b2a3440000, 0xf546300caa3440000, 0xe23ac00d6a3440000, 0xf58d1021aa3440000, 0x31885a232a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 262], checked_children (n := 0) [row361] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0xe23ac00d6a3440000, 0xf5851023aa3440000, 0x21885a1b2a3440000, 0x25b956098a3440000, 0x338ae2256a3440000, 0x25d6b6098a3440000, 0x29aa581b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0xe23610356a3440000, 0xf588c00baa3440000, 0x21883a2b2a3440000, 0xe8b462b2a3440000, 0x1988d8356a3440000, 0x2ad1dc232a3440000, 0x25ba960b8a3440000, 0x19b16a232a3440000, 0x19b16a232a3440000, 0x19ab4a232a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x25a7560b8a3440000, 0x19b22c2b2a3440000, 0x25d696198a3440000, 0x29aa382b2a3440000, 0x5d6a2d98a3440000, 0x5ab52cb8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266, 261], checked_leaf (checkRow_sound (codes := [0x44e23ac00d6a3440001, 0x26f5851023aa3440000, 0x6431885a232a3440000, 0x2635d11621aa3440000, 0x222b9952256a3440000, 0x220d9b3621aa3440000, 0x6419aa682b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266], checked_children (n := 0) [row356, row357, row358, row359] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 268, 134], checked_leaf (checkRow_sound (codes := [0x1ac4750216a3440000, 0x2441da192a3440000, 0xf2b1d0212a3440000, 0x2a9356312a3440000, 0x35d152236a3440000, 0x111dac0296a3440000, 0xf4c8c0296a3440000, 0x3442ca192a3440000, 0x2d59c6212a3440000, 0x1c4758296a3440000, 0x2d7356212a3440000, 0x35d13a192a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0x111dac0296a3440000, 0xf4aac0192a3440000, 0x2442ba192a3440000, 0x2cca66292a3440000, 0x345446192a3440000, 0x3457422b6a3440000, 0x1c4458296a3440000, 0x2d9356192a3440000, 0x1d916a192a3440000, 0x2cd5c6292a3440000, 0x2d52b8192a3440000, 0x4d538e92a3440000, 0x55358d92a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 268], checked_children (n := 0) [row353, row354] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 133], checked_leaf (checkRow_sound (codes := [0xe188e02d6a3440000, 0xf532300aaa3440000, 0x1988e82d6a3440000, 0xe1d6c00a6a3440000, 0x2181da1a2a3440000, 0x3396e2226a3440000, 0x1e86ca0a6a3440000, 0x2c8b5c1b2a3440000, 0x29ae581a2a3440000, 0x31b2662a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 134], checked_leaf (checkRow_sound (codes := [0xe447500d6a3440000, 0xf5319022aa3440000, 0x25da960a8a3440000, 0x33d152256a3440000, 0x1e911a0d6a3440000, 0xe1d6102a6a3440000, 0x3182ca1a2a3440000, 0xe99c62a2a3440000, 0x1987582a6a3440000, 0x2e71dc222a3440000, 0x19b9ca222a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 137], checked_leaf (checkRow_sound (codes := [0xe188e02d6a3440000, 0xf532101aaa3440000, 0x25c7560a8a3440000, 0x1988882d6a3440000, 0x33d2222d6a3440000, 0x2c8b5c1b2a3440000, 0x29ae382a2a3440000, 0x29b2662a2a3440000, 0x5af52ca8a3440000, 0x4c6eaca8a3440000, 0x3b26d5a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 138], checked_leaf (checkRow_sound (codes := [0xe1d6102a6a3440000, 0x2182ba1a2a3440000, 0xd94461a2a3440000, 0x3397422a6a3440000, 0x1984582a6a3440000, 0x2cd1ea1a2a3440000, 0x29b2b81a2a3440000, 0x19b04a1a2a3440000, 0x5ba92da8a3440000, 0x6b1eb1a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 140], checked_leaf (checkRow_sound (codes := [0x1a447500d6a3440000, 0xf591d00a2a3440000, 0x2cd3560a2a3440000, 0x1c46880d6a3440000, 0x3691521d6a3440000, 0x10ebac00a6a3440000, 0x240eba0a2a3440000, 0x34ac460a2a3440000, 0x34b7421a6a3440000, 0x1c34580a6a3440000, 0x2d72b80a2a3440000, 0x57358ca2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 145], checked_leaf (checkRow_sound (codes := [0xe18b500d6a3440000, 0x25c7162a8a3440000, 0x198a880d6a3440000, 0x1e862a0d6a3440000, 0xe1d690226a3440000, 0xd9586222a3440000, 0x3396c2326a3440000, 0x1e869a226a3440000, 0x2c8abc332a3440000, 0x2e723c2a2a3440000, 0x5af12ea8a3440000, 0x4bb52ca8a3440000, 0x5ba672a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 146], checked_leaf (checkRow_sound (codes := [0xcc4750256a3440000, 0xf591900aaa3440000, 0x25da960a8a3440000, 0x339152356a3440000, 0x1e311a256a3440000, 0xe6b6100a6a3440000, 0xe1942a0a763440000, 0xd8c462a2a3440000, 0x1994580a6a3440000, 0x1e961a0a6a3440000, 0x2c5abc232a3440000, 0x2e71ea222a3440000, 0x31b356222a3440000, 0x19ac4a222a3440000, 0x4b8d2f28a3440000, 0x6b1e7622a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 161], checked_leaf (checkRow_sound (codes := [0xe18750156a3440000, 0x198688156a3440000, 0x33d252156a3440000, 0x1e861a156a3440000, 0xe1d6102a6a3440000, 0x3397422a6a3440000, 0x1986882a6a3440000, 0x1e861a2a6a3440000, 0x2c9abc132a3440000, 0x2e725c1a2a3440000, 0x5ba57322a3440000, 0x6b2675a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290, 261], checked_leaf (checkRow_sound (codes := [0x44e188e02e6a3440006, 0x34f532300aaa3440000, 0x621988e82e6a3440006, 0x44e1d6c00a6a3440001, 0x642181da1a2a3440000, 0x623396e2226a3440000, 0x641e86ca0a6a3440000, 0x142c8b3c2b2a3440006, 0x6429ae581a2a3440000, 0x6431b2662a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290], checked_children (n := 0) [row343, row344, row345, row346, row347, row348, row349, row350, row351] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 134], checked_leaf (checkRow_sound (codes := [0x2d10ba0a523440000, 0x1aa319023aa3440000, 0x35911a0b6a3440000, 0x2d3542236a3440000, 0x1ac68c00baa3440000, 0x2d109a1a523440000, 0x2e54d2236a3440000, 0xdd13a232a3440000, 0x35d152236a3440000, 0x2d4742236a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 138], checked_leaf (checkRow_sound (codes := [0x1ac28c01baa3440000, 0x2d119a0a523440000, 0x2caac2336a3440000, 0xca428336a3440000, 0xd916a1b2a3440000, 0x25d9521b8a3440000, 0xd53581b2a3440000, 0x2644521b8a3440000, 0x653532b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 140], checked_leaf (checkRow_sound (codes := [0x35073a0a523440000, 0x194b5c00b2a3440000, 0x2c55880b2a3440000, 0x16b7380b2a3440000, 0x26b5380b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 146], checked_leaf (checkRow_sound (codes := [0x1aa91900baa3440000, 0x35911a0b6a3440000, 0x2d95420b6a3440000, 0x2d199a0a523440000, 0xcb8280b6a3440000, 0x2d54c2236a3440000, 0x2d5ac2236a3440000, 0x2558420b6a3440000, 0x6b163636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 148], checked_leaf (checkRow_sound (codes := [0x15d708a0a523440000, 0x151d310236a3440000, 0x31b152236a3440000, 0x354582238a3440000, 0x26b952236a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292, 162], checked_leaf (checkRow_sound (codes := [0x1a9919013aa3440000, 0xca708136a3440000, 0x2d92e2136a3440000, 0x299ac2136a3440000, 0x18a943a1a323440000, 0x34361a136a3440000, 0x2d8452136a3440000, 0x2d94c2136a3440000, 0xdd1d8132a3440000, 0x34b742136a3440000, 0x253842136a3440000, 0x4dac3536a3440000, 0x692ea536a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292], checked_children (n := 0) [row336, row337, row338, row339, row340, row341] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 133], checked_leaf (checkRow_sound (codes := [0xd1d6c00c6a3440000, 0xf5651024aa3440000, 0x2141da1c2a3440000, 0xed5462c2a3440000, 0x3356e2246a3440000, 0x1e46ca0c6a3440000, 0x1dab3c242a3440000, 0x19ab3a242a3440000, 0x29d6b6242a3440000, 0x195aba242a3440000, 0x195aba242a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 134], checked_leaf (checkRow_sound (codes := [0xd1d6102c6a3440000, 0xf568c00caa3440000, 0x3142ca1c2a3440000, 0xe59c62c2a3440000, 0x1947582c6a3440000, 0x16b5cc1c2a3440000, 0x3176662c2a3440000, 0x29b5381c2a3440000, 0x31d5462c2a3440000, 0x295adc1c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 137], checked_leaf (checkRow_sound (codes := [0x1eaa6a1c2a3440000, 0x3176c6342a3440000, 0x29aea81c2a3440000, 0x19aa0a1c2a3440000, 0x29d6c61c2a3440000, 0x195aca1c2a3440000, 0x195aca1c2a3440000, 0x1d6a8dc2a3440000, 0x14ecaf42a3440000, 0x15acaf42a3440000, 0x67aab1c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 138], checked_leaf (checkRow_sound (codes := [0xd1d6102c6a3440000, 0xf528c01caa3440000, 0x2142ba1c2a3440000, 0xeca562c2a3440000, 0xd54461c2a3440000, 0x3357422c6a3440000, 0x1944582c6a3440000, 0x16b5cc1c2a3440000, 0x31b6661c2a3440000, 0x2975382c2a3440000, 0x29d5462c2a3440000, 0x29d5c62c2a3440000, 0x31573a1c2a3440000, 0x2958562c2a3440000, 0x1d538ec2a3440000, 0x1d54d5c2a3440000, 0x1566adc2a3440000, 0x3d54d5c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 140], checked_leaf (checkRow_sound (codes := [0x8ebac00c6a3440000, 0xf6a8c00c6a3440000, 0x220eba0c2a3440000, 0x2eaa660c2a3440000, 0xaac462c2a3440000, 0x32b7421c6a3440000, 0x1a34580c6a3440000, 0x33b6660c2a3440000, 0x2d75380c2a3440000, 0x2eb5c60c2a3440000, 0x1ad5ca0c2a3440000, 0x6b538cc2a3440000, 0x2766acc2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 161], checked_leaf (checkRow_sound (codes := [0xd1d6102c6a3440000, 0xf564c014aa3440000, 0xed656142a3440000, 0x3357422c6a3440000, 0x1946882c6a3440000, 0x1e461a2c6a3440000, 0x1eb1ea142a3440000, 0x16aecc1c2a3440000, 0x29aeb8142a3440000, 0x19b18a142a3440000, 0x31d6c6142a3440000, 0x1d6b8d42a3440000, 0x1d6ccd42a3440000, 0x67ac7542a3440000, 0x67abb142a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 162], checked_leaf (checkRow_sound (codes := [0xceb610146a3440000, 0x210eba142a3440000, 0xdac46142a3440000, 0x33b742146a3440000, 0x193458146a3440000, 0x1e361a146a3440000, 0x3551ea1c2a3440000, 0x3575cc142a3440000, 0x19d5ca142a3440000, 0x19d5ca142a3440000, 0x29d456142a3440000, 0x1766ad42a3440000, 0x1d66ad42a3440000, 0x6d5475c2a3440000, 0x3d73b142a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 164], checked_leaf (checkRow_sound (codes := [0x1ab28c01caa3440000, 0x18b943a12323440000, 0x2dcac21c6a3440000, 0xd38281c6a3440000, 0x32b4c21c6a3440000, 0xd75382c2a3440000, 0xd518a1c2a3440000, 0xdd5462c2a3440000, 0xad5ca1c2a3440000, 0xad5ca1c2a3440000, 0xad4562c2a3440000, 0x6754d5c2a3440000, 0x2d73b1c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 193], checked_leaf (checkRow_sound (codes := [0x1e51ea2c2a3440000, 0x16adcc2c2a3440000, 0x3176662c2a3440000, 0x29ad382c2a3440000, 0x19518a2c2a3440000, 0x31d5462c2a3440000, 0x29d5c62c2a3440000, 0x1959ca2c2a3440000, 0x1959ca2c2a3440000, 0x295a862c2a3440000, 0x1d538ec2a3440000, 0x1d54cec2a3440000, 0x14e6aec2a3440000, 0x15a6aec2a3440000, 0x679476c2a3440000, 0x6793b2c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322, 261], checked_leaf (checkRow_sound (codes := [0x44d1d6c00c6a3440001, 0x28e635500c6a3440000, 0x642141da1c2a3440000, 0x260ed5462c2a3440000, 0x221ed5422c6a3440000, 0x641e46ca0c6a3440000, 0x141eaa6a1c2a3440006, 0x4431aa6a1c2a3440006, 0x6421ceea1c2a3440001, 0x64314eea1c2a3440000, 0x34315aea1c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322], checked_children (n := 0) [row325, row326, row327, row328, row329, row330, row331, row332, row333, row334] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515], checked_children (n := 1) [row324, row335, row342, row352, row355, row360] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 261, 131], checked_leaf (checkRow_sound (codes := [0x6635d0146a3440000, 0xf585102c6a3440000, 0x21885a0b6a3440000, 0x259b56112a3440000, 0x1d9752146a3440000, 0x2596b6112a3440000, 0x2bae58112a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 261], checked_children (n := 0) [row322] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 262, 133], checked_leaf (checkRow_sound (codes := [0x662ea0256a3440000, 0xf594a0216a3440000, 0x21881a1d6a3440000, 0x3430d41d6a3440000, 0x3431521d6a3440000, 0x36a8b12b2a3440000, 0x3428d11d6a3440000, 0x3428d11d6a3440000, 0x2d92b40b2a3440000, 0xdd1521c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 262], checked_children (n := 0) [row320] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289, 133], checked_leaf (checkRow_sound (codes := [0x6636a0236a3440000, 0xf584d0226a3440000, 0x25bac60a2a3440000, 0x1d96e2226a3440000, 0x2e3102236a3440000, 0x36acb12a2a3440000, 0x3434d11a6a3440000, 0x4d4b72a2a3440000, 0x6b6931a6a3440000, 0xdd2521a6a3440000, 0x4ba3aca2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289, 134], checked_leaf (checkRow_sound (codes := [0x6636202b6a3440000, 0xf586500a6a3440000, 0x1998a82d6a3440000, 0x3431322d6a3440000, 0x36a5d11a2a3440000, 0x34a5811a2a3440000, 0x6aae31b2a3440000, 0x68a9b1b2a3440000, 0xdd2b2226a3440000, 0x2a908a1b2a3440000, 0x35b3221b2a3440000, 0x34b0ea1a2a3440000, 0x3d74a626a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289, 145], checked_leaf (checkRow_sound (codes := [0x6636202b6a3440000, 0xf586500a6a3440000, 0x25b8c62a2a3440000, 0x1d96622a6a3440000, 0x1e331a226a3440000, 0x36add10a2a3440000, 0x34ad810a2a3440000, 0x4b5870a2a3440000, 0x3c98b0d2a3440000, 0x58e870a2a3440000, 0x2a8e0a0b2a3440000, 0x35d2560a2a3440000, 0x35b2260d2a3440000, 0x2cd6560a2a3440000, 0x6b20aca2a3440000, 0x5ae070a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289, 262], checked_leaf (checkRow_sound (codes := [0x326636202b6a3440001, 0x26f586500a6a3440000, 0x323188e82b6a3440001, 0x641e31422e6a3440000, 0x2c36a5d11a2a3440000, 0x2a34a5811a2a3440000, 0x6406aab31d2a3440000, 0x26059a9d1a2a3440000, 0x2c0dd2b2226a3440000, 0x262e908a1a2a3440000, 0x4c35b1a21d2a3440000, 0x2634b0ea1a2a3440000, 0x2603d74a626a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289], checked_children (n := 0) [row315, row316, row317, row318] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 131], checked_leaf (checkRow_sound (codes := [0x1ac28c02b6a3440000, 0x2d119a12323440000, 0x2caac2336a3440000, 0xca428336a3440000, 0x3591521b2a3440000, 0x34b742136a3440000, 0x3552981b2a3440000, 0x25c442136a3440000, 0x6b353136a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 133], checked_leaf (checkRow_sound (codes := [0x1ac28d0236a3440000, 0x2d11aa0a323440000, 0x2e84440b6a3440000, 0x2caae2236a3440000, 0x299422236a3440000, 0x26aab10b2a3440000, 0x2554310b2a3440000, 0x6cb3b0b2a3440000, 0x3552b80b2a3440000, 0x5b2b88b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 134], checked_leaf (checkRow_sound (codes := [0x1ac46500b6a3440000, 0x2d10aa1a323440000, 0x3594c40b6a3440000, 0x2e56b2232a3440000, 0x2e954c0b6a3440000, 0x2554810b6a3440000, 0x2654d10b6a3440000, 0x6b91b0b6a3440000, 0x4d51b0b6a3440000, 0x358ab2232a3440000, 0x2dd622236a3440000, 0x2dc622236a3440000, 0x5ba32a32a3440000, 0x6a652a36a3440000, 0x6ca63636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 145], checked_leaf (checkRow_sound (codes := [0x1ac2a500b6a3440000, 0x2e8414236a3440000, 0x34aae2236a3440000, 0x2e9722236a3440000, 0x26a9810b2a3440000, 0x6558b0b2a3440000, 0x4d42b0b2a3440000, 0x34b722236a3440000, 0x25b1622b6a3440000, 0x5b1888b2a3440000, 0x58452a36a3440000, 0x4d503636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 146], checked_leaf (checkRow_sound (codes := [0xa15ca0a723440000, 0x2e82140b6a3440000, 0xca1680b6a3440000, 0x29954c0b6a3440000, 0x2642910b6a3440000, 0x6a11b0b6a3440000, 0x4a1530b6a3440000, 0x25c2220b6a3440000, 0x2eaa52236a3440000, 0x5a232a32a3440000, 0x582c28b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 148], checked_leaf (checkRow_sound (codes := [0x1614750236a3440000, 0x16b81aa0a323440000, 0x2c2294236a3440000, 0xca152236a3440000, 0x2cb952236a3440000, 0x354581232a3440000, 0x2aa191232a3440000, 0x52153236a3440000, 0x2ecac2236a3440000, 0x358b52236a3440000, 0x2e2222236a3440000, 0x355a52236a3440000, 0x52252a36a3440000, 0x4c323636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 161], checked_leaf (checkRow_sound (codes := [0x1ac2650136a3440000, 0x2cb662136a3440000, 0xca468136a3440000, 0x299442136a3440000, 0x2e9742136a3440000, 0x26a581132a3440000, 0x5b483136a3440000, 0x6a41b136a3440000, 0x4a453136a3440000, 0x3592b2132a3440000, 0x25dac2136a3440000, 0x26b352136a3440000, 0x4ba0a536a3440000, 0x4946a536a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 162], checked_leaf (checkRow_sound (codes := [0x6d81aa1a323440000, 0x34b0ba132a3440000, 0x2d82b2132a3440000, 0x2982c2136a3440000, 0x3596c2136a3440000, 0x25a191132a3440000, 0x6a58b132a3440000, 0x5a2b3132a3440000, 0x422e3136a3440000, 0x3594b8132a3440000, 0x2622c2136a3440000, 0x2eb252136a3440000, 0x4d603536a3440000, 0x5a353136a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 259], checked_leaf (checkRow_sound (codes := [0x278caac00b6a3440000, 0x641a129a1a323440000, 0x260caacc0b6a3440000, 0x260cb8280b6a3440000, 0x260d916a0b6a3440000, 0x1634b742136a3440000, 0x640d53580b6a3440000, 0x4625c442136a3440000, 0x1606b353136a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 273], checked_leaf (checkRow_sound (codes := [0x27ac2a500b6a3440000, 0x562e8414236a3440000, 0x2234aae2236a3440000, 0x262e9722236a3440000, 0x2a26a9810b2a3440000, 0x3406558b0b2a3440000, 0x2604d42b0b2a3440000, 0x1634b722236a3440000, 0x2625b1622b6a3440000, 0x3a05b1888b2a3440000, 0x56058452a36a3440000, 0x1604d503636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292, 274], checked_leaf (checkRow_sound (codes := [0x620a15ca0a723440000, 0x562e82140b6a3440000, 0x220ca1680b6a3440000, 0x2229954c0b6a3440000, 0x542642910b6a3440000, 0x2606a11b0b6a3440000, 0x2604a1530b6a3440000, 0x4625c2220b6a3440000, 0x642eaa52236a3440000, 0x3a05a232a32a3440000, 0x560582c28b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292], checked_children (n := 0) [row303, row304, row305, row306, row307, row308, row309, row310, row311, row312, row313] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 131], checked_leaf (checkRow_sound (codes := [0x2e8d9a142a3440000, 0x2eb0d6142a3440000, 0x1db2b2142a3440000, 0x35b296142a3440000, 0x35b196142a3440000, 0x2bae98142a3440000, 0x29ae06142a3440000, 0x5b2b2d42a3440000, 0x6b31ad42a3440000, 0x6acb9542a3440000, 0x6ae97142a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 133], checked_leaf (checkRow_sound (codes := [0x2d8eb40c2a3440000, 0xdd1521c6a3440000, 0x35b1a60c2a3440000, 0x2baea80c2a3440000, 0x4b53ccc2a3440000, 0x3b6b88c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 134], checked_leaf (checkRow_sound (codes := [0x2d95941c2a3440000, 0xdcab2246a3440000, 0x2a8c8a1c2a3440000, 0x26a5aa1c2a3440000, 0x35b5a21c2a3440000, 0x34acaa1c2a3440000, 0x31aa6a1c2a3440000, 0x53552e46a3440000, 0x6b6329c2a3440000, 0x6366a9c2a3440000, 0x3d72a646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 137], checked_leaf (checkRow_sound (codes := [0x2d8e941c2a3440000, 0xdd1322c6a3440000, 0x35d1162c2a3440000, 0x26acaa1c2a3440000, 0x1db2a21c2a3440000, 0x2cd5162c2a3440000, 0x35b0a61c2a3440000, 0x35aca81c2a3440000, 0x29d5462c2a3440000, 0x5b102dc2a3440000, 0x1b50cdc2a3440000, 0x6a8895c2a3440000, 0x43502ec6a3440000, 0x3b4889c2a3440000, 0x3b6029c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 161], checked_leaf (checkRow_sound (codes := [0xdd2b2146a3440000, 0x2a8c8a1c2a3440000, 0x35d0d6142a3440000, 0x2bb2a21c2a3440000, 0x35b0a62c2a3440000, 0x2cd4d6142a3440000, 0x5b182d42a3440000, 0x1b58cd42a3440000, 0x6b08ad42a3440000, 0x5ac87142a3440000, 0x6950a5c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 162], checked_leaf (checkRow_sound (codes := [0xd9ab2146a3440000, 0x2c6c8a142a3440000, 0x3598d6142a3440000, 0x2bb4b8142a3440000, 0x19b03a142a3440000, 0x29d656142a3440000, 0x6a688d42a3440000, 0x43452d46a3440000, 0x6b487142a3440000, 0x6943a546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 164], checked_leaf (checkRow_sound (codes := [0x2d95a21c2a3440000, 0x3588ba1c2a3440000, 0x26a8d62c2a3440000, 0x3554b81c2a3440000, 0xd503a1c2a3440000, 0xeaa562c2a3440000, 0x5a5889c2a3440000, 0x5b0329c2a3440000, 0x6b01a9c2a3440000, 0x5c88b1c2a3440000, 0x4b82a5c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321, 262], checked_leaf (checkRow_sound (codes := [0x4c2d95941c2a3440001, 0x440d5ab2346a3440000, 0x642a8c8a1c2a3440000, 0x4c26a5aa1c2a3440000, 0x4c35b5a21c2a3440000, 0x4c34acaa1c2a3440000, 0x4231aa6a1c2a3440001, 0x44043552f46a3440000, 0x6a06b6329c2a3440000, 0x4606971a9c2a3440000, 0x4403956a746a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321], checked_children (n := 0) [row294, row295, row296, row297, row298, row299, row300, row301] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 131], checked_leaf (checkRow_sound (codes := [0x71aec0146a3440000, 0xf528c02c6a3440000, 0x2142ba0c6a3440000, 0x35b616142a3440000, 0x29a446146a3440000, 0x1dbac2146a3440000, 0x31a438146a3440000, 0x31b5c2146a3440000, 0x353616146a3440000, 0x1dd732142a3440000, 0x3575c214aa3440000, 0x25b596142a3440000, 0x1db4c2146a3440000, 0x1ca452146a3440000, 0x1d538ccaa3440000, 0x53742d4aa3440000, 0x5b612d46a3440000, 0x5774654aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 133], checked_leaf (checkRow_sound (codes := [0x71aea0246a3440000, 0xf528d0246a3440000, 0x21429a1c6a3440000, 0x35b6260c2a3440000, 0x3524441c6a3440000, 0x1dbaa2246a3440000, 0x2e2832246a3440000, 0x2d36141c6a3440000, 0xe753224aa3440000, 0x25b5a60c2a3440000, 0x1db4a2246a3440000, 0x53532e4aa3440000, 0x6b6129c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 134], checked_leaf (checkRow_sound (codes := [0x7176202c6a3440000, 0xf5a6200c6a3440000, 0x21419a2c6a3440000, 0x25d4a60c6a3440000, 0x3426b42c6a3440000, 0x19c6a82c6a3440000, 0x342ab22c6a3440000, 0x2db0b40c6a3440000, 0xea9c21caa3440000, 0x11ae022c6a3440000, 0x35b0a60c6a3440000, 0x1db9a2342a3440000, 0x35ae221caa3440000, 0x1cc6a22c6a3440000, 0x42ae2ec6a3440000, 0x6b6b29c2a3440000, 0x6a6c29caa3440000, 0x58ea674aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 137], checked_leaf (checkRow_sound (codes := [0x2d36340c6a3440000, 0xe75421caa3440000, 0x3635460caa3440000, 0x3536260c6a3440000, 0x3535a80c6a3440000, 0x29d5460caa3440000, 0x2635aa0c6a3440000, 0x1db6220c6a3440000, 0x2cc8d60caa3440000, 0x635094c6a3440000, 0x43502dcaa3440000, 0x55602cc6a3440000, 0x1a85ccc6a3440000, 0x3b6028c6a3440000, 0x3a4588c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 140], checked_leaf (checkRow_sound (codes := [0x18d76200c6a3440000, 0xf5a6200c6a3440000, 0x22159a0c6a3440000, 0x35b0a62c2a3440000, 0x2d22260c6a3440000, 0x3522340c6a3440000, 0x1dd6222c6a3440000, 0x3521a80c6a3440000, 0x2e41c20c6a3440000, 0x1ec54a0c6a3440000, 0x29b0b42c6a3440000, 0x33a9c20caa3440000, 0x1eaa3234aa3440000, 0x31b0a62c6a3440000, 0x1eb9a22c2a3440000, 0x1daa3234aa3440000, 0x25aca62c2a3440000, 0x1da6222c6a3440000, 0x1c5ab234aa3440000, 0x5a982ec2a3440000, 0x4a982ccaa3440000, 0x2b082ec6a3440000, 0x442e2cc6a3440000, 0x3b082ac6a3440000, 0x3a2b2ac2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 161], checked_leaf (checkRow_sound (codes := [0x71b6201c6a3440000, 0xf52650146a3440000, 0x35b0a62c2a3440000, 0x1db662146a3440000, 0x31a4281c6a3440000, 0x2e28421c6a3440000, 0x1e38ca146a3440000, 0xe75c214aa3440000, 0x31b602146a3440000, 0x33d63214aa3440000, 0x33b732142a3440000, 0x1dd63214aa3440000, 0x1dd63214aa3440000, 0x5b582d42a3440000, 0x43582d4aa3440000, 0x53602d4aa3440000, 0x5760654aa3440000, 0x58c5654aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 162], checked_leaf (checkRow_sound (codes := [0x18d70e0146a3440000, 0x21159a146a3440000, 0xda216146a3440000, 0x1dd6222c6a3440000, 0x2921d8146a3440000, 0x2e21c2146a3440000, 0x1e274a146a3440000, 0xea9c21caa3440000, 0xdae02146a3440000, 0x36ba3214aa3440000, 0x1da6222c6a3440000, 0x1c22a22c6a3440000, 0x1cdab214aa3440000, 0x5b082d46a3440000, 0x422e2d46a3440000, 0x5aa065caa3440000, 0x582a65caa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 164], checked_leaf (checkRow_sound (codes := [0x1a946501c6a3440000, 0x1894ba12323440000, 0x2e22141c6a3440000, 0x2dd6221c6a3440000, 0xd21681c6a3440000, 0x29a1421c6a3440000, 0x3556c21c6a3440000, 0x2eab321c2a3440000, 0x2eaa321caa3440000, 0x2eaa321caa3440000, 0x2da6221c6a3440000, 0x2522a21c6a3440000, 0x265ab21caa3440000, 0x5b0829c6a3440000, 0x5a2b29c2a3440000, 0x522c29c6a3440000, 0x6aa035c6a3440000, 0x462a66caa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 193], checked_leaf (checkRow_sound (codes := [0x2d30b42c6a3440000, 0xe69c22caa3440000, 0x11ae022c6a3440000, 0x33ca322caa3440000, 0x3530a62c6a3440000, 0x1dd9a22c2a3440000, 0x356e222caa3440000, 0x1dca322caa3440000, 0x25aca62c2a3440000, 0x1da6222c6a3440000, 0x1ca4222c6a3440000, 0x1ccb322caa3440000, 0x5a982ec2a3440000, 0x42982ecaa3440000, 0x52a02ecaa3440000, 0x55082ec6a3440000, 0x42862ec6a3440000, 0x3b082ac6a3440000, 0x3b432ac2a3440000, 0x3a442ac6a3440000, 0x56a066caa3440000, 0x58c266caa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 261], checked_leaf (checkRow_sound (codes := [0x3bb1ae200c6a3440001, 0x28e6aab00c2a3440000, 0x662362aa0c2a3440000, 0x6635b6260c2a3440000, 0x523524441c6a3440000, 0x2235aa621c6a3440000, 0x282c38221c6a3440000, 0x4c2d76340c2a3440001, 0x280eb5621c6a3440000, 0x6825b5a60c2a3440000, 0x381ed5aa0c2a3440000, 0x280435635c6a3440000, 0x3c03d63a8c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 265], checked_leaf (checkRow_sound (codes := [0x4c2d36340c6a3440001, 0x2c0e75421caa3440000, 0x2c3635460caa3440000, 0x5c3536260c6a3440000, 0x5c3535a80c6a3440000, 0x1c29d5460caa3440000, 0x682635aa0c6a3440000, 0x661db6220c6a3440000, 0x642cc8d60caa3440000, 0x260635094c6a3440000, 0x28043502dcaa3440000, 0x54055602cc6a3440000, 0x1401a85ccc6a3440000, 0x5603b6028c6a3440000, 0x5603a4588c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322, 268], checked_leaf (checkRow_sound (codes := [0x338d76200c6a3440001, 0x16f5a6200c6a3440000, 0x6422159a0c6a3440000, 0x6635b0a62c2a3440000, 0x622d22260c6a3440000, 0x523522340c6a3440000, 0x621dd6222c6a3440000, 0x623521a80c6a3440000, 0x542e41c20c6a3440000, 0x221ec54a0c6a3440000, 0x4c29b0b42c6a3440001, 0x2c33a9c20caa3440000, 0x2c1eaa3234aa3440000, 0x5c31b0a62c6a3440000, 0x381eb9a22c2a3440000, 0x2c1daa3234aa3440000, 0x6825aca62c2a3440000, 0x661da6222c6a3440000, 0x341c5ab234aa3440000, 0x2805a982ec2a3440000, 0x2804a982ccaa3440000, 0x5402b082ec6a3440000, 0x540442e2cc6a3440000, 0x5603b082ac6a3440000, 0x3803a2b2ac2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322], checked_children (n := 0) [row281, row282, row283, row284, row285, row286, row287, row288, row289, row290, row291, row292] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522], checked_children (n := 1) [row280, row293, row302, row314, row319, row321] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 261, 131], checked_leaf (checkRow_sound (codes := [0x658ae00b6a3440000, 0x1733250116a3440000, 0x2eca92236a3440000, 0x1753290136a3440000, 0xcdb08a1a523440000, 0x2ed552236a3440000, 0x2cd512236a3440000, 0x25b8b2146a3440000, 0x2b9692146a3440000, 0x2cd652136a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 261], checked_children (n := 0) [row278] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 262, 133], checked_leaf (checkRow_sound (codes := [0x6457101d6a3440000, 0x17394a0216a3440000, 0x2e791a216a3440000, 0x17534a01c6a3440000, 0x35a1ca11523440000, 0x2cd2ac196a3440000, 0x36a8b1296a3440000, 0x2cda91196a3440000, 0xdd1322c6a3440000, 0x2eb5421c6a3440000, 0x2cd36a196a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 262], checked_children (n := 0) [row276] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273, 131], checked_leaf (checkRow_sound (codes := [0x1618b30296a3440000, 0x31b23a116a3440000, 0x2bc8822c6a3440000, 0x2e33222c6a3440000, 0x17532b0116a3440000, 0x23948a116a3440000, 0x2ed532256a3440000, 0x2cd532216a3440000, 0x25b9c2116a3440000, 0x2e3256116a3440000, 0x6a639516a3440000, 0x6b233516a3440000, 0x5d6a6666a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273, 133], checked_leaf (checkRow_sound (codes := [0x1618b50196a3440000, 0x2ec8d21c6a3440000, 0x17532a0196a3440000, 0x2ed5421d6a3440000, 0x2cd542196a3440000, 0x2dc531316a3440000, 0x5d5131d6a3440000, 0x59553196a3440000, 0x25a982216a3440000, 0x2eb2a21c6a3440000, 0x5d32a5c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273, 134], checked_leaf (checkRow_sound (codes := [0x16459d0096a3440000, 0x31b1aa216a3440000, 0x2cb546096a3440000, 0x17535a0216a3440000, 0x239aaa096a3440000, 0x2dc9e1096a3440000, 0x4dabb096a3440000, 0x59aa7096a3440000, 0x2e3106216a3440000, 0x2eb532246a3440000, 0x17763646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273, 137], checked_leaf (checkRow_sound (codes := [0x1618b50196a3440000, 0x31b22a196a3440000, 0x2bc8520c6a3440000, 0x2e77222c6a3440000, 0x2dc561196a3440000, 0x4d48b196a3440000, 0x575030d6a3440000, 0x59503196a3440000, 0x25aa02196a3440000, 0x2d9a221d6a3440000, 0x6a609596a3440000, 0x6b203596a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273, 262], checked_leaf (checkRow_sound (codes := [0x527459d0216a3440006, 0x1c31b1aa216a3440000, 0x222cd9460d6a3440000, 0x197535a0216a3440001, 0x1633d4aa216a3440001, 0x2c362ab1296a3440000, 0x140474eb316a3440001, 0x22059aa70d6a3440000, 0x2a2e3106216a3440000, 0x2c34d5322c6a3440000, 0x440172e3746a3440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273], checked_children (n := 0) [row270, row271, row272, row273, row274] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 131], checked_leaf (checkRow_sound (codes := [0x6c57300c6a3440000, 0x1739290116a3440000, 0x3190ba156a3440000, 0x2e9132356a3440000, 0x2e9942296a3440000, 0xee34c0146a3440000, 0xf5ac1a21523440000, 0x23841a156a3440000, 0x2bc4222c6a3440000, 0x2cc8b2256a3440000, 0x2ea5c2146a3440000, 0x2e3296146a3440000, 0x2cd2b2156a3440000, 0x2c9452116a3440000, 0x6b0b3546a3440000, 0x59733156a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 133], checked_leaf (checkRow_sound (codes := [0x6c57101c6a3440000, 0x17392a0096a3440000, 0xee34a0246a3440000, 0xf5ac4a09523440000, 0x2cc8c21d6a3440000, 0x1eaa91316a3440000, 0x2cd431096a3440000, 0x588d31d6a3440000, 0x2c46821c6a3440000, 0x36b1521c6a3440000, 0x2cd2a21d6a3440000, 0x297052256a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 134], checked_leaf (checkRow_sound (codes := [0x173a6200c6a3440000, 0x3185aa256a3440000, 0x2ba8e80d6a3440000, 0x2ca8c60d6a3440000, 0xeea6200c6a3440000, 0x181b94a19523440000, 0x33d4aa0c6a3440000, 0x2bc722256a3440000, 0x1e54e1296a3440000, 0x2e74c18c6a3440000, 0x47b1b0d6a3440000, 0x5791d4c6a3440000, 0x5d5178c6a3440000, 0x298886346a3440000, 0x368ab22c6a3440000, 0x2ed6260c6a3440000, 0x2cd33a0e6a3440000, 0x17a63656a3440000, 0x572ad0d6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 137], checked_leaf (checkRow_sound (codes := [0x6c57101c6a3440000, 0x17390a0296a3440000, 0x3190aa1d6a3440000, 0x2e91621d6a3440000, 0x2e79422d6a3440000, 0x1eaae1096a3440000, 0x2cd431096a3440000, 0x4c41b1d6a3440000, 0x564232d6a3440000, 0x588831d6a3440000, 0x2c46821c6a3440000, 0x2dd1521c6a3440000, 0x2cd1a22d6a3440000, 0x2e7ac2346a3440000, 0x6b0835c6a3440000, 0x595031d6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 140], checked_leaf (checkRow_sound (codes := [0x17495a0096a3440000, 0x3485aa0d6a3440000, 0x2ec9d8096a3440000, 0x2ecab8096a3440000, 0x171a6201c6a3440000, 0xf5614a09523440000, 0x34a22a096a3440000, 0x2ca168096a3440000, 0x2ed558096a3440000, 0x3555e1096a3440000, 0x2ca331096a3440000, 0x4c0bb0d6a3440000, 0x5c139496a3440000, 0x2e8ab22c6a3440000, 0x2e8b521c6a3440000, 0x2cc23a096a3440000, 0x2ed6b8096a3440000, 0x183435d6a3440000, 0x5832b096a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 145], checked_leaf (checkRow_sound (codes := [0x14c59d00c6a3440000, 0x3191aa0d6a3440000, 0x2e9952216a3440000, 0x2e7952256a3440000, 0xee36200c6a3440000, 0x23842a0d6a3440000, 0x2cc9c20d6a3440000, 0x2e7aa22c6a3440000, 0x1ea8e1296a3440000, 0x4c43b0d6a3440000, 0x589830d6a3440000, 0x59423296a3440000, 0x2c55820c6a3440000, 0x29d1060c6a3440000, 0x36b1322c6a3440000, 0x2dd1322c6a3440000, 0x6b1834c6a3440000, 0x17063656a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 261], checked_leaf (checkRow_sound (codes := [0x446c57101c6a3440006, 0x177392a00d6a3440000, 0x696e34a01c6a3440001, 0x62f1ac4a11523440000, 0x2a2cc8c21d6a3440000, 0x220dcae1196a3440000, 0x642cd411196a3440000, 0x2c0588d31d6a3440000, 0x2c2c46821c6a3440000, 0x2c36b1521c6a3440000, 0x422cd2a21d6a3440000, 0x64297052256a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 265], checked_leaf (checkRow_sound (codes := [0x346c57101c6a3440006, 0x577390a0296a3440000, 0x1c3190aa1d6a3440000, 0x1a2e91621d6a3440000, 0x262e7152346a3440000, 0x220eaae1196a3440000, 0x642cd411196a3440000, 0x6404c41b1d6a3440000, 0x2a05c4231d6a3440000, 0x2a0588831d6a3440000, 0x2c2c46821c6a3440000, 0x2c2dd1521c6a3440000, 0x422cd3221d6a3440000, 0x442e7ac2346a3440001, 0x6406b0835c6a3440000, 0x220595031d6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274, 268], checked_leaf (checkRow_sound (codes := [0x657495900d6a3440000, 0x1c3485aa0d6a3440000, 0x2c2ea9980d6a3440000, 0x1c2ea8b80d6a3440000, 0x5771a6201c6a3440001, 0x64f560ca29523440000, 0x1636a0aa0c6a3440000, 0x262cc1180d6a3440000, 0x262ed5521c6a3440000, 0x263554e1196a3440000, 0x222ea1c18c6a3440000, 0x1404c0bb0d6a3440000, 0x2205c13d4c6a3440000, 0x2c2e8ab22c6a3440000, 0x262e8b521c6a3440000, 0x222ec23a0c6a3440000, 0x442eba521c6a3440001, 0x640183435d6a3440000, 0x220582ad0d6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274], checked_children (n := 0) [row260, row261, row262, row263, row264, row265, row266, row267, row268] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 131], checked_leaf (checkRow_sound (codes := [0x17590b0116a3440000, 0x3530ba146a3440000, 0x2d9546096a3440000, 0xed8c2a09523440000, 0x1ca44a116a3440000, 0x2ea8b2246a3440000, 0x2eb2b2146a3440000, 0x2d8446116a3440000, 0x6b0b3546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 133], checked_leaf (checkRow_sound (codes := [0x17590a0196a3440000, 0x2e911a196a3440000, 0xed8c1a11523440000, 0x2b842a216a3440000, 0x2ea8c21c6a3440000, 0x2b9811616a3440000, 0x5a8d31c6a3440000, 0x2eb2a21c6a3440000, 0x2b9452216a3440000, 0x5d1635c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 134], checked_leaf (checkRow_sound (codes := [0x17585a0216a3440000, 0x3585aa0c6a3440000, 0x2b888a216a3440000, 0x2daa16216a3440000, 0x2d054a19523440000, 0x1ea62a216a3440000, 0x2ec53a216a3440000, 0x2ea6b1a16a3440000, 0x6d4bb0c6a3440000, 0x5c547616a3440000, 0x2ea626216a3440000, 0x2ed632216a3440000, 0x1d633666a3440000, 0x3bb43616a3440000, 0x5c627616a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 137], checked_leaf (checkRow_sound (codes := [0x17591a0096a3440000, 0x3530aa1c6a3440000, 0x2b910a096a3440000, 0x2bd958096a3440000, 0x2b9841496a3440000, 0x6a41b1c6a3440000, 0x5a8831c6a3440000, 0x2eb1a22c6a3440000, 0x2ed4d8196a3440000, 0x1d4435c6a3440000, 0x6b0835c6a3440000, 0x5d1035c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 138], checked_leaf (checkRow_sound (codes := [0xed813a09523440000, 0x1ca22a096a3440000, 0x2b814a096a3440000, 0x2bb958096a3440000, 0x2b8341496a3440000, 0x6a0bb0c6a3440000, 0x5c157096a3440000, 0x2d8226096a3440000, 0x2ed6b8096a3440000, 0x1c2336c6a3440000, 0x5c2a7096a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 140], checked_leaf (checkRow_sound (codes := [0x166ba10196a3440000, 0x2e85aa0c6a3440000, 0x2c888a196a3440000, 0x2eca98196a3440000, 0x1ac213a19523440000, 0x25222a196a3440000, 0x2c214a196a3440000, 0x2dc558196a3440000, 0x2cc0c1596a3440000, 0x6a0bb0c6a3440000, 0x2ca2c2196a3440000, 0x2ea6e8196a3440000, 0x6a2334c6a3440000, 0x4a343596a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 145], checked_leaf (checkRow_sound (codes := [0x3531aa0c6a3440000, 0x2d9516216a3440000, 0x2bd918296a3440000, 0x1ca42a216a3440000, 0x2ea9c20c6a3440000, 0x2bb8a8296a3440000, 0x6a43b0c6a3440000, 0x5a9830c6a3440000, 0x5c427616a3440000, 0x6b1834c6a3440000, 0x39463616a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 146], checked_leaf (checkRow_sound (codes := [0x17485a0296a3440000, 0x3185aa2c6a3440000, 0x2caa16296a3440000, 0x2bab18296a3440000, 0xed611a21523440000, 0x1c222a296a3440000, 0x2e45c22c6a3440000, 0x2bc568296a3440000, 0x2bc0c1616a3440000, 0x620bb2c6a3440000, 0x545832c6a3440000, 0x52167616a3440000, 0x2e95a22c6a3440000, 0x2d2226216a3440000, 0x2b82c2296a3440000, 0x2ec6b8296a3440000, 0x685836c6a3440000, 0x38343696a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 259], checked_leaf (checkRow_sound (codes := [0x1b7590b0116a3440000, 0x4c3530ba146a3440000, 0x222e9946296a3440000, 0x62ed842a19523440000, 0x621ca44a116a3440000, 0x282cc8b22c6a3440000, 0x422eb2b2146a3440000, 0x622d8446116a3440000, 0x4c06b0b3546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 265], checked_leaf (checkRow_sound (codes := [0x65759190296a3440000, 0x4c3530aa1c6a3440000, 0x222e910a196a3440000, 0x222ed958196a3440000, 0x222ba461296a3440000, 0x6406a41b1c6a3440000, 0x2a05a8831c6a3440000, 0x422eb1a22c6a3440000, 0x222ed4d8196a3440000, 0x4401d4435c6a3440000, 0x4406b0835c6a3440000, 0x2205d1035c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276, 266], checked_leaf (checkRow_sound (codes := [0x66ed811a19523440000, 0x441cc21a296a3440001, 0x222ec138296a3440000, 0x262b99522c6a3440000, 0x142ec0b1296a3440000, 0x6406a0bb0c6a3440000, 0x2205c157296a3440000, 0x442e8216296a3440001, 0x342e9ab22c6a3440001, 0x4401c2336c6a3440000, 0x2205c2a7296a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276], checked_children (n := 0) [row248, row249, row250, row251, row252, row253, row254, row255, row256, row257, row258] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 131], checked_leaf (checkRow_sound (codes := [0x6ca730146a3440000, 0x1733290146a3440000, 0x31b0ba146a3440000, 0x2955880c6a3440000, 0x2ed1322c6a3440000, 0x29d1560c6a3440000, 0x2ca732146a3440000, 0x2e3296146a3440000, 0x2ba698146a3440000, 0x2cd6b2146a3440000, 0x29b086146a3440000, 0x6a4b9546a3440000, 0x6b0b3546a3440000, 0x5b9570c6a3440000, 0x59733156a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 133], checked_leaf (checkRow_sound (codes := [0x6cc6a01c6a3440000, 0x17332a00c6a3440000, 0x2e59d80c6a3440000, 0x2e716a0c6a3440000, 0xdd1322c6a3440000, 0x2c46821c6a3440000, 0x2dd1521c6a3440000, 0x2ba6a80c6a3440000, 0x2cd6a21c6a3440000, 0x29d6021c6a3440000, 0x5d5531c6a3440000, 0x599635c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 134], checked_leaf (checkRow_sound (codes := [0x6d39a0246a3440000, 0x166a5a00c6a3440000, 0x31a5aa246a3440000, 0x2ec9d2246a3440000, 0x2c688a0c6a3440000, 0x2e88d60c6a3440000, 0xdc9d2246a3440000, 0x2e2886246a3440000, 0x2dcab2246a3440000, 0x29b8a6246a3440000, 0x29d732246a3440000, 0x63ab3646a3440000, 0x17ae3646a3440000, 0x57a2b8c6a3440000, 0x5d726646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 137], checked_leaf (checkRow_sound (codes := [0x6cc6a01c6a3440000, 0x17330a02c6a3440000, 0x31b0aa1c6a3440000, 0x2b58520c6a3440000, 0x2ed1521c6a3440000, 0x2e31021c6a3440000, 0x2cd9521c6a3440000, 0xdd1521c6a3440000, 0x2c46821c6a3440000, 0x2d99521c6a3440000, 0x2ba4a82c6a3440000, 0x2cd5a22c6a3440000, 0x2e7a52346a3440000, 0x6a4895c6a3440000, 0x43a835c6a3440000, 0x6b0835c6a3440000, 0x595031d6a3440000, 0x599035c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 138], checked_leaf (checkRow_sound (codes := [0x2d899c0c6a3440000, 0x2e88860c6a3440000, 0x2d88bc0c6a3440000, 0x2bb4a80c6a3440000, 0x29b0260c6a3440000, 0x2e7a622c6a3440000, 0x6a5894c6a3440000, 0x438336c6a3440000, 0x5a8870c6a3440000, 0x534278c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 140], checked_leaf (checkRow_sound (codes := [0x16539a00c6a3440000, 0x17195a00c6a3440000, 0x3585aa0c6a3440000, 0x2aac180c6a3440000, 0x2e8b521c6a3440000, 0x2e89820c6a3440000, 0x2cab521c6a3440000, 0x2e89d20c6a3440000, 0x2e8ab22c6a3440000, 0x2ccb521c6a3440000, 0x2d34a81c6a3440000, 0x29b0621c6a3440000, 0x2eb3521c6a3440000, 0x6a5894c6a3440000, 0x4d4334c6a3440000, 0x1b0635c6a3440000, 0x5aa831c6a3440000, 0x5d02a5c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 145], checked_leaf (checkRow_sound (codes := [0x6cb9a00c6a3440000, 0x31b1aa0c6a3440000, 0x294c580c6a3440000, 0x2e85560c6a3440000, 0x2cd9322c6a3440000, 0x2c55820c6a3440000, 0x2e31060c6a3440000, 0x2dd1322c6a3440000, 0x2d99322c6a3440000, 0x6a5894c6a3440000, 0x6b1834c6a3440000, 0x6360d4c6a3440000, 0x5a5070c6a3440000, 0x575032c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 146], checked_leaf (checkRow_sound (codes := [0x6d39a0246a3440000, 0x17394a00c6a3440000, 0x3185aa2c6a3440000, 0x2bcb52246a3440000, 0x2ccb520c6a3440000, 0x2e6ae2246a3440000, 0x2a3582246a3440000, 0x29c886246a3440000, 0x2dcab2246a3440000, 0x2dcab2246a3440000, 0x2cd5a22c6a3440000, 0x29a426246a3440000, 0x29d432246a3440000, 0x2e7ae2246a3440000, 0x6a583646a3440000, 0x17463646a3440000, 0x589832d6a3440000, 0x5782a646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 148], checked_leaf (checkRow_sound (codes := [0x17585a00c6a3440000, 0x3525aa246a3440000, 0x2b888a0c6a3440000, 0x2e8a960c6a3440000, 0x2ecab2246a3440000, 0x2eb5a2246a3440000, 0x2d84260c6a3440000, 0x2eb0320c6a3440000, 0x2bb352346a3440000, 0x1d433646a3440000, 0x6a583646a3440000, 0x3b0634c6a3440000, 0x5c983646a3440000, 0x5b826646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 161], checked_leaf (checkRow_sound (codes := [0x65b990146a3440000, 0x2bc452146a3440000, 0x2ed1d2146a3440000, 0x2e3182146a3440000, 0x2c3b52146a3440000, 0x2cdab2146a3440000, 0xdd1d2146a3440000, 0x2c3582146a3440000, 0x2e3086146a3440000, 0x2dd2b2146a3440000, 0x2d9ab2146a3440000, 0x5a487146a3440000, 0x57683146a3440000, 0x59583156a3440000, 0x57a0a546a3440000, 0x59983546a3440000, 0x59706546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 262], checked_leaf (checkRow_sound (codes := [0x4b65c5a00c6a3440006, 0x4b66a5a00c6a3440000, 0x4c26a5aa0c6a3440000, 0x262b88dc0c6a3440000, 0x262c688a0c6a3440000, 0x2c2e88d60c6a3440000, 0x2834a8bc0d6a3440000, 0x2a2cc8860c6a3440000, 0x2a2d88bc0c6a3440000, 0x422ed2a60c6a3440001, 0x3429dab2256a3440002, 0x440677194e6a3440001, 0x4406761d4c6a3440001, 0x22057a2b8c6a3440000, 0x220592a78d6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 266], checked_leaf (checkRow_sound (codes := [0x2a2d899c0c6a3440000, 0x2a2e88860c6a3440000, 0x2a2d88bc0c6a3440000, 0x662bb4a80c6a3440000, 0x6229b0260c6a3440000, 0x442e7a622c6a3440001, 0x6406a5894c6a3440000, 0x440438336c6a3440000, 0x2a05a8870c6a3440000, 0x220534278c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 268], checked_leaf (checkRow_sound (codes := [0x536539a00c6a3440006, 0x537195a00c6a3440000, 0x1c3585aa0c6a3440000, 0x2c2aac180c6a3440000, 0x162e8b521c6a3440000, 0x2a2e89820c6a3440000, 0x262cab521c6a3440000, 0x2c2e89d20c6a3440000, 0x2c2e8ab22c6a3440000, 0x262ccb521c6a3440000, 0x662d34a81c6a3440000, 0x6429b0621c6a3440000, 0x442eb3521c6a3440001, 0x1406a5894c6a3440000, 0x4404d4334c6a3440000, 0x6401b0635c6a3440000, 0x2605aa831c6a3440000, 0x1605d02a5c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321, 274], checked_leaf (checkRow_sound (codes := [0x3b66aca00c6a3440006, 0x577394a00c6a3440000, 0x1c3185aa2c6a3440000, 0x1a2e89e22c6a3440000, 0x262ccb520c6a3440000, 0x2a2ccb322c6a3440000, 0x2c2aac8c0c6a3440000, 0x262e8a820c6a3440000, 0x261d8a9c0c6a3440000, 0x261caa1c0d6a3440000, 0x422cd5a22c6a3440000, 0x462cb8220c6a3440000, 0x442c741c0c6a3440000, 0x142c729c0d6a3440001, 0x4404c5836c6a3440000, 0x440178636c6a3440000, 0x22058983356a3440000, 0x2205382b8c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321], checked_children (n := 0) [row233, row234, row235, row236, row237, row238, row239, row240, row241, row242, row243, row244, row245, row246] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 131], checked_leaf (checkRow_sound (codes := [0xee34c0146a3440000, 0xcd842a1d523440000, 0xbd44a0c6a3440000, 0x2bcb422c6a3440000, 0x29d4280c6a3440000, 0x2ca8b2346a3440000, 0x35533a0c6a3440000, 0xeb742146a3440000, 0x2bb4c2146a3440000, 0x2cd2b2156a3440000, 0x29d4560c6a3440000, 0x630b9556a3440000, 0x690b3556a3440000, 0x5d9466c6a3440000, 0x5d9332c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 133], checked_leaf (checkRow_sound (codes := [0xee34a0246a3440000, 0xcd843a15523440000, 0x2bcb52246a3440000, 0x2c34221c6a3440000, 0x2ca8e21c6a3440000, 0xeb532246a3440000, 0x2d4582246a3440000, 0x36b5421c6a3440000, 0x2bb4a2246a3440000, 0x2cd2a21d6a3440000, 0x297452246a3440000, 0x5d94a5c6a3440000, 0x591635e6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 134], checked_leaf (checkRow_sound (codes := [0xf5a6200c6a3440000, 0x350d4a0d523440000, 0x23d4aa0c6a3440000, 0x2bc722256a3440000, 0x2e794a0c6a3440000, 0xea9c22c6a3440000, 0x35a8860c6a3440000, 0x36aa322c6a3440000, 0x2cd6a60c6a3440000, 0x2cdb3a0c6a3440000, 0x63a33656a3440000, 0x17b43656a3440000, 0x57b2b0c6a3440000, 0x59b274c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 137], checked_leaf (checkRow_sound (codes := [0xeb5421c6a3440000, 0xd518a0c6a3440000, 0x36b5421c6a3440000, 0x2bb6220c6a3440000, 0x2cd1a22d6a3440000, 0x2cdad21c6a3440000, 0x630895d6a3440000, 0x438435d6a3440000, 0x690835d6a3440000, 0x5b5031c6a3440000, 0x599035c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 138], checked_leaf (checkRow_sound (codes := [0xf5a6200c6a3440000, 0xcd813a0d523440000, 0x23a0aa0c6a3440000, 0x2e51e22c6a3440000, 0x2bc1520c6a3440000, 0x2c611a0c6a3440000, 0x2c79522c6a3440000, 0xeab322c6a3440000, 0x35a8860c6a3440000, 0x36aa322c6a3440000, 0x2ba6222c6a3440000, 0x29a2a60c6a3440000, 0x2cdab22c6a3440000, 0x685894d6a3440000, 0x1c23d4d6a3440000, 0x5aa066c6a3440000, 0x582a66c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 140], checked_leaf (checkRow_sound (codes := [0x171a6201c6a3440000, 0x18c213a1d523440000, 0x31a22a0c6a3440000, 0x2e5a521c6a3440000, 0x2ea1180c6a3440000, 0x2ca1320c6a3440000, 0x2cd5521c6a3440000, 0x35a9c20c6a3440000, 0x2eaa322c6a3440000, 0x2eaa322c6a3440000, 0x2da6221c6a3440000, 0x29a2c21c6a3440000, 0x2cbb521c6a3440000, 0x685894d6a3440000, 0x4c2334d6a3440000, 0x1a3435c6a3440000, 0x5ca0a5c6a3440000, 0x5a2a31c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 145], checked_leaf (checkRow_sound (codes := [0xee36200c6a3440000, 0x23a42a0c6a3440000, 0x2bcb52246a3440000, 0x2ca9e20c6a3440000, 0x2c7aa22c6a3440000, 0x2d4e020c6a3440000, 0x2e35060c6a3440000, 0x36b532246a3440000, 0x36b532246a3440000, 0x631894d6a3440000, 0x691834d6a3440000, 0x17463646a3440000, 0x5b506646a3440000, 0x5790a646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 146], checked_leaf (checkRow_sound (codes := [0x75b1a00c6a3440000, 0xf560ca0d523440000, 0x31a22a0c6a3440000, 0x29c1580c6a3440000, 0x2c45e22c6a3440000, 0x2e79422c6a3440000, 0x35aa020c6a3440000, 0x2eaa322c6a3440000, 0x2eaa322c6a3440000, 0x2cd5a22c6a3440000, 0x2ca2a20c6a3440000, 0x2962c22c6a3440000, 0x2c7b522c6a3440000, 0x68583656a3440000, 0x163436c6a3440000, 0x5a9832c6a3440000, 0x562a32c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 148], checked_leaf (checkRow_sound (codes := [0xec611a0d523440000, 0x1d222a0c6a3440000, 0x2b214a0c6a3440000, 0x2d45e2246a3440000, 0x2bd552246a3440000, 0x2e95a2256a3440000, 0x2d22a60c6a3440000, 0x2ba2c20c6a3440000, 0x2ed6b2246a3440000, 0x1c233656a3440000, 0x68583656a3440000, 0x3a3434c6a3440000, 0x5c983646a3440000, 0x5a2a6646a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 161], checked_leaf (checkRow_sound (codes := [0xee26202c6a3440000, 0x2bda52146a3440000, 0x2bc452146a3440000, 0x2c3432146a3440000, 0x2ca5e2146a3440000, 0x2c7ad2146a3440000, 0xeb5c2146a3440000, 0x2d2e02146a3440000, 0xeb602146a3440000, 0x36b632146a3440000, 0x36b632146a3440000, 0x5b606546a3440000, 0x57a0a546a3440000, 0x5b583146a3440000, 0x57453146a3440000, 0x59983546a3440000, 0x59456546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 164], checked_leaf (checkRow_sound (codes := [0x1a960ca1d523440000, 0x1e5a522c6a3440000, 0x1e21522c6a3440000, 0x21a1322c6a3440000, 0x2545e22c6a3440000, 0x23d5522c6a3440000, 0x1da6222c6a3440000, 0x2695a22d6a3440000, 0x21a2a22c6a3440000, 0xba2c22c6a3440000, 0x26d6b22c6a3440000, 0x5aa066c6a3440000, 0x3ca0a6c6a3440000, 0x5a9832c6a3440000, 0x3a2a32c6a3440000, 0x4c9836c6a3440000, 0x4a2a66c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 193], checked_leaf (checkRow_sound (codes := [0xea9c22c6a3440000, 0x2a2e022c6a3440000, 0xeaa022c6a3440000, 0x36aa322c6a3440000, 0x36aa322c6a3440000, 0x2ba6222c6a3440000, 0x2cd5a2256a3440000, 0x2c34222c6a3440000, 0x2974422c6a3440000, 0x2cdab22c6a3440000, 0x62589656a3440000, 0x43833656a3440000, 0x68583656a3440000, 0x17063656a3440000, 0x5aa066c6a3440000, 0x56a0c6c6a3440000, 0x5a9832c6a3440000, 0x574232c6a3440000, 0x58983746a3440000, 0x594266c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 261], checked_leaf (checkRow_sound (codes := [0x46f1b6200c6a3440001, 0x62cd843a15523440000, 0x222eaa621c6a3440000, 0x262c642a0c6a3440000, 0x282ca8e21c6a3440000, 0x280dd5621c6a3440000, 0x2c0d518a0c6a3440000, 0x2c36b5421c6a3440000, 0x682eb4a21c6a3440000, 0x422cd2a21d6a3440000, 0x6429d4521c6a3440000, 0x2205d94a5c6a3440000, 0x220591635e6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 265], checked_leaf (checkRow_sound (codes := [0x2c0eb5421c6a3440000, 0x2c0d518a0c6a3440000, 0x2c36b5421c6a3440000, 0x662bb6220c6a3440000, 0x622cb9a22c6a3440000, 0x342cdad21c6a3440001, 0x640630895d6a3440000, 0x440438435d6a3440000, 0x640690835d6a3440000, 0x2205b5031c6a3440000, 0x220599035c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 268], checked_leaf (checkRow_sound (codes := [0x5771a6201c6a3440001, 0x62f1614a0d523440000, 0x6231a22a0c6a3440000, 0x222e5a521c6a3440000, 0x262ea1180c6a3440000, 0x282ca1320c6a3440000, 0x262cd5521c6a3440000, 0x2c35a9c20c6a3440000, 0x2c2eaa322c6a3440000, 0x2c2eaa322c6a3440000, 0x662da6221c6a3440000, 0x6429a2c21c6a3440000, 0x642cbb521c6a3440001, 0x140685894d6a3440000, 0x4404c2334d6a3440000, 0x6401a3435c6a3440000, 0x2205ca0a5c6a3440000, 0x2605a2a31c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 273], checked_leaf (checkRow_sound (codes := [0x56ee36200c6a3440001, 0x6623a42a0c6a3440000, 0x222ea9e22c6a3440000, 0x282ca9e20c6a3440000, 0x262c7aa22c6a3440000, 0x2c2d4e020c6a3440000, 0x282e35060c6a3440000, 0x282d353c0c6a3440000, 0x282d353c0c6a3440000, 0x640631894d6a3440000, 0x640691834d6a3440000, 0x44017863656a3440000, 0x2205b9066c6a3440000, 0x1605390b8c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 276], checked_leaf (checkRow_sound (codes := [0x66ec611a0d523440000, 0x621d222a0c6a3440000, 0x222b214a0c6a3440000, 0x682ec5a2256a3440001, 0x222ba54c0c6a3440000, 0x422e95a2256a3440000, 0x622d22a60c6a3440000, 0x642ba2c20c6a3440000, 0x442bbb52346a3440001, 0x4401c233656a3440000, 0x44068583656a3440000, 0x6403a3434c6a3440000, 0x22058983a56a3440000, 0x220523274c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322, 289], checked_leaf (checkRow_sound (codes := [0x56ee26202c6a3440001, 0x222bda52146a3440000, 0x262bc452146a3440000, 0x282c3432146a3440000, 0x282ca5e2146a3440000, 0x262c7ad2146a3440000, 0x2c0eb5c2146a3440000, 0x2c2d2e02146a3440000, 0x260eb602146a3440000, 0x2c36b632146a3440000, 0x2c36b632146a3440000, 0x2205b606546a3440000, 0x22057a0a546a3440000, 0x2205b583146a3440000, 0x26057453146a3440000, 0x22059983546a3440000, 0x28059456546a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322], checked_children (n := 0) [row214, row215, row216, row217, row218, row219, row220, row221, row222, row223, row224, row225, row226, row227, row228, row229, row230, row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546], checked_children (n := 1) [row213, row232, row247, row259, row269, row275, row277] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [row212, row279, row323, row362, row370, row375, row380, row383, row386, row389] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 262], checked_children (n := 1) [row210] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259, 134], checked_leaf (checkRow_sound (codes := [0x19a34812b563440000, 0x10055908c763440000, 0x1a328223563440000, 0x1a429901d563440000, 0x24c4222b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0x13568b00c563440000, 0xd698a21563440000, 0x2569d20c563440000, 0x1004e908c763440000, 0x2274b22c563440000, 0x1aca8c00b563440000, 0x24c2a20b563440000, 0x20a98761563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259, 148], checked_leaf (checkRow_sound (codes := [0x1858d08c763440000, 0x1a968b024563440000, 0x2969d224563440000, 0x22c45223563440000, 0x1a169c00d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259, 162], checked_leaf (checkRow_sound (codes := [0x13168b02c563440000, 0xdca8819563440000, 0xd02c719563440000, 0x100ac9094763440000, 0xa163a19563440000, 0xa973119563440000, 0x1c08c22b563440000, 0x1ac28c02b563440000, 0x2423222b563440000, 0x2202c759563440000, 0x32a2b119563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259], checked_children (n := 0) [row200, row201, row202, row203] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274, 133], checked_leaf (checkRow_sound (codes := [0x13568c019563440000, 0x2b288624563440000, 0xba9d224563440000, 0x2b6090a4563440000, 0x26ae10a9563440000, 0x1a468d019563440000, 0x1080ea21c563440000, 0x214210ed563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274, 134], checked_leaf (checkRow_sound (codes := [0x1004cc0a9763440000, 0x2b421621563440000, 0xb59d22c563440000, 0x2b60c08c563440000, 0x6a19899563440000, 0x5a1c299563440000, 0x24a13211763440000, 0x1080d322c563440000, 0x230502ec563440000, 0x210550ec563440000, 0x1953119563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274, 161], checked_leaf (checkRow_sound (codes := [0xd782819563440000, 0x2572a219563440000, 0x2baa1119563440000, 0x2cb0a619563440000, 0x3155d119563440000, 0x6a19899563440000, 0x26b0d099563440000, 0x35ae4099563440000, 0x4a88719563440000, 0x195a119563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274, 162], checked_leaf (checkRow_sound (codes := [0x13345c029563440000, 0x1994221c563440000, 0x2994a61c563440000, 0xe56321d563440000, 0x10074c091763440000, 0x2ea5a21c563440000, 0xb52c21d563440000, 0x2b04c09c563440000, 0x2036b21c563440000, 0x25b19099563440000, 0x25c6961c563440000, 0x1a445d019563440000, 0x24153211763440000, 0x10815321c563440000, 0x23811a19563440000, 0x2215c05d563440000, 0x356505c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274], checked_children (n := 0) [row195, row196, row197, row198] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292], checked_children (n := 1) [row194, row199, row204, row205, row206, row207, row208] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 304, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 304], checked_children (n := 1) [row192] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 162, 133], checked_leaf (checkRow_sound (codes := [0x1ab36101a563440000, 0xc88e9a22563440000, 0x3076121a563440000, 0x1a888b223563440000, 0x60a13223563440000, 0x24c4521a563440000, 0x1a561c22a563440000, 0x14070d21a563440000, 0x1a0b1a22b563440000, 0x14816421a563440000, 0x1ab81d222563440000, 0x1d82b062563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 162, 145], checked_leaf (checkRow_sound (codes := [0x1ab34b022563440000, 0x282e1622563440000, 0x3074b222563440000, 0x1a889c20b563440000, 0x1a82e3222563440000, 0x24a1a20b563440000, 0x10861d222563440000, 0x1a561d222563440000, 0xe1019a22563440000, 0x460d2e2563440000, 0x2c20d0e2563440000, 0x1488282e2563440000, 0x17461d222563440000, 0x17381d222563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 162], checked_children (n := 0) [row185, row186] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 164, 131], checked_leaf (checkRow_sound (codes := [0x23229813563440000, 0x160a5c213563440000, 0x1a3a2c213563440000, 0x6329113563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 164, 146], checked_leaf (checkRow_sound (codes := [0x18274ca0b563440000, 0x276980b563440000, 0x2d45c223563440000, 0x2d71420b563440000, 0x1858ea223563440000, 0x14572220b563440000, 0x4052522b563440000, 0x1405a3223563440000, 0x474188b563440000, 0x3414c08b563440000, 0x286610a3563440000, 0x2508b10b563440000, 0xca0270b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 164], checked_children (n := 0) [row182, row183] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 134], checked_leaf (checkRow_sound (codes := [0x11102c22b563440000, 0x14462160d563440000, 0xc461180d563440000, 0xec614235563440000, 0xe845c225563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 138], checked_leaf (checkRow_sound (codes := [0x1eb9160c563440000, 0x10460bc0d563440000, 0x14461320d563440000, 0x14cc1460d563440000, 0x14091960d563440000, 0xc051980d563440000, 0x14e50460d563440000, 0x1891034b563440000, 0x891514b563440000, 0x1850894b563440000, 0x18b1110b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 140], checked_leaf (checkRow_sound (codes := [0x1b3928609563440000, 0xf3910a09563440000, 0x1b4710a09563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 162], checked_leaf (checkRow_sound (codes := [0x2444522b563440000, 0x108a2c213563440000, 0x14070b215563440000, 0xe891e215563440000, 0xe82e4215563440000, 0x46212d5563440000, 0x2c2210d5563440000, 0x1c02c353563440000, 0x1c229113563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 164], checked_leaf (checkRow_sound (codes := [0x2321181d563440000, 0x16045c21d563440000, 0x126a1521b563440000, 0x531111b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 176], checked_leaf (checkRow_sound (codes := [0x1a161182d563440000, 0x1a161422d563440000, 0xe661422d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259, 194], checked_leaf (checkRow_sound (codes := [0xf045c225563440000, 0x88a2c223563440000, 0x143221625563440000, 0xc3211825563440000, 0xe845c225563440000, 0xebc14225563440000, 0xe01c761563440000, 0xcac1c161563440000, 0xcac1c161563440000, 0xac28761563440000, 0x19011963563440000, 0x21015363563440000, 0x1406212e5563440000, 0x2a2210e5563440000, 0x1a02c363563440000, 0x1d211123563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259], checked_children (n := 0) [row172, row173, row174, row175, row176, row177, row178] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 133], checked_leaf (checkRow_sound (codes := [0x3468ba21563440000, 0xc88a3a29563440000, 0xc852ba21563440000, 0x2888b621563440000, 0x286ab809563440000, 0xc4b28409563440000, 0xc3910a09563440000, 0x14091a609563440000, 0x14071a809563440000, 0x186110ac9563440000, 0x2b128889563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 134], checked_leaf (checkRow_sound (codes := [0x3445ca19563440000, 0xc851da21563440000, 0xc851ca29563440000, 0x2054ba19563440000, 0x30b13219563440000, 0x29754621563440000, 0xc5845421563440000, 0xc3881a21563440000, 0x1d94a621563440000, 0x10405aa19563440000, 0x14409d219563440000, 0x18c162629563440000, 0x148762621563440000, 0x1860a0ae1563440000, 0x2b1602a1563440000, 0x35121099563440000, 0x290a3159563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 161], checked_leaf (checkRow_sound (codes := [0x3465ca11563440000, 0xc891da11563440000, 0x2885c611563440000, 0x28759811563440000, 0x30b1b211563440000, 0x29764611563440000, 0xc3901a11563440000, 0x1e90d611563440000, 0xc3908a11563440000, 0x14461d211563440000, 0x18ca26611563440000, 0xe080ba11563440000, 0x18903351563440000, 0x186101ad1563440000, 0x2890d0d1563440000, 0x18b0b111563440000, 0x290e4151563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 164], checked_leaf (checkRow_sound (codes := [0x4451da19563440000, 0x4295ca19563440000, 0x5559819563440000, 0x5d13219563440000, 0x1a2169119563440000, 0x2515a219563440000, 0x18488b159563440000, 0x10408ba19563440000, 0x58ca819563440000, 0x42963159563440000, 0x40523a19563440000, 0x140819899563440000, 0x144143299563440000, 0x30b21099563440000, 0x588b119563440000, 0x18e122159563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 176], checked_leaf (checkRow_sound (codes := [0x18445c629563440000, 0x18294e629563440000, 0x18345d829563440000, 0x183953229563440000, 0x183951629563440000, 0x1b419a229563440000, 0x7609d829563440000, 0x1b408d629563440000, 0x18385a829563440000, 0x704f3829563440000, 0xf41190a9563440000, 0x189602a9563440000, 0xf09610a9563440000, 0x1b380a629563440000, 0xe722629563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 193], checked_leaf (checkRow_sound (codes := [0xc4b41421563440000, 0xc3881a21563440000, 0x1d94a621563440000, 0xc3888a21563440000, 0x13065a161563440000, 0xf099a161563440000, 0x1a06ca161563440000, 0x26088761563440000, 0x1408ca621563440000, 0x1406ca821563440000, 0x148762621563440000, 0xc80a3a21563440000, 0x14081a2e1563440000, 0x20099ae1563440000, 0x2894a0e1563440000, 0x18642961563440000, 0xe0a0ae1563440000, 0x2b1418a1563440000, 0x2b1602a1563440000, 0x351190a1563440000, 0x18a8b121563440000, 0x290e2161563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266, 194], checked_leaf (checkRow_sound (codes := [0x3119561563440000, 0x1b3099a21563440000, 0xf514a621563440000, 0x19e08ba21563440000, 0x10305aa21563440000, 0xc515a221563440000, 0x18d162621563440000, 0xe008ba21563440000, 0x1000ca761563440000, 0xf60ca161563440000, 0xb142761563440000, 0x188406761563440000, 0x515a2e1563440000, 0x20099ae1563440000, 0x1a514a621563440000, 0x1b305a161563440000, 0x188186ae1563440000, 0x18119aa1563440000, 0x28ac32a1563440000, 0x2ca016a1563440000, 0x1ab08d621563440000, 0x29602761563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266], checked_children (n := 0) [row164, row165, row166, row167, row168, row169, row170] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 131], checked_leaf (checkRow_sound (codes := [0x24a43213563440000, 0x108a2c213563440000, 0x140319813563440000, 0x1a0b1d213563440000, 0x148a64613563440000, 0x17030b813563440000, 0x17090b213563440000, 0x18402c353563440000, 0x2ca1310b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 133], checked_leaf (checkRow_sound (codes := [0x318a3a0b563440000, 0x18886ba23563440000, 0x282ab80b563440000, 0x1a888b223563440000, 0x60a13223563440000, 0x24a4221b563440000, 0xf431102b563440000, 0x14031a80b563440000, 0x1a0b1a22b563440000, 0x14816421b563440000, 0x186d1505b563440000, 0x2e813063563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 134], checked_leaf (checkRow_sound (codes := [0x31519a23563440000, 0x18885ca2b563440000, 0x8a63a23563440000, 0x28a53223563440000, 0x29a54623563440000, 0xe008ca0b563440000, 0x10816222b563440000, 0xf488d00b563440000, 0x148a62623563440000, 0x148163223563440000, 0x18e063a23563440000, 0x18bc25223563440000, 0x183d2214b563440000, 0x2c80274b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 137], checked_leaf (checkRow_sound (codes := [0xe82b510b563440000, 0x1a3a0d10b563440000, 0x1a322d10b563440000, 0x2b0a830b563440000, 0x1aba0a10b563440000, 0x2c2ab10b563440000, 0xe0214a0b563440000, 0x10851d14b563440000, 0xe1014a0b563440000, 0x1c02234b563440000, 0x1a421a14b563440000, 0x1a3846a0b563440000, 0x1c02234b563440000, 0x1a380ea0b563440000, 0xca2214b563440000, 0x2c21510b563440000, 0x2981314b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 138], checked_leaf (checkRow_sound (codes := [0x34519a0b563440000, 0x18895ca0b563440000, 0x8b23a0b563440000, 0x2855980b563440000, 0x28b1320b563440000, 0x29b1460b563440000, 0xc4881a0b563440000, 0x3488d60b563440000, 0xc4888a0b563440000, 0x1408ca80b563440000, 0x148b2260b563440000, 0x188123a0b563440000, 0x17085a80b563440000, 0x18e123a0b563440000, 0x2888d10b563440000, 0x2912214b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 140], checked_leaf (checkRow_sound (codes := [0x18545e10b563440000, 0x1a1158b0b563440000, 0x1a116b10b563440000, 0x30458b0b563440000, 0x17115310b563440000, 0x10509c20b563440000, 0x18c8ab00b563440000, 0x1080a3a0b563440000, 0x1a0ce1a0b563440000, 0x18632314b563440000, 0x1a4233a0b563440000, 0x1a0d19a0b563440000, 0x18418334b563440000, 0x186b2114b563440000, 0x14688b10b563440000, 0x18632214b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 145], checked_leaf (checkRow_sound (codes := [0x3189ea0b563440000, 0x8a63a23563440000, 0x2829982b563440000, 0x1a889c20b563440000, 0x29a62623563440000, 0x24a1a20b563440000, 0x108a2a223563440000, 0xf431500b563440000, 0x1a5013223563440000, 0x17031a80b563440000, 0x17091a20b563440000, 0x18bc2422b563440000, 0x18402a363563440000, 0x141d1310b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 146], checked_leaf (checkRow_sound (codes := [0xe599a23563440000, 0x18835ca23563440000, 0x8323a2b563440000, 0x2831322b563440000, 0x1a845c223563440000, 0x181355623563440000, 0x10516220b563440000, 0xf48a900b563440000, 0xe00a1a0b563440000, 0x1a08ea22b563440000, 0x14832262b563440000, 0x14812322b563440000, 0x188063a23563440000, 0x17085a223563440000, 0x18b165223563440000, 0x2c08d10b563440000, 0x181d2214b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 148], checked_leaf (checkRow_sound (codes := [0x18435ca0b563440000, 0x5323a0b563440000, 0x18545d223563440000, 0x2d31460b563440000, 0x1858ea223563440000, 0x14532260b563440000, 0x140b2320b563440000, 0x180863a0b563440000, 0x1b0323a0b563440000, 0x14685a223563440000, 0x19e12520b563440000, 0x2c08b14b563440000, 0x144142663563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 161], checked_leaf (checkRow_sound (codes := [0x31919a13563440000, 0x28359813563440000, 0x28a63213563440000, 0x1a885c213563440000, 0x29a64613563440000, 0x60a1c213563440000, 0x2421d213563440000, 0x108c25213563440000, 0xf430d013563440000, 0x1a5023213563440000, 0x1acc25213563440000, 0x186d2b053563440000, 0x2cc1d053563440000, 0x2bd64053563440000, 0x2e81c053563440000, 0x144828653563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 164], checked_leaf (checkRow_sound (codes := [0x13521912b563440000, 0x155982b563440000, 0x531322b563440000, 0x3445c22b563440000, 0xd31462b563440000, 0x18ca82b563440000, 0x10599a22b563440000, 0x4532262b563440000, 0x40b2322b563440000, 0x136a2322b563440000, 0x200a566b563440000, 0x368ab06b563440000, 0x2609d06b563440000, 0x1eb2206b563440000, 0x3409c06b563440000, 0x24c0266b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 176], checked_leaf (checkRow_sound (codes := [0x13034b12b563440000, 0x3159982b563440000, 0x3631322b563440000, 0x2044332b563440000, 0x3435162b563440000, 0x18185a82b563440000, 0x18e12322b563440000, 0x18485a22b563440000, 0x5c17422b563440000, 0x200a566b563440000, 0x34ca306b563440000, 0x2009d32b563440000, 0x1e96206b563440000, 0x2689d22b563440000, 0x3614232b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 193], checked_leaf (checkRow_sound (codes := [0xc1881a23563440000, 0x2521a223563440000, 0x2994a623563440000, 0x1868ab223563440000, 0xc4288a23563440000, 0x1402ca823563440000, 0x1a0aea223563440000, 0x148a62623563440000, 0x148163223563440000, 0x18810ba23563440000, 0x17025a823563440000, 0x18e063a23563440000, 0x17085a223563440000, 0x18b12d223563440000, 0x2828d123563440000, 0x143085323563440000, 0x1a889d223563440000, 0x1ab162223563440000, 0x2c098363563440000, 0x29062163563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290, 194], checked_leaf (checkRow_sound (codes := [0x4509c223563440000, 0x45162223563440000, 0x1b50a3223563440000, 0x1a80a3223563440000, 0x18062363563440000, 0x300e2363563440000, 0x21142363563440000, 0xb144363563440000, 0x26c03363563440000, 0x1810a363563440000, 0x21c03363563440000, 0xd119163563440000, 0xba04363563440000, 0x180162363563440000, 0x1ab0ac223563440000, 0x2e09d063563440000, 0x2ba02323563440000, 0x2e09c063563440000, 0x144142663563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290], checked_children (n := 0) [row149, row150, row151, row152, row153, row154, row155, row156, row157, row158, row159, row160, row161, row162] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324], checked_children (n := 1) [row148, row163, row171, row179, row180, row181, row184, row187, row188, row189, row190] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 261, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 261], checked_children (n := 0) [row146] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 289, 133], checked_leaf (checkRow_sound (codes := [0x18d2e811a563440000, 0x1566008b963440000, 0x108ad022b563440000, 0x18ca55023563440000, 0x129084213763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 289, 145], checked_leaf (checkRow_sound (codes := [0xc2c4508b963440000, 0x14bc4312a563440000, 0x2971d222563440000, 0x116205222763440000, 0x18ca5402b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 289], checked_children (n := 0) [row143, row144] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 131], checked_leaf (checkRow_sound (codes := [0x5e2a811d563440000, 0x1005590a3363440000, 0x1c29822d563440000, 0x1a42a901b563440000, 0x24a4221b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 133], checked_leaf (checkRow_sound (codes := [0x2b2e008a963440000, 0x2b7010a2363440000, 0x10841c22a763440000, 0x10816222b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 145], checked_leaf (checkRow_sound (codes := [0x5e28312d563440000, 0x33541622363440000, 0xb4ed222963440000, 0x2b2c10a2963440000, 0x25b1b08a363440000, 0x1a42ab00b563440000, 0x10841d222763440000, 0x251320ca363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 146], checked_leaf (checkRow_sound (codes := [0x1404cd0a3363440000, 0x33429622363440000, 0xb4ec22a963440000, 0x2b60c0a2363440000, 0x6a1988a763440000, 0x5a1c28a763440000, 0x24a1320b563440000, 0x108155223563440000, 0x23401ae2363440000, 0x251910e2363440000, 0x195310a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 148], checked_leaf (checkRow_sound (codes := [0xf154310d563440000, 0x2acc0a3363440000, 0x1ac29622363440000, 0x1ac19a22363440000, 0x1a76c20a963440000, 0x1970508a963440000, 0x1ba0d0a2363440000, 0x258d90aa363440000, 0x1a156300b563440000, 0x1020e520a763440000, 0x25213223563440000, 0x100b1520b563440000, 0x209910ea363440000, 0x30ad306a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 161], checked_leaf (checkRow_sound (codes := [0x5e343115563440000, 0x2b54181a363440000, 0xe56521a763440000, 0x2b30109a963440000, 0x6b0829a763440000, 0x25b1909a363440000, 0x1c28521d563440000, 0x1a428b02b563440000, 0x10842521a763440000, 0x194a11a763440000, 0x3515a05a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 162], checked_leaf (checkRow_sound (codes := [0x100acc093363440000, 0x2b42981a363440000, 0x2b52911a363440000, 0x2b80c09a363440000, 0x3a2989a363440000, 0x582969a363440000, 0x2421322b563440000, 0x10811522b563440000, 0x395511a363440000, 0x2540571a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 259], checked_leaf (checkRow_sound (codes := [0x425e2a811d563440000, 0x67005590a3363440000, 0x581c39021d563440000, 0x67a42b102b563440000, 0x5624c4222b563440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 273], checked_leaf (checkRow_sound (codes := [0x4b9e28310d563440000, 0x4433541622363440000, 0x640b4ed222963440000, 0x3a2b2c10a2963440000, 0x6825b1b08a363440000, 0x59a42ab00b563440000, 0x450841d222763440000, 0x28251320ca363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292, 274], checked_leaf (checkRow_sound (codes := [0x67404cd0a3363440000, 0x5433429622363440000, 0x640b4ec22a963440000, 0x562b60c0a2363440000, 0x4a06a1988a763440000, 0x4a05a1c28a763440000, 0x6824a1320b563440000, 0x6708155223563440000, 0x5423401ae2363440000, 0x28251910e2363440000, 0x220195310a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292], checked_children (n := 0) [row132, row133, row134, row135, row136, row137, row138, row139, row140, row141] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304, 133], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304, 161], checked_leaf (checkRow_sound (codes := [0xe1833215563440000, 0xe1831615563440000, 0x118c20655563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304, 164], checked_leaf (checkRow_sound (codes := [0x19a221615963440000, 0x19a199815363440000, 0x72c1c215763440000, 0x1bc01895363440000, 0x103801695363440000, 0x182863215763440000, 0x362d4215963440000, 0x1e610395963440000, 0x106610715363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304, 261], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304], checked_children (n := 0) [row127, row128, row129, row130] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 133], checked_leaf (checkRow_sound (codes := [0x118a6060a563440000, 0x118a5880a563440000, 0x118d5c22a563440000, 0x2971d222563440000, 0x12901c21a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 137], checked_leaf (checkRow_sound (codes := [0x19cc2c60a363440000, 0x19c41ca0a363440000, 0x1b4710a0a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 161], checked_leaf (checkRow_sound (codes := [0x118a4181a563440000, 0x1052ec21a563440000, 0x13056521a763440000, 0x632911a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 164], checked_leaf (checkRow_sound (codes := [0x346c5812363440000, 0x346e522a563440000, 0xb8ec22a563440000, 0x24a4321a563440000, 0x10816521a563440000, 0x231082ea563440000, 0x2114c0ea563440000, 0x1a016035a563440000, 0x2118d11a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 176], checked_leaf (checkRow_sound (codes := [0x10b0f182a563440000, 0x10b0f422a563440000, 0x1ec8066a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321, 292], checked_leaf (checkRow_sound (codes := [0x560c74181a563440000, 0x1c2cd6321a563440000, 0x1c2994c61a563440000, 0x6824a4321a563440000, 0x670816521a563440000, 0x334187381a563440000, 0x574685c21a563440000, 0x537088071a363440000, 0x522509d11a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321], checked_children (n := 0) [row120, row121, row122, row123, row124, row125] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 131], checked_leaf (checkRow_sound (codes := [0x12901c212763440000, 0x144621612363440000, 0x144619812363440000, 0x1a4c29612363440000, 0xe8a5c212963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 133], checked_leaf (checkRow_sound (codes := [0x19576101a363440000, 0xc86a1a2a963440000, 0xf0519a22363440000, 0xe502142a363440000, 0xe3011a22363440000, 0x1a2a29622363440000, 0xe8811622363440000, 0x1880a422a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 137], checked_leaf (checkRow_sound (codes := [0x316a3a0a963440000, 0xc86a5a0a963440000, 0xf051ca0a363440000, 0x3055c60a363440000, 0x2855b80a363440000, 0xe502540a363440000, 0xe3014a0a363440000, 0x14462260a363440000, 0x14461a80a363440000, 0x20898aca363440000, 0x2b94088a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 138], checked_leaf (checkRow_sound (codes := [0x3445ca0a763440000, 0x16055910a763440000, 0x16055910a763440000, 0x2054ba0a763440000, 0x28d1320a763440000, 0x2c55910a763440000, 0x3499914a763440000, 0x26c9914a763440000, 0x148cd14a763440000, 0x10405aa0a763440000, 0x14409d20a763440000, 0x1a08ca14a763440000, 0x18e12214a763440000, 0x8c8394a763440000, 0x2894328a763440000, 0x2c16108a763440000, 0x290a314a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 140], checked_leaf (checkRow_sound (codes := [0x1a845d10a763440000, 0x2041db0a763440000, 0x1a221d10a763440000, 0x162c0b10a763440000, 0x185213b0a763440000, 0x12805c40a763440000, 0x12809c20a763440000, 0x1948cd00a763440000, 0x13099914a763440000, 0x2009994a763440000, 0x2688d14a763440000, 0x18447414a763440000, 0x2440334a763440000, 0x18652114a763440000, 0x14420388a763440000, 0x18646314a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 161], checked_leaf (checkRow_sound (codes := [0x1ac74b012363440000, 0xc870da12963440000, 0x2855981a363440000, 0x1a845c21a963440000, 0xe300ca12363440000, 0x12902221a763440000, 0x1a2a0c62a363440000, 0x14460a81a363440000, 0x1a4c0a62a363440000, 0xe880c612363440000, 0x198940712363440000, 0x2c8c0752363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 162], checked_leaf (checkRow_sound (codes := [0x1abb0b012363440000, 0xf08cca12363440000, 0x30ae1612363440000, 0x28ad9812363440000, 0x1a82dc212963440000, 0xe00cca12363440000, 0x1080e5212763440000, 0x1a514c612363440000, 0xe82e5212963440000, 0x188125212763440000, 0x208c1ad2363440000, 0x20941752363440000, 0x18945712363440000, 0x2c80275a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 164], checked_leaf (checkRow_sound (codes := [0x18350da1a363440000, 0x1828cca1a363440000, 0x2ae981a363440000, 0x1a50d111a363440000, 0x2314a81a363440000, 0x10398a15a363440000, 0x14408c61a363440000, 0x1b08e215a363440000, 0x10056561a363440000, 0x1440c189a363440000, 0x288e109a363440000, 0x184a0271a363440000, 0x1a60e215a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 176], checked_leaf (checkRow_sound (codes := [0x1822e162a963440000, 0x3685322a763440000, 0x1822dc22a963440000, 0x10e42322a763440000, 0x1305a162a363440000, 0xc40c18aa363440000, 0x184c016aa363440000, 0xc4c0272a363440000, 0x24c02c6a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 193], checked_leaf (checkRow_sound (codes := [0x45643422963440000, 0x45683222963440000, 0x296ea222963440000, 0x183cab222963440000, 0x13025a162763440000, 0xc8c99162963440000, 0x306c2362963440000, 0x188085362763440000, 0xe8a5a222963440000, 0x1880a5222763440000, 0x1410982e2963440000, 0x1880a0362763440000, 0x2810b2a2763440000, 0x2c1490a2763440000, 0x30162362763440000, 0x1d15a062963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 194], checked_leaf (checkRow_sound (codes := [0xe810d422363440000, 0xd808ca22363440000, 0xe814a622363440000, 0x3008c762363440000, 0x14310a622363440000, 0x1430ca822363440000, 0x2018a762363440000, 0xe808c622363440000, 0x183c02762363440000, 0xf0404762363440000, 0x204c1ae2363440000, 0x20541762363440000, 0x2ba018a2363440000, 0x2ca016a2363440000, 0x198a02722363440000, 0x2c602762363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 259], checked_leaf (checkRow_sound (codes := [0x651101c22a763440000, 0x654462162a363440000, 0x26c461182a363440000, 0x2964c1162a363440000, 0x64e845c22a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 265], checked_leaf (checkRow_sound (codes := [0x2a316a3a0a963440000, 0x16c86a5a0a963440000, 0x54f051ca0a363440000, 0x443055c60a363440000, 0x442855b80a363440000, 0x66e502540a363440000, 0x26e3014a0a363440000, 0x6b4462260a363440000, 0x6b4461a80a363440000, 0x6420898aca363440000, 0x662b94088a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 266], checked_leaf (checkRow_sound (codes := [0x2a3445ca0a763440000, 0x2d6055910a763440000, 0x656055910a763440000, 0x442054ba0a763440000, 0x2828d1320a763440000, 0x642c55910a763440000, 0x543499914a763440000, 0x2826c9914a763440000, 0x64148cd14a763440000, 0x590405aa0a763440000, 0x294409d20a763440000, 0x4ba08ca14a763440000, 0x538e12214a763440000, 0x5208c8394a763440000, 0x682894328a763440000, 0x462c16108a763440000, 0x42290a314a763440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 289], checked_leaf (checkRow_sound (codes := [0x541478ca1a363440000, 0x158870da1a963440000, 0x442855981a363440000, 0x55a845c21a963440000, 0x544270521a963440000, 0x6b2902221a763440000, 0x34f290d01a363440000, 0x6b4460a81a363440000, 0x1964c2a21a763440000, 0x554882c21a763440000, 0x3383ca415a363440000, 0x542e09c05a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324, 290], checked_leaf (checkRow_sound (codes := [0x2da845d11a363440000, 0x65a3a0d11a363440000, 0x65a3a01b1a363440000, 0x27aba1111a363440000, 0x2a2ca1171a363440000, 0x26e008ca1a363440000, 0x692814a61a363440000, 0x26f488d01a363440000, 0x5384c0275a363440000, 0x22269b315a363440000, 0x65a3831a1a363440000, 0x5583d2115a363440000, 0x2383d2215a363440000, 0x222c80275a363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324], checked_children (n := 0) [row103, row104, row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518], checked_children (n := 1) [row102, row119, row126, row131, row142, row145] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 262, 131], checked_leaf (checkRow_sound (codes := [0x1346e9011563440000, 0x11c641a15563440000, 0xc69880d563440000, 0x12e299023563440000, 0x24c4222b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 262, 133], checked_leaf (checkRow_sound (codes := [0x2b2e008c563440000, 0x2b7010a1563440000, 0x10842c21d563440000, 0x10816222b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 262], checked_children (n := 0) [row98, row99] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274, 131], checked_leaf (checkRow_sound (codes := [0x13570b011563440000, 0x1e2a821c563440000, 0x2571d211563440000, 0x11c629a11563440000, 0x2e74b214563440000, 0x12e68b021563440000, 0x24c2a219563440000, 0x2b3035c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274, 133], checked_leaf (checkRow_sound (codes := [0x13570a019563440000, 0x2b288624563440000, 0x14bc98224563440000, 0x2b6090a4563440000, 0x574829c563440000, 0x12e68c019563440000, 0x1080ea21c563440000, 0x550835c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274, 134], checked_leaf (checkRow_sound (codes := [0x10cc1aa19563440000, 0x2b421621563440000, 0x18b41d22c563440000, 0x2b60c08c563440000, 0x181a03899563440000, 0x562c2a1563440000, 0x24c15219563440000, 0x10815521c563440000, 0x1813959563440000, 0x5814359563440000, 0x1953119563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274, 145], checked_leaf (checkRow_sound (codes := [0x2b28460c563440000, 0x2d79a221563440000, 0xba9c22c563440000, 0x2b421621563440000, 0x2e75a20c563440000, 0x18b42b22c563440000, 0x574328c563440000, 0x5a1b2a1563440000, 0x550334c563440000, 0x581a361563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274, 261], checked_leaf (checkRow_sound (codes := [0x4b3570a019563440000, 0x28332a860c563440000, 0x298ba9822c563440000, 0x46336290a1563440000, 0x580574829c563440000, 0x2b2e68c019563440000, 0x29080ea21c563440000, 0x340550835c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274], checked_children (n := 0) [row92, row93, row94, row95, row96] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276, 131], checked_leaf (checkRow_sound (codes := [0xce705a11563440000, 0x1ac70b011563440000, 0x2971d214563440000, 0x34a43214563440000, 0x13169d021563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276, 134], checked_leaf (checkRow_sound (codes := [0x19370d021563440000, 0xf380aa29563440000, 0x1aa21621563440000, 0x1a629829563440000, 0x19aa1c221563440000, 0x197050a1563440000, 0x1b80c0a9563440000, 0x521d29c563440000, 0x1314ec019563440000, 0x19c4e0229563440000, 0x3522221c563440000, 0x100b15219563440000, 0x18421035c563440000, 0x2c2335c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276, 146], checked_leaf (checkRow_sound (codes := [0x1ab85a021563440000, 0x19544621563440000, 0x2b8ea20c563440000, 0x15e4c4221563440000, 0xd614ba21563440000, 0x1a121629563440000, 0x23a5a22c563440000, 0x19a15d221563440000, 0x1b14c0a1563440000, 0x3a432ac563440000, 0x14075828c563440000, 0x13345c00d563440000, 0x2615320c563440000, 0x100753221563440000, 0x1c611a0c563440000, 0x44452ec563440000, 0x1441502cc563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276, 259], checked_leaf (checkRow_sound (codes := [0x32ce705a11563440000, 0x1bac70b011563440000, 0x4c2971d214563440000, 0x3c34a43214563440000, 0x233169d021563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276], checked_children (n := 0) [row87, row88, row89, row90] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 131], checked_leaf (checkRow_sound (codes := [0x19c301a13563440000, 0x1c328213563440000, 0x174301613563440000, 0x11c229a13563440000, 0x1c161213563440000, 0x24b4b213563440000, 0x1c08c22b563440000, 0x10e89d00b563440000, 0x2423222b563440000, 0x174c8422b563440000, 0x22a2b063563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 133], checked_leaf (checkRow_sound (codes := [0x19c302a0b563440000, 0x2b2a880b563440000, 0x18b8a8223563440000, 0x2b8090a3563440000, 0x1430212ab563440000, 0x16622109b563440000, 0x1c08d223563440000, 0x10e89902b563440000, 0x10812a21b563440000, 0x152911b563440000, 0x2542b10b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 134], checked_leaf (checkRow_sound (codes := [0x11c20aa2b563440000, 0x2942b223563440000, 0xb56c223563440000, 0x2b80c08b563440000, 0x1600432ab563440000, 0x1602042ab563440000, 0x2a225223563440000, 0xb565223563440000, 0x3565063563440000, 0x170420663563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 145], checked_leaf (checkRow_sound (codes := [0x17430260b563440000, 0x18ba85223563440000, 0xe15a80b563440000, 0x24b5a20b563440000, 0xb565223563440000, 0x16621d08b563440000, 0x16620b0a3563440000, 0x16080868b563440000, 0x16628460b563440000, 0x152b10b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 146], checked_leaf (checkRow_sound (codes := [0x19980aa23563440000, 0x19942223563440000, 0x17180a623563440000, 0x18b544223563440000, 0x11c14aa0b563440000, 0x2ea5a223563440000, 0xb52c22b563440000, 0x2b04c0a3563440000, 0x14314188b563440000, 0x16610b08b563440000, 0x16014428b563440000, 0x12e4cc00b563440000, 0x2419520b563440000, 0x108153223563440000, 0x2bc1180b563440000, 0x2215c06b563440000, 0x3565063563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 148], checked_leaf (checkRow_sound (codes := [0xe1c22a0b563440000, 0x1954182b563440000, 0x16183260b563440000, 0x19c54420b563440000, 0xf414aa0b563440000, 0xa16b223563440000, 0x25a5a223563440000, 0x1ab2c20b563440000, 0x1c14c08b563440000, 0x16610b08b563440000, 0x14030468b563440000, 0x1344e900b563440000, 0x31162223563440000, 0x10095320b563440000, 0x1e21182b563440000, 0x2214b10b563440000, 0x16035070b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x1c30222b563440000, 0x2b28182b563440000, 0x2c30a62b563440000, 0xeaa322b563440000, 0x1c10a22b563440000, 0x2942322b563440000, 0x24a5a22b563440000, 0xb56422b563440000, 0x62438ab563440000, 0x238402ab563440000, 0x253190ab563440000, 0x268690ab563440000, 0x230872b563440000, 0x150b12b563440000, 0x22a1c06b563440000, 0x39aa06b563440000, 0x3541c06b563440000, 0x542466b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 261], checked_leaf (checkRow_sound (codes := [0x579c302a0b563440000, 0x262b2a880b563440000, 0x278b8a8223563440000, 0x562b8090a3563440000, 0x47430212ab563440000, 0x4c2536308b563440000, 0x261c08d223563440000, 0x2b2e29c00b563440000, 0x260bd2a223563440000, 0x16038ac14b563440000, 0x142542b10b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 273], checked_leaf (checkRow_sound (codes := [0x6b7430260b563440000, 0x278ba85223563440000, 0x180e15a80b563440000, 0x6824b5a20b563440000, 0x640b565223563440000, 0x596621d08b563440000, 0x4b6620b0a3563440000, 0x596080868b563440000, 0x2b6628460b563440000, 0x140152b10b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290, 276], checked_leaf (checkRow_sound (codes := [0x52e1c22a0b563440000, 0x261954182b563440000, 0x536183260b563440000, 0x279c54420b563440000, 0x16f414aa0b563440000, 0x440a16b223563440000, 0x6825a5a223563440000, 0x641ab2c20b563440000, 0x161c14c08b563440000, 0x1b6610b08b563440000, 0x534030468b563440000, 0x29344e900b563440000, 0x4631162223563440000, 0x290095320b563440000, 0x261e21182b563440000, 0x142214b10b563440000, 0x236035070b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290], checked_children (n := 0) [row76, row77, row78, row79, row80, row81, row82, row83, row84, row85] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 131], checked_leaf (checkRow_sound (codes := [0x19c303215563440000, 0x19c301615563440000, 0x1a3c8422d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 134], checked_leaf (checkRow_sound (codes := [0x19a221625563440000, 0x720d982d563440000, 0x5ac1c225563440000, 0x1030432ad563440000, 0x1032042ad563440000, 0x18286321d563440000, 0x1842d422d563440000, 0x1c61032d563440000, 0x182620665563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 146], checked_leaf (checkRow_sound (codes := [0x19e50160d563440000, 0x1b340d80d563440000, 0x1b3c2220d563440000, 0x18e42560d563440000, 0x19a12160d563440000, 0x1a070a60d563440000, 0x18a13460d563440000, 0x13075908d563440000, 0x13311908d563440000, 0x2075828d563440000, 0x18475180d563440000, 0x18450d60d563440000, 0x18475420d563440000, 0x1304cc60d563440000, 0x18c15660d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 148], checked_leaf (checkRow_sound (codes := [0xf150560d563440000, 0x19941d80d563440000, 0xf1c2260d563440000, 0xf44c420d563440000, 0x13460d08d563440000, 0x2650d60d563440000, 0x168cd60d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 162], checked_leaf (checkRow_sound (codes := [0x1a181a21d563440000, 0x7141d81d563440000, 0x1a180a61d563440000, 0x4042331d563440000, 0x19105d11d563440000, 0xa14331d563440000, 0x405a31d563440000, 0x4214631d563440000, 0x1810d29d563440000, 0x10034329d563440000, 0x10e10b09d563440000, 0x10114429d563440000, 0x1a642521d563440000, 0x19c42521d563440000, 0x19481d05d563440000, 0x1c15031d563440000, 0x1a441d05d563440000, 0x2415065d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 259], checked_leaf (checkRow_sound (codes := [0x6b9c303215563440000, 0x6b9c301615563440000, 0x1623184395563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304, 262], checked_leaf (checkRow_sound (codes := [0x559a221625563440000, 0x359a19980d563440000, 0x4472c1c21d563440000, 0x461bc0188d563440000, 0x590380168d563440000, 0x558286321d563440000, 0x26362d4225563440000, 0x261e6103a5563440000, 0x230661070d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304], checked_children (n := 0) [row68, row69, row70, row71, row72, row73, row74] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 131], checked_leaf (checkRow_sound (codes := [0x1332e9022563440000, 0x11b229a22563440000, 0x1e16121a563440000, 0x23b4b222563440000, 0xb918a0a563440000, 0x24c4521a563440000, 0x18b91d00a563440000, 0x1d10d21a563440000, 0x2b91e22a563440000, 0x2d22421a563440000, 0x1a561d222563440000, 0x23a2b062563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 133], checked_leaf (checkRow_sound (codes := [0x24c4521a563440000, 0x108a2c21a563440000, 0x1d10b22a563440000, 0x3391e22a563440000, 0xb76422a563440000, 0x230212ea563440000, 0x21a210ea563440000, 0x2062c35a563440000, 0x2162911a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 134], checked_leaf (checkRow_sound (codes := [0x13374c00a563440000, 0x11b20ca2a563440000, 0x2b221622563440000, 0x2ba1980a563440000, 0x18ba1c222563440000, 0x198c5222563440000, 0x18b8e9022563440000, 0x1080e521a563440000, 0x2d223222563440000, 0xb765222563440000, 0x23801aca563440000, 0x1602042ea563440000, 0x1a010566a563440000, 0x25a0331a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 137], checked_leaf (checkRow_sound (codes := [0x589a3a0a563440000, 0x11b22ca0a563440000, 0x2b22460a563440000, 0x1e16320a563440000, 0x2ba0b80a563440000, 0x252ec60a563440000, 0x10321ca0a563440000, 0x10e74460a563440000, 0x10861ca0a563440000, 0x1d12b20a563440000, 0x2633560a563440000, 0x23644a0a563440000, 0x230252ca563440000, 0x23808aca563440000, 0x21a250ca563440000, 0x2521c14a563440000, 0x2162b10a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 138], checked_leaf (checkRow_sound (codes := [0x133a5c00a563440000, 0x760dca0a563440000, 0x2e8cba0a563440000, 0x170c5d80a563440000, 0x18e0eb80a563440000, 0x1c94320a563440000, 0x1ac94b00a563440000, 0x238c8a0a563440000, 0x1838cd80a563440000, 0x18b82560a563440000, 0x188723a0a563440000, 0x39418ca563440000, 0x1431202ca563440000, 0x1b11250ca563440000, 0x1b094b10a563440000, 0x1b10e314a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 145], checked_leaf (checkRow_sound (codes := [0x1732cd022563440000, 0x2b221622563440000, 0x1e14b222563440000, 0x23b5c20a563440000, 0x18ba23222563440000, 0x24c2b20a563440000, 0x1a331d00a563440000, 0x108a2b222563440000, 0x23318a0a563440000, 0x2300d2e2563440000, 0x21a0d0e2563440000, 0x1602282e2563440000, 0x16661d222563440000, 0x1a3a1d222563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 146], checked_leaf (checkRow_sound (codes := [0x11e14ba0a563440000, 0x2b12160a563440000, 0x23a5c22a563440000, 0x18b15d222563440000, 0x2b8f5222563440000, 0x2d12320a563440000, 0xb72522a563440000, 0x23621a0a563440000, 0x23041ae2563440000, 0x2110d0ea563440000, 0x1601442ca563440000, 0x2315c06a563440000, 0x1a0145662563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 148], checked_leaf (checkRow_sound (codes := [0x19c70d00a563440000, 0xf414ba0a563440000, 0x1d12160a563440000, 0x1b16980a563440000, 0x1da5c222563440000, 0x19d11c20a563440000, 0x19c8e900a563440000, 0x10516320a563440000, 0x338e8222563440000, 0x1e8f5222563440000, 0x31163222563440000, 0x1bb2520a563440000, 0x1b821a0a563440000, 0x2510d0ca563440000, 0x2620474a563440000, 0x2314b10a563440000, 0x2320570a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 161], checked_leaf (checkRow_sound (codes := [0x11838ca1a563440000, 0x1d14c21a563440000, 0x2ba0981a563440000, 0x2534c61a563440000, 0x18ba2421a563440000, 0x1990521a563440000, 0x2423521a563440000, 0x18b92901a563440000, 0x10862521a563440000, 0x2672821a563440000, 0x17073505a563440000, 0x3b3505a563440000, 0x14090565a563440000, 0x6b1c05a563440000, 0x14410565a563440000, 0x35ae405a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 162], checked_leaf (checkRow_sound (codes := [0x18c159a1a563440000, 0x8b19a1a563440000, 0x2912b21a563440000, 0x25a5c21a563440000, 0xbb2c21a563440000, 0x88e981a563440000, 0x2c99d21a563440000, 0x2912521a563440000, 0xbb2521a563440000, 0x26a2321a563440000, 0x14080d71a563440000, 0x194b11a563440000, 0x2515c05a563440000, 0x3b2505a563440000, 0x2517305a563440000, 0x14416065a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 176], checked_leaf (checkRow_sound (codes := [0x19912162a563440000, 0x18370d22a563440000, 0x7075982a563440000, 0x18170d62a563440000, 0x5e11c22a563440000, 0x18185d82a563440000, 0x1842e322a563440000, 0x18485d22a563440000, 0x18436162a563440000, 0x1880d72a563440000, 0x18e80d62a563440000, 0x19c81d06a563440000, 0x18612066a563440000, 0x1a381d06a563440000, 0x2316066a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 193], checked_leaf (checkRow_sound (codes := [0x19943222563440000, 0x2622b222563440000, 0x369ab222563440000, 0xe9ab222563440000, 0x26348622563440000, 0x1d06b222563440000, 0x2b8f5222563440000, 0x2d223222563440000, 0xb765222563440000, 0x23641a22563440000, 0x1643962563440000, 0x1430602e2563440000, 0x5843362563440000, 0x1442282e2563440000, 0x1406c5322563440000, 0x174b122563440000, 0x1408c5662563440000, 0x3ba3062563440000, 0x14479d222563440000, 0x185ae3222563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 261], checked_leaf (checkRow_sound (codes := [0x3424c4521a563440000, 0x3508a2c21a563440000, 0x441d10b22a563440000, 0x523391e22a563440000, 0x640b76422a563440000, 0x44230212ea563440000, 0x1421a210ea563440000, 0x442062c35a563440000, 0x142162911a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 265], checked_leaf (checkRow_sound (codes := [0x14589a3a0a563440000, 0x651b22ca0a563440000, 0x542b22460a563440000, 0x441e16320a563440000, 0x342ba0b80a563440000, 0x64252ec60a563440000, 0x550321ca0a563440000, 0x150e74460a563440000, 0x150861ca0a563440000, 0x441d12b20a563440000, 0x442633560a563440000, 0x4423644a0a563440000, 0x44230252ca563440000, 0x5423808aca563440000, 0x1421a250ca563440000, 0x342521c14a563440000, 0x142162b10a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 273], checked_leaf (checkRow_sound (codes := [0x45732cd022563440000, 0x542b221622563440000, 0x441e14b222563440000, 0x6423b5c20a563440000, 0x358ba23222563440000, 0x4424c2b20a563440000, 0x45a331d00a563440000, 0x3508a2b222563440000, 0x3423318a0a563440000, 0x442300d2e2563440000, 0x1421a0d0e2563440000, 0x45602282e2563440000, 0x156661d222563440000, 0x35a3a1d222563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 276], checked_leaf (checkRow_sound (codes := [0x159c70d00a563440000, 0x14f414ba0a563440000, 0x141d12160a563440000, 0x141b16980a563440000, 0x641da5c222563440000, 0x359d11c20a563440000, 0x559c8e900a563440000, 0x350516320a563440000, 0x44338e8222563440000, 0x421e8f5222563440000, 0x4431163222563440000, 0x641bb2520a563440000, 0x141b821a0a563440000, 0x142510d0ca563440000, 0x322620474a563440000, 0x142314b10a563440000, 0x522320570a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 289], checked_leaf (checkRow_sound (codes := [0x351838ca1a563440000, 0x341d14c21a563440000, 0x342ba0981a563440000, 0x642534c61a563440000, 0x358ba2421a563440000, 0x341990521a563440000, 0x342423521a563440000, 0x558b92901a563440000, 0x450862521a563440000, 0x442672821a563440000, 0x437073505a563440000, 0x3203b3505a563440000, 0x154090565a563440000, 0x1406b1c05a563440000, 0x454410565a563440000, 0x6435ae405a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322, 304], checked_leaf (checkRow_sound (codes := [0x559912162a563440000, 0x458370d22a563440000, 0x147075982a563440000, 0x458170d62a563440000, 0x345e11c22a563440000, 0x358185d82a563440000, 0x55842e322a563440000, 0x358485d22a563440000, 0x358436162a563440000, 0x141880d72a563440000, 0x158e80d62a563440000, 0x159c81d06a563440000, 0x158612066a563440000, 0x45a381d06a563440000, 0x442316066a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322], checked_children (n := 0) [row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 131], checked_leaf (checkRow_sound (codes := [0x1162b224563440000, 0x190c5d224563440000, 0x193a1d224563440000, 0x19561d224563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 134], checked_leaf (checkRow_sound (codes := [0x18370da0c563440000, 0x183859a2c563440000, 0x386b22c563440000, 0x1462dc22c563440000, 0x1115c21c563440000, 0x1930ec22c563440000, 0x420e521c563440000, 0x1862d422c563440000, 0x40b1521c563440000, 0x1a801acc563440000, 0x1422042ec563440000, 0x18210566c563440000, 0x2aa0331c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 138], checked_leaf (checkRow_sound (codes := [0x183d19a0c563440000, 0x183959a0c563440000, 0x3b19a0c563440000, 0x396b20c563440000, 0x18396960c563440000, 0x1315c20c563440000, 0x19514c60c563440000, 0x18218ba0c563440000, 0x34cca0c563440000, 0x43d5460c563440000, 0x40713a0c563440000, 0x1b211914c563440000, 0x189502cc563440000, 0x89550cc563440000, 0x19314c60c563440000, 0x8ad310c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 140], checked_leaf (checkRow_sound (codes := [0x33c5da0c563440000, 0x33a73a0c563440000, 0xb3cc1a0c563440000, 0x1b554860c563440000, 0x1b34c8a0c563440000, 0x1b344314c563440000, 0x1b540d60c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 146], checked_leaf (checkRow_sound (codes := [0x183359a24563440000, 0x336b224563440000, 0x143c5d224563440000, 0x14675c20c563440000, 0x1834ee224563440000, 0x18675420c563440000, 0x40753224563440000, 0x180cd1a0c563440000, 0x1a041ae4563440000, 0xa10d0ec563440000, 0x1421442cc563440000, 0x1315c06c563440000, 0x182145664563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 148], checked_leaf (checkRow_sound (codes := [0x3370da0c563440000, 0x3570d60c563440000, 0xb516160c563440000, 0x1516320c563440000, 0x1616160c563440000, 0x1510d0cc563440000, 0x1314b10c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 162], checked_leaf (checkRow_sound (codes := [0x184359a1c563440000, 0x1b19a1c563440000, 0x436b21c563440000, 0x144c5d21c563440000, 0x18436961c563440000, 0x14cca1c563440000, 0x1854ec21c563440000, 0x4635461c563440000, 0x4095321c563440000, 0x40853a1c563440000, 0x18140c75c563440000, 0x3656305c563440000, 0x1515c05c563440000, 0x1e95505c563440000, 0x2a17305c563440000, 0x14035071c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 176], checked_leaf (checkRow_sound (codes := [0x3370d22c563440000, 0x3467522c563440000, 0x3350b22c563440000, 0x3445d22c563440000, 0x19940c62c563440000, 0xf342522c563440000, 0x341d32c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 194], checked_leaf (checkRow_sound (codes := [0xb15c214563440000, 0x19d0ec214563440000, 0x45163214563440000, 0x430e1a14563440000, 0x1990cc154563440000, 0x1990cc154563440000, 0x31143354563440000, 0x43143354563440000, 0x33803354563440000, 0x1810d2d4563440000, 0x1c041ad4563440000, 0xd10d0d4563440000, 0x1411442d4563440000, 0x1ab0ec214563440000, 0x19d0e5214563440000, 0x1d15c054563440000, 0x180945654563440000, 0xb14b114563440000, 0x2d0c3314563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 259], checked_leaf (checkRow_sound (codes := [0x441163322c563440000, 0x145070e62c563440000, 0x1553c1c22c563440000, 0x141602c35c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 266], checked_leaf (checkRow_sound (codes := [0x4583d19a0c563440000, 0x6583959a0c563440000, 0x4403b19a0c563440000, 0x640396b20c563440000, 0x658396960c563440000, 0x541315c20c563440000, 0x359514c60c563440000, 0x358218ba0c563440000, 0x2a034cca0c563440000, 0x2243d5460c563440000, 0x2240713a0c563440000, 0x35b211914c563440000, 0x28189502cc563440000, 0x22089550cc563440000, 0x559314c60c563440000, 0x2208ad310c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 274], checked_leaf (checkRow_sound (codes := [0x458674ba0c563440000, 0x4405cd9a0c563440000, 0x458570d60c563440000, 0x454675c20c563440000, 0x278546c60c563440000, 0x278675420c563440000, 0x238ea1560c563440000, 0x2780cd1a0c563440000, 0x238879614c563440000, 0x442a1310cc563440000, 0x45421442cc563440000, 0x2b854cc60c563440000, 0x238e15560c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 290], checked_leaf (checkRow_sound (codes := [0x6584359a1c563440000, 0x4401b19a1c563440000, 0x640436b21c563440000, 0x5544c5d21c563440000, 0x658436961c563440000, 0x2a014cca1c563440000, 0x23854ec21c563440000, 0x224635461c563440000, 0x284095321c563440000, 0x2240853a1c563440000, 0x2b8140c75c563440000, 0x223656305c563440000, 0x141515c05c563440000, 0x161e95505c563440000, 0x442a17305c563440000, 0x234035071c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324, 304], checked_leaf (checkRow_sound (codes := [0x443370d22c563440000, 0x343467522c563440000, 0x2a3350b22c563440000, 0x283445d22c563440000, 0x2b9940c62c563440000, 0x26f342522c563440000, 0x220341d32c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324], checked_children (n := 0) [row34, row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46, row47] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548], checked_children (n := 1) [row33, row48, row67, row75, row86, row91, row97, row100] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 262, 133], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 262], checked_children (n := 0) [row31] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 131], checked_leaf (checkRow_sound (codes := [0x1a1619812d63440000, 0x16161c212d63440000, 0xe5c1421ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 134], checked_leaf (checkRow_sound (codes := [0x1422e1622d63440000, 0x3385322ad63440000, 0x1422dc222d63440000, 0x10e42321ad63440000, 0x17052160ad63440000, 0xc40432aad63440000, 0xc42042aad63440000, 0xc440566ad63440000, 0x2460266ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 162], checked_leaf (checkRow_sound (codes := [0x141721612d63440000, 0x3370d212d63440000, 0x31759812d63440000, 0xd70d612d63440000, 0x14171c212d63440000, 0x18185d812d63440000, 0x10e0e3212d63440000, 0x13085d212d63440000, 0x170861612d63440000, 0x17180d612d63440000, 0xce80d612d63440000, 0xf481d052d63440000, 0xc0960652d63440000, 0xe681d052d63440000, 0x146120652d63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 164], checked_leaf (checkRow_sound (codes := [0x2b50d21ad63440000, 0x2c45c21ad63440000, 0x3185d81ad63440000, 0x3485d21ad63440000, 0x18188b11ad63440000, 0x7280d61ad63440000, 0x13281d05ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 194], checked_leaf (checkRow_sound (codes := [0x18b0ca822d63440000, 0x809c2e2d63440000, 0x14b0e2222d63440000, 0x1710a1622d63440000, 0x310a2e2d63440000, 0xa1462e2d63440000, 0x15110d0e2d63440000, 0x421442e2d63440000, 0xce05c0a2d63440000, 0xc03432a2d63440000, 0xe910e0a2d63440000, 0xc11442a2d63440000, 0xee0a3222d63440000, 0xcd08c622d63440000, 0x15d09e062d63440000, 0xc5182662d63440000, 0x16309e062d63440000, 0x23142662d63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 259], checked_leaf (checkRow_sound (codes := [0x27a161182ad63440000, 0x276161422ad63440000, 0x1ae5c1421ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324, 290], checked_leaf (checkRow_sound (codes := [0x653034b11ad63440000, 0x283155981ad63440000, 0x283531321ad63440000, 0x2a2044331ad63440000, 0x282c39161ad63440000, 0x6b8185a81ad63440000, 0x554e12321ad63440000, 0x6b4485a21ad63440000, 0x645c17421ad63440000, 0x2220c8565ad63440000, 0x2234ca305ad63440000, 0x222009d31ad63440000, 0x161eb2205ad63440000, 0x222689d21ad63440000, 0x162418235ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324], checked_children (n := 0) [row23, row24, row25, row26, row27, row28, row29] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560], checked_children (n := 1) [row22, row30] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [row21, row32, row101, row147, row191, row193, row209] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row20, row211, row390] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row19, row393, row960, row968, row974, row988, row990, row998] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 3) [row16, row17] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 3) [row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 4) [row3, row15] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 6 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row18, row1000, row1038] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row1041, row1077] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
