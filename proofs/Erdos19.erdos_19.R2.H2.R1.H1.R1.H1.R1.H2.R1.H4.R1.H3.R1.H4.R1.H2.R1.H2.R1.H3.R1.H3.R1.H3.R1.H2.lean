import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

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

open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

private def inBand (xs : List Nat) : Bool :=
  decide ((583357320076071464 < prefixKey xs ∧ prefixKey xs ≤ 583357320076083732) ∧ xs[1]?.getD 0 = 2054)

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
private def row665 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row665] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row662, row663] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row660] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row656, row657, row658] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row654] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row653, row655, row659] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row650, row651] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row649] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row647] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row641, row642, row643, row644, row645] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row636, row637, row638, row639] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row631, row632, row633, row634] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row630, row635, row640, row646] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row629, row648, row652, row661] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row627] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row626] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row622, row623] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row619, row620] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row616, row617] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row611, row612, row613, row614] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row606, row607, row608, row609] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row598, row599, row600, row601, row602, row603, row604] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row594, row595, row596] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row589, row590, row591, row592] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row588, row593, row597, row605, row610, row615, row618, row621, row624] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row586] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row578, row579, row580, row581, row582, row583, row584] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row576] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row562, row563, row564, row565, row566, row567, row568, row569, row570, row571, row572, row573, row574] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row556, row557, row558, row559, row560] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row548, row549, row550, row551, row552, row553, row554] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row539, row540, row541, row542, row543, row544, row545, row546] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row535, row536, row537] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row534, row538, row547, row555, row561, row575, row577, row585] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 3) [row531, row532] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 261, 131], checked_leaf (checkRow_sound (codes := [0x14222b12189b440000, 0x8d02b10c89b440000, 0x88ba014c89b440000, 0x2e88816189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 261], checked_children (n := 0) [row521] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 265, 133], checked_leaf (checkRow_sound (codes := [0xe814e98d89b440000, 0x14222c10b89b440000, 0xee40ea0c89b440000, 0xadd4812389b440000, 0xd5c00b8c89b440000, 0x156a6500b89b440000, 0x15510d10b89b440000, 0x1ae54c00b89b440000, 0x155120a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 265], checked_children (n := 0) [row519] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268, 131], checked_leaf (checkRow_sound (codes := [0xe81a894989b440000, 0xd517510989b440000, 0xa897414989b440000, 0xf543510989b440000, 0x1685ab10989b440000, 0x195ba300989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268, 133], checked_leaf (checkRow_sound (codes := [0xd502832189b440000, 0x2e54116189b440000, 0xd514422189b440000, 0x105c4316189b440000, 0x15510322189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268, 137], checked_leaf (checkRow_sound (codes := [0xe81719a989b440000, 0xd51b116189b440000, 0xd500432989b440000, 0x1685a911989b440000, 0x1d08432989b440000, 0x11518c15989b440000, 0x1aa0e16189b440000, 0x195ba101989b440000, 0x15510421989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268, 138], checked_leaf (checkRow_sound (codes := [0xe542916189b440000, 0xd514422189b440000, 0x15d08032189b440000, 0x1aa0e16189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268, 259], checked_leaf (checkRow_sound (codes := [0x22e80709a989b440000, 0x22c5068da189b440000, 0x16a898c1a989b440000, 0x52e540e16189b440000, 0x1d6858b12989b440000, 0x53a546b02189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268], checked_children (n := 0) [row513, row514, row515, row516, row517] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273, 133], checked_leaf (checkRow_sound (codes := [0x17518ba2189b440000, 0x1aad58a2189b440000, 0xee586a2189b440000, 0xadd5812189b440000, 0xb4c0da2189b440000, 0x185286a2189b440000, 0x116d4b02189b440000, 0x116073a2189b440000, 0x135580a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273, 137], checked_leaf (checkRow_sound (codes := [0xf5a0cc2989b440000, 0x182a2c11989b440000, 0x132a0c15989b440000, 0x1302ac15989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273, 140], checked_leaf (checkRow_sound (codes := [0x35a1e10989b440000, 0x12e54414989b440000, 0x13055c14989b440000, 0x146aa880989b440000, 0x15615d10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273, 268], checked_leaf (checkRow_sound (codes := [0x1d46d5ca2189b440000, 0x1686c2ca2189b440000, 0x1b7559c02189b440000, 0x1785cb0a2189b440000, 0x1d5615d12189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273], checked_children (n := 0) [row508, row509, row510, row511] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 131], checked_leaf (checkRow_sound (codes := [0x155a1e10989b440000, 0x170143b0989b440000, 0xa815c10989b440000, 0xc6170b0989b440000, 0x1551ae10989b440000, 0x2e54414989b440000, 0x15512b10989b440000, 0x16e54310989b440000, 0x18556880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 133], checked_leaf (checkRow_sound (codes := [0x1a8c43a2189b440000, 0x196a19a2189b440000, 0xf2b2902189b440000, 0xea16822189b440000, 0xa815912189b440000, 0xd0b6912189b440000, 0x196129a2189b440000, 0x86829a2189b440000, 0xd6b01a2189b440000, 0x115c6b02189b440000, 0x1161a9a2189b440000, 0x194a6b02189b440000, 0x12aa0522189b440000, 0x196b01a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 137], checked_leaf (checkRow_sound (codes := [0x170a4581989b440000, 0x155a3410989b440000, 0xc2bb510989b440000, 0x170141b1989b440000, 0xa816111989b440000, 0xd0b6c10989b440000, 0x15512911989b440000, 0x16e54610989b440000, 0x18aac10989b440000, 0x1551b510989b440000, 0x14694510989b440000, 0x194a6c01989b440000, 0x1758a0a0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 138], checked_leaf (checkRow_sound (codes := [0x170a1d80989b440000, 0xc2b8c16189b440000, 0x15517113189b440000, 0xd0dad10989b440000, 0x15515912189b440000, 0x18cad10989b440000, 0x15519d10989b440000, 0x198c28b0989b440000, 0x194b5c00989b440000, 0x1a12d80989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 140], checked_leaf (checkRow_sound (codes := [0x146a19a2189b440000, 0xd5d08a2189b440000, 0x841a9a2189b440000, 0xd580ea2189b440000, 0x1b214ca2189b440000, 0x17540ba2189b440000, 0x14654522189b440000, 0x146a0d12189b440000, 0x175508a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 145], checked_leaf (checkRow_sound (codes := [0x3505896989b440000, 0x100f1b2989b440000, 0xc2a0436989b440000, 0x35a1912989b440000, 0xa80e112989b440000, 0xd6a3112989b440000, 0x1551b112989b440000, 0x86821a2989b440000, 0x15511912989b440000, 0x6419b2989b440000, 0x18aa832989b440000, 0x16058b2989b440000, 0x16808b2989b440000, 0x15ad4112989b440000, 0x12aa0422989b440000, 0x1a840196989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 146], checked_leaf (checkRow_sound (codes := [0x17021d82989b440000, 0x1550f112989b440000, 0xea14422989b440000, 0x170019b2989b440000, 0x50e1b2989b440000, 0xc6181b2989b440000, 0x10c31b2989b440000, 0x2e42116989b440000, 0x10819b2989b440000, 0x16e41912989b440000, 0x15d08032989b440000, 0x15621d12989b440000, 0x14680d12989b440000, 0x198c08b2989b440000, 0x10214436989b440000, 0x18554182989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276, 259], checked_leaf (checkRow_sound (codes := [0x1795c0d12189b440000, 0x16c4d41a2189b440000, 0x16b5b88a2189b440000, 0x22d0d70a2189b440000, 0x531606ea2189b440000, 0x6384435a2189b440000, 0x531606ba2189b440000, 0x17b4429a2189b440000, 0x6306570a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276], checked_children (n := 0) [row499, row500, row501, row502, row503, row504, row505, row506] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 131], checked_leaf (checkRow_sound (codes := [0x195a5812589b440000, 0xd0a7522589b440000, 0xf114d13589b440000, 0xd117510d89b440000, 0xd11b510d89b440000, 0xb1a6813589b440000, 0xf143510d89b440000, 0x14c5ab00d89b440000, 0x191ba300d89b440000, 0x16044522589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 133], checked_leaf (checkRow_sound (codes := [0xc03b0b0d89b440000, 0x1115c10d89b440000, 0xc2070b0d89b440000, 0xc2046b0d89b440000, 0xd0c30b0d89b440000, 0x3444414d89b440000, 0xd0901a0d89b440000, 0x15086b10d89b440000, 0x150903a0d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 137], checked_leaf (checkRow_sound (codes := [0xc8d04a0d89b440000, 0x195a4411d89b440000, 0xd0a7422d89b440000, 0xca134a0d89b440000, 0xf114e12d89b440000, 0xd607510d89b440000, 0xd1004b0d89b440000, 0x14c5a901d89b440000, 0x159886a0d89b440000, 0x15686810d89b440000, 0x1a80d10d89b440000, 0x191ba101d89b440000, 0x15030421d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 138], checked_leaf (checkRow_sound (codes := [0xc8c34a0d89b440000, 0xd0bac20d89b440000, 0xca18ca2589b440000, 0xf143112d89b440000, 0xd034422589b440000, 0x159886a0d89b440000, 0x1a82d10d89b440000, 0x15ac2910d89b440000, 0x1a10586d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 140], checked_leaf (checkRow_sound (codes := [0xc0d4194d89b440000, 0xd0ba910d89b440000, 0xd014430d89b440000, 0x84ba114d89b440000, 0xf21a910d89b440000, 0xd0a2420d89b440000, 0x142d5910d89b440000, 0x15842030d89b440000, 0x18431b0d89b440000, 0x110c5c14d89b440000, 0x1a07510d89b440000, 0x195d1900d89b440000, 0x15081c20d89b440000, 0x1c40d80d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 145], checked_leaf (checkRow_sound (codes := [0xf0a6cc0d89b440000, 0x195ac410d89b440000, 0xf216cc0d89b440000, 0xf116e10d89b440000, 0xd616e10d89b440000, 0x13154414d89b440000, 0x13155c00d89b440000, 0x15e28580d89b440000, 0x15635810d89b440000, 0x15ac2910d89b440000, 0x17058580d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 146], checked_leaf (checkRow_sound (codes := [0xc0d81b0d89b440000, 0x10acc10d89b440000, 0xd0b4c10d89b440000, 0xc2031b0d89b440000, 0xc114694d89b440000, 0xd618d10d89b440000, 0xd002c34d89b440000, 0x86b4e10d89b440000, 0xf143510d89b440000, 0x14658d10d89b440000, 0x18286b0d89b440000, 0x15095910d89b440000, 0x1a82910d89b440000, 0x1a02d30d89b440000, 0x1a155c00d89b440000, 0x16042c20d89b440000, 0x1c28580d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 148], checked_leaf (checkRow_sound (codes := [0x18521e80d89b440000, 0xb6ac110d89b440000, 0xd098ca0d89b440000, 0xd0b4420d89b440000, 0xf0ba910d89b440000, 0xd000cb0d89b440000, 0xd0b7110d89b440000, 0x32a2114d89b440000, 0xd680ca0d89b440000, 0x172a1910d89b440000, 0x15c431a0d89b440000, 0x15842830d89b440000, 0x154b8810d89b440000, 0x15a14e10d89b440000, 0x174508a0d89b440000, 0x182b4180d89b440000, 0x15e40c14d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 162], checked_leaf (checkRow_sound (codes := [0x1b5913589b440000, 0x1021c33589b440000, 0x3235913589b440000, 0xa1a833589b440000, 0x3115913589b440000, 0x11b5913589b440000, 0x1021c33589b440000, 0x103a833589b440000, 0x654833589b440000, 0x11c08b3589b440000, 0x1462a323589b440000, 0x14188523589b440000, 0x14294b23589b440000, 0x14206523589b440000, 0x18220d83589b440000, 0x18028d83589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 259], checked_leaf (checkRow_sound (codes := [0x5856d5810d89b440000, 0x46d0bb510d89b440000, 0x26ce17510d89b440000, 0x26d117510d89b440000, 0x26d116e10d89b440000, 0x463154414d89b440000, 0x66e142c14d89b440000, 0x4b7154310d89b440000, 0x4b7156300d89b440000, 0x478156880d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 265], checked_leaf (checkRow_sound (codes := [0x26f0304a0d89b440000, 0x5791d4410d89b440000, 0x66d036c10d89b440000, 0x16ca134a0d89b440000, 0x16c8185d0d89b440000, 0x26d407414d89b440000, 0x16d1004b0d89b440000, 0x594c5a901d89b440000, 0x1759084b0d89b440000, 0x275686810d89b440000, 0x261a80d10d89b440000, 0x2794a6600d89b440000, 0x2b5030421d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292, 273], checked_leaf (checkRow_sound (codes := [0x2bb0a5cc0d89b440000, 0x1d95ac410d89b440000, 0x16f216cc0d89b440000, 0x19b115e10d89b440000, 0x16d616e10d89b440000, 0x173154414d89b440000, 0x1b3155c00d89b440000, 0x175e28580d89b440000, 0x1b5635810d89b440000, 0x275ac2910d89b440000, 0x177058580d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292], checked_children (n := 0) [row486, row487, row488, row489, row490, row491, row492, row493, row494, row495, row496, row497] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 133], checked_leaf (checkRow_sound (codes := [0x1403b0b0b89b440000, 0x142070b0b89b440000, 0x142046b0b89b440000, 0xa8c30b0b89b440000, 0xa8901a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 137], checked_leaf (checkRow_sound (codes := [0x148d04a0b89b440000, 0x150a7422b89b440000, 0x14a134a0b89b440000, 0x169886a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 140], checked_leaf (checkRow_sound (codes := [0x140d4194b89b440000, 0xa8ba910b89b440000, 0xa814430b89b440000, 0x1aa1a910b89b440000, 0xa8a2420b89b440000, 0x16842030b89b440000, 0x28431b0b89b440000, 0x1507510b89b440000, 0x2540d80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 145], checked_leaf (checkRow_sound (codes := [0x1ad06cc0b89b440000, 0x1aaa2cc0b89b440000, 0x1752a880b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 148], checked_leaf (checkRow_sound (codes := [0x185c0d80b89b440000, 0x15d8d10b89b440000, 0x150b4420b89b440000, 0x180a31b0b89b440000, 0x85b4c10b89b440000, 0x30b81b0b89b440000, 0x86d4d10b89b440000, 0x556110b89b440000, 0x16842830b89b440000, 0x186148b0b89b440000, 0x1094d80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 164], checked_leaf (checkRow_sound (codes := [0x4680ca2b89b440000, 0x853ac22b89b440000, 0x5098ca2b89b440000, 0x50b4422b89b440000, 0x188a6e12b89b440000, 0x88b7112b89b440000, 0x8114432b89b440000, 0x88b7112b89b440000, 0x18a1a912b89b440000, 0x81a2422b89b440000, 0x14c431a2b89b440000, 0x14c43522b89b440000, 0x1406912b89b440000, 0x15118d12b89b440000, 0x14a3422b89b440000, 0x1082d86b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 261], checked_leaf (checkRow_sound (codes := [0x27403b0b0b89b440000, 0x4742070b0b89b440000, 0x4742046b0b89b440000, 0x16a8c30b0b89b440000, 0x26a8901a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296, 273], checked_leaf (checkRow_sound (codes := [0x27ad06cc0b89b440000, 0x17aaa2cc0b89b440000, 0x17752a880b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296], checked_children (n := 0) [row477, row478, row479, row480, row481, row482, row483, row484] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 259], checked_leaf (checkRow_sound (codes := [0x5d4222b12189b440000, 0x2cb6343a2189b440000, 0x5732c0da2189b440000, 0x677088da2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 265], checked_leaf (checkRow_sound (codes := [0x2945c40b1989b440000, 0x5d4222c11989b440000, 0x698554d11989b440000, 0x28b53a811989b440000, 0x1990d6d11989b440000, 0x2b55b8811989b440000, 0x2d5510d11989b440000, 0x4b7554c01989b440000, 0x1955120a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 266], checked_leaf (checkRow_sound (codes := [0x2945c43ba189b440000, 0x698556b10989b440000, 0x26a8b8414989b440000, 0x26d0b2514989b440000, 0x2b55b8310989b440000, 0x4b7556300989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 268], checked_leaf (checkRow_sound (codes := [0x1d50da3a2189b440000, 0x677046ca2189b440000, 0x26d5101a2189b440000, 0x2d5506b12189b440000, 0x1955103a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 273], checked_leaf (checkRow_sound (codes := [0x2828c6b12989b440000, 0x5d4221c12989b440000, 0x46e858e12989b440000, 0x288021eb2989b440000, 0x5702074a2989b440000, 0x26a8d4e12989b440000, 0x2c10073b2989b440000, 0x2d5510b12989b440000, 0x57a040896989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 274], checked_leaf (checkRow_sound (codes := [0x2945c03b0989b440000, 0x5d4215c10989b440000, 0x26c51b0b0989b440000, 0x28b5d5810989b440000, 0x672ab3014989b440000, 0x562e88414989b440000, 0x2956b2b00989b440000, 0x2d5512b10989b440000, 0x279516880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 276], checked_leaf (checkRow_sound (codes := [0x2946203b2989b440000, 0x2c01a1cb2989b440000, 0x6982a6b12989b440000, 0x26c0c70b2989b440000, 0x28a9a1e12989b440000, 0x16d616e12989b440000, 0x268538416989b440000, 0x2686046b2989b440000, 0x26d092916989b440000, 0x2b5538312989b440000, 0x2a10843b2989b440000, 0x4b72a6302989b440000, 0x2790a6882989b440000, 0x181092b16989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 290], checked_leaf (checkRow_sound (codes := [0x26c53b512989b440000, 0x46c547512989b440000, 0x46c546e12989b440000, 0x28b1d5812989b440000, 0x16d0bb512989b440000, 0x26a8c4416989b440000, 0x26d0b2116989b440000, 0x2b55c4312989b440000, 0x4b7546302989b440000, 0x279506882989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 292], checked_leaf (checkRow_sound (codes := [0x26c03b0b2989b440000, 0x5c1115c12989b440000, 0x6982043b2989b440000, 0x46c2046b2989b440000, 0x1996003b2989b440000, 0x563444416989b440000, 0x26d0901a2989b440000, 0x2d5086b12989b440000, 0x1950903a2989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517, 296], checked_leaf (checkRow_sound (codes := [0x262e206b1989b440000, 0x462aa7511989b440000, 0x2628c70b1989b440000, 0x16b517511989b440000, 0x268592915989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517], checked_children (n := 0) [row466, row467, row468, row469, row470, row471, row472, row473, row474, row475] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560], checked_children (n := 1) [row465, row476, row485, row498, row507, row512, row518, row520] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 261, 131], checked_leaf (checkRow_sound (codes := [0x15030382989b440000, 0x17544382989b440000, 0x1ac44382989b440000, 0x194843a2989b440000, 0x150b0382989b440000, 0x194843a2989b440000, 0x18544312989b440000, 0x15504312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 261], checked_children (n := 0) [row463] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 265, 133], checked_leaf (checkRow_sound (codes := [0x15030580b89b440000, 0x1ae46880b89b440000, 0x2c46880b89b440000, 0x1a5881a0b89b440000, 0x194845a0b89b440000, 0x150b0580b89b440000, 0x194845a0b89b440000, 0x1aa134a0b89b440000, 0x15a6880b89b440000, 0x180aa910b89b440000, 0x10a68b0b89b440000, 0x16e8a100b89b440000, 0x14212d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 265], checked_children (n := 0) [row461] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268, 131], checked_leaf (checkRow_sound (codes := [0x195d5880989b440000, 0x19535880c89b440000, 0x19a96500989b440000, 0x2a158b0989b440000, 0x182a2b10989b440000, 0x16e8a300989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268, 133], checked_leaf (checkRow_sound (codes := [0x19421da0c89b440000, 0x150a1d80c89b440000, 0x32ba3a0c89b440000, 0x2a358a0c89b440000, 0x15a108a0c89b440000, 0x15e50d00c89b440000, 0x19aa2d10c89b440000, 0x12ea13a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268, 137], checked_leaf (checkRow_sound (codes := [0x195d4181989b440000, 0x15022981c89b440000, 0x1a2161a1989b440000, 0x32b2021989b440000, 0x32a6881989b440000, 0x2d42031989b440000, 0x1d8a116989b440000, 0x186a8d11989b440000, 0x2b2831989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268, 138], checked_leaf (checkRow_sound (codes := [0x2d41832189b440000, 0x1d8a916189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268, 259], checked_leaf (checkRow_sound (codes := [0x159599d00c89b440006, 0x2d9535880c89b440000, 0x279ab2d00c89b440000, 0x2790985a0c89b440000, 0x2b82a2b10c89b440000, 0x2bb2b6300c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268], checked_children (n := 0) [row455, row456, row457, row458, row459] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273, 133], checked_leaf (checkRow_sound (codes := [0x156a5882989b440000, 0x134458a2989b440000, 0x3455882989b440000, 0x15e8a0c2989b440000, 0x111d1816989b440000, 0x1605896989b440000, 0x156d1816989b440000, 0x11b9882989b440000, 0x1582b512989b440000, 0x196a5812989b440000, 0x158d0a16989b440000, 0x1ae0ac12989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273, 137], checked_leaf (checkRow_sound (codes := [0x156a6881989b440000, 0x134468a1989b440000, 0x3456881989b440000, 0x11ba881989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273, 140], checked_leaf (checkRow_sound (codes := [0x1168c5a0989b440000, 0x156ac580989b440000, 0x15ce880989b440000, 0x1585ad10989b440000, 0x158d1514989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273, 268], checked_leaf (checkRow_sound (codes := [0x1d94cc5a2189b440000, 0x1d56ac582189b440000, 0x1c328e8a2189b440000, 0x179aba502189b440000, 0x179ac2d12189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273], checked_children (n := 0) [row450, row451, row452, row453] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 131], checked_leaf (checkRow_sound (codes := [0x1a281da0989b440000, 0x1a281da0989b440000, 0x19595880989b440000, 0x1595880989b440000, 0x19a160a0989b440000, 0x2ab5880989b440000, 0x15e8a500989b440000, 0x1aea8510989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 133], checked_leaf (checkRow_sound (codes := [0x12a39d00c89b440000, 0x2a35880c89b440000, 0x3550ba0c89b440000, 0x19d408a0c89b440000, 0x110a1ea0c89b440000, 0x19421da0c89b440000, 0x1aa1a3a0c89b440000, 0x182385a0c89b440000, 0x19dc16a0c89b440000, 0x1aa10ba0c89b440000, 0x172108a0c89b440000, 0x14216b10c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 137], checked_leaf (checkRow_sound (codes := [0x12a38d01c89b440000, 0x2a34881c89b440000, 0x35509a1c89b440000, 0x15082981989b440000, 0x1594181989b440000, 0x32a6021c89b440000, 0x2ab4181989b440000, 0x18654d11989b440000, 0x5c5031c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 138], checked_leaf (checkRow_sound (codes := [0x12accd00c89b440000, 0x35519a0c89b440000, 0x2acc580989b440000, 0x1eab522489b440000, 0x18655d10989b440000, 0x183a1522489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 140], checked_leaf (checkRow_sound (codes := [0x195ac182189b440000, 0x1ab2820c89b440000, 0x1ab6822189b440000, 0x2b5830c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 145], checked_leaf (checkRow_sound (codes := [0x1322ee00c89b440000, 0x32ae880c89b440000, 0x19d506a0c89b440000, 0x1162c6a0c89b440000, 0x14cc5a0c89b440000, 0x19a12ea0c89b440000, 0x322c5a0c89b440000, 0x15ea8d00c89b440000, 0x1ea50a0c89b440000, 0x175506a0c89b440000, 0x1aea8510c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 146], checked_leaf (checkRow_sound (codes := [0x2aac880c89b440000, 0x15c40522189b440000, 0x15ac182189b440000, 0x15a10520c89b440000, 0x556832189b440000, 0x2b6830c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276, 259], checked_leaf (checkRow_sound (codes := [0x1932b9d00c89b440006, 0x5d72c1d80c89b440000, 0x2d1021da0c89b440000, 0x2c14d58a0c89b440000, 0x279a128a0c89b440000, 0x2c15958a0c89b440000, 0x279ab6500c89b440000, 0x27b2b4510c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276], checked_children (n := 0) [row441, row442, row443, row444, row445, row446, row447, row448] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 131], checked_leaf (checkRow_sound (codes := [0x18a81da0c89b440000, 0x18a81da0c89b440000, 0x1aa133a0c89b440000, 0x19621da0c89b440000, 0x19a36500c89b440000, 0x19a360a0c89b440000, 0x1582a0a0c89b440000, 0x15e2a500c89b440000, 0x1a82a3a0c89b440000, 0x1702a0a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 133], checked_leaf (checkRow_sound (codes := [0x16a39d00c89b440000, 0x32358a0c89b440000, 0x19d54d00c89b440000, 0x19d408a0c89b440000, 0x196a1ea0c89b440000, 0x1ad76a0c89b440000, 0x1abb6a0c89b440000, 0x1aa1b3a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 137], checked_leaf (checkRow_sound (codes := [0x14a9a901c89b440000, 0xa9a8a0c89b440000, 0x1aa10d21c89b440000, 0x19d54902c89b440000, 0x196229a1c89b440000, 0x19a36102c89b440000, 0x1aa6822c89b440000, 0x1ad08d21c89b440000, 0x1a82a1a1c89b440000, 0x168c5521c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 138], checked_leaf (checkRow_sound (codes := [0x14ace902489b440000, 0x1ab2820c89b440000, 0x19d56900c89b440000, 0x198a8520c89b440000, 0x15e2a902489b440000, 0x143428a6489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 140], checked_leaf (checkRow_sound (codes := [0x1960e9a0c89b440000, 0x19ab2900c89b440000, 0x1ab6820c89b440000, 0x158501a0c89b440000, 0x1ea88a0c89b440000, 0x1a8519a0c89b440000, 0x168c9d20c89b440000, 0x143a81a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 145], checked_leaf (checkRow_sound (codes := [0x1722ee00c89b440000, 0x328e8a0c89b440000, 0x19d426a0c89b440000, 0x1962c6a0c89b440000, 0x19a166a0c89b440000, 0x15ea8d00c89b440000, 0x1ea50a0c89b440000, 0x170ca6a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 146], checked_leaf (checkRow_sound (codes := [0x32ac8a0c89b440000, 0x1aa6822489b440000, 0x15940522489b440000, 0x19a36902489b440000, 0x19a341a2489b440000, 0x1a829ea0c89b440000, 0x1a8a8520c89b440000, 0x143a50a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 148], checked_leaf (checkRow_sound (codes := [0x1940e9a0c89b440000, 0x1940e9a0c89b440000, 0x19ab0d00c89b440000, 0x15a10520c89b440000, 0x1950f1a0c89b440000, 0x1ab88a0c89b440000, 0x19ab01a0c89b440000, 0x15e52900c89b440000, 0x1ab6820c89b440000, 0x1aad88a0c89b440000, 0x170501a0c89b440000, 0x1b00a9a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 162], checked_leaf (checkRow_sound (codes := [0x1a86822c89b440000, 0x3551e22c89b440000, 0x1953522c89b440000, 0x19a32902c89b440000, 0x1aa6822c89b440000, 0x19a301a2c89b440000, 0x3315406c89b440000, 0x2b54406c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 259], checked_leaf (checkRow_sound (codes := [0x2d8a81da0c89b440001, 0x2d8a81da0c89b440001, 0x5daa133a0c89b440000, 0x2d9621da0c89b440000, 0x279a36500c89b440000, 0x279a360a0c89b440000, 0x57582a0a0c89b440000, 0x575e2a500c89b440000, 0x5da82a3a0c89b440000, 0x57702a0a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 265], checked_leaf (checkRow_sound (codes := [0x2b4a9a901c89b440006, 0x160a9a8a0c89b440000, 0x2daa10d21c89b440001, 0x479d54902c89b440000, 0x2d96229a1c89b440000, 0x279a36102c89b440000, 0x261aa6822c89b440000, 0x4dad08d21c89b440000, 0x5da82a1a1c89b440000, 0x4d68c5521c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292, 273], checked_leaf (checkRow_sound (codes := [0x19722ee00c89b440006, 0x1c328e8a0c89b440000, 0x179d426a0c89b440000, 0x1b962c6a0c89b440000, 0x179a166a0c89b440000, 0x475ea8d00c89b440000, 0x161ea50a0c89b440000, 0x1770ca6a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292], checked_children (n := 0) [row428, row429, row430, row431, row432, row433, row434, row435, row436, row437, row438, row439] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 133], checked_leaf (checkRow_sound (codes := [0xa99a880b89b440000, 0x17237080b89b440000, 0x1ac50d00b89b440000, 0x1ac408a0b89b440000, 0xa421dc0d89b440000, 0x8581d80d89b440000, 0x1909a3a0d89b440000, 0x1a854d10b89b440000, 0x17450d00b89b440000, 0x19512d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 137], checked_leaf (checkRow_sound (codes := [0xa99a880b89b440000, 0x16238d01c89b440000, 0x1aa10d21c89b440000, 0x1ac409a1c89b440000, 0x2c509a1d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 140], checked_leaf (checkRow_sound (codes := [0xaeb8180b89b440000, 0xa9d4182389b440000, 0x194b2900b89b440000, 0x1695820c89b440000, 0x2a12830b89b440000, 0x32b3522389b440000, 0x2c52914b89b440000, 0x1536822389b440000, 0x182b4422389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 145], checked_leaf (checkRow_sound (codes := [0xb52e880d89b440000, 0x1a22e8a0c89b440000, 0x1ac506a0b89b440000, 0x150d0d14b89b440000, 0x1415ad10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 148], checked_leaf (checkRow_sound (codes := [0x151ccd02489b440000, 0x2ac59a2489b440000, 0x16210520b89b440000, 0xacd4180b89b440000, 0x1532822389b440000, 0x15084522389b440000, 0x3553522389b440000, 0x2e8a820b89b440000, 0x1450a522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 164], checked_leaf (checkRow_sound (codes := [0x54c68a2389b440000, 0x1586822389b440000, 0x1aaa6902389b440000, 0x14a10522389b440000, 0x8ed41a2389b440000, 0x191b2902389b440000, 0x1536822389b440000, 0x191b01a2389b440000, 0x18544522389b440000, 0x17152902389b440000, 0x11b6822389b440000, 0x142b4422389b440000, 0x142144a6389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 261], checked_leaf (checkRow_sound (codes := [0x66a99a880b89b440000, 0x577237080b89b440000, 0x57ac50d00b89b440000, 0x47ac408a0b89b440000, 0x2ca421dc0d89b440000, 0x1c8581d80d89b440000, 0x1d909a3a0d89b440000, 0x47a854d10b89b440000, 0x577450d00b89b440000, 0x179512d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296, 273], checked_leaf (checkRow_sound (codes := [0x4cb52e880d89b440000, 0x4da22e8a0c89b440000, 0x17ac506a0b89b440000, 0x2750d0d14b89b440000, 0x17415ad10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296], checked_children (n := 0) [row419, row420, row421, row422, row423, row424, row425, row426] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 133], checked_leaf (checkRow_sound (codes := [0x1aa398a0c89b440000, 0xf554d00c89b440000, 0xf5408a0c89b440000, 0xb621da0c89b440000, 0x150d33a0c89b440000, 0x17554b00c89b440000, 0x195188a0c89b440000, 0x175113a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 137], checked_leaf (checkRow_sound (codes := [0x1aa388a1c89b440000, 0x1aa18d21c89b440000, 0xee58902c89b440000, 0x150ba1a1c89b440000, 0x15616521c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 140], checked_leaf (checkRow_sound (codes := [0xd6ba900c89b440000, 0x190d5d20c89b440000, 0x14559d22489b440000, 0x145c99a2489b440000, 0x1ea81a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 145], checked_leaf (checkRow_sound (codes := [0x1722c8c2c89b440000, 0xe958622c89b440000, 0x1a954622c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 148], checked_leaf (checkRow_sound (codes := [0x1960e9a0c89b440000, 0xf2b0d00c89b440000, 0xf214520c89b440000, 0xb5cc1a0c89b440000, 0xd5988a0c89b440000, 0xd0d41a0c89b440000, 0x172b0d00c89b440000, 0x150d4520c89b440000, 0x175888a0c89b440000, 0x186541a0c89b440000, 0x1e0a9a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 164], checked_leaf (checkRow_sound (codes := [0x55cc112ca9b440000, 0xd0c7522c89b440000, 0xf2071a2c89b440000, 0xf2041a2c89b440000, 0xd11b116c89b440000, 0xd623036c89b440000, 0xd11a916c89b440000, 0x14459d22c89b440000, 0x146899a2c89b440000, 0x14644522c89b440000, 0x1a94622c89b440000, 0x19ad4406c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 168], checked_leaf (checkRow_sound (codes := [0x156a6821c89b440000, 0x172c6901c89b440000, 0x172041a1c89b440000, 0x1594621c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304, 261], checked_leaf (checkRow_sound (codes := [0x4baa398a0c89b440000, 0x46f554d00c89b440000, 0x46f5408a0c89b440000, 0x2cb621da0c89b440000, 0x1d50d33a0c89b440000, 0x4b7554b00c89b440000, 0x2795188a0c89b440000, 0x1d75113a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304], checked_children (n := 0) [row410, row411, row412, row413, row414, row415, row416, row417] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 259], checked_leaf (checkRow_sound (codes := [0x2d95d5880989b440000, 0x2d95d5880989b440000, 0x279a96500989b440000, 0x4c2a158b0989b440000, 0x2b82a2b10989b440000, 0x6b6e8a300989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 261], checked_leaf (checkRow_sound (codes := [0x2d56a1982989b440000, 0x2d10819a2989b440000, 0x2daa12322989b440000, 0x1c15c5882989b440000, 0x275a16022989b440000, 0x17585a912989b440000, 0x1758d1116989b440000, 0x234212b12989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 265], checked_leaf (checkRow_sound (codes := [0x2d95d4181989b440000, 0x2d50c2981989b440000, 0x2da2161a1989b440000, 0x2a32b2021989b440000, 0x4d72d4111989b440000, 0x6a2d42031989b440000, 0x2b82a2911989b440000, 0x6b6e8a101989b440000, 0x2a2ab0031989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 266], checked_leaf (checkRow_sound (codes := [0x6a2d41832189b440000, 0x5758881a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 273], checked_leaf (checkRow_sound (codes := [0x1d168c5a0989b440000, 0x1d56ac580989b440000, 0x1c15ce880989b440000, 0x17585ad10989b440000, 0x1758d1514989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 274], checked_leaf (checkRow_sound (codes := [0x4515ce902189b440006, 0x279a96902189b440000, 0x43aacc510989b440000, 0x175858d12989b440000, 0x6b6e89902189b440000, 0x4343b10a0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 276], checked_leaf (checkRow_sound (codes := [0x2d100e9a2189b440000, 0x261ab2822189b440000, 0x161ea88a2189b440000, 0x2a2aa1832189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 290], checked_leaf (checkRow_sound (codes := [0x4555ce902189b440006, 0x279ab6902189b440000, 0x261ab2822189b440000, 0x279a14522189b440000, 0x175e54d02189b440000, 0x23b0541a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 292], checked_leaf (checkRow_sound (codes := [0x2d960e9a2189b440000, 0x279ab2902189b440000, 0x261ab6822189b440000, 0x5758501a2189b440000, 0x161ea88a2189b440000, 0x5da8519a2189b440000, 0x4d68c9d22189b440000, 0x4343a81a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 296], checked_leaf (checkRow_sound (codes := [0x26aeb8181989b440000, 0x26b5d4181989b440000, 0x2794b2901989b440000, 0x2a1695822189b440000, 0x562a12831989b440000, 0x1742d4d11989b440000, 0x2795a2911989b440000, 0x174688d15989b440000, 0x4345881a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524, 304], checked_leaf (checkRow_sound (codes := [0x26d6ba902189b440000, 0x2d90d5d22189b440000, 0x2b95b9902189b440000, 0x2b95d5822189b440000, 0x421ea81a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524], checked_children (n := 0) [row398, row399, row400, row401, row402, row403, row404, row405, row406, row407, row408] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 259], checked_leaf (checkRow_sound (codes := [0x2da281da0989b440001, 0x2da281da0989b440001, 0x2d9595880989b440000, 0x2c1595880989b440000, 0x279a160a0989b440000, 0x4c2ab5880989b440000, 0x575e8a500989b440000, 0x57aea8510989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 261], checked_leaf (checkRow_sound (codes := [0x2da2819a2989b440001, 0x2da2819a2989b440001, 0x179c56102989b440000, 0x575c42022989b440000, 0x2d5081982989b440000, 0x2d9581982989b440000, 0x175a12116989b440000, 0x2d90a1912989b440000, 0x275a10032989b440000, 0x1732ba102989b440000, 0x27aa16022989b440000, 0x1772c2912989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 265], checked_leaf (checkRow_sound (codes := [0x2da2829a1989b440001, 0x2da2829a1989b440001, 0x179c56500989b440000, 0x2d5082981989b440000, 0x2c1594181989b440000, 0x161ab20a0989b440000, 0x4c2ab4181989b440000, 0x1732ba500989b440000, 0x1772c2d10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 266], checked_leaf (checkRow_sound (codes := [0x2da20e9a2189b440001, 0x179c54d02189b440000, 0x2c15ac1a2189b440000, 0x575e8a902189b440000, 0x2372b1d00989b440000, 0x234342ca0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 268], checked_leaf (checkRow_sound (codes := [0x2d95ac182189b440000, 0x161ab08a2189b440000, 0x261ab6822189b440000, 0x172ea88a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 273], checked_leaf (checkRow_sound (codes := [0x5da28c116989b440000, 0x5da28c116989b440000, 0x261c16036989b440000, 0x2d958c182989b440000, 0x2c158c182989b440000, 0x279ab0116989b440000, 0x4c2aac182989b440000, 0x575e8a102989b440000, 0x461dd1022989b440000, 0x262a16032989b440000, 0x57aea8112989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 274], checked_leaf (checkRow_sound (codes := [0x2da20e9a2189b440001, 0x575c40522189b440000, 0x2c15ac182189b440000, 0x279a141a2189b440000, 0x262a16832189b440000, 0x5770881a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 290], checked_leaf (checkRow_sound (codes := [0x175e54d02189b440000, 0x575e58522189b440000, 0x2c16ac1a2189b440000, 0x161ab08a2189b440000, 0x279a141a2189b440000, 0x2372a5d02189b440000, 0x27aa14522189b440000, 0x2343429a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 292], checked_leaf (checkRow_sound (codes := [0x2d940e9a2189b440001, 0x2d940e9a2189b440001, 0x179ab0d02189b440000, 0x575a10522189b440000, 0x2b950f1a2189b440000, 0x161ab88a2189b440000, 0x279ab01a2189b440000, 0x575e52902189b440000, 0x261ab6822189b440000, 0x17aad88a2189b440000, 0x5770501a2189b440000, 0x43b00a9a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 296], checked_leaf (checkRow_sound (codes := [0x5d140e9c2989b440000, 0x17a2b0d01989b440000, 0x576210521989b440000, 0x26acd4181989b440000, 0x1615908a1989b440000, 0x2790b01a1989b440000, 0x577452901989b440000, 0x462e8a821989b440000, 0x2342161a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532, 304], checked_leaf (checkRow_sound (codes := [0x4d960e9a2189b440000, 0x16f2b0d02189b440000, 0x46f214522189b440000, 0x2ab5cc1a2189b440000, 0x16d5988a2189b440000, 0x26d0d41a2189b440000, 0x1772b0d02189b440000, 0x2750d4522189b440000, 0x1775888a2189b440000, 0x4786541a2189b440000, 0x421e0a9a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532], checked_children (n := 0) [row386, row387, row388, row389, row390, row391, row392, row393, row394, row395, row396] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548, 265], checked_leaf (checkRow_sound (codes := [0x292238d01d89b440006, 0x5c2234881d89b440000, 0x2da210d21d89b440001, 0x2c34509a1d89b440001, 0x16d198580d89b440000, 0x161a92e22d89b440000, 0x161a320a0d89b440000, 0x4d7088d21d89b440000, 0x1da88a521d89b440000, 0x1d28d11a1d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548, 266], checked_leaf (checkRow_sound (codes := [0x2922ccd00d89b440006, 0x661a96820d89b440000, 0x2c34519a0d89b440001, 0x475888520d89b440000, 0x279a94e00d89b440000, 0x222b44414d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548, 273], checked_leaf (checkRow_sound (codes := [0x5db22c882d89b440000, 0x5c222c882d89b440000, 0x479c409c2d89b440000, 0x1d962c580d89b440000, 0x179a90614d89b440000, 0x475e88d00d89b440000, 0x161e850a0d89b440000, 0x17ae88510d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548, 274], checked_leaf (checkRow_sound (codes := [0x5c22ac880d89b440000, 0x2da205d22589b440001, 0x479c401a0d89b440000, 0x161a92e22d89b440000, 0x279a90520d89b440000, 0x1da889d22589b440000, 0x47a888520d89b440000, 0x2303468c0d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548, 276], checked_leaf (checkRow_sound (codes := [0x2911ccd02589b440006, 0x5c11ac882589b440000, 0x2c32859a2589b440001, 0x479a041a2589b440000, 0x2c14ac194d89b440000, 0x161a908a0d89b440000, 0x279a82914d89b440000, 0x275ad2900d89b440000, 0x261a96820d89b440000, 0x172e888a0d89b440000, 0x27b2a2910d89b440000, 0x222b42114d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548], checked_children (n := 0) [row380, row381, row382, row383, row384] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 552, 261], checked_leaf (checkRow_sound (codes := [0x66a99a880b89b440000, 0x57aa3a880b89b440000, 0x57ac50d00b89b440000, 0x47ac408a0b89b440000, 0x26a4235a0b89b440000, 0x168583580b89b440000, 0x1795126a0b89b440000, 0x2614b0d14b89b440000, 0x577450d00b89b440000, 0x179512d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 552, 273], checked_leaf (checkRow_sound (codes := [0x46b53a880b89b440000, 0x47a23a8a0b89b440000, 0x17ac506a0b89b440000, 0x2750d0d14b89b440000, 0x17415ad10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 552, 276], checked_leaf (checkRow_sound (codes := [0x4791d48a2389b440000, 0x57aa86902389b440000, 0x576210520b89b440000, 0x26acd4180b89b440000, 0x261532822389b440000, 0x275084522389b440000, 0x163553522389b440000, 0x462e8a820b89b440000, 0x17450a522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 552], checked_children (n := 0) [row376, row377, row378] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560, 261], checked_leaf (checkRow_sound (codes := [0x2c2821cb0ca9b440000, 0x698554b10ca9b440000, 0x56f540880ca9b440000, 0x2cb621ca0ca9b440000, 0x1990d6b10ca9b440000, 0x693554b00ca9b440000, 0x279514880ca9b440000, 0x1810b2314ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560, 265], checked_leaf (checkRow_sound (codes := [0x2daa20ca1ca9b440001, 0x2daa14c21ca9b440001, 0x5dae42421ca9b440000, 0x2da2a0c21ca9b440001, 0x693554901ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560, 268], checked_leaf (checkRow_sound (codes := [0x26d6a4c024a9b440000, 0x2d90b5c20ca9b440000, 0x693555900ca9b440000, 0x2d9511c20ca9b440000, 0x521ca8180ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560, 273], checked_leaf (checkRow_sound (codes := [0x1daace0a0ca9b440000, 0x16f5544c0ca9b440000, 0x17a554680ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560, 276], checked_leaf (checkRow_sound (codes := [0x4d960e1a0ca9b440000, 0x16f2b0c00ca9b440000, 0x46ea14420ca9b440000, 0x2c050e1b0ca9b440000, 0x16d0b4c10ca9b440000, 0x26d0d4180ca9b440000, 0x2394a5c00ca9b440000, 0x470214434ca9b440000, 0x179610c14ca9b440000, 0x478554180ca9b440000, 0x221a12980ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560], checked_children (n := 0) [row370, row371, row372, row373, row374] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577], checked_children (n := 1) [row369, row375, row379, row385, row397, row409, row418, row427, row440, row449, row454, row460, row462] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 261, 131], checked_leaf (checkRow_sound (codes := [0x1ad34382149b440000, 0x104b43a2149b440000, 0x1ad34382149b440000, 0xedc0d82149b440000, 0xf4b4d02149b440000, 0x135c0da2149b440000, 0x106985a2149b440000, 0x12d22b12149b440000, 0x12522ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 261], checked_children (n := 0) [row366] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x18dd2880b49b440000, 0x14534480b49b440000, 0xd92880b49b440000, 0x1a0364a0b49b440000, 0x14ea2580b49b440000, 0xcb6080b49b440000, 0x2532d80b49b440000, 0x16682880b49b440000, 0x1a4360a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 265, 133], checked_leaf (checkRow_sound (codes := [0x1ad34480b49b440000, 0x14590580b49b440000, 0x1ad34480b49b440000, 0x1a0bad80b49b440000, 0x1ac94c00b49b440000, 0x14510d80b49b440000, 0x1ada6400b49b440000, 0x2d80d80b49b440000, 0x2d32880b49b440000, 0x1a514d80b49b440000, 0x16c22580b49b440000, 0x174b0c00b49b440000, 0x16416880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 265], checked_children (n := 0) [row363, row364] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266, 131], checked_leaf (checkRow_sound (codes := [0xedc2982149b440000, 0xf4b6902149b440000, 0x175c0d82149b440000, 0x11897022149b440000, 0x118d6912149b440000, 0x125159a2149b440000, 0x12c14322149b440000, 0x11e941a2149b440000, 0x125c0322149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0xeea2c80949b440000, 0xf4b6c00949b440000, 0x174c2580949b440000, 0x15c16880949b440000, 0x1ac96300949b440000, 0x14512b80949b440000, 0x1a0963a0949b440000, 0x11d16880949b440000, 0x16c11d80949b440000, 0x174b2300949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a5b2901949b440000, 0x12ea0c81949b440000, 0x2eb2981949b440000, 0x2682c21949b440000, 0x1a516981949b440000, 0x1b514c81949b440000, 0x12c14421949b440000, 0x16680521949b440000, 0x174b2101949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266, 261], checked_leaf (checkRow_sound (codes := [0x26f4c0da2149b440000, 0x26e8d0dc2149b440000, 0x2734c0da2149b440000, 0x231e160a2149b440000, 0x2ba5b0b02149b440000, 0x2b2ea0b82149b440000, 0x2ba5b0b02149b440000, 0x2335d03a2149b440000, 0x2d2ea5812149b440000, 0x233196b02149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266], checked_children (n := 0) [row358, row359, row360, row361] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0x1ae95880949b440000, 0x145a1c80949b440000, 0x19cb2500949b440000, 0xf416cc0949b440000, 0xe8d6c80949b440000, 0x146a2580949b440000, 0x158b8480949b440000, 0x17511d80949b440000, 0x1a594380949b440000, 0x1a4b03a0949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268, 133], checked_leaf (checkRow_sound (codes := [0x175a5812149b440000, 0x17505d12149b440000, 0x13500332149b440000, 0xf4171a2149b440000, 0xe8d6982149b440000, 0x185a0e82149b440000, 0x11d14422149b440000, 0x1aeb0b02149b440000, 0x10514b82149b440000, 0x1ad14b82149b440000, 0x35a5882149b440000, 0x12d80322149b440000, 0x19cd6902149b440000, 0x19e12916149b440000, 0x12d10322149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268, 137], checked_leaf (checkRow_sound (codes := [0x1ae94181949b440000, 0x145a2181949b440000, 0x1a0b21a1949b440000, 0x3592021949b440000, 0x1aeb0c01949b440000, 0x10514c81949b440000, 0x1ad14c81949b440000, 0x1a0b0d81949b440000, 0x35a6081949b440000, 0x12d80421949b440000, 0x2596981949b440000, 0x1ad84581949b440000, 0x12d10421949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268, 138], checked_leaf (checkRow_sound (codes := [0xee1a982149b440000, 0xeeb6102149b440000, 0x118b81a2149b440000, 0x11d14422149b440000, 0x14539d82149b440000, 0x14405da2149b440000, 0x1a894ba2149b440000, 0x2d11832149b440000, 0x2cb19a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268, 259], checked_leaf (checkRow_sound (codes := [0x1d75a5882149b440000, 0x1d34a58a2149b440000, 0x239ca6e02149b440000, 0x22f037582149b440000, 0x16f4d4d02149b440000, 0x1784c0da2149b440000, 0x239cc0da2149b440000, 0x1d2e05d12149b440000, 0x2334d43a2149b440000, 0x23a4a43a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268], checked_children (n := 0) [row352, row353, row354, row355, row356] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x14eb5882149b440000, 0x134358a2149b440000, 0x36b5882149b440000, 0x118daea2149b440000, 0xf5c0d82149b440000, 0xf437502149b440000, 0x175c0d82149b440000, 0x184385a2149b440000, 0x10ea1d12149b440000, 0x118d4d12149b440000, 0x1b521d82149b440000, 0x11e948a2149b440000, 0x1a41a8a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 133], checked_leaf (checkRow_sound (codes := [0x14eb5812149b440000, 0x30358b2149b440000, 0x12e01d12149b440000, 0xf4c0da2149b440000, 0xf533502149b440000, 0x134c0da2149b440000, 0x18538582149b440000, 0x1a5b0b02149b440000, 0x12ea0b82149b440000, 0x1a5b0b02149b440000, 0x1ad06b82149b440000, 0xeb5882149b440000, 0x1999ad02149b440000, 0x12e35812149b440000, 0x19e06516149b440000, 0x1a5d00a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x14eb4481949b440000, 0x17530581949b440000, 0x2dd4481949b440000, 0x1a5b0c01949b440000, 0x12ea0c81949b440000, 0x1a5b0c01949b440000, 0x2e82d81949b440000, 0xeb2881949b440000, 0x2e34481949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 138], checked_leaf (checkRow_sound (codes := [0xf5c2c80949b440000, 0xe0d6cc0949b440000, 0x175c2c80949b440000, 0x1a5b1c00949b440000, 0x12ea1c80949b440000, 0x1a5b1c00949b440000, 0x1ab16c80949b440000, 0x1cd6880949b440000, 0x2eac480949b440000, 0x11e944a0949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 140], checked_leaf (checkRow_sound (codes := [0x175ac480949b440000, 0x1758c580949b440000, 0xf506cc2149b440000, 0xf4d6c00949b440000, 0x185c2580949b440000, 0x1aeb1c00949b440000, 0x10515c80949b440000, 0x2e95d80949b440000, 0x358e880949b440000, 0x19cd6c00949b440000, 0x19e94580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 266], checked_leaf (checkRow_sound (codes := [0x26e680da0c49b440000, 0x16f53a502149b440000, 0x2774c0d80c49b440000, 0x1799d6c02149b440000, 0x194405da2149b440000, 0x1b2ed5c02149b440000, 0x17331b5a2149b440000, 0x221cd70a0c49b440000, 0x1c268c5a2149b440000, 0x175d9a502149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273, 268], checked_leaf (checkRow_sound (codes := [0x6375cec02149b440006, 0x1d758c582149b440000, 0x26f506cc2149b440000, 0x26f0c6ca2149b440000, 0x1706c2ca2149b440000, 0x29aca5d02149b440000, 0x261ea6812149b440000, 0x1b2dd5812149b440000, 0x1c348e8a2149b440000, 0x179dd2502149b440000, 0x179e16512149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273], checked_children (n := 0) [row344, row345, row346, row347, row348, row349, row350] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 131], checked_leaf (checkRow_sound (codes := [0x1ada1982149b440000, 0x1ada1982149b440000, 0x19cb6902149b440000, 0x118b6822149b440000, 0xf616982149b440000, 0x18616982149b440000, 0x1309a9a2149b440000, 0x19c385a2149b440000, 0x12d15912149b440000, 0x100d6832149b440000, 0x170d6912149b440000, 0x1a4343a2149b440000, 0x12514522149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x1ada1c80949b440000, 0x1ada1c80949b440000, 0xf616c80949b440000, 0x18616c80949b440000, 0x170ba580949b440000, 0x184963a0949b440000, 0x1adb2300949b440000, 0x2d82b80949b440000, 0x2d95880949b440000, 0x19c96c00949b440000, 0x13516880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 137], checked_leaf (checkRow_sound (codes := [0x1ada0c81949b440000, 0x1ada0c81949b440000, 0x19cb6c00949b440000, 0x19c96500949b440000, 0x1adb2101949b440000, 0x2dc2c80949b440000, 0x1ab1ac80949b440000, 0x2d94881949b440000, 0x16696880949b440000, 0x1a4344a1949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 138], checked_leaf (checkRow_sound (codes := [0xf610da2149b440000, 0x18610da2149b440000, 0x19d38582149b440000, 0x171b5c02149b440000, 0x12eb5902149b440000, 0x1ab1a982149b440000, 0x2b96c22149b440000, 0x1eb2822149b440000, 0x12eb08a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 140], checked_leaf (checkRow_sound (codes := [0x1adcc480949b440000, 0x19cb7400949b440000, 0xf0bac80949b440000, 0x170da580949b440000, 0x19dc2580949b440000, 0x17595c00949b440000, 0x1ad15c80949b440000, 0x1a0b2b80949b440000, 0x2cce880949b440000, 0x15cbac00949b440000, 0x1a4a1ca0949b440000, 0x1b082d80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 145], checked_leaf (checkRow_sound (codes := [0x1adac812149b440000, 0x1adac812149b440000, 0x1cb6832149b440000, 0xf610da2149b440000, 0x18610da2149b440000, 0x170b8d82149b440000, 0x19c94d02149b440000, 0x1adb1902149b440000, 0x2ea1982149b440000, 0x2b96c22149b440000, 0x2eac882149b440000, 0x1cd6822149b440000, 0x19c96902149b440000, 0x3596912149b440000, 0x4b2836149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274, 261], checked_leaf (checkRow_sound (codes := [0x26edd4812149b440000, 0x272ec0d12149b440000, 0x22ce135a2149b440000, 0x2306135a2149b440000, 0x23703b582149b440000, 0x279db2902149b440000, 0x2730d29a2149b440000, 0x23ad06b82149b440000, 0x2634d48a2149b440000, 0x235997502149b440000, 0x23a5130a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274], checked_children (n := 0) [row336, row337, row338, row339, row340, row341, row342] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0x185a1c80949b440000, 0x2c95880949b440000, 0x198b2880949b440000, 0xf5b2c00949b440000, 0x16616580949b440000, 0x185a2c80949b440000, 0x25b1880949b440000, 0x19c96c00949b440000, 0x1add0580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 133], checked_leaf (checkRow_sound (codes := [0x105a19a2149b440000, 0x12815912149b440000, 0x118b6912149b440000, 0xf5b2902149b440000, 0x12e129a2149b440000, 0x185a2982149b440000, 0x11eb01a2149b440000, 0x11d16982149b440000, 0x1a586b02149b440000, 0x26129a2149b440000, 0x105a1912149b440000, 0x11d02832149b440000, 0x134d6902149b440000, 0x1a0b2822149b440000, 0x13612916149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 137], checked_leaf (checkRow_sound (codes := [0x185a2181949b440000, 0x2c94181949b440000, 0x1cb6880949b440000, 0x11d16c80949b440000, 0x1a586c01949b440000, 0x2e16580949b440000, 0x25b0181949b440000, 0x134d6c00949b440000, 0x17694580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 138], checked_leaf (checkRow_sound (codes := [0xf4bac00949b440000, 0x16e1ac80949b440000, 0x15e94580949b440000, 0x13515c80949b440000, 0x1a595c00949b440000, 0x1ab16580949b440000, 0x2eac480949b440000, 0x11cbac00949b440000, 0x134b5c00949b440000, 0x10312d80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 140], checked_leaf (checkRow_sound (codes := [0x1acac182149b440000, 0x1eb4882149b440000, 0xf4b2902149b440000, 0x184129a2149b440000, 0x15ea0d82149b440000, 0x1db4812149b440000, 0x12dd4812149b440000, 0x1d96022149b440000, 0x12dd08a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 145], checked_leaf (checkRow_sound (codes := [0x1a5ac112149b440000, 0x25ac1a2149b440000, 0x19ca2912149b440000, 0xf496902149b440000, 0x16616982149b440000, 0x184829a2149b440000, 0x15c10da2149b440000, 0x1a4a5d02149b440000, 0x2e14d82149b440000, 0x1a3129a2149b440000, 0x25ac182149b440000, 0x19c96902149b440000, 0x1d92822149b440000, 0x184a2832149b440000, 0x1a4c2916149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 146], checked_leaf (checkRow_sound (codes := [0x2cac182149b440000, 0x1eba982149b440000, 0x170a29d2149b440000, 0x1a5b4112149b440000, 0x1a535c02149b440000, 0x2614ca2149b440000, 0x1ab14d82149b440000, 0x14510532149b440000, 0x164b81a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276, 259], checked_leaf (checkRow_sound (codes := [0x16c4c0da2149b440000, 0x1635b8882149b440000, 0x2318d70a2149b440000, 0x22f4a7502149b440000, 0x236e07582149b440000, 0x2304c35a2149b440000, 0x162ed4882149b440000, 0x231ca7502149b440000, 0x2364bb0a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276], checked_children (n := 0) [row327, row328, row329, row330, row331, row332, row333, row334] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 131], checked_leaf (checkRow_sound (codes := [0x14dd1d00c49b440000, 0xdb18a0c49b440000, 0x3536b80c49b440000, 0x1e374a0c49b440000, 0xcaba500c89b440000, 0x148d4510c49b440000, 0x1e2a898ca9b440000, 0x19aa04a0c89b440000, 0x16214380ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 133], checked_leaf (checkRow_sound (codes := [0x14dd1902c49b440000, 0x31d1da0c49b440000, 0x1a8a6b22449b440000, 0xf636810c49b440000, 0x160c4510c49b440000, 0x15896910c49b440000, 0x135a4b02449b440000, 0x16636300c49b440000, 0x129a0322449b440000, 0x19d46c00c89b440000, 0x16cc6300c49b440000, 0x161a0422c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 137], checked_leaf (checkRow_sound (codes := [0x14dd2901c49b440000, 0xdb01a1c49b440000, 0x3536981c49b440000, 0x1a886521c49b440000, 0x135a4c01c49b440000, 0x16636101c49b440000, 0x2ba2922449b440000, 0x129a0421c49b440000, 0x16a04521c89b440000, 0x16cc6101c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 138], checked_leaf (checkRow_sound (codes := [0xf2b0814c89b440000, 0x16218d10ca9b440000, 0x1d0a834c89b440000, 0x15896910c49b440000, 0x135a5c00c49b440000, 0x26b19a0c49b440000, 0x2ba2c20c49b440000, 0x2bba980c49b440000, 0x19d421a0c89b440000, 0x1ab88a0c89b440000, 0x16a01d20c89b440000, 0x16cd1900c49b440000, 0x14307580c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 140], checked_leaf (checkRow_sound (codes := [0x16e8e900c49b440000, 0x35b5980c49b440000, 0x1d92820c49b440000, 0xf1ba810c49b440000, 0x15840d22c89b440000, 0x15894912c49b440000, 0x17531902449b440000, 0x33b4d22449b440000, 0x12d01c20c49b440000, 0x19a36102c89b440000, 0x143084a64a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x14dce902449b440000, 0xdac1a2449b440000, 0x198371a2449b440000, 0xe238d024a9b440000, 0x16607510c49b440000, 0x135a5c00c49b440000, 0x16635902449b440000, 0x2bba980c49b440000, 0x1a36822489b440000, 0x19d46902489b440000, 0x166c04a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0x1a40cda0c49b440000, 0x1a40cda0c49b440000, 0x19d90d00c49b440000, 0x15890520c49b440000, 0xf6b4810c49b440000, 0x1a2b4810ca9b440000, 0x1983a8b0c49b440000, 0x131b5c00c49b440000, 0x166b1900c49b440000, 0x23a2980c49b440000, 0x1a0a2c20c49b440000, 0x1ab6020c89b440000, 0x19d56100c89b440000, 0x162b8880ca9b440000, 0x166421a0ca9b440000, 0x16307510c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 148], checked_leaf (checkRow_sound (codes := [0x2d8c1a0c49b440000, 0x1d36022449b440000, 0x1eba1a0c49b440000, 0x150d3114c89b440000, 0x158d4d10c49b440000, 0x161b9902449b440000, 0x2bb4e80c49b440000, 0x16635c00c49b440000, 0x16502520c49b440000, 0x14318d80c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 261], checked_leaf (checkRow_sound (codes := [0x2da181da0c49b440000, 0x2da181da0c49b440000, 0x1da89a3a0c49b440000, 0x26f636810c49b440000, 0x2760c4510c49b440000, 0x275896910c49b440000, 0x2baca6300c49b440000, 0x2b6636300c49b440000, 0x179d404a0c89b440000, 0x579d46c00c89b440000, 0x2b74a6300c49b440000, 0x1766404a0ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 265], checked_leaf (checkRow_sound (codes := [0x454dd2901c49b440006, 0x2631d05a0c49b440000, 0x2c3536981c49b440000, 0x2da886521c49b440000, 0x2baca6101c49b440000, 0x2b6636101c49b440000, 0x2623a2922c49b440000, 0x2b29a0421c49b440000, 0x696a04521c89b440000, 0x2b6cc6101c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290, 273], checked_leaf (checkRow_sound (codes := [0x534ece500c49b440006, 0x1c268c5a0c49b440000, 0x175e1b580c49b440000, 0x26f6a6810c49b440000, 0x276607510c49b440000, 0x2b35a5c00c49b440000, 0x2a26a5ca0c49b440000, 0x2623d29a0c49b440000, 0x661aa70a0c89b440000, 0x175957500c89b440000, 0x1766404a0ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290], checked_children (n := 0) [row315, row316, row317, row318, row319, row320, row321, row322, row323, row324, row325] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x169b1810c49b440000, 0x15d07112c49b440000, 0x15804432c49b440000, 0xf196500c49b440000, 0x171b0510c49b440000, 0x159a2610c49b440000, 0x128a4322449b440000, 0x19996c00c49b440000, 0x171b2300c49b440000, 0x16884422c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 133], checked_leaf (checkRow_sound (codes := [0x16811d10c49b440000, 0x17600394c49b440000, 0xee86500c49b440000, 0x175c4510c49b440000, 0x158b4180c49b440000, 0x12d06314c49b440000, 0x160a6314c49b440000, 0x19d104a0c49b440000, 0x160b4380c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 137], checked_leaf (checkRow_sound (codes := [0x169b0111c49b440000, 0x15d07510c49b440000, 0x15e23032c49b440000, 0x3534811c49b440000, 0x176a4111c49b440000, 0x143c0d10c49b440000, 0x128a4421c49b440000, 0x171b2101c49b440000, 0x16830521c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 138], checked_leaf (checkRow_sound (codes := [0xf590d00c49b440000, 0x15da2610c49b440000, 0x15834522449b440000, 0x2dc5810c49b440000, 0x143c0912c49b440000, 0x143c0832c49b440000, 0x128a1c20c49b440000, 0x15d98d00c49b440000, 0x143144a6449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 140], checked_leaf (checkRow_sound (codes := [0x16d8c110c49b440000, 0x158da910c49b440000, 0x1db6020c49b440000, 0xeeb8110c49b440000, 0x1459a910c49b440000, 0x15e12910c49b440000, 0x1dd4030c49b440000, 0x35a5810c49b440000, 0x168c5d10c49b440000, 0x14307510c49b440000, 0x1ad819a0c49b440000, 0x1dd4880c49b440000, 0x17591900c49b440000, 0x16881d20c49b440000, 0x143c0d80c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 145], checked_leaf (checkRow_sound (codes := [0x169ac112449b440000, 0x15e12614c49b440000, 0xf196902449b440000, 0x171d0510c49b440000, 0x3535810c49b440000, 0x16631814c49b440000, 0x163c2114c49b440000, 0x19996902449b440000, 0x19b2822449b440000, 0x160b84a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x15d18d10c49b440000, 0x15802530c49b440000, 0x14690e14c49b440000, 0x159c2cc0c49b440000, 0x160b1914c49b440000, 0x143c2910c49b440000, 0x14302434c49b440000, 0x165d4c00c49b440000, 0x16882520c49b440000, 0x14338580c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x1ad8c110c49b440000, 0x1db4880c49b440000, 0x19d16110c49b440000, 0xedd4110c49b440000, 0x1ad94110c49b440000, 0x19dc08b0c49b440000, 0x3535810c49b440000, 0x165d0814c49b440000, 0x1aba0d10c49b440000, 0x19cb6100c49b440000, 0x1d96020c49b440000, 0x165d4880c49b440000, 0x1a6a21a0c49b440000, 0x2314d10c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 162], checked_leaf (checkRow_sound (codes := [0x1edac22c49b440000, 0x1d36022c49b440000, 0x1e3ac22c49b440000, 0x18d0832c49b440000, 0x1d38032c49b440000, 0x2b10c22c49b440000, 0x2ba6422c49b440000, 0x2bda406c49b440000, 0x2ba2406c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 265], checked_leaf (checkRow_sound (codes := [0x2d69b0111c49b440000, 0x275d07510c49b440000, 0x175900594c49b440000, 0x1a3534811c49b440000, 0x2b76a4111c49b440000, 0x2743a0c14c49b440000, 0x2b28a4421c49b440000, 0x2b71b2101c49b440000, 0x296830521c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292, 273], checked_leaf (checkRow_sound (codes := [0x1969cc510c49b440000, 0x179da2e10c49b440000, 0x26eec4510c49b440000, 0x1771d0510c49b440000, 0x1a3535810c49b440000, 0x196631814c49b440000, 0x2623ba114c49b440000, 0x271dc6c00c49b440000, 0x161d3a880c49b440000, 0x17a0d44a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292], checked_children (n := 0) [row303, row304, row305, row306, row307, row308, row309, row310, row311, row312, row313] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x75ba080b49b440000, 0x18dba080b49b440000, 0x1a1b2c00b49b440000, 0x181b2880b49b440000, 0x7416cc0b49b440000, 0x18db2c00b49b440000, 0x141b8480b49b440000, 0x17580580b49b440000, 0x1a996880b49b440000, 0x1a196c00b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 133], checked_leaf (checkRow_sound (codes := [0x1a9c2c80b49b440000, 0x35c2580b49b440000, 0x18597580b49b440000, 0x16e06c80b49b440000, 0x1a5a6c00b49b440000, 0x160b4180b49b440000, 0x17586c00b49b440000, 0x1b0a6c80b49b440000, 0x128a6880b49b440000, 0x1a4a6c00b49b440000, 0x1ac14580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 137], checked_leaf (checkRow_sound (codes := [0x169b8480b49b440000, 0xdc2580b49b440000, 0x1a5a6c00b49b440000, 0x21b6880b49b440000, 0x1ad32c00b49b440000, 0x12916c80b49b440000, 0x1b0b4c80b49b440000, 0x166a0580b49b440000, 0x168d0580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x16e14c80b49b440000, 0x1a5b4c00b49b440000, 0x104b8420b49b440000, 0x160b4180b49b440000, 0x146a6580b49b440000, 0x16e16180b49b440000, 0x2c16420b49b440000, 0x1a8b6180b49b440000, 0x128b4180b49b440000, 0x26b4880b49b440000, 0x120a2c20b49b440000, 0x134a0ca0b49b440000, 0x10032d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x1add0180b49b440000, 0x1add0180b49b440000, 0x1a596100b49b440000, 0x2c96020b49b440000, 0x1a0ba1a0b49b440000, 0x146b6180b49b440000, 0x145c2180b49b440000, 0x128a2420b49b440000, 0x1b586c00b49b440000, 0x1b0a6580b49b440000, 0x1b0a6580b49b440000, 0x104b4420b49b440000, 0x1a6b4c00b49b440000, 0x1acb4180b49b440000, 0x1b4a0d80b49b440000, 0x1b414d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 145], checked_leaf (checkRow_sound (codes := [0x75d4480b49b440000, 0x1a9d0580b49b440000, 0x146d3580b49b440000, 0x1ae06c80b49b440000, 0x1a1bac00b49b440000, 0x10686ca0b49b440000, 0x13506c80b49b440000, 0x1a8b6180b49b440000, 0x26a6880b49b440000, 0x18cd6c00b49b440000, 0x134a44a0b49b440000, 0x1b414580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x16dc4480b49b440000, 0x1a5b4c00b49b440000, 0x105b4420b49b440000, 0x1b0b4c80b49b440000, 0x1a9c2580b49b440000, 0x1a4b0d00b49b440000, 0x1b0b6180b49b440000, 0x2cb6420b49b440000, 0x26b6020b49b440000, 0x1a4b6100b49b440000, 0x1b422d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x1add0180b49b440000, 0x25b4880b49b440000, 0x18594180b49b440000, 0x1ad96100b49b440000, 0x174a0d80b49b440000, 0x128b4c80b49b440000, 0x1a8b0d80b49b440000, 0x1a4b6100b49b440000, 0x2c96020b49b440000, 0x10094d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 162], checked_leaf (checkRow_sound (codes := [0x10cc45a2349b440000, 0x29ba982349b440000, 0x2c36022349b440000, 0x31ba1a2349b440000, 0x1b1b4812349b440000, 0x14540d22389b440000, 0x144b4912349b440000, 0x17526502349b440000, 0x2d14c22349b440000, 0x2dd4982349b440000, 0x108b4422349b440000, 0x11b6022389b440000, 0x1aa36102389b440000, 0x140884a63a9b440000, 0x14034ca2349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 164], checked_leaf (checkRow_sound (codes := [0x14e94112349b440000, 0x16838d12349b440000, 0x14118532349b440000, 0x14022532349b440000, 0x18cb2902349b440000, 0x14d13112349b440000, 0x141a2522349b440000, 0x2e26812349b440000, 0x14606912349b440000, 0x14606832349b440000, 0x10522c22349b440000, 0x18cb6102349b440000, 0xd96022349b440000, 0x145a2422349b440000, 0x140a24a6349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 259], checked_leaf (checkRow_sound (codes := [0x2675ba080b49b440000, 0x278dba080b49b440000, 0x27a1b2c00b49b440000, 0x2781b2880b49b440000, 0x267416cc0b49b440000, 0x278db2c00b49b440000, 0x2741b8480b49b440000, 0x277580580b49b440000, 0x27a996880b49b440000, 0x27a196c00b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 261], checked_leaf (checkRow_sound (codes := [0x27a9c2c80b49b440000, 0x1635c2580b49b440000, 0x178597580b49b440000, 0x276e06c80b49b440000, 0x27a5a6c00b49b440000, 0x2760b4180b49b440000, 0x277586c00b49b440000, 0x27b0a6c80b49b440000, 0x2728a6880b49b440000, 0x27a4a6c00b49b440000, 0x17ac14580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296, 273], checked_leaf (checkRow_sound (codes := [0x1675d4480b49b440000, 0x17a9d0580b49b440000, 0x1746d3580b49b440000, 0x27ae06c80b49b440000, 0x17a1bac00b49b440000, 0x270686ca0b49b440000, 0x273506c80b49b440000, 0x27a8b6180b49b440000, 0x2626a6880b49b440000, 0x178cd6c00b49b440000, 0x2734a44a0b49b440000, 0x17b414580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296], checked_children (n := 0) [row289, row290, row291, row292, row293, row294, row295, row296, row297, row298, row299, row300, row301] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 131], checked_leaf (checkRow_sound (codes := [0x6815c10c49b440000, 0xe917510c49b440000, 0xe91b510c49b440000, 0x45d0414c49b440000, 0x14eba810c49b440000, 0xe982e14c49b440000, 0x155103a0c89b440000, 0x1a9ba300c49b440000, 0x128a4522449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 133], checked_leaf (checkRow_sound (codes := [0x16ea5812449b440000, 0xe8c30b0c49b440000, 0x55c68134a9b440000, 0x174c4414c49b440000, 0xe8901a0c49b440000, 0x17532b00c49b440000, 0x16886b10c49b440000, 0x1b2a6300ca9b440000, 0x14ca0522449b440000, 0x168903a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 137], checked_leaf (checkRow_sound (codes := [0x16ea6011c49b440000, 0xee07510c49b440000, 0xe9004b0c49b440000, 0x17532901c49b440000, 0x16e86810c49b440000, 0x1d80d10c49b440000, 0x15504421c89b440000, 0x1b2a6101ca9b440000, 0x1a9ba101c49b440000, 0x16830421c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 138], checked_leaf (checkRow_sound (codes := [0x15518c14c89b440000, 0xec82e14c49b440000, 0xe834422449b440000, 0x17515910c49b440000, 0x1d82d10c49b440000, 0x15dc2910c49b440000, 0x15501c20c89b440000, 0x1b2b1900ca9b440000, 0x1d10586c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 140], checked_leaf (checkRow_sound (codes := [0xe8ba910c49b440000, 0xe814430c49b440000, 0x144ba114c49b440000, 0xee16114c49b440000, 0xe8a2420c49b440000, 0x128c5c14c49b440000, 0x1d07510c49b440000, 0x1add1900c49b440000, 0x16881c20c49b440000, 0x1dc0d80c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 145], checked_leaf (checkRow_sound (codes := [0x16eae010c49b440000, 0xf5a2e10c49b440000, 0x17507414c49b440000, 0x171d4414c49b440000, 0x17505d10c49b440000, 0x17035d10c49b440000, 0x15eb4110c49b440000, 0x176a0580c49b440000, 0x130d44a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 146], checked_leaf (checkRow_sound (codes := [0x1aeac810c49b440000, 0xee18d10c49b440000, 0xc5b4420c49b440000, 0x15598814c89b440000, 0x146b4e10c49b440000, 0xe943414c89b440000, 0x17595900c49b440000, 0x16895910c49b440000, 0x1d82910c49b440000, 0x158b4030c49b440000, 0x175908a0c49b440000, 0x1a8b4180c49b440000, 0x129d5c00c49b440000, 0x128a2c20c49b440000, 0x1d38580c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 148], checked_leaf (checkRow_sound (codes := [0x140ae110c49b440000, 0xc5b4c10c49b440000, 0xf0b81b0c49b440000, 0xa8d7110ca9b440000, 0x174a2114c49b440000, 0xc6d4d10c49b440000, 0x168d8d10c49b440000, 0x174a0d10c49b440000, 0x1e148b0c49b440000, 0x1a535c00c49b440000, 0x16502c20c49b440000, 0x16cd08a0c49b440000, 0x1acb4180c49b440000, 0x1894d80c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 162], checked_leaf (checkRow_sound (codes := [0x1752e012c49b440000, 0xc438ca2c49b440000, 0xc53ac22c49b440000, 0xc534422c49b440000, 0x5637012ca9b440000, 0xc540c22c89b440000, 0xc6b8912c49b440000, 0x17195902c49b440000, 0x158c61a2c49b440000, 0x158c6522c49b440000, 0x15021c22c89b440000, 0x1b231902ca9b440000, 0x14c02c22c49b440000, 0x18a8586c89b440000, 0x18ca422ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 164], checked_leaf (checkRow_sound (codes := [0xc8b7112c49b440000, 0xc114432c49b440000, 0xc8b7112c49b440000, 0x75d4112c49b440000, 0xcc17116c49b440000, 0xc1a2422c49b440000, 0x14cd4812c49b440000, 0x1c06912c49b440000, 0x15918d12c49b440000, 0x18dd1902c49b440000, 0x14181c22c49b440000, 0x10522c22c49b440000, 0x1ca3422c49b440000, 0x1882d86c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 168], checked_leaf (checkRow_sound (codes := [0x148b7111c49b440000, 0x14114431c49b440000, 0x148b7111c49b440000, 0x14c17115c49b440000, 0x141a2421c49b440000, 0x2c06911c49b440000, 0x16918d11c49b440000, 0x2ca3421c49b440000, 0x2882d85c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 259], checked_leaf (checkRow_sound (codes := [0x2c6815c10c49b440000, 0x29a916b10c49b440000, 0x26f1170b0c49b440000, 0x2645d0414c49b440000, 0x274e94414c49b440000, 0x66e942c14c89b440000, 0x6955103a0c89b440000, 0x29a996b00c49b440000, 0x27a996880c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304, 261], checked_leaf (checkRow_sound (codes := [0x29a9d5810c49b440000, 0x1986b6b10c49b440000, 0x2745c4414c49b440000, 0x2774c4414c49b440000, 0x26c592914c49b440000, 0x2b6dc4310c49b440000, 0x2d6886b10c49b440000, 0x29aca6b00c49b440000, 0x27a8a6880c49b440000, 0x1968903a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304], checked_children (n := 0) [row275, row276, row277, row278, row279, row280, row281, row282, row283, row284, row285, row286, row287] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 131], checked_leaf (checkRow_sound (codes := [0x18dd5880c49b440000, 0x1a995880c49b440000, 0xd95880c49b440000, 0x19c36500c49b440000, 0x198360a0c49b440000, 0xe158b0c49b440000, 0x15ea2510c49b440000, 0xd958a0c49b440000, 0x18522b10c49b440000, 0x15c3a500c49b440000, 0x14612b10c49b440000, 0x17436300c49b440000, 0x1ad38510c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 133], checked_leaf (checkRow_sound (codes := [0x1a421da0c49b440000, 0x14581d80c49b440000, 0x1a421da0c49b440000, 0x1a89a3a0c49b440000, 0x2d35880c49b440000, 0x1cb0d14c49b440000, 0x19cb0d00c49b440000, 0x5358b0c49b440000, 0x19d12d10c49b440000, 0x184b0b14c49b440000, 0x36b8d10c49b440000, 0x14096b10c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x18dd4181c49b440000, 0x14182981c49b440000, 0xd94181c49b440000, 0x1a0361a1c49b440000, 0x3586021c49b440000, 0x17038594c49b440000, 0x1461a0b0c49b440000, 0x148c3510c49b440000, 0x14583510c49b440000, 0x128c65c0c49b440000, 0x1291a6a0c49b440000, 0x1adc0d10c49b440000, 0x2d380b0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x15c101a0c49b440000, 0x158d0d14c49b440000, 0x1680cd10c49b440000, 0x14581d10c49b440000, 0x15ea0d10c49b440000, 0x168d1d20c49b440000, 0x1ac119a0c49b440000, 0x2ba4414c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 140], checked_leaf (checkRow_sound (codes := [0x1aeac180c49b440000, 0x1a9ac182449b440000, 0x19cb2900c49b440000, 0x3591820c49b440000, 0x145c2980c49b440000, 0x158b0520c49b440000, 0x158b3522449b440000, 0x14411914c49b440000, 0x14522832449b440000, 0x1ad05d10c49b440000, 0x2d81830c49b440000, 0x1a8a2522449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x10e8c5a0c49b440000, 0x1752c580c49b440000, 0x2e8c580c49b440000, 0x19c166a0c49b440000, 0xdce880c49b440000, 0x158d0d14c49b440000, 0x199ba500c49b440000, 0x1b52e810c49b440000, 0x15ea0d10c49b440000, 0x19e06d10c49b440000, 0x1a8d6510c49b440000, 0x1ad98510c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0x10dce902449b440000, 0xdac182449b440000, 0x34359a2449b440000, 0x15890520c49b440000, 0x1400cd94c49b440000, 0x158b2e10c49b440000, 0x15c17522449b440000, 0x168c5d22449b440000, 0x2916832449b440000, 0x1ad21d10c49b440000, 0x16880530c49b440000, 0x2b80536449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0x1acac180c49b440000, 0x2cac180c49b440000, 0x1d32822449b440000, 0x15884522449b440000, 0x1410cd12c49b440000, 0x15e04d12c49b440000, 0x14582830c49b440000, 0x1a8b1d22449b440000, 0x1a8b0520c49b440000, 0x2d21832449b440000, 0x2d1a910c49b440000, 0x2b82c06c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 162], checked_leaf (checkRow_sound (codes := [0x14dce902449b440000, 0xeac1a2449b440000, 0x19d36902449b440000, 0x1d86822449b440000, 0x15884522449b440000, 0x19914522449b440000, 0x1e36822449b440000, 0x19ca6902449b440000, 0x168c5d22449b440000, 0x1ac059a2449b440000, 0x1a914522449b440000, 0x1a8b0522449b440000, 0x2ba4116449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 164], checked_leaf (checkRow_sound (codes := [0x1b10e9a2449b440000, 0x199b2902449b440000, 0x1d36822449b440000, 0x199b01a2449b440000, 0x29b19a2449b440000, 0x199b2902449b440000, 0x19b6822449b440000, 0x171b1902449b440000, 0x17035d22449b440000, 0x1b5a4622449b440000, 0x143b4422449b440000, 0x143144a6449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 168], checked_leaf (checkRow_sound (codes := [0x6eb8181c49b440000, 0x14cd4181c49b440000, 0x1a1b2901c49b440000, 0x3435822449b440000, 0x14484521c49b440000, 0x148b0521c49b440000, 0x145d2911c49b440000, 0x170ba831c49b440000, 0x14404531c49b440000, 0x17504d11c49b440000, 0x16982831c49b440000, 0x1ad82521c49b440000, 0x2ca2c05c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 176], checked_leaf (checkRow_sound (codes := [0x75cc1a2449b440000, 0xf1ba902449b440000, 0x18635d22449b440000, 0xc1b81a2449b440000, 0x145d19a2449b440000, 0x170b1d22449b440000, 0x148b8522449b440000, 0x1a9b9902449b440000, 0x1ae35822449b440000, 0x1b5a4622449b440000, 0x1d94622449b440000, 0x19dd4406449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 266], checked_leaf (checkRow_sound (codes := [0x261cb2914c49b440000, 0x2758d0d14c49b440000, 0x2c05ac8b0c49b440000, 0x2a2895830c49b440000, 0x275ea0d10c49b440000, 0x2a05d1830c49b440000, 0x2b84b1914c49b440000, 0x234306ca0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 268], checked_leaf (checkRow_sound (codes := [0x2daeac180c49b440000, 0x2daeac180c49b440000, 0x279cb2900c49b440000, 0x2a3591820c49b440000, 0x2daeac110c49b440000, 0x2a2d11830c49b440000, 0x179dd0d00c49b440000, 0x2b8515910c49b440000, 0x179e14d10c49b440000, 0x2b74b1900c49b440000, 0x2a2d81830c49b440000, 0x23b0a21a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 274], checked_leaf (checkRow_sound (codes := [0x2da40cda0c49b440000, 0x2da40cda0c49b440000, 0x279d90d00c49b440000, 0x275890520c49b440000, 0x2c2dac880c49b440000, 0x261dd2820c49b440000, 0x279cb2900c49b440000, 0x2730d0d14c49b440000, 0x2636ba910c49b440000, 0x23ad21d10c49b440000, 0x260596830c49b440000, 0x23b0a44a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 276], checked_leaf (checkRow_sound (codes := [0x2dacac180c49b440000, 0x2c2cac180c49b440000, 0x161d908a0c49b440000, 0x2798b01a0c49b440000, 0x2c2cac1a0c49b440000, 0x275cd2900c49b440000, 0x261d96820c49b440000, 0x237585d00c49b440000, 0x2628b2830c49b440000, 0x177614d10c49b440000, 0x27adc2910c49b440000, 0x2343161a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 290], checked_leaf (checkRow_sound (codes := [0x450cce902c49b440006, 0x2c0cac182c49b440000, 0x2c34319a2c49b440000, 0x261ca6822c49b440000, 0x2798301a2c49b440000, 0x275910522c49b440000, 0x2758d29c2c49b440000, 0x275c13522c49b440000, 0x2d28d19a2c49b440000, 0x2dac11d22c49b440000, 0x262912832c49b440000, 0x262b80436c49b440000, 0x262b94406c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 292], checked_leaf (checkRow_sound (codes := [0x26ccd4182c49b440000, 0x161c9b522c49b440000, 0x261c32822c49b440000, 0x279c84522c49b440000, 0x2c34c5d22c49b440000, 0x2799b2902c49b440000, 0x261996822c49b440000, 0x2bb1b1902c49b440000, 0x2bb435822c49b440000, 0x27acc4522c49b440000, 0x270394622c49b440000, 0x222b22116c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 296], checked_leaf (checkRow_sound (codes := [0x2675d4181c49b440000, 0x274cd4181c49b440000, 0x27a1b2901c49b440000, 0x262c32821c49b440000, 0x274484521c49b440000, 0x2748b0521c49b440000, 0x2745d2911c49b440000, 0x2770ba831c49b440000, 0x274404531c49b440000, 0x277504d11c49b440000, 0x276982831c49b440000, 0x27ad82521c49b440000, 0x262ca2c05c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321, 304], checked_leaf (checkRow_sound (codes := [0x2c750e1a2549b440000, 0x26f4a4c02549b440000, 0x2d8535c22549b440000, 0x26c5a4422549b440000, 0x2d3505c22549b440000, 0x292ea5902549b440000, 0x2708b8422549b440000, 0x29a995902549b440000, 0x2da831c22549b440000, 0x27b584622549b440000, 0x261d90522549b440000, 0x221832982549b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321], checked_children (n := 0) [row254, row255, row256, row257, row258, row259, row260, row261, row262, row263, row264, row265, row266, row267, row268, row269, row270, row271, row272, row273] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0xce17182c49b440000, 0xee36902449b440000, 0x17606580c49b440000, 0x106229a2449b440000, 0x11d04522449b440000, 0x14d19912c49b440000, 0x161a0322449b440000, 0x15eb8522449b440000, 0x16911d80c49b440000, 0x15d20522449b440000, 0x129c43a2449b440000, 0x129a0522449b440000, 0x12d04322449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x14d1a911c49b440000, 0x161a0421c49b440000, 0xdb0181c49b440000, 0x2536981c49b440000, 0x12e04521c49b440000, 0x129c44a1c49b440000, 0x1ad34181c49b440000, 0x12d04421c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0xf0ba980c49b440000, 0xeeb6100c49b440000, 0x106161a0c49b440000, 0x118c29a0c49b440000, 0x11d02c20c49b440000, 0x168ce910c49b440000, 0x16501c20c49b440000, 0x15ea2522449b440000, 0x25b5980c49b440000, 0x1d36022449b440000, 0x1ad21d80c49b440000, 0x12d01c20c49b440000, 0x12b14036449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0xce17182c49b440000, 0xf196902449b440000, 0x14e16982449b440000, 0x106221a2c49b440000, 0x14d0ee10c49b440000, 0x15e20522449b440000, 0x15cd4522449b440000, 0xdac182449b440000, 0x1d37182c49b440000, 0x1d32822449b440000, 0x1a9a0522449b440000, 0x16c04522449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0xeeb6100c49b440000, 0x170b2980c49b440000, 0x106161a0c49b440000, 0x15e22d22449b440000, 0x2d8c180c49b440000, 0x1dba980c49b440000, 0x1d96020c49b440000, 0x12e21ca0c49b440000, 0x12d02c20c49b440000, 0x16e21d22449b440000, 0x1ac22522c49b440000, 0x12b14086c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0xf1b2902449b440000, 0x18e129a2449b440000, 0x15dc0d22449b440000, 0x15822d22449b440000, 0x15822522449b440000, 0x199b6102449b440000, 0x19b6022449b440000, 0x1a921ea2449b440000, 0x16821d22449b440000, 0x16822522449b440000, 0x1ab14036449b440000, 0x2bd8036449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 168], checked_leaf (checkRow_sound (codes := [0x70ba981c49b440000, 0x171b6101c49b440000, 0x101c29a1c49b440000, 0x12822c21c49b440000, 0x14d02521c49b440000, 0x17102521c49b440000, 0x175c2c21c49b440000, 0x29b5982449b440000, 0x29ba981c49b440000, 0x2996021c49b440000, 0x1ad02831c49b440000, 0x128b4085c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 176], checked_leaf (checkRow_sound (codes := [0x16e20c16289b440000, 0x171a2116449b440000, 0xec18d22449b440000, 0xe822c22449b440000, 0x16821c22289b440000, 0x17581d22289b440000, 0x14d03522289b440000, 0x16cc1d22449b440000, 0x16821c22449b440000, 0x16823522449b440000, 0x1d82d22449b440000, 0x1d02d86449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x29ac882549b440000, 0x1c86916549b440000, 0x1e32822549b440000, 0x1dc2832549b440000, 0xcac1a2549b440000, 0x2c319a2549b440000, 0x1c331a2549b440000, 0x1d32822549b440000, 0x685832549b440000, 0x141c5d12549b440000, 0x14110532549b440000, 0x180258b2549b440000, 0x14095912549b440000, 0x586832549b440000, 0x14394422549b440000, 0x143061a2549b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322], checked_children (n := 0) [row244, row245, row246, row247, row248, row249, row250, row251, row252] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 261], checked_leaf (checkRow_sound (codes := [0x2d0e82b16149b440000, 0x2d4534382149b440000, 0x2d0d02b12149b440000, 0x26ce82dc2149b440000, 0x26f1b6502149b440000, 0x270dc25a2149b440000, 0x2781b4582149b440000, 0x2d0e82ba2149b440000, 0x2d08b4312149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 265], checked_leaf (checkRow_sound (codes := [0x2d8dd2881949b440000, 0x2d4534481949b440000, 0x2c0d92881949b440000, 0x2da0364a1949b440000, 0x2d4ea2581949b440000, 0x2c0cb6081949b440000, 0x2c2532d81949b440000, 0x2b6682881949b440000, 0x29a4360a1949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 266], checked_leaf (checkRow_sound (codes := [0x26cdc3582149b440000, 0x26f1b6c02149b440000, 0x270dc2ca2149b440000, 0x2718370a2149b440000, 0x275ea2512149b440000, 0x2c0d958a2149b440000, 0x2c2c363a2149b440000, 0x261c374a2149b440000, 0x292ea03a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 268], checked_leaf (checkRow_sound (codes := [0x2dae95880949b440000, 0x2d45a1c80949b440000, 0x279cb2500949b440000, 0x26f416cc0949b440000, 0x26e8d6c80949b440000, 0x2746a2580949b440000, 0x2758b8480949b440000, 0x2d7511d80949b440000, 0x2ba594380949b440000, 0x29a4b03a0949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 273], checked_leaf (checkRow_sound (codes := [0x2d4ea1d12149b440000, 0x2d6535812149b440000, 0x2c0cb58a2149b440000, 0x279c34512149b440000, 0x26ce82dc2149b440000, 0x26f192d02149b440000, 0x274cc2d82149b440000, 0x274634582149b440000, 0x2d4ea1d82149b440000, 0x271e940a2149b440000, 0x2c0cb5882149b440000, 0x279c32d02149b440000, 0x27a438516149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 274], checked_leaf (checkRow_sound (codes := [0x550dd5c02149b440006, 0x2c0d95882149b440000, 0x2c34363a2149b440000, 0x261e37582149b440000, 0x26cdc2c1a149b440000, 0x274e145d2149b440000, 0x276634512149b440000, 0x275c38512149b440000, 0x2d0e15ca2149b440000, 0x275ea0582149b440000, 0x2b4616312149b440000, 0x29a4343a2149b440000, 0x2764370a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 276], checked_leaf (checkRow_sound (codes := [0x2d85a1c80949b440000, 0x2c2c95880949b440000, 0x2798b2880949b440000, 0x26f5b2c00949b440000, 0x276616580949b440000, 0x2785a2c80949b440000, 0x2c25b1880949b440000, 0x279c96c00949b440000, 0x27add0580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 290], checked_leaf (checkRow_sound (codes := [0x454dd1d02149b440006, 0x2c0db18a2149b440000, 0x2c3536b82149b440000, 0x261e374a2149b440000, 0x26caba502189b440001, 0x2748d4512149b440000, 0x661e2a89a1a9b440000, 0x679aa04a2189b440000, 0x6b62143821a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 296], checked_leaf (checkRow_sound (codes := [0x2675ba081949b440000, 0x278dba081949b440000, 0x27a1b2c01949b440000, 0x2781b2881949b440000, 0x267416cc1949b440000, 0x278db2c01949b440000, 0x2741b8481949b440000, 0x277580581949b440000, 0x27a996881949b440000, 0x27a196c01949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 304], checked_leaf (checkRow_sound (codes := [0x2c6815c12149b440000, 0x26e917512149b440000, 0x26e91b512149b440000, 0x2645d0416149b440000, 0x274eba812149b440000, 0x26e982e16149b440000, 0x6955103a2189b440000, 0x2ba9ba302149b440000, 0x2728a4522449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 321], checked_leaf (checkRow_sound (codes := [0x2d8dd5882149b440000, 0x2da995882149b440000, 0x2c0d95882149b440000, 0x279c36502149b440000, 0x2798360a2149b440000, 0x2c0e158b2149b440000, 0x275ea2512149b440000, 0x2c0d958a2149b440000, 0x2b8522b12149b440000, 0x275c3a502149b440000, 0x2b4612b12149b440000, 0x2b7436302149b440000, 0x27ad38512149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515, 322], checked_leaf (checkRow_sound (codes := [0x26ce17582149b440000, 0x26ee36c02149b440000, 0x274e16582149b440000, 0x270622ca2149b440000, 0x2718385a2149b440000, 0x294dc1d12149b440000, 0x275dc0582149b440000, 0x2c0db1882149b440000, 0x2c2536b82149b440000, 0x261d37582149b440000, 0x282dc03b2149b440000, 0x2bad34382149b440000, 0x272d37082149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515], checked_children (n := 0) [row231, row232, row233, row234, row235, row236, row237, row238, row239, row240, row241, row242] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 259], checked_leaf (checkRow_sound (codes := [0x2d8dd2880b49b440000, 0x2d4534480b49b440000, 0x2c0d92880b49b440000, 0x2da0364a0b49b440000, 0x2d4ea2580b49b440000, 0x2c0cb6080b49b440000, 0x2c2532d80b49b440000, 0x2b6682880b49b440000, 0x29a4360a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 261], checked_leaf (checkRow_sound (codes := [0x2dad34480b49b440000, 0x1d4590580b49b440000, 0x2dad34480b49b440000, 0x1da0bad80b49b440000, 0x2bac94c00b49b440000, 0x294510d80b49b440000, 0x2bada6400b49b440000, 0x282d80d80b49b440000, 0x2c2d32880b49b440000, 0x2da514d80b49b440000, 0x2d6c22580b49b440000, 0x2b74b0c00b49b440000, 0x1b6416880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 266], checked_leaf (checkRow_sound (codes := [0x29a5b2900b49b440000, 0x2b2ea0c80b49b440000, 0x282eb2980b49b440000, 0x282682c20b49b440000, 0x2da516980b49b440000, 0x2db514c80b49b440000, 0x2b2c14420b49b440000, 0x296680520b49b440000, 0x2b74b2100b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 268], checked_leaf (checkRow_sound (codes := [0x2dae94180b49b440000, 0x2d45a2180b49b440000, 0x2da0b21a0b49b440000, 0x2a3592020b49b440000, 0x1baeb0c00b49b440000, 0x1b0514c80b49b440000, 0x1bad14c80b49b440000, 0x23a0b0d80b49b440000, 0x1c35a6080b49b440000, 0x2b2d80420b49b440000, 0x2c2596980b49b440000, 0x23ad84580b49b440000, 0x2b2d10420b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 273], checked_leaf (checkRow_sound (codes := [0x1d4eb4480b49b440000, 0x1d7530580b49b440000, 0x1c2dd4480b49b440000, 0x2ba5b0c00b49b440000, 0x2b2ea0c80b49b440000, 0x2ba5b0c00b49b440000, 0x182e82d80b49b440000, 0x1c0eb2880b49b440000, 0x2c2e34480b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 274], checked_leaf (checkRow_sound (codes := [0x2dada0c80b49b440000, 0x2dada0c80b49b440000, 0x279cb6c00949b440000, 0x279c96500949b440000, 0x2badb2100b49b440000, 0x262dc2c80949b440000, 0x27ab1ac80949b440000, 0x2c2d94880b49b440000, 0x276696880949b440000, 0x23a4344a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 276], checked_leaf (checkRow_sound (codes := [0x2d85a2180b49b440000, 0x2c2c94180b49b440000, 0x161cb6880949b440000, 0x171d16c80949b440000, 0x23a586c00b49b440000, 0x162e16580949b440000, 0x2c25b0180b49b440000, 0x1734d6c00949b440000, 0x177694580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 290], checked_leaf (checkRow_sound (codes := [0x454dd2902349b440006, 0x2c0db01a2349b440000, 0x2c3536982349b440000, 0x2da886522349b440000, 0x2b35a4c02349b440000, 0x2b6636102349b440000, 0x262ba2922449b440000, 0x2b29a0422349b440000, 0x696a04522389b440000, 0x2b6cc6102349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 292], checked_leaf (checkRow_sound (codes := [0x2d69b0112349b440000, 0x275d07512149b440000, 0x275e23032549b440000, 0x1a3534812349b440000, 0x2b76a4112349b440000, 0x2743c0d12149b440000, 0x2b28a4422349b440000, 0x2b71b2102349b440000, 0x296830522349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 296], checked_leaf (checkRow_sound (codes := [0x2769b8481949b440000, 0x160dc2581949b440000, 0x27a5a6c01949b440000, 0x1621b6881949b440000, 0x27ad32c01949b440000, 0x172916c81949b440000, 0x27b0b4c81949b440000, 0x1766a0581949b440000, 0x1768d0581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 304], checked_leaf (checkRow_sound (codes := [0x1d6ea6012349b440000, 0x26ee07512149b440000, 0x16e9004b2149b440000, 0x297532902349b440000, 0x276e86812149b440000, 0x261d80d12149b440000, 0x6b5504422389b440000, 0x178ab26021a9b440000, 0x2ba9ba102349b440000, 0x2b6830422349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 321], checked_leaf (checkRow_sound (codes := [0x2d8dd4182349b440000, 0x2d4182982349b440000, 0x2c0d94182349b440000, 0x2da0361a2349b440000, 0x2a3586022349b440000, 0x277038596149b440000, 0x17461a0b2149b440000, 0x1748c3512149b440000, 0x174583512149b440000, 0x2728c65c2149b440000, 0x17291a6a2149b440000, 0x27adc0d12149b440000, 0x162d380b2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521, 322], checked_leaf (checkRow_sound (codes := [0x294d1a912349b440000, 0x2b61a0422349b440000, 0x2c0db0182349b440000, 0x2c2536982349b440000, 0x292e04522349b440000, 0x2329c44a2349b440000, 0x2bad34182349b440000, 0x2b2d04422349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521], checked_children (n := 0) [row217, row218, row219, row220, row221, row222, row223, row224, row225, row226, row227, row228, row229] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 259], checked_leaf (checkRow_sound (codes := [0x1d4eb5882149b440000, 0x1d34358a2149b440000, 0x1c36b5882149b440000, 0x1718daea2149b440000, 0x26f5c0d82149b440000, 0x16f437502149b440000, 0x2775c0d82149b440000, 0x1784385a2149b440000, 0x1d0ea1d12149b440000, 0x2718d4d12149b440000, 0x2db521d82149b440000, 0x271e948a2149b440000, 0x17a41a8a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 261], checked_leaf (checkRow_sound (codes := [0x1d4eb5812149b440000, 0x1c30358b2149b440000, 0x1d2e01d12149b440000, 0x26f4c0da2149b440000, 0x16f533502149b440000, 0x2734c0da2149b440000, 0x178538582149b440000, 0x2ba5b0b02149b440000, 0x2b2ea0b82149b440000, 0x2ba5b0b02149b440000, 0x1bad06b82149b440000, 0x1c0eb5882149b440000, 0x17999ad02149b440000, 0x2d2e35812149b440000, 0x179e06516149b440000, 0x17a5d00a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 265], checked_leaf (checkRow_sound (codes := [0x1d4eb4481949b440000, 0x1d7530581949b440000, 0x1c2dd4481949b440000, 0x2ba5b0c01949b440000, 0x2b2ea0c81949b440000, 0x2ba5b0c01949b440000, 0x182e82d81949b440000, 0x1c0eb2881949b440000, 0x2c2e34481949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 266], checked_leaf (checkRow_sound (codes := [0x26f5c2c80949b440000, 0x26e0d6cc0949b440000, 0x2775c2c80949b440000, 0x2ba5b1c00949b440000, 0x2b2ea1c80949b440000, 0x2ba5b1c00949b440000, 0x27ab16c80949b440000, 0x261cd6880949b440000, 0x2c2eac480949b440000, 0x271e944a0949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 268], checked_leaf (checkRow_sound (codes := [0x1d75ac480949b440000, 0x1d758c580949b440000, 0x26f506cc2149b440000, 0x16f4d6c00949b440000, 0x1785c2580949b440000, 0x1baeb1c00949b440000, 0x1b0515c80949b440000, 0x182e95d80949b440000, 0x1c358e880949b440000, 0x179cd6c00949b440000, 0x179e94580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 274], checked_leaf (checkRow_sound (codes := [0x530ece502149b440006, 0x1c2e8c582149b440000, 0x1758db582149b440000, 0x26f6a6812149b440000, 0x27aea7012149b440000, 0x17a538512149b440000, 0x2ba5a5c02149b440000, 0x282ea5d82149b440000, 0x1a26a1ca2149b440000, 0x262bd6982149b440000, 0x1c0e8e8a2149b440000, 0x261ea60a2149b440000, 0x1759d6502149b440000, 0x17a8d6512149b440000, 0x17ad18582149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 276], checked_leaf (checkRow_sound (codes := [0x19a9cc512149b440000, 0x1d700ec16149b440000, 0x179d82616149b440000, 0x26eec4512149b440000, 0x27b4a6812149b440000, 0x162914696149b440000, 0x1a2535812149b440000, 0x2d6e05d12149b440000, 0x180539896149b440000, 0x262bba912149b440000, 0x2c31ac4a2149b440000, 0x271dc6c02149b440000, 0x161d3a882149b440000, 0x17aea0582149b440000, 0x17adc2512149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 290], checked_leaf (checkRow_sound (codes := [0x454dce902449b440006, 0x2c0dac1a2449b440000, 0x2798371a2449b440000, 0x26e238d024a9b440001, 0x276607512149b440000, 0x2b35a5c02149b440000, 0x2b6635902449b440000, 0x262bba982149b440000, 0x261e36822449b440000, 0x271dc6902449b440000, 0x1766c04a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 292], checked_leaf (checkRow_sound (codes := [0x2d69ac112449b440000, 0x175e12616149b440000, 0x26f196902449b440000, 0x1771d0512149b440000, 0x1a3535812149b440000, 0x196631816149b440000, 0x2763c2116149b440000, 0x279996902449b440000, 0x2619b2822449b440000, 0x1760b84a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 296], checked_leaf (checkRow_sound (codes := [0x1675d4481949b440000, 0x17a9d0581949b440000, 0x1746d3581949b440000, 0x27ae06c81949b440000, 0x17a1bac01949b440000, 0x270686ca1949b440000, 0x273506c81949b440000, 0x27a8b6181949b440000, 0x2626a6881949b440000, 0x178cd6c01949b440000, 0x2734a44a1949b440000, 0x17b414581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 304], checked_leaf (checkRow_sound (codes := [0x1d6eae012149b440000, 0x16f5a2e12149b440000, 0x277507416149b440000, 0x1771d4416149b440000, 0x2d7505d12149b440000, 0x1d7035d12149b440000, 0x275eb4112149b440000, 0x1776a0582149b440000, 0x1730d44a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 321], checked_leaf (checkRow_sound (codes := [0x1d0e8c5a2149b440000, 0x1d752c582149b440000, 0x1c2e8c582149b440000, 0x179c166a2149b440000, 0x1c0dce882149b440000, 0x2758d0d16149b440000, 0x1799ba502149b440000, 0x2db52e812149b440000, 0x275ea0d12149b440000, 0x179e06d12149b440000, 0x17a8d6512149b440000, 0x17ad98512149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529, 322], checked_leaf (checkRow_sound (codes := [0x26ce17182549b440000, 0x26f196902449b440000, 0x274e16982449b440000, 0x2706221a2549b440000, 0x194d0ee12149b440000, 0x275e20522449b440000, 0x275cd4522449b440000, 0x2c0dac182449b440000, 0x261d37182549b440000, 0x261d32822449b440000, 0x27a9a0522449b440000, 0x276c04522449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529], checked_children (n := 0) [row203, row204, row205, row206, row207, row208, row209, row210, row211, row212, row213, row214, row215] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580], checked_children (n := 1) [row202, row216, row230, row243, row253, row274, row288, row302, row314, row326, row335, row343, row351, row357, row362, row365, row367] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 261, 131], checked_leaf (checkRow_sound (codes := [0x2a34312189b440000, 0x88b4310c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 261], checked_children (n := 0) [row200] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 265, 133], checked_leaf (checkRow_sound (codes := [0x195b0d00b89b440000, 0x156a0982389b440000, 0x156d0902389b440000, 0x14294808b91b440000, 0x2a34410b89b440000, 0x168408b0b89b440000, 0x14aa2912389b440000, 0x195a8880b95b440000, 0x1ac05021395b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 265], checked_children (n := 0) [row198] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268, 131], checked_leaf (checkRow_sound (codes := [0x154a2314989b440000, 0x1ae42b80989b440000, 0x17458b02189b440000, 0x195a5812189b440000, 0x1b542b10989b440000, 0x1aa54380995b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268, 133], checked_leaf (checkRow_sound (codes := [0x1b580b0a991b440000, 0x1b0803aa991b440000, 0x1428430a991b440000, 0x19505c12989b440000, 0x16a80322189b440000, 0xc55111a991b440000, 0xc6aa912189b440000, 0x1ac08321195b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268, 137], checked_leaf (checkRow_sound (codes := [0x154a2115989b440000, 0x14640195989b440000, 0x17458c01989b440000, 0x1a88a035989b440000, 0x154c0c15989b440000, 0x150a0495989b440000, 0x16ad0809991b440000, 0x1aa10895989b440000, 0x195a4411989b440000, 0x16a80421989b440000, 0x150a01b1989b440000, 0x1aa54181995b440000, 0x1ac08221995b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268, 138], checked_leaf (checkRow_sound (codes := [0xc29410a991b440000, 0xf444416989b440000, 0x1588102a991b440000, 0x1635e82989b440000, 0x1505c82989b440000, 0x142d0b82989b440000, 0xe848422995b440000, 0xc554182989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268, 259], checked_leaf (checkRow_sound (codes := [0x6354223c2989b440000, 0x197540b82989b440000, 0x1bac54b02189b440000, 0x1d95a5812189b440000, 0x636e43312989b440000, 0x537446b02189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268], checked_children (n := 0) [row192, row193, row194, row195, row196] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273, 133], checked_leaf (checkRow_sound (codes := [0x195b0b02189b440000, 0x156a0b82189b440000, 0x156d0b02189b440000, 0x1720630a991b440000, 0x18aa1c12989b440000, 0xd6d2822c89b440000, 0xae35812189b440000, 0xd422822c89b440000, 0x151b0022c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273, 137], checked_leaf (checkRow_sound (codes := [0x2aa0c81989b440000, 0x17528581989b440000, 0x16640d09991b440000, 0x1742b401989b440000, 0x18ab4411989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273, 140], checked_leaf (checkRow_sound (codes := [0x154a1914c89b440000, 0x17541d80989b440000, 0x17459c00989b440000, 0x19d15408991b440000, 0x1b581d08991b440000, 0xea828a8991b440000, 0x17211d08991b440000, 0x195ac410989b440000, 0xc551614991b440000, 0xc6aac10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273, 268], checked_leaf (checkRow_sound (codes := [0x6a14159a0c89b440000, 0x4ba555900c89b440000, 0x4a25599a0c89b440000, 0x439ca81a0c89b440000, 0x239435d00c89b440000, 0x221419da0c89b440000, 0x239405da0c89b440000, 0x4d960e9a0c89b440000, 0x22d587500c89b440000, 0x42eccb0a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273], checked_children (n := 0) [row187, row188, row189, row190] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x1a956b00c89b440000, 0x14294308991b440000, 0x17158b02489b440000, 0x85a1c10989b440000, 0xf554522489b440000, 0x142c6821491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 133], checked_leaf (checkRow_sound (codes := [0xd516982189b440000, 0x15687302189b440000, 0x142d010a991b440000, 0x85a1912189b440000, 0xd514522189b440000, 0x19544383195b440000, 0x190b2822189b440000, 0x16e28321491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 137], checked_leaf (checkRow_sound (codes := [0x1a956901c89b440000, 0x14294109991b440000, 0x17158c01c89b440000, 0x1d2a022c89b440000, 0xd516c80989b440000, 0x15687401989b440000, 0x142d0508991b440000, 0x85a2111989b440000, 0x19544681995b440000, 0x16e28221c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x1a8c5d08c91b440000, 0x14281d08991b440000, 0x19d15508991b440000, 0x15411914d89b440000, 0x15699c00989b440000, 0x1d56508991b440000, 0x156ae010989b440000, 0xea08e14c91b440000, 0x19541e80995b440000, 0x1a82d10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0xf2a4414c89b440000, 0x15621a14c91b440000, 0x2a58320c91b440000, 0x1da8d08c91b440000, 0xc2a4508c91b440000, 0x14221d08c91b440000, 0xf540aa0c91b440000, 0x16ac9820c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 145], checked_leaf (checkRow_sound (codes := [0x1a955c00c89b440000, 0x17205d08c91b440000, 0x17159c00c89b440000, 0x184aa822189b440000, 0xd514c82989b440000, 0x15685c03189b440000, 0x16a39808c91b440000, 0x1ab0d22c89b440000, 0x1550e112989b440000, 0xf554422c89b440000, 0xd414522189b440000, 0x15580522189b440000, 0x195a4422c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0x142a190a191b440000, 0x17159c00c89b440000, 0x1caad22189b440000, 0x17221a16191b440000, 0x142c0d0a191b440000, 0x1ab2d20c89b440000, 0x17054222191b440000, 0x142d4220c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 259], checked_leaf (checkRow_sound (codes := [0x69a956b00c89b440000, 0x63428430a991b440000, 0x155158b02c91b440000, 0x1686c0c12989b440000, 0x16f558622c89b440000, 0x4742c6821491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276, 265], checked_leaf (checkRow_sound (codes := [0x69a956901c89b440000, 0x6b4294109991b440000, 0x1b7158c01c89b440000, 0x561d2a022c89b440000, 0x239506c81989b440000, 0x235687401989b440000, 0x5342d0509991b440000, 0x2c85a2111989b440000, 0x639544681995b440000, 0x4b6e28221c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276], checked_children (n := 0) [row177, row178, row179, row180, row181, row182, row183, row184, row185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x18d46b02489b440000, 0x16158b02a91b440000, 0x16844322489b440000, 0xee54522489b440000, 0x1a954380a95b440000, 0x14646822489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 133], checked_leaf (checkRow_sound (codes := [0x10a63a0c89b440000, 0x144a4308a91b440000, 0xf5084a0c89b440000, 0x12828322295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 137], checked_leaf (checkRow_sound (codes := [0x18d46c01c89b440000, 0x16158d01a91b440000, 0x171a8181c89b440000, 0x10a61a1c89b440000, 0x144a4109a91b440000, 0x1a16122c89b440000, 0x16844421c89b440000, 0x1a954181a95b440000, 0x12828421a95b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 138], checked_leaf (checkRow_sound (codes := [0x1a0c5d08d91b440000, 0x19915508d91b440000, 0x15511914c89b440000, 0x1aa02334c89b440000, 0x19d94108a91b440000, 0x16841c20c89b440000, 0xec08e14a91b440000, 0x1a22d10c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 140], checked_leaf (checkRow_sound (codes := [0x1b205d80d89b440000, 0x162c5d00a91b440000, 0x2d58320c89b440000, 0x1ca8d08d91b440000, 0xec068a8a91b440000, 0x16e85808a91b440000, 0x19da4508a91b440000, 0x1b215910d89b440000, 0xf054c10d89b440000, 0x1aaa1980a95b440000, 0x12841c20a95b440000, 0x1850d10d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 145], checked_leaf (checkRow_sound (codes := [0x18d45d02489b440000, 0x16159d00a91b440000, 0x181aa822489b440000, 0x19605da0c89b440000, 0x17031d08a91b440000, 0x182161a0c89b440000, 0xee54422c89b440000, 0xf1aa822489b440000, 0x16844522489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x16159d00a91b440000, 0x19aad22489b440000, 0x144a1908a91b440000, 0x1a14d22489b440000, 0x182149a2489b440000, 0x1a941e80a95b440000, 0x14654420c89b440000, 0x15d080a6489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x1aa35c00c89b440000, 0x14ac5d02291b440000, 0x1d54180c89b440000, 0x18554420c89b440000, 0x19031da0c89b440000, 0x14680d08a91b440000, 0x1ad4ca0c89b440000, 0xf2b6100c89b440000, 0xf556020c89b440000, 0x16941e22291b440000, 0x14634222291b440000, 0x1a14d10c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x1d28522c89b440000, 0x19aa522c89b440000, 0x1a10d22c89b440000, 0x182109a2c89b440000, 0x18aa506c89b440000, 0x1ad80a6c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 259], checked_leaf (checkRow_sound (codes := [0x4ba956300c89b440000, 0x156158b02a91b440000, 0x69b0543a0c89b440000, 0x46f156c00c89b440000, 0x45a954380a95b440000, 0x578446822589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 265], checked_leaf (checkRow_sound (codes := [0x538d46c01c89b440000, 0x156158d01a91b440000, 0x5371a8181c89b440000, 0x2a10a61a1c89b440000, 0x4b44a4109a91b440000, 0x261a16122c89b440000, 0x6b6844421c89b440000, 0x45a954181a95b440000, 0x452828421a95b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292, 273], checked_leaf (checkRow_sound (codes := [0x1ba955c00c89b440000, 0x156159d00a91b440000, 0x179d284a0c89b440000, 0x299605da0c89b440000, 0x1d7031d08a91b440000, 0x2782161a0c89b440000, 0x56f546c00c89b440000, 0x16ee2b0a0c89b440000, 0x476844522689b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292], checked_children (n := 0) [row164, row165, row166, row167, row168, row169, row170, row171, row172, row173, row174, row175] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 133], checked_leaf (checkRow_sound (codes := [0x84371a2389b440000, 0xa916982389b440000, 0x1aa801a2389b440000, 0x1aab0522389b440000, 0xa914522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 137], checked_leaf (checkRow_sound (codes := [0x15522c80b89b440000, 0x18d42e80b89b440000, 0x21aa880b89b440000, 0xae804a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 140], checked_leaf (checkRow_sound (codes := [0x14b4108b91b440000, 0x180b8188b95b440000, 0x1440a828b91b440000, 0x1a8aa108b91b440000, 0x1b4a4508b91b440000, 0x14a4508b91b440000, 0x182068a8b91b440000, 0x142a8420b95b440000, 0x2a88e14b91b440000, 0x2ab4180b89b440000, 0x3554c10b89b440000, 0x550d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 145], checked_leaf (checkRow_sound (codes := [0x56a2c80b89b440000, 0x10d40ea2389b440000, 0x1a1aa822389b440000, 0x15420522389b440000, 0xb694522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 148], checked_leaf (checkRow_sound (codes := [0x12a18ca0b89b440000, 0x2554180b89b440000, 0x1a554420b89b440000, 0xa8b4c80b89b440000, 0x1586d22389b440000, 0x1aaa2c22389b440000, 0xa8a2c20b89b440000, 0x1a850036389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 164], checked_leaf (checkRow_sound (codes := [0x72b4c02389b440000, 0xd54182389b440000, 0x18d54422389b440000, 0xb0329a2389b440000, 0x10b0d22389b440000, 0x190b09a2389b440000, 0x2a34422389b440000, 0x172a2c22389b440000, 0x18d56022389b440000, 0x168420a6389b440000, 0x1a854032389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 261], checked_leaf (checkRow_sound (codes := [0x2684371a2389b440000, 0x16a916982389b440000, 0x17aa801a2389b440000, 0x67aab0522389b440000, 0x26a914522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296, 273], checked_leaf (checkRow_sound (codes := [0x1656a2c80b89b440000, 0x170d40ea2389b440000, 0x47a1aa822389b440000, 0x675420522389b440000, 0x26b694522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296], checked_children (n := 0) [row155, row156, row157, row158, row159, row160, row161, row162] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 133], checked_leaf (checkRow_sound (codes := [0xadc4b02489b440000, 0xb026ba2489b440000, 0x1aaa6b00c89b440000, 0x14aa0522489b440000, 0xa834322489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 137], checked_leaf (checkRow_sound (codes := [0x190a4ca1c89b440000, 0x17154c01c89b440000, 0x1ae28521c89b440000, 0x15504421c89b440000, 0x1aaa6901c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 140], checked_leaf (checkRow_sound (codes := [0x1aac5c00c89b440000, 0xf542e20c89b440000, 0x2e581a0c89b440000, 0xb035ca0c89b440000, 0x16a73a0c89b440000, 0x1aab5900c89b440000, 0xa8a1c20c89b440000, 0xee40ea0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 145], checked_leaf (checkRow_sound (codes := [0x19605ca0c89b440000, 0x1a959c00c89b440000, 0x2e2b0a0c89b440000, 0x1aac04a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 148], checked_leaf (checkRow_sound (codes := [0xb035ca0c89b440000, 0x1aad5900c89b440000, 0xf540ea0c89b440000, 0x3554520c89b440000, 0xae35c00c89b440000, 0xb0d4ca0c89b440000, 0xd0d4ea0c89b440000, 0x19535c00c89b440000, 0x15502c20c89b440000, 0xb5c0ca0c89b440000, 0x32b81a0c89b440000, 0x654ea0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 164], checked_leaf (checkRow_sound (codes := [0x18aa5c02c89b440000, 0x1b142b22c89b440000, 0xf1429c2c89b440000, 0x3121c16c89b440000, 0x19018b36c89b440000, 0xc1188d6c89b440000, 0x18ab5902c89b440000, 0x81a1c22c89b440000, 0x8522c22c89b440000, 0xd6c2d22c89b440000, 0xd6c2d06c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x17143521c89b440000, 0x171429c1c89b440000, 0x1a8580a5c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304, 261], checked_leaf (checkRow_sound (codes := [0x28b636b00c89b440000, 0x28b5073a0c89b440000, 0x69aaa6b00c89b440000, 0x26a8c70a0c89b440000, 0x18b0b83a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304], checked_children (n := 0) [row146, row147, row148, row149, row150, row151, row152, row153] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 133], checked_leaf (checkRow_sound (codes := [0x176358a0a91b440000, 0xf5088a0a91b440000, 0xf5a8d00a91b440000, 0x26385a0a91b440000, 0xea836a0a91b440000, 0x1ac08ba0a91b440000, 0x16c088a0a91b440000, 0x182973a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 137], checked_leaf (checkRow_sound (codes := [0x1889a9a1a91b440000, 0x16ec81a1a91b440000, 0x16850d21a91b440000, 0x1ac089a1a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 140], checked_leaf (checkRow_sound (codes := [0x184c29a0a91b440000, 0xf054520a91b440000, 0xf550d00a91b440000, 0xc2d41a0a91b440000, 0xea988a0a91b440000, 0x182b19a0a91b440000, 0x14295d20a91b440000, 0x186a11a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x14e8f0a0a91b440000, 0xf5508a0a91b440000, 0xf1aa500a91b440000, 0x16cc86a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x31c0da2291b440000, 0xf2ba900a91b440000, 0xf2b6820a91b440000, 0x1a8459a2291b440000, 0x168441a2291b440000, 0x14235d22291b440000, 0x142b01a0a91b440000, 0x1dc1114a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 164], checked_leaf (checkRow_sound (codes := [0xc1b81a1291b440000, 0xf1ba901291b440000, 0xf1b6821291b440000, 0x181b19a1291b440000, 0x14435d21291b440000, 0x141b01a1291b440000, 0x198d4435291b440000, 0x15e94605291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 168], checked_leaf (checkRow_sound (codes := [0x170441a1a91b440000, 0x17236821a91b440000, 0x17646901a91b440000, 0x16e211a1a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x14285d22a91b440000, 0x16645902a91b440000, 0x160441a2a91b440000, 0xf2b4422a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 268], checked_leaf (checkRow_sound (codes := [0x2784c29a0a91b440000, 0x46f054520a91b440000, 0x16f550d00a91b440000, 0x26c2d41a0a91b440000, 0x16ea988a0a91b440000, 0x2d82b19a0a91b440000, 0x2d4295d20a91b440000, 0x4386a11a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 276], checked_leaf (checkRow_sound (codes := [0x2631c0da2291b440000, 0x26f2ba900a91b440000, 0x26f2b6820a91b440000, 0x4da8459a2291b440000, 0x4768441a2291b440000, 0x2d4235d22291b440000, 0x2742b01a0a91b440000, 0x421dc1114a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 292], checked_leaf (checkRow_sound (codes := [0x26c6c4522a91b440000, 0x26f1ba902a91b440000, 0x16f4348c2a91b440000, 0x2bb1b1902a91b440000, 0x2bb435822a91b440000, 0x2784c4522a91b440000, 0x1618d5406a91b440000, 0x178095622a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 296], checked_leaf (checkRow_sound (codes := [0x4770441a1a91b440000, 0x477236821a91b440000, 0x477646901a91b440000, 0x436e211a1a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321, 304], checked_leaf (checkRow_sound (codes := [0x2d4285d22a91b440001, 0x4b6645902a91b440000, 0x4760441a2a91b440000, 0x26f2b4422a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321], checked_children (n := 0) [row132, row133, row134, row135, row136, row137, row138, row139, row140, row141, row142, row143, row144] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x16915912289b440000, 0xec20421295b440000, 0x45a1c10a89b440000, 0xe8a4521291b440000, 0xe6a41a2289b440000, 0x1ac04321295b440000, 0x1a1a43a2289b440000, 0x1a8a4521291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 133], checked_leaf (checkRow_sound (codes := [0x1aa86b00a91b440000, 0x17504b82289b440000, 0x17684b02289b440000, 0x26061a2a89b440000, 0x16915c10a89b440000, 0x14d80322289b440000, 0xedd0522289b440000, 0x6e15912289b440000, 0xe914522289b440000, 0x1ad44380a95b440000, 0x188b2822289b440000, 0x12834322289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 137], checked_leaf (checkRow_sound (codes := [0x1aa86901a91b440000, 0x17504c81a89b440000, 0x17684c01a89b440000, 0x26065a0a89b440000, 0x350a121a91b440000, 0x16914c11a89b440000, 0x14d80421a89b440000, 0x6e16111a89b440000, 0x160a4421a89b440000, 0x1ac04221a95b440000, 0x1ad44181a95b440000, 0x1a9a4681a89b440000, 0x12834421a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x1aa95900a91b440000, 0x17505c80a89b440000, 0x17685c00a89b440000, 0x350a320a91b440000, 0x184161a0a89b440000, 0xc502994a89b440000, 0xc6b4c10a89b440000, 0x1752e010a89b440000, 0xe8a2a20a91b440000, 0xf414c14a89b440000, 0x1ac01a20a95b440000, 0x1ad41980a95b440000, 0x1c22d10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x31b9d80a89b440000, 0x28a5c80a89b440000, 0x18585ca0a89b440000, 0x18586b80a89b440000, 0x1702ec10a89b440000, 0x16c01c20a89b440000, 0xf594c00a89b440000, 0x145019b0a89b440000, 0xe8d4c10a89b440000, 0x1ad21e80a89b440000, 0x128a1c20a89b440000, 0x158d0d10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x1ad85c00a89b440000, 0x17505c80a89b440000, 0x17685c00a89b440000, 0x2604da2289b440000, 0x18510d22289b440000, 0x1690cc12a89b440000, 0xec20222295b440000, 0xf598522289b440000, 0x171ae010a89b440000, 0xe6a44a0a89b440000, 0xe114522289b440000, 0x14d80522289b440000, 0x1a0a4222295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x1aa35902291b440000, 0x17625c02289b440000, 0x2610da0a89b440000, 0x3508b22291b440000, 0x18512c20a89b440000, 0x168acc10a89b440000, 0xec02220a95b440000, 0xedc2c22289b440000, 0x16e21a22291b440000, 0x148d4422289b440000, 0x1a9a1e80a89b440000, 0x1a8a2a20a91b440000, 0x19c14036289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0xe8b4c80a89b440000, 0x17439c00a89b440000, 0x20d0da0a89b440000, 0x1d86d22289b440000, 0x2d0e110a89b440000, 0xe5234a0a89b440000, 0xe8a2c20a89b440000, 0x1aa21e80a95b440000, 0x18594420a89b440000, 0x171a1d22289b440000, 0x1ad22c22289b440000, 0x158b00a6289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ac35901291b440000, 0x17425d01291b440000, 0x3510b21291b440000, 0x1d86d21291b440000, 0x14d01d21291b440000, 0xec031a1291b440000, 0xf583521291b440000, 0x12821c21295b440000, 0x1ad21981295b440000, 0x148d4422289b440000, 0x1e16035291b440000, 0x158940a5291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x5319a2289b440000, 0x28319a2289b440000, 0x18b0d22289b440000, 0x180b09a2289b440000, 0x14521c22289b440000, 0xf520ca2289b440000, 0xc8a2522289b440000, 0x16dc1c22289b440000, 0x141a1d22289b440000, 0x14523422289b440000, 0x198a2036289b440000, 0x158a08b2289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 168], checked_leaf (checkRow_sound (codes := [0x31b8d81a89b440000, 0x148b4c81a89b440000, 0x2886981a89b440000, 0x1a886c21a89b440000, 0x6c02c21a89b440000, 0x16102221a95b440000, 0x16e82c21a89b440000, 0x10522c21a89b440000, 0x13520ca1a89b440000, 0x148a2c21a89b440000, 0x145b0031a89b440000, 0x144b00a5a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x16e25c02289b440000, 0x18135ca2289b440000, 0x185b8b22289b440000, 0x30b89a2289b440000, 0x1a821c22289b440000, 0x17535902289b440000, 0x7502c22289b440000, 0x18d21ca2289b440000, 0x141a1c22289b440000, 0x14522c22289b440000, 0xc6b8036289b440000, 0xc6b80a6289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x44c21a2a89b440000, 0xc894422a89b440000, 0xc6a4c12a89b440000, 0x309a036a89b440000, 0x450e112a89b440000, 0x2915912a89b440000, 0xe917112a89b440000, 0xe900432a89b440000, 0x106a5c22a89b440000, 0x1a895c22a89b440000, 0x188b0422a89b440000, 0x1a111916a89b440000, 0x2521836a89b440000, 0x211a116a89b440000, 0x184a2c22a89b440000, 0x1d82506a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x148acc12a89b440000, 0x14c01c22a89b440000, 0xe102222a95b440000, 0xee82c22a89b440000, 0x108acca2a89b440000, 0xe822a22a91b440000, 0xe620ca2a89b440000, 0xe902c22a89b440000, 0x1a021a22a95b440000, 0x1aa21982a95b440000, 0x18c02c22a89b440000, 0x1a921e82a89b440000, 0x12821c22a89b440000, 0x1a822a22a91b440000, 0x158b0032a89b440000, 0x158900a6a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 259], checked_leaf (checkRow_sound (codes := [0x2a6c19c14a89b440000, 0x26ecc04a0a89b440000, 0x2c45a1c10a89b440000, 0x2941a03b0a89b440000, 0x26e1b84a0a89b440000, 0x652a04322295b440000, 0x29a1b03a0a89b440000, 0x2760b84a0a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 265], checked_leaf (checkRow_sound (codes := [0x55aa86901a91b440000, 0x2b7504c81a89b440000, 0x2b7684c01a89b440000, 0x2626065a0a89b440000, 0x54350a121a91b440000, 0x2d6914c11a89b440000, 0x2b4d80421a89b440000, 0x2c6e16111a89b440000, 0x2b60a4421a89b440000, 0x69ac04221a95b440000, 0x65ad44181a95b440000, 0x23a9a4681a89b440000, 0x2b2834421a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324, 273], checked_leaf (checkRow_sound (codes := [0x2bad85c00a89b440000, 0x2b7505c80a89b440000, 0x2b7685c00a89b440000, 0x262604da2289b440000, 0x278510d22289b440000, 0x2d690cc12a89b440000, 0x66ec20222295b440000, 0x26f598522289b440000, 0x2d71ae010a89b440000, 0x26e6a44a0a89b440000, 0x26e114522289b440000, 0x274d80522289b440000, 0x47a0a4222295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324], checked_children (n := 0) [row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 259], checked_leaf (checkRow_sound (codes := [0x5c2a34312189b440000, 0x28a838312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 265], checked_leaf (checkRow_sound (codes := [0x2b9594c01989b440000, 0x281614d81989b440000, 0x2d9580c15989b440000, 0x4b4294809991b440000, 0x5c2a34411989b440000, 0x1bb554081989b440000, 0x28a838511989b440000, 0x6595a8881995b440000, 0x59ac05021a95b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 266], checked_leaf (checkRow_sound (codes := [0x2990bab80989b440000, 0x2d54a2314989b440000, 0x2d9582314989b440000, 0x69b056b10989b440000, 0x28a8c1d10989b440000, 0x6595a8380995b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 268], checked_leaf (checkRow_sound (codes := [0x1baa94b00a91b440000, 0x1a2e18ba0a91b440000, 0x1bb0b0ba0a91b440000, 0x4d54159a0a91b440001, 0x46eaa0520a91b440000, 0x16ee501a0a91b440000, 0x16f5881a0a91b440000, 0x4bb508320a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 273], checked_leaf (checkRow_sound (codes := [0x2b9594b02189b440000, 0x2a1414ba2189b440000, 0x2d9580b16189b440000, 0x1d7206308d91b440000, 0x2cad21c12989b440000, 0x56f550d02189b440000, 0x597239812989b440000, 0x16f4a10a2189b440000, 0x47a954022a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 274], checked_leaf (checkRow_sound (codes := [0x2b90963a0989b440000, 0x637144316291b440000, 0x4b4294308991b440000, 0x5c2aa1c10989b440000, 0x56f552c00989b440000, 0x67a954522291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 276], checked_leaf (checkRow_sound (codes := [0x2990a73a2189b440000, 0x4552c4316191b440000, 0x4b42a430a191b440000, 0x2881c1d12989b440000, 0x16f5086a2189b440000, 0x455646b02191b440000, 0x47aaa0520a91b440000, 0x4b6e28322291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 290], checked_leaf (checkRow_sound (codes := [0x2b95a6302189b440000, 0x2d9506316189b440000, 0x19b5403a2189b440000, 0x56f546c02189b440000, 0x6595a4381195b440000, 0x47a940522a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 292], checked_leaf (checkRow_sound (codes := [0x2a10a63a2189b440000, 0x4b44a4309191b440000, 0x16f5084a2189b440000, 0x59a828322295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 296], checked_leaf (checkRow_sound (codes := [0x26b4a6501989b440000, 0x26a6065a1989b440000, 0x26a8a6881989b440000, 0x57aa86c01989b440000, 0x17a0aac15989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 304], checked_leaf (checkRow_sound (codes := [0x28b636b02189b440000, 0x28b5073a2189b440000, 0x69aaa6b02189b440000, 0x26a8c70a2189b440000, 0x18b0b83a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 321], checked_leaf (checkRow_sound (codes := [0x2d76358a1191b440000, 0x46f5088a1191b440000, 0x46f5a8d01191b440000, 0x2626385a1191b440000, 0x16ea836a1191b440000, 0x4dac08ba1191b440000, 0x476c088a1191b440000, 0x1d82973a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 322], checked_leaf (checkRow_sound (codes := [0x5c29a1c11189b440000, 0x6968043b1189b440000, 0x66ee844a1189b440000, 0x6b6119c15189b440000, 0x16ecc04a1189b440000, 0x69ac843a1189b440000, 0x176e804a1189b440000, 0x59ac04321295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517, 324], checked_leaf (checkRow_sound (codes := [0x2baca6301189b440000, 0x2830a6b81189b440000, 0x2bac36301189b440000, 0x2a25063a1189b440000, 0x2d6915c11189b440000, 0x26c504595189b440000, 0x26ee86c01189b440000, 0x2941a1e11189b440000, 0x16f0bae11189b440000, 0x65ad44381195b440000, 0x17ae804a1189b440000, 0x1b60b4381189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517], checked_children (n := 0) [row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111, row112] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 261], checked_leaf (checkRow_sound (codes := [0x2b5694b02189b440000, 0x2b56a0b82189b440000, 0x295480b1a989b440000, 0x1d8286b0a991b440000, 0x1d8aa1c12989b440000, 0x16c1aa217191b440000, 0x2cae35812189b440000, 0x16c6a5512189b440000, 0x17b5500a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 265], checked_leaf (checkRow_sound (codes := [0x6a2aa0c81989b440000, 0x182e2b581989b440000, 0x4d6640d09991b440000, 0x19602a615989b440000, 0x1d8ab4411989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 268], checked_leaf (checkRow_sound (codes := [0x1954a1e14989b440000, 0x197541d80989b440000, 0x196051e14989b440000, 0x179d15408991b440000, 0x1db581d08991b440000, 0x16ea828a8991b440000, 0x1d7211d08991b440000, 0x1d95ac410989b440000, 0x16c551614991b440000, 0x16c6aac10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 276], checked_leaf (checkRow_sound (codes := [0x459545d02191b440000, 0x5d5605c16189b440000, 0x1ba955c02189b440000, 0x17982a516189b440000, 0x1baa3580a191b440000, 0x295405e16189b440000, 0x1baa3580a191b440000, 0x479d5410a191b440000, 0x5d91ac4a2189b440000, 0x26f2a5402195b440000, 0x16f5082a2191b440000, 0x176e402a2191b440000, 0x15b2546a2191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 292], checked_leaf (checkRow_sound (codes := [0x1ba955c02189b440000, 0x194151e16189b440000, 0x17983540a991b440000, 0x299605da2189b440000, 0x1d7031d09191b440000, 0x479d94109191b440000, 0x26ec05615191b440000, 0x16f02ac12989b440000, 0x17b0544a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 296], checked_leaf (checkRow_sound (codes := [0x674284509991b440000, 0x27a5c4509991b440000, 0x17a835409991b440000, 0x2686a6c11989b440000, 0x160d51615991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 304], checked_leaf (checkRow_sound (codes := [0x1b9605ca2189b440001, 0x1ba959c02189b440000, 0x162e2b0a2189b440000, 0x17aac04a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 321], checked_leaf (checkRow_sound (codes := [0x1b4e8f0a1191b440000, 0x66f5508a1191b440000, 0x16f1aa501191b440000, 0x176cc86a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529, 324], checked_leaf (checkRow_sound (codes := [0x2b74a5c01189b440000, 0x2b7505c81189b440000, 0x2bad85c01189b440000, 0x1a3511ca1189b440000, 0x2784161a1189b440000, 0x1a6c0f215191b440000, 0x26c6a6c11189b440000, 0x16ceb2c01189b440000, 0x2d71ae011189b440000, 0x26f406c15189b440000, 0x16e83ac11189b440000, 0x17ae804a1189b440000, 0x1770b02a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529], checked_children (n := 0) [row89, row90, row91, row92, row93, row94, row95, row96, row97] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584], checked_children (n := 1) [row88, row98, row113, row131, row145, row154, row163, row176, row186, row191, row197, row199] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 2) [row87, row201, row368, row464] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 521], checked_children (n := 1) [row85] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522, 265, 131], checked_leaf (checkRow_sound (codes := [0x12597101329b440000, 0x12dd2101329b440000, 0x1ad82021329b440000, 0x1ad92101329b440000, 0x14192881329b440000, 0x12e14421329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522, 265], checked_children (n := 0) [row83] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522], checked_children (n := 1) [row82] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 261], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 265, 131], checked_leaf (checkRow_sound (codes := [0x134344a1329b440000, 0x16510581329b440000, 0x1a036081329b440000, 0x17034481329b440000, 0x12cd4c01329b440000, 0x16636401329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 265, 133], checked_leaf (checkRow_sound (codes := [0x135a0842329b440000, 0x12c3aa02329b440000, 0x1ae14282329b440000, 0x1a5b0a02329b440000, 0x16828582329b440000, 0x12d06a12329b440000, 0x12d0408a329b440000, 0x168c408a329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 265], checked_children (n := 0) [row77, row78] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 266, 131], checked_leaf (checkRow_sound (codes := [0x134a1ca1129b440000, 0x12ca2c61129b440000, 0x130b1ca1129b440000, 0x17592301129b440000, 0x12d92861129b440000, 0x1ae10461129b440000, 0x19dd0581129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 266, 133], checked_leaf (checkRow_sound (codes := [0x135a0342129b440000, 0x12cb9a02129b440000, 0x2eb1062129b440000, 0x1a5b1302129b440000, 0x1a839aa2429b440000, 0x11dc50a2429b440000, 0x1d045aa429b440000, 0x1050456a429b440000, 0x2839076429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 266, 137], checked_leaf (checkRow_sound (codes := [0x135a0441929b440000, 0x12cd6201929b440000, 0x1a5b1401929b440000, 0x1ad92201929b440000, 0x16095081929b440000, 0x2eb2009929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 266], checked_children (n := 0) [row73, row74, row75] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 522, 259], checked_leaf (checkRow_sound (codes := [0x636599d01429b440006, 0x1d65c2561429b440000, 0x196635d01429b440000, 0x1c3536b11429b440000, 0x1b053a871429b440000, 0x1a3436061429b440000, 0x1c36963a1429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 522, 261], checked_leaf (checkRow_sound (codes := [0x171da0542429b440000, 0x636eb9a02429b440006, 0x1d2ea2a62429b440000, 0x1d35c13a2429b440000, 0x156e29d02429b440000, 0x151ea50a2429b440000, 0x1758a680a429b440000, 0x1728a680a429b440000, 0x1d4539562429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 522, 265], checked_leaf (checkRow_sound (codes := [0x1dac16541c29b440000, 0x6365d2a01c29b440006, 0x15ac56501c29b440000, 0x1c2c3a215c29b440000, 0x150505511c29b440000, 0x1a2d86009c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 522], checked_children (n := 0) [row69, row70, row71] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529], checked_children (n := 1) [row68, row72, row76, row79, row80] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a5123a1129b440000, 0x1a594381129b440000, 0x16512061129b440000, 0x1a8923a1129b440000, 0x12896561129b440000, 0xe0b4481129b440000, 0x160b5c81129b440000, 0x1ac02381129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 261], checked_children (n := 0) [row65] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a5121a1329b440000, 0x1a594181329b440000, 0x16416b81129b440000, 0x13535881529b440000, 0x16e92101329b440000, 0x1ad92301129b440000, 0x1ad34481329b440000, 0x3536c81329b440000, 0x1ac02181329b440000, 0x1ae30581329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 265, 133], checked_leaf (checkRow_sound (codes := [0x1ac12040b29b440000, 0x16e12a80b29b440000, 0x176a2280b29b440000, 0x12eb1500b29b440000, 0x17592200b29b440000, 0x1ad11580b29b440000, 0x1a8b2008b29b440000, 0x16096008b29b440000, 0x1ac02280b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 265], checked_children (n := 0) [row62, row63] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266, 131], checked_leaf (checkRow_sound (codes := [0x1a5119a1429b440000, 0x16510161429b440000, 0x12d119a1429b440000, 0xe0b4181429b440000, 0x12c343a1429b440000, 0x18b41b1429b440000, 0x10534071429b440000, 0x1e14435429b440000, 0x1063440d429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266, 133], checked_leaf (checkRow_sound (codes := [0x15c10540c29b440000, 0x16e15a80c29b440000, 0x16510260c29b440000, 0x19daa500c29b440000, 0xe0b4280c29b440000, 0x19c154a0c29b440000, 0x174a0388c29b440000, 0x1050456a429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266, 137], checked_leaf (checkRow_sound (codes := [0x15c10540c29b440000, 0x16e14a81c29b440000, 0x19daa102c29b440000, 0x2dc9880c29b440000, 0x17528581c29b440000, 0x10315510c29b440000, 0x3414189c29b440000, 0x14394408c29b440000, 0x17316a80c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266, 261], checked_leaf (checkRow_sound (codes := [0x6bac10340c29b440000, 0x5d6e15a80c29b440000, 0x6b6510260c29b440000, 0x292eaab00c29b440000, 0x66e0b4280c29b440000, 0x659c154a0c29b440000, 0x6b74a0388c29b440000, 0x592ca0068c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266], checked_children (n := 0) [row57, row58, row59, row60] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 268, 137], checked_leaf (checkRow_sound (codes := [0x130a2a81929b440000, 0x17596201929b440000, 0x2d8a881929b440000, 0x1ad88581929b440000, 0x1ada2281929b440000, 0x35b6281929b440000, 0x2588581929b440000, 0x128b0409929b440000, 0x16090509929b440000, 0x14682409929b440000, 0x184b2a81929b440000, 0x1758a501929b440000, 0x144b2a81929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 268, 138], checked_leaf (checkRow_sound (codes := [0xe0a2a82129b440000, 0x11d0b4a2129b440000, 0x1ad41d82129b440000, 0x17541d82129b440000, 0x105a0272129b440000, 0x1050ab12129b440000, 0x2ca188a129b440000, 0x184a206a129b440000, 0x1ab0288a129b440000, 0x106a220e129b440000, 0x17315582129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 268], checked_children (n := 0) [row54, row55] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 131], checked_leaf (checkRow_sound (codes := [0x1450e911429b440000, 0x14580171429b440000, 0x3535d11429b440000, 0x2e14171429b440000, 0x17500331429b440000, 0x160b5981429b440000, 0x3536b81429b440000, 0x2536061429b440000, 0x17510321429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 133], checked_leaf (checkRow_sound (codes := [0x15880550c29b440000, 0x1450ea10c29b440000, 0x14096a10c29b440000, 0x17056b10c29b440000, 0x2db1310c29b440000, 0x160d3214c29b440000, 0x17615310c29b440000, 0x160b5a80c29b440000, 0x19c154a0c29b440000, 0x17511d08c29b440000, 0x17512508c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 137], checked_leaf (checkRow_sound (codes := [0x17080151c29b440000, 0x1450ea10c29b440000, 0x17056911c29b440000, 0x3535a12c29b440000, 0x15d19112c29b440000, 0x2d3aa81c29b440000, 0x2bb10a0c29b440000, 0x16e11d08c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 138], checked_leaf (checkRow_sound (codes := [0x35ae942429b440000, 0x2ab4862429b440000, 0x35c99a2429b440000, 0x19c151a2429b440000, 0x1ad28562429b440000, 0x1a8a53a2429b440000, 0x1441416a429b440000, 0x1468032a429b440000, 0x14382a22429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 140], checked_leaf (checkRow_sound (codes := [0x35aea10c29b440000, 0x1609aa14c29b440000, 0x17509e10c29b440000, 0x160aea80c29b440000, 0x19c0a1a2c29b440000, 0x2dd5a80c29b440000, 0x25b0260c29b440000, 0x2ca83a0c29b440000, 0x1a0aa3a0c29b440000, 0x1750e90a429b440000, 0x16612d08c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273, 266], checked_leaf (checkRow_sound (codes := [0x4da515942c29b440000, 0x642a94862c29b440000, 0x457055912c29b440000, 0x455d111c2c29b440000, 0x63b530262c29b440000, 0x454311116c29b440000, 0x6425c2162c29b440000, 0x6560a2322c29b440000, 0x2743a2222c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273], checked_children (n := 0) [row47, row48, row49, row50, row51, row52] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517, 259], checked_leaf (checkRow_sound (codes := [0x16ecd6901429b440001, 0x1d2cac1a1429b440001, 0x632c16861429b440000, 0x638536b11429b440000, 0x530522871429b440000, 0x62e8305a1429b440000, 0x632831da1429b440000, 0x638532ba1429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517, 265], checked_leaf (checkRow_sound (codes := [0x6b2d11840c29b440000, 0x16ecd6a00c29b440001, 0x1d2cac2a0c29b440001, 0x271dd10a0c29b440000, 0x638536a11c29b440000, 0x232d05511c29b440000, 0x5328a6009c29b440000, 0x4320a6809c29b440000, 0x234539581c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517, 266], checked_leaf (checkRow_sound (codes := [0x6b2d0c142429b440000, 0x16eeb4a02429b440001, 0x532e14262429b440000, 0x271dc81a2429b440000, 0x62f0342a2429b440000, 0x631d056a2429b440000, 0x6398a6d0a429b440000, 0x5328a406a429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517, 268], checked_leaf (checkRow_sound (codes := [0x6385b5a10c29b440000, 0x530514270c29b440000, 0x232d0ab10c29b440000, 0x62e882aa0c29b440000, 0x63288eaa0c29b440000, 0x631d0a6a0c29b440000, 0x5328b0308c29b440000, 0x4320b4308c29b440000, 0x5328a2068c29b440000, 0x2345c9d80c29b440000, 0x231ea22a0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517, 273], checked_leaf (checkRow_sound (codes := [0x6500b1916c29b440000, 0x5d040ca16c29b440000, 0x6300b3216c29b440000, 0x2718d1116c29b440000, 0x23a095316c29b440000, 0x432837262c29b440000, 0x232d05312c29b440000, 0x632831aa2c29b440000, 0x531d054c2c29b440000, 0x2325073a2c29b440000, 0x233506c62c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517], checked_children (n := 0) [row41, row42, row43, row44, row45] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521, 259], checked_leaf (checkRow_sound (codes := [0x5da5121a1329b440001, 0x5da594181329b440001, 0x5364d6881329b440001, 0x433034581329b440000, 0x6b6e92101329b440000, 0x4335360c1329b440000, 0x63ad34481329b440000, 0x623536c81329b440000, 0x6bac02181329b440000, 0x4374344c1329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521, 261], checked_leaf (checkRow_sound (codes := [0x6bac12040b29b440000, 0x5d6e12a80b29b440000, 0x5d76a2280b29b440000, 0x292eb1500b29b440000, 0x6b7592200b29b440000, 0x2dad11580b29b440000, 0x59a8b2008b29b440000, 0x4b6096008b29b440000, 0x6bac02280b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521, 266], checked_leaf (checkRow_sound (codes := [0x6bac10142329b440000, 0x5d6e14a82329b440000, 0x292eaa902329b440000, 0x63ad1a2a2329b440000, 0x522838296329b440000, 0x530505512329b440000, 0x522ca408a329b440000, 0x53858440a329b440000, 0x230586aa2329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521, 268], checked_leaf (checkRow_sound (codes := [0x4330a2a80b29b440000, 0x537596200b29b440000, 0x222d8a880b29b440000, 0x23ad88580b29b440000, 0x63ada2280b29b440000, 0x6235b6280b29b440000, 0x522588580b29b440000, 0x5328b0408b29b440000, 0x436090508b29b440000, 0x534682408b29b440000, 0x6384b2a80b29b440000, 0x23758a500b29b440000, 0x2344b2a80b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521, 273], checked_leaf (checkRow_sound (codes := [0x6b7080152329b440000, 0x2d4040d96329b440000, 0x2b6099116329b440000, 0x623532a16329b440000, 0x236405516329b440000, 0x623536a82329b440000, 0x422ca50a2329b440000, 0x6b441418a329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521], checked_children (n := 0) [row35, row36, row37, row38, row39] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530], checked_children (n := 1) [row34, row40, row46, row53, row56, row61, row64, row66] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 265, 131], checked_leaf (checkRow_sound (codes := [0x16ecc481129b440000, 0x156b2c00b29b440000, 0x195cc480d29b440000, 0x1a5b1881129b440000, 0xf558482929b440000, 0x135b1400b29b440000, 0x19db2c01129b440000, 0x18554480b29b440000, 0x175a1c81129b440000, 0x1a815480b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 265], checked_children (n := 0) [row32] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a094441929b440000, 0x1aea2281929b440000, 0x126b6201929b440000, 0x1a58ac01929b440000, 0x1ae884a1929b440000, 0x1a596201929b440000, 0x14494281929b440000, 0x1a888581929b440000, 0x1b4a8581929b440000, 0x24b6009929b440000, 0x1a516409929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 266], checked_children (n := 0) [row30] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273, 131], checked_leaf (checkRow_sound (codes := [0x16ecc811429b440000, 0x195ce810c29b440000, 0x34a1070c29b440000, 0x185a1911429b440000, 0xf558812c29b440000, 0x17481074c29b440000, 0x1ad15310c29b440000, 0x17485d01429b440000, 0x1b441da0c29b440000, 0x19db2901429b440000, 0x175a1981429b440000, 0x165b0161429b440000, 0x25b1060c29b440000, 0x1acb1300c29b440000, 0x2c15310c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273, 133], checked_leaf (checkRow_sound (codes := [0x15c14142c29b440000, 0x12559902c29b440000, 0x16841982c29b440000, 0x34a5062c29b440000, 0x1a4a5302c29b440000, 0x15d81022c29b440000, 0x1700ca12c29b440000, 0x14481116c29b440000, 0x19e15112c29b440000, 0x17485a02c29b440000, 0x1b4419a2c29b440000, 0x15e881c2c29b440000, 0x174119a2c29b440000, 0x2c15982c29b440000, 0x2c12962c29b440000, 0x16050162c29b440000, 0x16408322c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273, 137], checked_leaf (checkRow_sound (codes := [0x2ca1850c29b440000, 0x16ecc210c29b440000, 0x195cc112c29b440000, 0x1a4a5501c29b440000, 0x185a1a10c29b440000, 0xf558510c29b440000, 0x19e15510c29b440000, 0x19db2a00c29b440000, 0x175a1a80c29b440000, 0x1b0a84a0c29b440000, 0x34b1808c29b440000, 0x144a1888c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273, 138], checked_leaf (checkRow_sound (codes := [0x18415850c29b440000, 0x175cc210c29b440000, 0x4b4270c29b440000, 0x1a4a9d00c29b440000, 0x1748ea00c29b440000, 0x19d886a0c29b440000, 0x19db4a02429b440000, 0x165b0260c29b440000, 0x1a8883a0c29b440000, 0x34ac80a429b440000, 0x14590068c29b440000, 0x166b0308c29b440000, 0x25a8162429b440000, 0x1aca9902429b440000, 0x1b312aa0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273, 266], checked_leaf (checkRow_sound (codes := [0x538415850c29b440000, 0x4375cc210c29b440000, 0x6204b4270c29b440000, 0x23a4a9d00c29b440000, 0x53748ea00c29b440000, 0x439d886a0c29b440000, 0x53a595a00c29b440000, 0x6365b0260c29b440000, 0x43a8883a0c29b440000, 0x4224b5808c29b440000, 0x534590068c29b440000, 0x5366b0308c29b440000, 0x523494260c29b440000, 0x23a589d00c29b440000, 0x23b312aa0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273], checked_children (n := 0) [row24, row25, row26, row27, row28] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 131], checked_leaf (checkRow_sound (codes := [0x19519d10c29b440000, 0x16a81d10c29b440000, 0x168c8460c29b440000, 0x25ae981429b440000, 0x135a9c00c29b440000, 0x2caa860c29b440000, 0x35a9d80c29b440000, 0xc654510c29b440000, 0x1464c510c29b440000, 0x1a554310c29b440000, 0x1754c112c29b440000, 0x145a0871429b440000, 0x12809ca0c29b440000, 0x19854580c29b440000, 0x168c9880c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 133], checked_leaf (checkRow_sound (codes := [0x160ac142429b440000, 0x13535a02429b440000, 0x195631a2429b440000, 0x168c8162429b440000, 0x1a52ab02429b440000, 0x16509822429b440000, 0x135a9902429b440000, 0x35aa962429b440000, 0x19ea81a2429b440000, 0xf5a0aa2429b440000, 0x2e4e9a2429b440000, 0x1ea8ea2429b440000, 0x118b410a429b440000, 0x160ac10a429b440000, 0x1650086a429b440000, 0x128099a2429b440000, 0x11d02a22429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 137], checked_leaf (checkRow_sound (codes := [0x160ac440c29b440000, 0x1951a911c29b440000, 0x16a82911c29b440000, 0x1a52ac01c29b440000, 0x25aea80c29b440000, 0x135aa101c29b440000, 0x19ea84a0c29b440000, 0x1a554111c29b440000, 0x1754c510c29b440000, 0x1b30ad10c29b440000, 0x118b4408c29b440000, 0x160ac408c29b440000, 0x1280a1a1c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 138], checked_leaf (checkRow_sound (codes := [0x16062c40c29b440000, 0x185cea10c29b440000, 0x16882a60c29b440000, 0x1a555c00c29b440000, 0xf016a10c29b440000, 0x19d0ae10c29b440000, 0x16015a10c29b440000, 0x145a0270c29b440000, 0x1ac0ab10c29b440000, 0x1a515c08c29b440000, 0x16500468c29b440000, 0x146a1888c29b440000, 0x158d62c0c29b440000, 0x1b315580c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 140], checked_leaf (checkRow_sound (codes := [0x19d80aa2429b440000, 0x1b54e902429b440000, 0x2d54162429b440000, 0x1d588a2429b440000, 0xea171a2429b440000, 0x327a9a2429b440000, 0x1e474a2c29b440000, 0x19a14ea2429b440000, 0x1ae74a02429b440000, 0x2aa2962429b440000, 0x2b431a2429b440000, 0x2b56522429b440000, 0x158a0d0a429b440000, 0x16860d0a429b440000, 0x5a686a429b440000, 0x1828e9a2429b440000, 0x15856522429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 145], checked_leaf (checkRow_sound (codes := [0x25ccc16c29b440000, 0x32660a2c29b440000, 0x3508172c29b440000, 0x1a529c02c29b440000, 0x26a9c16c29b440000, 0x25aca82c29b440000, 0x2ca8162c29b440000, 0x19e08c16c29b440000, 0x35a9982c29b440000, 0x2e4e1a2c29b440000, 0x19d08e12c29b440000, 0x34519a2c29b440000, 0x2c54162c29b440000, 0x1b30a912c29b440000, 0x34aab22c29b440000, 0x250cca2c29b440000, 0x2514c62c29b440000, 0x2ed4b82c29b440000, 0x2509916c29b440000, 0x1b314a82c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 261], checked_leaf (checkRow_sound (codes := [0x1960ac142c29b440000, 0x433531a02c29b440001, 0x2d6a81912c29b440000, 0x6550b0162c29b440000, 0x23652b302c29b440000, 0x296509822c29b440000, 0x29b4a9902c29b440000, 0x296008176c29b440000, 0x175c0b116c29b440000, 0x62f014a12c29b440000, 0x65b00c1b2c29b440000, 0x535e08e12c29b440000, 0x17589410ac29b440000, 0x19688c10ac29b440000, 0x536c0086ac29b440000, 0x29a0099a2c29b440000, 0x275c02a22c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274, 265], checked_leaf (checkRow_sound (codes := [0x1b60ac440c29b440000, 0x65151a115c29b440000, 0x2d6a82911c29b440000, 0x23a52ac01c29b440000, 0x1c25aea80c29b440000, 0x2b35aa101c29b440000, 0x179ea84a0c29b440000, 0x65a554111c29b440000, 0x15754c510c29b440000, 0x15b30ad10c29b440000, 0x1718b4408c29b440000, 0x1b60ac408c29b440000, 0x1730162a0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274], checked_children (n := 0) [row15, row16, row17, row18, row19, row20, row21, row22] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 259], checked_leaf (checkRow_sound (codes := [0x2db554480b29b440000, 0x5556b2c00b29b440001, 0x2db554480b29b440000, 0x65a5b0580b29b440000, 0x2d6e42c80b29b440000, 0x2b35b1400b29b440000, 0x53a586c01329b440000, 0x658554480b29b440000, 0x643556c80b29b440000, 0x2ba815480b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 261], checked_leaf (checkRow_sound (codes := [0x53a086842329b440000, 0x2db554182329b440000, 0x5556b2902329b440001, 0x2db554182329b440000, 0x23a585502329b440000, 0x23ae850a2329b440000, 0x2c0654196329b440000, 0x2b35b1102329b440000, 0x23a611516329b440000, 0x2380d1516329b440000, 0x5300a688a329b440000, 0x63a0b600a329b440000, 0x4320b680a329b440000, 0x2ba815182329b440000, 0x23b0b5512329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 266], checked_leaf (checkRow_sound (codes := [0x53a094440b29b440000, 0x63aea2280b29b440000, 0x5326b6200b29b440001, 0x23a58ac00b29b440000, 0x23ae884a0b29b440000, 0x53a596200b29b440000, 0x634494280b29b440000, 0x53a888580b29b440000, 0x53b4a8580b29b440000, 0x4224b6008b29b440000, 0x63a516408b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 268], checked_leaf (checkRow_sound (codes := [0x65aca21a2329b440000, 0x296ad4182329b440000, 0x2b6ea8182329b440000, 0x222dca882329b440000, 0x222dca0a2329b440000, 0x53463aa82329b440000, 0x6344a0a82329b440000, 0x45aab6102329b440000, 0x53a840d82329b440000, 0x422e544c2329b440000, 0x422d3280a329b440000, 0x422d1488a329b440000, 0x53689050a329b440000, 0x2d44aa912329b440000, 0x2368cb582329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 273], checked_leaf (checkRow_sound (codes := [0x6234a2852329b440000, 0x2d2654116329b440000, 0x2c0554196329b440000, 0x23a4a5502329b440000, 0x54349a916329b440001, 0x2d2654116329b440000, 0x23ae15512329b440000, 0x53a586a02329b440000, 0x643556982329b440000, 0x43a8881a2329b440000, 0x4224a680a329b440000, 0x6204b688a329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521, 274], checked_leaf (checkRow_sound (codes := [0x53602c442529b440000, 0x65951a912329b440000, 0x2d6a82912329b440000, 0x23a52ac02329b440000, 0x6425ba982329b440000, 0x2b35aa102329b440000, 0x23a6a84a2329b440000, 0x65a554112329b440000, 0x557558112329b440000, 0x53ac08d12329b440000, 0x63a0b440a329b440000, 0x5360cc40a529b440000, 0x2b280a1a2329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521], checked_children (n := 0) [row8, row9, row10, row11, row12, row13] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532], checked_children (n := 1) [row7, row14, row23, row29, row31] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 2) [row6, row33, row67, row81, row84] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 3) [row4, row5, row86, row522, row523, row524, row525, row526, row527, row528, row529] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 4) [row3, row530] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 6 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row533, row587, row625] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row628, row664] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
