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
  decide ((prefixKey xs ≤ 583292035329720609) ∧ xs[1]?.getD 0 ≠ 2054)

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
private def row1454 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1453 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row1454] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1452 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1451 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1450 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row1451, row1452] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1449 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1448 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row1449] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1447 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1446 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1445 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1444 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row1445, row1446, row1447] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1443 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1442 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row1443] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1441 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row1442, row1444, row1448] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1440 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1439 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1438 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row1439, row1440] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1437 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row1438] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1436 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1435 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row1436] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1434 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1433 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1432 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1431 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1430 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1429 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row1430, row1431, row1432, row1433, row1434] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1428 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1427 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1426 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1425 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1424 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row1425, row1426, row1427, row1428] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1423 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1422 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1421 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1420 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1419 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row1420, row1421, row1422, row1423] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1418 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row1419, row1424, row1429, row1435] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1417 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row1418, row1437, row1441, row1450] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1416 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1415 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row1416] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1414 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row1415] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1413 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1412 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1411 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1410 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [row1411] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1409 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row1410, row1412] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1408 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1407 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [row1408] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1406 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1405 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [row1406] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1404 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row1405, row1407] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1403 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1402 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1401 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1400 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [row1401, row1402] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1399 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row1400, row1403] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1398 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1397 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [row1398] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1396 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1395 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [row1396] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1394 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1393 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1392 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [row1393, row1394] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1391 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1390 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1389 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1388 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1387 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1386 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [row1387, row1388, row1389, row1390, row1391] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1385 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row1386, row1392, row1395, row1397] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1384 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1383 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1382 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1381 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [row1382, row1383] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1380 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1379 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1378 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1377 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1376 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1375 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [row1376, row1377, row1378, row1379, row1380] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1374 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1373 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1372 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1371 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1370 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [row1371, row1372, row1373, row1374] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1369 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row1370, row1375, row1381, row1384] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1368 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1367 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [row1368] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1366 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1365 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [row1366] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1364 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1363 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1362 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1361 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [row1362, row1363, row1364] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1360 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1359 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1358 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1357 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1356 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1355 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1354 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 145], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1353 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1352 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [row1353, row1354, row1355, row1356, row1357, row1358, row1359, row1360] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1351 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1350 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1349 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 145], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1348 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1347 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [row1348, row1349, row1350, row1351] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1346 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1345 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1344 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1343 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 145], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1342 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1341 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1340 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 161], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1339 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292, 162], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1338 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [row1339, row1340, row1341, row1342, row1343, row1344, row1345, row1346] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1337 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1336 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1335 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321, 164], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1334 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [row1335, row1336, row1337] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1333 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row1334, row1338, row1347, row1352, row1361, row1365, row1367] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1332 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 265], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1331 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 273, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1330 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530, 273], checked_children (n := 1) [row1331] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1329 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [row1330, row1332] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1328 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1327 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 273], checked_children (n := 1) [row1328] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1326 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1325 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1324 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1323 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 274], checked_children (n := 1) [row1324, row1325, row1326] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1322 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1321 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1320 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1319 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 276], checked_children (n := 1) [row1320, row1321, row1322] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1318 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1317 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1316 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546, 289], checked_children (n := 1) [row1317, row1318] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1315 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [row1316, row1319, row1323, row1327] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1314 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1313 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1312 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 274], checked_children (n := 1) [row1313, row1314] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1311 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1310 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1309 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1308 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1307 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548, 290], checked_children (n := 1) [row1308, row1309, row1310, row1311] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1306 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [row1307, row1312] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1305 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row1306, row1315, row1329] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1304 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1303 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 261], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1302 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1301 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545, 265], checked_children (n := 1) [row1302] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1300 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [row1301, row1303, row1304] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1299 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1298 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 265], checked_children (n := 1) [row1299] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1297 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 268], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1295 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1294 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1293 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1292 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 289], checked_children (n := 1) [row1293, row1294, row1295, row1296] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1291 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 521, 261], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1290 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 521], checked_children (n := 1) [row1291] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1289 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546, 524], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1288 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [row1289, row1290, row1292, row1297, row1298] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1287 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1286 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 265], checked_children (n := 1) [row1287] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1285 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 266], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1284 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1283 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1282 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1281 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1280 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 289], checked_children (n := 1) [row1281, row1282, row1283, row1284] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1279 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1278 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1277 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1276 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1275 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1274 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1273 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 290], checked_children (n := 1) [row1274, row1275, row1276, row1277, row1278, row1279] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1272 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1271 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 521], checked_children (n := 1) [row1272] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1270 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548, 522], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1269 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [row1270, row1271, row1273, row1280, row1285, row1286] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1268 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1267 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 265], checked_children (n := 1) [row1268] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1266 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1265 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 266], checked_children (n := 1) [row1266] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1264 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 273], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1263 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1262 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1261 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1260 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1259 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 266, 133], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1257 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289, 266], checked_children (n := 0) [row1258] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1256 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 289], checked_children (n := 1) [row1257, row1259, row1260, row1261, row1262, row1263] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1255 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1254 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1253 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1252 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1251 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1250 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1249 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x11d742c218ca440000, 0x12ccea0216ca440000, 0x174b426218ca440000, 0x170142b216ca440000, 0x105a426218da440000, 0x133aea0218ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x25a220d98ca440000, 0x105a226098da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1246 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 261], checked_children (n := 0) [row1247, row1248] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x1061427618ca440000, 0x12bb8a0218da440000, 0x163b421216ca440000, 0x1a6b420e18ca440000, 0x1a5a0a6218da440000, 0x1a576a0218ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x125d620196ca440000, 0x125c650194da440000, 0x1743250194da440000, 0x15c16e8194ca440000, 0x1a51508196ca440000, 0x134a158196ca440000, 0x134a688194da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x174b426218ca440000, 0x143b428216ca440000, 0x1eb1a1618ca440000, 0x18595a1216ca440000, 0x1a81858e14ca440000, 0x20b5a0e18ca440000, 0x14072a1216ca440000, 0x1cb6a6218ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1242 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 265], checked_children (n := 0) [row1243, row1244, row1245] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x1add4480b4ca440000, 0x16686c00b4da440000, 0x13436c00b4da440000, 0x11e96c00b4ca440000, 0x11c16880b4ca440000, 0x134a3580b4ca440000, 0x134a6880b4da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x15dd448094da440000, 0x14584580b4da440000, 0x1ac86c00b4da440000, 0x12c6058094da440000, 0x106b288094da440000, 0x1ac86c00b4da440000, 0x12c06880b4da440000, 0x164a0180b4da440000, 0x1a0b6980b4da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x175d448116ca440000, 0x12e96c0116ca440000, 0x12c0c58116ca440000, 0x1ac96c0116ca440000, 0x1341688116ca440000, 0x12d1058116ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1238 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290, 268], checked_children (n := 0) [row1239, row1240, row1241] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1237 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 290], checked_children (n := 1) [row1238, row1242, row1246, row1249, row1250, row1251, row1252, row1253, row1254, row1255] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1236 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1235 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1234 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 161, 138], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 161], checked_children (n := 0) [row1233] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 162, 137], checked_leaf (checkRow_sound (codes := [0x12e86c00a6da440000, 0x134a6c00a6da440000, 0x13436880a6da440000, 0x1a596c00a6ca440000, 0x12ca0380a6ca440000, 0x12d02580a6ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1230 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 162], checked_children (n := 0) [row1231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x12e90d0116da440000, 0x175d288116ca440000, 0x12d00c8116da440000, 0x1a5b640116ca440000, 0x12e94c0116da440000, 0x128d448116ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x12ca028196ca440000, 0x1641440996ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265, 145], checked_leaf (checkRow_sound (codes := [0x1453284216da440000, 0x283721216da440000, 0x18036a1216da440000, 0x1ad0408a16da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x12e86c0116da440000, 0x134a6c0116da440000, 0x1343688116da440000, 0x1a596c0116ca440000, 0x12ca038116ca440000, 0x12d0258116ca440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1225 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 265], checked_children (n := 0) [row1226, row1227, row1228, row1229] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x135202a216da440000, 0x26a252216da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x1641428096da440000, 0x1059440896da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 266, 161], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1221 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292, 266], checked_children (n := 0) [row1222, row1223, row1224] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1220 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 292], checked_children (n := 1) [row1221, row1225, row1230, row1232, row1234, row1235, row1236] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 290, 145], checked_leaf (checkRow_sound (codes := [0x103b2880a2da440000, 0x14396880a2da440000, 0x12c62880a2da440000, 0x14092c0ca2da440000, 0x164a1880a2da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1218 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 290], checked_children (n := 0) [row1219] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292, 145], checked_leaf (checkRow_sound (codes := [0x16414280b2da440000, 0x10594408b2da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292, 161], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292, 162], checked_leaf (checkRow_sound (codes := [0x1453058132da440000, 0x1342058132da440000, 0x24b442132da440000, 0x1641418132da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292, 273], checked_leaf (checkRow_sound (codes := [0x556414280b2da440000, 0x590594408b2da440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1213 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522, 292], checked_children (n := 0) [row1214, row1215, row1216, row1217] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1212 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577, 522], checked_children (n := 1) [row1213, row1218] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1211 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [row1212, row1220, row1237, row1256, row1264, row1265, row1267] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1210 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row1211, row1269, row1288, row1300] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1209 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row1210, row1305, row1333, row1369, row1385, row1399, row1404, row1409, row1413] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1208 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1207 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [row1208] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1206 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row1207] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1205 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1204 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1203 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1202 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [row1203, row1204] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1201 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1200 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1199 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [row1200, row1201] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1198 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1197 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1196 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [row1197, row1198] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1195 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1194 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1193 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1192 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1191 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290, 161], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1190 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [row1191, row1192, row1193, row1194, row1195] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1189 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 262], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1188 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1187 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1186 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 266], checked_children (n := 1) [row1187, row1188] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1185 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1184 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515, 268], checked_children (n := 1) [row1185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1183 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [row1184, row1186, row1189] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1182 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1181 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 261], checked_children (n := 1) [row1182] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1180 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 262], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1179 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1178 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1177 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1176 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1175 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522, 289], checked_children (n := 1) [row1176, row1177, row1178, row1179] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1174 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [row1175, row1180, row1181] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1173 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row1174, row1183, row1190, row1196, row1199, row1202, row1205] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1172 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1171 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [row1172] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1170 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row1171] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1169 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1168 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1167 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1166 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [row1167, row1168] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1165 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1164 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1163 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1162 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 137], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1161 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1160 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1159 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266, 261], checked_children (n := 1) [row1160, row1161] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1158 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [row1159, row1162, row1163, row1164, row1165] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1157 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1156 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1155 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1154 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1153 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [row1154, row1155, row1156, row1157] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1152 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1151 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1150 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [row1151, row1152] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1149 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1148 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1147 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [row1148, row1149] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1146 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1145 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1144 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1143 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 137, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1142 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 137], checked_children (n := 1) [row1143] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1141 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 138, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1140 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 138], checked_children (n := 1) [row1141] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1139 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 140, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1138 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 140], checked_children (n := 1) [row1139] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1137 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 145], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1136 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1135 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1134 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 161], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1133 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1132 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1131 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1130 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1129 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1128 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1127 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1125 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 261], checked_children (n := 1) [row1126, row1127, row1128, row1129, row1130, row1131, row1132, row1133] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1124 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1123 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1122 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1121 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1120 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1119 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 265], checked_children (n := 1) [row1120, row1121, row1122, row1123, row1124] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1118 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1117 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1116 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1115 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1114 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1113 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1112 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1111 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290, 268], checked_children (n := 1) [row1112, row1113, row1114, row1115, row1116, row1117, row1118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1110 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [row1111, row1119, row1125, row1134, row1135, row1136, row1137, row1138, row1140, row1142, row1144, row1145, row1146] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1109 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1108 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1107 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 138, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1106 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 138], checked_children (n := 1) [row1107] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1105 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 140, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1104 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 140], checked_children (n := 1) [row1105] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1103 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1102 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1101 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 162, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1100 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 162], checked_children (n := 1) [row1101] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1099 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1098 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1097 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1096 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1095 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1094 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 259], checked_children (n := 1) [row1095, row1096, row1097, row1098, row1099] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1093 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1092 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1091 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1090 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1089 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1088 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1087 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1086 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1085 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292, 266], checked_children (n := 1) [row1086, row1087, row1088, row1089, row1090, row1091, row1092, row1093] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1084 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [row1085, row1094, row1100, row1102, row1103, row1104, row1106, row1108, row1109] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1083 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1082 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1081 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1080 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1079 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1078 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1077 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 162], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1076 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296, 164], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1075 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [row1076, row1077, row1078, row1079, row1080, row1081, row1082, row1083] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1074 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1073 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1072 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 137, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1071 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 137], checked_children (n := 1) [row1072] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1070 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 140, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1069 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 140], checked_children (n := 1) [row1070] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1068 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 145], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1067 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 148], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1066 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1065 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1064 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 161], checked_children (n := 1) [row1065, row1066] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1063 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1062 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1061 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1060 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 164], checked_children (n := 1) [row1061, row1062, row1063] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1059 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 168], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1058 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322, 193], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1057 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [row1058, row1059, row1060, row1064, row1067, row1068, row1069, row1071, row1073, row1074] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1056 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 262], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1055 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1054 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1053 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1052 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 266], checked_children (n := 1) [row1053, row1054, row1055] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1051 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1050 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1049 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 268], checked_children (n := 1) [row1050, row1051] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1048 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1047 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1046 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1045 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1044 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1043 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1042 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 274], checked_children (n := 1) [row1043, row1044, row1045, row1046, row1047, row1048] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1041 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1040 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1039 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1038 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1037 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 276], checked_children (n := 1) [row1038, row1039, row1040, row1041] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1036 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1035 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1034 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1033 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1032 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1031 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1030 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1029 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1028 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1027 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x1758a8819653440000, 0x134ae5019453440000, 0x1a18e501d453440000, 0x258a8819653440000, 0x174962019653440000, 0x17412520b4d3440000, 0x2e806b19453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1026 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0xe9ba080d4d3440000, 0x3586880b4d3440000, 0x1ad86c00b4d3440000, 0x33d608094d3440000, 0x134a6c00b4d3440000, 0x2e94880b4d3440000, 0x1a396c0094d3440000, 0x16504580b4d3440000, 0x12606ca0b4d3440000, 0x17316c8094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1025 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x16cd4880b4d3440000, 0x12e92900b4d3440000, 0x144b4180b4d3440000, 0x1a4b2900b4d3440000, 0x133b2900c4d3440000, 0x13596100b4d3440000, 0x175b0180b4d3440000, 0x198d2d8094d3440000, 0x239458094d3440000, 0x160a2980b4d3440000, 0x163d458094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1024 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268, 148], checked_leaf (checkRow_sound (codes := [0x13590d00b4d3440000, 0x34b7080b453440000, 0x1a4b2900b4d3440000, 0x14506580b4d3440000, 0x2d84580b4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1023 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x175958811653440000, 0x25958811653440000, 0x174963011653440000, 0x125ce5019453440000, 0x1748e5019453440000, 0x25958819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1022 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290, 268], checked_children (n := 0) [row1023, row1024, row1025, row1026, row1027] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1021 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 290], checked_children (n := 1) [row1022, row1028, row1029, row1030, row1031, row1032, row1033, row1034, row1035, row1036] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1020 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1019 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1018 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1017 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1016 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1015 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1014 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x1709422216d3440000, 0x1a80a98216d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1013 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x1b5a148096d3440000, 0x1659940096d3440000, 0x269688096d3440000, 0x1a5b220096d3440000, 0x1358ac0096d3440000, 0x1289428096d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1012 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266, 146], checked_leaf (checkRow_sound (codes := [0x1700a91216d3440000, 0x2ca842216d3440000, 0x1a90ad8216d3440000, 0x26a803616d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1011 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266, 148], checked_leaf (checkRow_sound (codes := [0x1ad0ac8096d3440000, 0x1645458096d3440000, 0x34ba88096d3440000, 0x1a4b540096d3440000, 0x2c5458096d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1010 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x1749610116d3440000, 0x1a59610116d3440000, 0x259a82116d3440000, 0x130b052116d3440000, 0x1a5b210116d3440000, 0x1289418116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1009 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292, 266], checked_children (n := 0) [row1010, row1011, row1012, row1013, row1014] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1008 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 292], checked_children (n := 1) [row1009, row1015, row1016, row1017, row1018, row1019, row1020] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1007 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1006 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1005 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1004 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1003 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1002 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1001 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1000 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 296], checked_children (n := 1) [row1001, row1002, row1003, row1004, row1005, row1006, row1007] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row999 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row998 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row997 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row996 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 161, 140], checked_leaf (checkRow_sound (codes := [0x115ce500b853440000, 0x171763022853440000, 0x29a23622853440000, 0x1a1ae302a853440000, 0x17476300a853440000, 0x2555880b853440000, 0x17516310a853440000, 0x17434421a8d3440000, 0x12d14c21a8d3440000, 0x16e34181a8d3440000, 0x2ca038ca853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row995 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 161], checked_children (n := 0) [row996] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row994 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row993 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 164, 137], checked_leaf (checkRow_sound (codes := [0x1703422238d3440000, 0x17408d2238d3440000, 0x144a4510b8d3440000, 0x17440530b8d3440000, 0x17154510b8d3440000, 0x12b0ac20d8d3440000, 0x16e34280b8d3440000, 0x2c74211d853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row992 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 164], checked_children (n := 0) [row993] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row991 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row990 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515, 322], checked_children (n := 1) [row991, row992, row994, row995, row997, row998, row999] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row989 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [row990, row1000, row1008, row1021, row1037, row1042, row1049, row1052, row1056] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row988 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row987 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row986 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 261], checked_children (n := 1) [row987] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row985 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row984 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row983 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 262], checked_children (n := 1) [row984, row985] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row982 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row981 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row980 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row979 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 265], checked_children (n := 1) [row980, row981, row982] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row978 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 268], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row977 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row976 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row975 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row974 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row973 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row972 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 273], checked_children (n := 1) [row973, row974, row975, row976, row977] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row971 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row970 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row969 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row968 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row967 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row966 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 261, 137], checked_leaf (checkRow_sound (codes := [0x1a5b1400b2d3440000, 0x12ea1480b2d3440000, 0x1a5b1400b2d3440000, 0x25a1480b2d3440000, 0x1a5b0440b2d3440000, 0x2dc2280b2d3440000, 0x12d02a80b2d3440000, 0x12d12040b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row965 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 261, 145], checked_leaf (checkRow_sound (codes := [0x10e72a023353440000, 0x18416a8232d3440000, 0x3536a8232d3440000, 0x2ca604232d3440000, 0x1a5b110232d3440000, 0x1a5b110232d3440000, 0x26a14a232d3440000, 0x25a118232d3440000, 0x10e942a232d3440000, 0x1a5b014232d3440000, 0x16e9414232d3440000, 0x16022a8232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row964 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274, 261], checked_children (n := 0) [row965, row966] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row963 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 274], checked_children (n := 1) [row964, row967, row968, row969, row970, row971] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row962 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row961 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row960 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row959 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row958 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row957 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row956 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 146, 133], checked_leaf (checkRow_sound (codes := [0xe5b8211c253440000, 0x146a8111c2d3440000, 0x175a8111c2d3440000, 0x144b4051c253440000, 0x15c0aca1c253440000, 0x2eaa981c2d3440000, 0x2e0ad81c253440000, 0x2b0aca1c253440000, 0x3510a81c2d3440000, 0x198162a1c253440000, 0x170b4441c253440000, 0x145b8111c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row955 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 146], checked_children (n := 0) [row956] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row954 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 259, 137], checked_leaf (checkRow_sound (codes := [0x16516380a2d3440000, 0x128b0460a2d3440000, 0x3582380a2d3440000, 0x1a816380a2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row953 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 259, 145], checked_leaf (checkRow_sound (codes := [0xe696b022253440000, 0x23a2b822253440000, 0x1dd6b822253440000, 0x174d05622253440000, 0x16514b8222d3440000, 0x2c8e8622253440000, 0x128b016222d3440000, 0x174945622253440000, 0x1ac9450e2253440000, 0x26d45722253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row952 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 259, 146], checked_leaf (checkRow_sound (codes := [0x1a5ac3122253440000, 0x143c83125253440000, 0x15ea85123253440000, 0x145c80725253440000, 0x3510b8222d3440000, 0x12815c622253440000, 0x2cac4622253440000, 0x144b050e2253440000, 0x144b18a22253440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row951 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276, 259], checked_children (n := 0) [row952, row953, row954] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row950 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 276], checked_children (n := 1) [row951, row955, row957, row958, row959, row960, row961, row962] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row949 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row948 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row947 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row946 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row945 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row944 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row943 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 146, 133], checked_leaf (checkRow_sound (codes := [0x14dc2c8194d3440000, 0x35c2c8194d3440000, 0x1a436c0194d3440000, 0x1a5b210194d3440000, 0x1a5b210194d3440000, 0x25a218194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row942 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 146], checked_children (n := 0) [row943] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row941 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 148, 131], checked_leaf (checkRow_sound (codes := [0xf5d23029453440000, 0x1b3123a29453440000, 0x15dc23829453440000, 0x13410ba294d3440000, 0x165d04629453440000, 0x144d20629453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row940 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 148], checked_children (n := 0) [row941] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row939 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 276, 131], checked_leaf (checkRow_sound (codes := [0x135b230094d3440000, 0x26a238094d3440000, 0x175a238094d3440000, 0x1a512b8094d3440000, 0x174d44609513440000, 0x105d60609513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row938 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 276, 134], checked_leaf (checkRow_sound (codes := [0x185b62819653440000, 0x1a512a819653440000, 0x1a8955819653440000, 0x13515c819453440000, 0x1a595c019453440000, 0x2eaa5819653440000, 0x2eac4819453440000, 0x1a5962019653440000, 0x134b5c019453440000, 0x10312d819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row937 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289, 276], checked_children (n := 0) [row938, row939] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row936 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 289], checked_children (n := 1) [row937, row940, row942, row944, row945, row946, row947, row948, row949] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row935 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row934 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row933 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row932 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row931 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row930 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row929 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 146, 133], checked_leaf (checkRow_sound (codes := [0x10ebac0194d3440000, 0x1753058194d3440000, 0x2d1748194d3440000, 0x1a59610194d3440000, 0x12ea218194d3440000, 0x2eb618194d3440000, 0x2e82d8194d3440000, 0xcba88194d3440000, 0x2e14c8194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row928 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 146], checked_children (n := 0) [row929] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row927 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 148, 131], checked_leaf (checkRow_sound (codes := [0x14482b811653440000, 0x25163811653440000, 0x2cb84611853440000, 0x2c12b811653440000, 0x2cb04611653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row926 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 148], checked_children (n := 0) [row927] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row925 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 161, 148], checked_leaf (checkRow_sound (codes := [0x2611d80a653440000, 0x2c74580b453440000, 0x15894460a853440000, 0x25933a0a653440000, 0x2cb6460a653440000, 0x10593314a653440000, 0x1b0b0560a853440000, 0x18416460d453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row924 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 161], checked_children (n := 0) [row925] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row923 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0xf4169833453440000, 0xee928819453440000, 0x1ac0dc829453440000, 0x12bd3101c453440000, 0x12e8c162c453440000, 0x160a6161d513440000, 0x16502122b4d3440000, 0x12c1740d9453440000, 0x1ad9040e9453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row922 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x1358e5019453440000, 0x14318d819513440000, 0x16695101c653440000, 0x25625819453440000, 0x29d6a2238d3440000, 0x16886580b4d3440000, 0x16502520b4d3440000, 0x12c14aa1c653440000, 0x1ac8c4a19453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row921 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0x1ad06c80b4d3440000, 0x1ad06c80b4d3440000, 0x19cb6c00b453440000, 0x158d6c80b453440000, 0x12ea6c00b4d3440000, 0x2dc2c80b453440000, 0x1ab1ac80b453440000, 0x2ca6880b4d3440000, 0x165d2880b453440000, 0x1a422ca0b4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row920 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x1ad0ec8094d3440000, 0x15d9058094d3440000, 0x350ec8094d3440000, 0x1a596100b4d3440000, 0x12ea2180b4d3440000, 0x2eb6180b4d3440000, 0x2b82d8094d3440000, 0x34ba88094d3440000, 0x2d1ac8094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row919 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 148], checked_leaf (checkRow_sound (codes := [0x185a2180b4d3440000, 0x2516180b4d3440000, 0x1cb4580b453440000, 0x11d16580b453440000, 0x1a596100b4d3440000, 0x2e12d80b453440000, 0x3514c80b4d3440000, 0x174b6100b4d3440000, 0x17682d80b453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row918 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261, 161], checked_leaf (checkRow_sound (codes := [0xf414e82b453440000, 0x1ac0e5819453440000, 0x12bd0b034453440000, 0x358602234d3440000, 0x1358eb021453440000, 0x16694b014653440000, 0x2562b821453440000, 0x1291282234d3440000, 0x12c1a30e9453440000, 0x1ac8c4a19453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row917 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 261], checked_children (n := 0) [row918, row919, row920, row921, row922, row923] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row916 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 273, 133], checked_leaf (checkRow_sound (codes := [0x164d62019653440000, 0x2dc14819653440000, 0x19d925019453440000, 0x158d6c819453440000, 0x12eb14019653440000, 0x2dc2c819453440000, 0x2ea14819653440000, 0x174a42819cd3440000, 0x165d28819453440000, 0x1ad2258194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row915 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 273, 134], checked_leaf (checkRow_sound (codes := [0x1ac15e8094d3440000, 0x16412b609553440000, 0x164b056094d3440000, 0x12e99c019453440000, 0x160935631453440000, 0x164065619553440000, 0x1701646094d3440000, 0x160823a19453440000, 0x16092a619a53440000, 0x16092a629653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row914 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x1ac19d811653440000, 0x16406b621553440000, 0x12bd23031453440000, 0x158960621453440000, 0x12e95c011653440000, 0x1688f5819453440000, 0x2ea23811653440000, 0x160823a19453440000, 0x160962629653440000, 0x11d128621453440000, 0x12c12b0d1a53440000, 0x12d804629453440000, 0x1a8b02621653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row913 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 273], checked_children (n := 0) [row914, row915, row916] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row912 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 276, 131], checked_leaf (checkRow_sound (codes := [0xc5a23831453440000, 0x260a3829653440000, 0x165a246094d3440000, 0x3410b8294d3440000, 0x2cb04611653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row911 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 276, 133], checked_leaf (checkRow_sound (codes := [0xc5a26819453440000, 0x260a5819653440000, 0x1cb45819453440000, 0x11d165819453440000, 0x259a1a194d3440000, 0x2e12d819453440000, 0x3514c8194d3440000, 0x135915019653440000, 0x17682d819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row910 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 276, 161], checked_leaf (checkRow_sound (codes := [0x2611d811653440000, 0x2c745819453440000, 0x158944611853440000, 0x25933a11653440000, 0x2cb64611653440000, 0x105933151653440000, 0x1b0b05611853440000, 0x184164629453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row909 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290, 276], checked_children (n := 0) [row910, row911, row912] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row908 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 290], checked_children (n := 1) [row909, row913, row917, row924, row926, row928, row930, row931, row932, row933, row934, row935] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row907 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row906 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row905 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row904 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row903 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row902 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row901 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 146, 133], checked_leaf (checkRow_sound (codes := [0x10182aa216d3440000, 0x12832d4216d3440000, 0x1402aba21713440000, 0x1202aea216d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row900 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 146], checked_children (n := 0) [row901] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row899 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 148, 131], checked_leaf (checkRow_sound (codes := [0x1ad0ac819653440000, 0x164545819653440000, 0x34ba8811653440000, 0x1a4b54019653440000, 0x2c545819653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row898 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 148], checked_children (n := 0) [row899] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row897 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 161, 148], checked_leaf (checkRow_sound (codes := [0x1ad16380a653440000, 0x34d4580a653440000, 0x1a5d4580a653440000, 0x128b5c80a653440000, 0x35d2d80a653440000, 0x1a4b6300a653440000, 0x128a2b80a653440000, 0x185d2d80a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row896 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 161], checked_children (n := 0) [row897] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row895 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 162, 133], checked_leaf (checkRow_sound (codes := [0x17494380a653440000, 0x1a596300a653440000, 0x3594580a653440000, 0x100b6380a653440000, 0x2c06d80a6d3440000, 0x2512b80a653440000, 0x1a816380a653440000, 0x1a6163a0a653440000, 0x17082d80a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row894 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 162, 145], checked_leaf (checkRow_sound (codes := [0x26963a0a653440000, 0x1a534580a6d3440000, 0x2e16580a653440000, 0x2511d80a653440000, 0x12814d80a6d3440000, 0x126163a0a653440000, 0x120a2d80a653440000, 0x10594380a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row893 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 162, 148], checked_leaf (checkRow_sound (codes := [0x164a2b80a653440000, 0x2ca3580a653440000, 0x12ea3580a653440000, 0x128b1d80a653440000, 0x28b3580a653440000, 0x3597580a653440000, 0x2ca2b80a653440000, 0x12816b80a653440000, 0x166a3580a653440000, 0x125a3580a653440000, 0x12897580a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row892 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 162], checked_children (n := 0) [row893, row894, row895] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row891 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 133], checked_leaf (checkRow_sound (codes := [0x12eb2c00a653440000, 0x14480d80a6d3440000, 0x1a682ca0a653440000, 0x16094580a653440000, 0x16016380a653440000, 0x1a612ca0a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row890 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 137], checked_leaf (checkRow_sound (codes := [0x16094521a653440000, 0x16016181a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row889 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 145], checked_leaf (checkRow_sound (codes := [0x12e86c00a6d3440000, 0x1a182ca0a6d3440000, 0x2586880a6d3440000, 0x1ac96c00a653440000, 0x1a112ca0a6d3440000, 0x10696880a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row888 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0x14482980a6d3440000, 0x1a182d80a6d3440000, 0x2cb0420a6d3440000, 0x16112d80a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row887 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 148], checked_leaf (checkRow_sound (codes := [0x1ad0ac8096d3440000, 0x1645458096d3440000, 0x34ba88096d3440000, 0x1a4b540096d3440000, 0x2c5458096d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row886 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 161], checked_leaf (checkRow_sound (codes := [0x13196c0116d3440000, 0x13196c0116d3440000, 0x29d288116d3440000, 0x1a19688116d3440000, 0x1a196c0116d3440000, 0x1289458116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row885 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259, 162], checked_leaf (checkRow_sound (codes := [0x14c9458116d3440000, 0x1299ac0116d3440000, 0x219458116d3440000, 0x1701a58116d3440000, 0x299458116d3440000, 0x1299ac0116d3440000, 0x1611ad8116d3440000, 0x1059858116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row884 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 259], checked_children (n := 0) [row885, row886, row887, row888, row889, row890, row891] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row883 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x1608458116d3440000, 0x12812c2116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row882 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0x100a558216d3440000, 0x100aa1a216d3440000, 0x251152216d3440000, 0x12812a2216d3440000, 0x1250282a16d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row881 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 145], checked_leaf (checkRow_sound (codes := [0x140855a216d3440000, 0x251152216d3440000, 0x161102a216d3440000, 0x160a282a16d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row880 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 146], checked_leaf (checkRow_sound (codes := [0x12e0a58096d3440000, 0x2512a8096d3440000, 0x12d0158096d3440000, 0x144b640896d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row879 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 148], checked_leaf (checkRow_sound (codes := [0x128aac8096d3440000, 0x1285658096d3440000, 0x128a158096d3440000, 0x1280ad8096d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row878 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x100a6c8116d3440000, 0x2512c2116d3440000, 0x251298116d3440000, 0x1608458116d3440000, 0x1291458116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row877 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x14094d8116d3440000, 0x2c1ac2116d3440000, 0x2c14d8116d3440000, 0x1281ac2116d3440000, 0x12d00d8116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row876 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 265], checked_children (n := 0) [row877, row878, row879, row880, row881, row882, row883] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row875 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 131], checked_leaf (checkRow_sound (codes := [0x135814a19653440000, 0x175b14019653440000, 0x258688116d3440000, 0x176942819653440000, 0x1a112ca116d3440000, 0x128942819653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row874 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 133], checked_leaf (checkRow_sound (codes := [0x135813a21653440000, 0x1a5d014216d3440000, 0x175b13021653440000, 0x12e153821653440000, 0x260a5a21653440000, 0x25113a21653440000, 0x10506a1216d3440000, 0x1a112aa216d3440000, 0x128d030a1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row873 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 134], checked_leaf (checkRow_sound (codes := [0x1059a2a096d3440000, 0x160b644096d3440000, 0x1350ac8096d3440000, 0x2c0ad8096d3440000, 0x1a81628096d3440000, 0x259428096d3440000, 0x1ac9620096d3440000, 0x2ca240896d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row872 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 137], checked_leaf (checkRow_sound (codes := [0x12e154819653440000, 0x2c155819653440000, 0x12d142819653440000, 0x120b44099653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row871 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 140], checked_leaf (checkRow_sound (codes := [0x134b620096d3440000, 0x25b044096d3440000, 0x1ae8a50096d3440000, 0x1a5a858096d3440000, 0x100aac8096d3440000, 0x1a85658096d3440000, 0x1a8aa58096d3440000, 0x24b428096d3440000, 0x1a5a158096d3440000, 0x1a0962a096d3440000, 0x1200ad8096d3440000, 0x1749440896d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row870 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 161], checked_leaf (checkRow_sound (codes := [0x135823a11653440000, 0x175b23011653440000, 0x166b70811653440000, 0x12e15c811653440000, 0x2c15d811653440000, 0x1681a5811653440000, 0x1a496b011653440000, 0x12d143811653440000, 0x128943811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row869 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273, 162], checked_leaf (checkRow_sound (codes := [0x26963a11653440000, 0x1a53458116d3440000, 0x2e165811653440000, 0x2511d811653440000, 0x12814d8116d3440000, 0x126163a11653440000, 0x120a2d811653440000, 0x105943811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row868 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 273], checked_children (n := 0) [row869, row870, row871, row872, row873, row874, row875] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row867 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 274, 133], checked_leaf (checkRow_sound (codes := [0x14482a8096d3440000, 0x2d9044096d3440000, 0x1808ad8096d3440000, 0x2c0ad8096d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row866 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 274, 161], checked_leaf (checkRow_sound (codes := [0x29d058116d3440000, 0x1283458116d3440000, 0x251298116d3440000, 0x2cb642116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row865 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 274, 162], checked_leaf (checkRow_sound (codes := [0x16c80d8116d3440000, 0x218358116d3440000, 0x1283758116d3440000, 0x1809698116d3440000, 0x2c1698116d3440000, 0x2c1698116d3440000, 0x2cb2c2116d3440000, 0x12c16c2116d3440000, 0x12d0298116d3440000, 0x1698358116d3440000, 0x1202358116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row864 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292, 274], checked_children (n := 0) [row865, row866, row867] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row863 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 292], checked_children (n := 1) [row864, row868, row876, row884, row892, row896, row898, row900, row902, row903, row904, row905, row906, row907] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row862 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row861 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row860 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row859 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x134b2b00a653440000, 0x2ea2380a653440000, 0x35b2b80a653440000, 0x21b4581a653440000, 0x146b4c81a653440000, 0x12916581a653440000, 0x1b0b4c81a653440000, 0x1287a880a653440000, 0x1a816380a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row858 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 162, 145], checked_leaf (checkRow_sound (codes := [0x1b592b00a653440000, 0x145d1d80a653440000, 0x17492b00a653440000, 0x144b0460a653440000, 0x146b6380a653440000, 0x2511d80a653440000, 0x1b0b6380a653440000, 0x1a8b1d80a653440000, 0x174a2b80a653440000, 0x12896060a653440000, 0x17516380a653440000, 0x10594380a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row857 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 162, 148], checked_leaf (checkRow_sound (codes := [0x1a4a2b80a653440000, 0x2d82b80a653440000, 0x25a2b80a653440000, 0x2596c60a653440000, 0x128b2b80a653440000, 0x208f580a653440000, 0x2d8f580a653440000, 0x2ca2b80a653440000, 0x2596c60a653440000, 0x1660f580a653440000, 0x1008f580a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row856 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 162], checked_children (n := 0) [row857, row858, row859] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row855 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 164, 131], checked_leaf (checkRow_sound (codes := [0x184aa115c653440000, 0x17550111c653440000, 0x355a521c713440000, 0x2eb0221c653440000, 0x144a1421c653440000, 0x18cb5401c653440000, 0x140b0b214713440000, 0x2d44421c713440000, 0x28b1505c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row854 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 164, 145], checked_leaf (checkRow_sound (codes := [0x14e78214c713440000, 0x145b3310c653440000, 0x17542b10c653440000, 0x145a2260c653440000, 0x2e6a810c653440000, 0x14642b10c653440000, 0x25d1a14c653440000, 0x1add1300c653440000, 0x16881460c653440000, 0x14596308c653440000, 0x2d11c08c653440000, 0x145503a0c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row853 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 164, 146], checked_leaf (checkRow_sound (codes := [0x2d0caa0c713440000, 0x29a2340c713440000, 0xea13a0c713440000, 0x141a1460c713440000, 0x17054ba0c713440000, 0x28ad1a0c713440000, 0x2dad420c713440000, 0x2d42320c713440000, 0x1680a160c713440000, 0x145ae108c713440000, 0x2e0e508c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row852 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296, 164], checked_children (n := 0) [row853, row854, row855] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row851 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 296], checked_children (n := 1) [row852, row856, row860, row861, row862] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row850 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row849 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row848 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row847 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row846 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row845 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row844 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 146, 133], checked_leaf (checkRow_sound (codes := [0x14876a119913440000, 0x15c14841c853440000, 0x160b8a629913440000, 0x16400aa198d3440000, 0x1a81684cc853440000, 0x16880a62c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row843 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 146], checked_children (n := 0) [row844] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row842 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 148, 131], checked_leaf (checkRow_sound (codes := [0x143c1d111853440000, 0x17416b111853440000, 0x174168711853440000, 0x15e155119853440000, 0x142a4d61c913440000, 0x16010ba118d3440000, 0x16318d2148d3440000, 0x1a914d614913440000, 0x2c1690d4853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row841 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 148], checked_children (n := 0) [row842] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row840 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 161, 146], checked_leaf (checkRow_sound (codes := [0x16074a625853440000, 0x15c148622853440000, 0x285432e5853440000, 0x2d148722853440000, 0x16881d0e2853440000, 0x2ca0d0e2853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row839 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 161, 148], checked_leaf (checkRow_sound (codes := [0x1430ee10a853440000, 0x15e16b10a853440000, 0x15882870a853440000, 0x28b8332a8d3440000, 0x28b2870a853440000, 0x2c2033628d3440000, 0x2c14a0e5853440000, 0x2c6150658d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row838 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 161], checked_children (n := 0) [row839, row840] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row837 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 162, 133], checked_leaf (checkRow_sound (codes := [0x158a4b12a913440000, 0x16112821a8d3440000, 0x160a4b62a913440000, 0x16500d21a8d3440000, 0x16841d80b853440000, 0x1a816831a8d3440000, 0x1ad20d81a8d3440000, 0x12d04421a8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row836 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 162, 145], checked_leaf (checkRow_sound (codes := [0x158a6b10a913440000, 0x158a6b10a913440000, 0x15c15060c853440000, 0x168cea80b853440000, 0x2d12870a853440000, 0x16bc2b80a853440000, 0x12d10560a853440000, 0x2c60394a853440000, 0x2c62b10a853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row835 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 162, 148], checked_leaf (checkRow_sound (codes := [0x14526b622913440000, 0x16306522a8d3440000, 0x163021a0a8d3440000, 0x28d4332a8d3440000, 0x2894872a853440000, 0x16e22b2228d3440000, 0x1ad229622913440000, 0x2c2282e28d3440000, 0x2c62d0628d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row834 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 162], checked_children (n := 0) [row835, row836, row837] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row833 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164, 131], checked_leaf (checkRow_sound (codes := [0x144169113853440000, 0x14416b113853440000, 0x17519112b853440000, 0x16014d2138d3440000, 0x16514c2138d3440000, 0x16e18d813853440000, 0x16c1a5213853440000, 0x2c1a9113853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row832 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164, 137], checked_leaf (checkRow_sound (codes := [0x14406a10b8d3440000, 0x141810b0b8d3440000, 0x16016a20b8d3440000, 0x164011a0b8d3440000, 0x16e00328c8d3440000, 0x16882108b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row831 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164, 145], checked_leaf (checkRow_sound (codes := [0x1441aa10b853440000, 0x17615310b853440000, 0x140813b0b853440000, 0x16e0ab80b853440000, 0x12881560d853440000, 0x2c01d88b853440000, 0x2ba2308c853440000, 0x2c15310b853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row830 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164, 146], checked_leaf (checkRow_sound (codes := [0x16516220b8d3440000, 0x164011a0b8d3440000, 0x16c0ab223853440000, 0x168811a23853440000, 0x16882b0a3853440000, 0x2c22d0a3853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row829 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 164], checked_children (n := 0) [row830, row831, row832, row833] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row828 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row827 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 321], checked_children (n := 1) [row828, row829, row834, row838, row841, row843, row845, row846, row847, row848, row849, row850] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row826 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row825 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row824 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row823 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 161, 146], checked_leaf (checkRow_sound (codes := [0x166b0a00b8d3440000, 0x2d10a80b8d3440000, 0x1ad90a00b8d3440000, 0x2634280b8d3440000, 0x163044a0a8d3440000, 0x166a2220b8d3440000, 0x18456114b8d3440000, 0x16ea0a80b8d3440000, 0x5b6110a8d3440000, 0x174a0d80a8d3440000, 0x16cc2220b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row822 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 161], checked_children (n := 0) [row823] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row821 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 162, 133], checked_leaf (checkRow_sound (codes := [0xf0b4e81a853440000, 0xee94380a853440000, 0x1a86e580a853440000, 0x12bd8b022853440000, 0x3584421a8d3440000, 0x14062574a853440000, 0x174623a0a853440000, 0x16861d10a853440000, 0x14581a10b853440000, 0x128ba30ca853440000, 0x1ac623a0a853440000, 0x1ad8250ca853440000, 0x2dd00aca853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row820 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 162, 145], checked_leaf (checkRow_sound (codes := [0x170b9a80b853440000, 0x1306e5a0a853440000, 0x15ea1d80a853440000, 0x12bda300a853440000, 0x15894460a853440000, 0x14062574a853440000, 0x14602274b853440000, 0x15802c70a853440000, 0x128b330ca853440000, 0x12d02c60a853440000, 0x1ad80d0e2853440000, 0x16e800aca853440000, 0x12881a14b853440000, 0x1a8a2260b853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row819 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 162, 148], checked_leaf (checkRow_sound (codes := [0xeca1e80a853440000, 0x18370d82a853440000, 0x19e0cd82a853440000, 0x1a83632228d3440000, 0x158a21622853440000, 0x1430ea10d853440000, 0x145a0270b853440000, 0x143803b0a853440000, 0x12e1a3a0a853440000, 0x12814c62a853440000, 0x2d0c4aca853440000, 0x16c004aca853440000, 0x128c04aca853440000, 0x1a8a0474a853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row818 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 162], checked_children (n := 0) [row819, row820, row821] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row817 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 164, 137], checked_leaf (checkRow_sound (codes := [0x16061521d853440000, 0x171014a1c853440000, 0x14660a15c853440000, 0x141c80b9c853440000, 0x2e021a9c853440000, 0x2e15829c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row816 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 164, 145], checked_leaf (checkRow_sound (codes := [0x1b56ca02c853440000, 0x199a1e42c853440000, 0x12ccab00b853440000, 0x198a2a60c853440000, 0x17062a60c853440000, 0x176a2a60c853440000, 0x15d01460c853440000, 0x1a8032acc853440000, 0x16e080acc853440000, 0x1688190a3853440000, 0x168c2868c853440000, 0x16861560c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row815 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 164, 146], checked_leaf (checkRow_sound (codes := [0x14414a80b8d3440000, 0x2d82140b8d3440000, 0x1a116a80b8d3440000, 0x160214a0b8d3440000, 0x145a0230b8d3440000, 0x2d8a910b8d3440000, 0x29a02b0b8d3440000, 0x42ae10b8d3440000, 0x2c14188b8d3440000, 0x2ca0428b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row814 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 164], checked_children (n := 0) [row815, row816, row817] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row813 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row812 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322, 193], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row811 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522, 322], checked_children (n := 1) [row812, row813, row814, row818, row822, row824, row825, row826] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row810 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [row811, row827, row851, row863, row908, row936, row950, row963, row972, row978, row979, row983, row986, row988] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row809 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row808 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row807 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row806 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 289], checked_children (n := 1) [row807, row808, row809] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row805 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row804 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row803 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row802 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x17398182b453440000, 0x12cce102b453440000, 0x16588161d853440000, 0x176960611853440000, 0x12b966019453440000, 0x1640e5611a53440000, 0x170d25619453440000, 0x166825611a53440000, 0x1289650d9453440000, 0x170820ad1853440000, 0x1a8a23611853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row801 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x17398580b453440000, 0x12cce500b453440000, 0x16588360d853440000, 0x12e754019853440000, 0x1031ac80b453440000, 0x160d54631853440000, 0x160814a19653440000, 0x1640e2629a53440000, 0x170d62819653440000, 0x15ea25819453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row800 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x15cc0d833453440000, 0x1ac73200b853440000, 0x176b02621853440000, 0x12bb33021453440000, 0x118b28621453440000, 0x12baa3031853440000, 0x1431a9823453440000, 0x1680ec621453440000, 0x1a0b5a80b853440000, 0x19d014621853440000, 0x19eb44621453440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row799 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x1ab835819453440000, 0x16580b615853440000, 0x12b963031453440000, 0x158960611853440000, 0x12e763011853440000, 0x168d63811653440000, 0x2ea23819453440000, 0x160823a11653440000, 0x16412a619a53440000, 0x11da04611853440000, 0x1289630e9453440000, 0x174160611853440000, 0x1a8a22619853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row798 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 265], checked_children (n := 0) [row799, row800, row801, row802] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row797 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x19c07581d453440000, 0x12bb0b034453440000, 0x158905611853440000, 0x1a570e01c453440000, 0x258c5819453440000, 0x19d1ac611853440000, 0x12bb33011853440000, 0x1a0b5b811853440000, 0x12ea26611853440000, 0x118b60611853440000, 0x16862c611853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row796 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290, 268], checked_children (n := 0) [row797] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row795 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 290], checked_children (n := 1) [row796, row798, row803, row804, row805] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 162, 133], checked_leaf (checkRow_sound (codes := [0x1b4b2b00a653440000, 0x17594380a653440000, 0x16c8c580a653440000, 0x1a8b2b80a653440000, 0x13516380a653440000, 0x2c0ed80a653440000, 0x1a816380a653440000, 0x1a4b2b00a653440000, 0x16502460a653440000, 0x12812b80a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 162, 137], checked_leaf (checkRow_sound (codes := [0x1b4b0b02a653440000, 0x1a592b00a653440000, 0x166b7080a653440000, 0x13516181a653440000, 0x2c0ed80a653440000, 0x1681a580a653440000, 0x1a4b2b00a653440000, 0x12d01d80a653440000, 0x17016380a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 162, 140], checked_leaf (checkRow_sound (codes := [0x1349ab00a653440000, 0x25b8380a653440000, 0x1a497300a653440000, 0x12db8380a653440000, 0x186b2b80a653440000, 0x24a2b80a653440000, 0x128af580a653440000, 0x100b1d80a653440000, 0x16873580a653440000, 0x1a896b80a653440000, 0x2582c60a653440000, 0x1a516b80a653440000, 0x166a2b80a653440000, 0x1200f580a653440000, 0x16012c60a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 162], checked_children (n := 0) [row789, row790, row791] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x126560a19653440000, 0x1a5b22019653440000, 0x1b016c811653440000, 0x1a596c011653440000, 0x135b25011653440000, 0x105a22819653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0x16e42b121653440000, 0x105c28521653440000, 0x16609da21653440000, 0x2e155821653440000, 0x1a0115a21653440000, 0x2ec2a821653440000, 0x1a596a021653440000, 0x1b4b280a1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x12e0a5819653440000, 0x2512a819653440000, 0x12d015819653440000, 0x144b64099653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 140], checked_leaf (checkRow_sound (codes := [0x172b43821653440000, 0x2eb60421653440000, 0x12eb13021653440000, 0x176910a21653440000, 0x1464e8b21653440000, 0x12eaa8121653440000, 0x1050ea121653440000, 0x1b4b42121653440000, 0x2d89d121653440000, 0x174b62021653440000, 0x168814a21653440000, 0x1280ec0a1653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x1a5b23011653440000, 0x136b68811653440000, 0x2e16c811653440000, 0x2511d811653440000, 0x1a8165811653440000, 0x135b23011653440000, 0x120b45811653440000, 0x105a23811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x126b03a11653440000, 0x1a592b011653440000, 0x166b70811653440000, 0x12e0e5811653440000, 0x2c0ed811653440000, 0x1681a5811653440000, 0x1a5963011653440000, 0x12d01d811653440000, 0x170163811653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 265], checked_children (n := 0) [row782, row783, row784, row785, row786, row787] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x29a83a24653440000, 0x1a8384a14653440000, 0x1a82ab82c653440000, 0x1a80ad224653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 266, 162], checked_leaf (checkRow_sound (codes := [0x171a2b814653440000, 0x29a23a14653440000, 0x2e3b4a14653440000, 0x14035ca14653440000, 0x36161a14653440000, 0x1a836b814653440000, 0x1a816c214653440000, 0x2ca23214653440000, 0x184b61154653440000, 0x129c23a14653440000, 0x168234a14653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292, 266], checked_children (n := 0) [row779, row780] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 292], checked_children (n := 1) [row778, row781, row788, row792, row793, row794] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x1acc2b80a653440000, 0x1ac73500a653440000, 0x1b596300a653440000, 0x1ac94380a653440000, 0x185b6380a653440000, 0x13596101a653440000, 0x13516181a653440000, 0x1a8b6181a653440000, 0x170b3380a653440000, 0x1647ac00a653440000, 0x35b2b80a653440000, 0x1ac01d80a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 162, 137], checked_leaf (checkRow_sound (codes := [0x1acd4380a653440000, 0x1a5706a0a653440000, 0x1a6b2b00a653440000, 0x1a6b2b00a653440000, 0x10592860a653440000, 0x13596300a653440000, 0x13516380a653440000, 0x1b0b1d80a653440000, 0x1b0b1d80a653440000, 0x1a8b6380a653440000, 0x2cd5880a653440000, 0x16402c60a653440000, 0x1b4b2b00a653440000, 0x16c02460a653440000, 0x1b516380a653440000, 0x1b516380a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 162, 140], checked_leaf (checkRow_sound (codes := [0x1acb1e00a653440000, 0x165ba300a653440000, 0x165ba300a653440000, 0x105b8460a653440000, 0x1acb3300a653440000, 0x186b2b80a653440000, 0x18696b80a653440000, 0x18696b80a653440000, 0x25b2c60a653440000, 0x1acd6300a653440000, 0x1b096b80a653440000, 0x1708f580a653440000, 0x1708f580a653440000, 0x165d6300a653440000, 0x105d6060a653440000, 0x1b416b80a653440000, 0x2c96c60a653440000, 0x1ac0f580a653440000, 0x1ac0f580a653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 162], checked_children (n := 0) [row771, row772, row773] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 164, 131], checked_leaf (checkRow_sound (codes := [0x1457a9114653440000, 0x170b5111c653440000, 0x142b4421c653440000, 0x140d59114653440000, 0x14e12a15c653440000, 0x2caa115c653440000, 0x1acb61014653440000, 0x2d50421c653440000, 0x144151a1c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 164, 137], checked_leaf (checkRow_sound (codes := [0x17515a10c653440000, 0x28c2350c653440000, 0x16879510c653440000, 0x28a1470c653440000, 0x2e50314c653440000, 0x14511a14c653440000, 0x25ca314c653440000, 0x1add1a00c653440000, 0x1680a460c653440000, 0x145b1c08c653440000, 0x2d82308c653440000, 0x144153a0c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 164, 138], checked_leaf (checkRow_sound (codes := [0x18cc1aa2c653440000, 0x2982342c653440000, 0x18e0d4a2c653440000, 0x14181462c653440000, 0x1b04e1a2c653440000, 0x20cd1a2c653440000, 0x254ec22c653440000, 0x2c42b22c653440000, 0x1280a962c653440000, 0x186ce1a2c653440000, 0x1408ec22c653440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296, 164], checked_children (n := 0) [row767, row768, row769] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 296], checked_children (n := 1) [row766, row770, row774, row775, row776] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 161, 138], checked_leaf (checkRow_sound (codes := [0x140d0535a853440000, 0x146181b1a853440000, 0x128d0dc1a853440000, 0x16c101a1a853440000, 0x168c0d11a853440000, 0x1a8a0531a853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 161], checked_children (n := 0) [row761] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 162, 133], checked_leaf (checkRow_sound (codes := [0x173c1d80a853440000, 0x12ccdd00a853440000, 0x16542b60c853440000, 0x144ac260c853440000, 0x15896b10a853440000, 0x16074260d853440000, 0x15c17521a913440000, 0x16084b62a953440000, 0x15dc0d81a853440000, 0x15c20521a913440000, 0x1a916821a913440000, 0x16c00d21a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 162, 137], checked_leaf (checkRow_sound (codes := [0x173c0d81a853440000, 0x12cccd01a853440000, 0x16540b62c853440000, 0x17694260c853440000, 0x12b97300a853440000, 0x15895060c853440000, 0x14078274c853440000, 0x15812870a853440000, 0x16086b60a953440000, 0x17422a60d913440000, 0x15d80460a853440000, 0x12896b0ca853440000, 0x12d12860a853440000, 0x1ac82a60d853440000, 0x1a8a1a60c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 162, 140], checked_leaf (checkRow_sound (codes := [0x15e0cd832853440000, 0x1ac6f200c853440000, 0x2c74260c853440000, 0x174a2a60c853440000, 0x12bb8b022853440000, 0x118b41622853440000, 0x144b5a10b853440000, 0x160aee21a913440000, 0x1588a860d853440000, 0x17423521a913440000, 0x174c21a1a853440000, 0x16c06b21a913440000, 0x16e009622913440000, 0x1ac22d21a913440000, 0x16882b21a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 162], checked_children (n := 0) [row757, row758, row759] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 164, 137], checked_leaf (checkRow_sound (codes := [0x12654b02b853440000, 0x164d4142b853440000, 0x12ed1300b853440000, 0x198a8560c853440000, 0x16805a60c913440000, 0x17116a60c913440000, 0x15d01460c853440000, 0x1a8182acc853440000, 0x169010acc913440000, 0x16881908b913440000, 0x16820568c913440000, 0x16809d60c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 164, 138], checked_leaf (checkRow_sound (codes := [0x1660a521d853440000, 0x171011a1c913440000, 0x16c0ab20b913440000, 0x168811a0b913440000, 0x168c2909c853440000, 0x1a802d29c853440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 164], checked_children (n := 0) [row754, row755] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 137], checked_leaf (checkRow_sound (codes := [0x1740e9419913440000, 0x1740d1a19913440000, 0x168aca819913440000, 0x16500a619913440000, 0x163202a19913440000, 0x1690c5419913440000, 0x168cd5219913440000, 0x1690d0a19913440000, 0x16c0022d9913440000, 0x2ca03299913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 145], checked_leaf (checkRow_sound (codes := [0x254e8609913440000, 0x15c143409913440000, 0x16076a609913440000, 0x15c150609913440000, 0x1681854c9913440000, 0x2d150709913440000, 0x16882a609913440000, 0x16e102609913440000, 0x2ca2a0c9913440000, 0x2b943089913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 161], checked_leaf (checkRow_sound (codes := [0x16074a629913440000, 0x15c148611913440000, 0x285432e9913440000, 0x2d148711913440000, 0x16881d0d1913440000, 0x2ca0d0d1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 162], checked_leaf (checkRow_sound (codes := [0x16078d611913440000, 0x160b4a619913440000, 0x15c148611913440000, 0x170aca819913440000, 0x165222619953440000, 0x163203a11913440000, 0x28b432d1913440000, 0x2d148711913440000, 0x16c62b211913440000, 0x16e101611913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 164], checked_leaf (checkRow_sound (codes := [0x1610e2629953440000, 0x161013a19913440000, 0x16c0ab219913440000, 0x168811a19913440000, 0x2b8182a9913440000, 0x2ba190a1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266, 168], checked_leaf (checkRow_sound (codes := [0x160a43419913440000, 0x14668d159913440000, 0x160a88619913440000, 0x1680ca621913440000, 0x1690e2621953440000, 0x159013a21913440000, 0x2c083359913440000, 0x290ab159913440000, 0x168818299913440000, 0x2ca19099913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321, 266], checked_children (n := 0) [row746, row747, row748, row749, row750, row751] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530, 321], checked_children (n := 1) [row745, row752, row753, row756, row760, row762, row763, row764] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [row744, row765, row777, row795, row806] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row743, row810, row989, row1057, row1075, row1084, row1110, row1147, row1150, row1153, row1158, row1166, row1169] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262, 133], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [row741] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 138], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 140], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 146], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276, 259], checked_children (n := 1) [row731, row732, row733, row734] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [row730, row735, row736, row737, row738, row739] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 146, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 146], checked_children (n := 1) [row726] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 148, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 148], checked_children (n := 1) [row724] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 162], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 259], checked_children (n := 1) [row718, row719, row720, row721] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 138, 133], checked_leaf (checkRow_sound (codes := [0x3558d8132e3440000, 0x1459a508b2e3440000, 0x144b418132e3440000, 0x30aa18132e3440000, 0x168da408b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 138], checked_children (n := 0) [row712] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 140, 131], checked_leaf (checkRow_sound (codes := [0x1aa6ab021323440000, 0x2eb036112a3440000, 0x1a56ab0212a3440000, 0x1caa88192a3440000, 0x16d6238112a3440000, 0x1aa8a30292e3440000, 0x2d81c6112a3440000, 0x1704ab621323440000, 0x172753021323440000, 0x16e9428192a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 140], checked_children (n := 0) [row710] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 161, 138], checked_leaf (checkRow_sound (codes := [0x14598d81a2e3440000, 0x105b4421a2e3440000, 0x142aa115c2e3440000, 0x10515521a2e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 161], checked_children (n := 0) [row706] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292, 274], checked_children (n := 1) [row704, row705, row707, row708, row709, row711, row713, row714, row715, row716] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [row703, row717, row722, row723, row725, row727, row728] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 164], checked_children (n := 1) [row699, row700] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304, 168], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [row697, row698, row701] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 131], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 134], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 146, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 146], checked_children (n := 1) [row693] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 148, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 148], checked_children (n := 1) [row691] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 162], checked_children (n := 1) [row687, row688, row689] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 164], checked_children (n := 1) [row684, row685] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 176], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 194], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 162, 148], checked_leaf (checkRow_sound (codes := [0x14382b10a2a3440000, 0x14503570a2a3440000, 0x1d0e0b0a2a3440000, 0x2d82c0ca2a3440000, 0x2d82b10a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 162], checked_children (n := 0) [row677] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 164, 146], checked_leaf (checkRow_sound (codes := [0x3582910b6a3440000, 0x1ad42910b6a3440000, 0x14542030b6a3440000, 0x135811a0b6a3440000, 0x14581420b6a3440000, 0xd58094b6a3440000, 0x2d42114b6a3440000, 0x2d81110b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 164], checked_children (n := 0) [row675] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 259], checked_children (n := 1) [row672, row673, row674, row676, row678, row679, row680] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 138, 133], checked_leaf (checkRow_sound (codes := [0x174aa90232a3440000, 0x19d0a580b2a3440000, 0x132ae90232a3440000, 0x350996218a3440000, 0x350a580b2a3440000, 0x1ae822a0b2a3440000, 0x1adc294232a3440000, 0x28832b0b2a3440000, 0x1a9a2a1332a3440000, 0x1ad82540b2a3440000, 0x28a2294b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 138], checked_children (n := 0) [row666] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 140, 131], checked_leaf (checkRow_sound (codes := [0x1585591252a3440000, 0x16062c6112a3440000, 0x14561e1112a3440000, 0x1ad62b1112a3440000, 0x1458256112a3440000, 0x1ad61d8112a3440000, 0x1450258d12a3440000, 0x1458188d12a3440000, 0x1ad61e8112a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 140], checked_children (n := 0) [row664] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 161, 138], checked_leaf (checkRow_sound (codes := [0x1ad90b01a2a3440000, 0x1ad90b01a2a3440000, 0x2d10b81a2a3440000, 0x2b12981a2a3440000, 0x18316421a2a3440000, 0x16e82a21c2a3440000, 0x175c2981a2a3440000, 0x1aa80ea1c2a3440000, 0x10502995a2a3440000, 0x1aea0e81a2a3440000, 0x12ea2c21a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 161, 140], checked_leaf (checkRow_sound (codes := [0x163b3300a2a3440000, 0x160a6b60a8a3440000, 0x14072b80a2a3440000, 0x18595b80a2a3440000, 0x158acc12a2a3440000, 0x16cc2c60a2a3440000, 0xec02560a2a3440000, 0x1ad62a80b2a3440000, 0x160a2560a2a3440000, 0x1ad63280b2a3440000, 0x12ea2c60a2a3440000, 0x143b0070a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 161], checked_children (n := 0) [row659, row660] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 162, 133], checked_leaf (checkRow_sound (codes := [0x173aa101c2a3440000, 0x1750e181a2a3440000, 0x1ab8e500a2a3440000, 0x350596228a3440000, 0x1050e96222a3440000, 0x16862c60a2a3440000, 0x16877410a2a3440000, 0x1ad82c60a2a3440000, 0x2882b70a2a3440000, 0x19da2b10a2a3440000, 0x1eb4070a2a3440000, 0x1ad82c60a2a3440000, 0x2ca2c0ca2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 162, 137], checked_leaf (checkRow_sound (codes := [0x173aa300c2a3440000, 0x1750e380a2a3440000, 0x1abca300c2a3440000, 0x2d0e460a2a3440000, 0x3515b80a2a3440000, 0x1050ec60a2a3440000, 0x16877410a2a3440000, 0xed02c60a2a3440000, 0x2882b70a2a3440000, 0x19da0b12a2a3440000, 0xf0b4070a2a3440000, 0x2e03294b2a3440000, 0x2502574a2a3440000, 0x2da220cc2a3440000, 0x35a1a10c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 162, 140], checked_leaf (checkRow_sound (codes := [0x15d53300c2a3440000, 0x2872b80a2a3440000, 0x128aec60a2a3440000, 0x14072560a2a3440000, 0x185ad380c2a3440000, 0x14314c62a2a3440000, 0x16e1ac60a2a3440000, 0xe81a560a2a3440000, 0x18b0570a2a3440000, 0xe8a0570a2a3440000, 0x1050c4aca2a3440000, 0x128a058ca2a3440000, 0x2ea0570a2a3440000, 0x183a0570a2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 162], checked_children (n := 0) [row655, row656, row657] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164, 131], checked_leaf (checkRow_sound (codes := [0x2d8191132a3440000, 0x16dc191132a3440000, 0x1450e03132a3440000, 0x18d61d8152a3440000, 0x1458342132a3440000, 0xdc18ad42a3440000, 0x2dc210d42a3440000, 0x358291132a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164, 137], checked_leaf (checkRow_sound (codes := [0x1704e580b2a3440000, 0x30aa360c2a3440000, 0x288ea80b2a3440000, 0x1404e560c2a3440000, 0x3582a10b2a3440000, 0x1ad40b12b2a3440000, 0xc6a8070d2a3440000, 0x1b561a80d2a3440000, 0x145a1460c2a3440000, 0x145ac088b2a3440000, 0x35a210ab2a3440000, 0x2d81310b2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164, 138], checked_leaf (checkRow_sound (codes := [0x151d82b2a3440000, 0x1854e960c8a3440000, 0x28599a1c2a3440000, 0x14055c21c2a3440000, 0x3540435c2a3440000, 0x6a8199d2a3440000, 0xdc02d5c2a3440000, 0x1a8a04d5c2a3440000, 0x186a01a9c2a3440000, 0x2da0429c2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164, 145], checked_leaf (checkRow_sound (codes := [0x282ab60c8a3440000, 0x14155d60c8a3440000, 0x140899a232a3440000, 0x180ae22232a3440000, 0x1458132232a3440000, 0x181a156252a3440000, 0x2d80a1632a3440000, 0x31a807a52a3440000, 0x2da190a32a3440000, 0x2dac02a32a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 164], checked_children (n := 0) [row650, row651, row652, row653] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 193, 138], checked_leaf (checkRow_sound (codes := [0x14566260d8a3440000, 0xf0a4340d8a3440000, 0x143b0a60d8a3440000, 0xe8a8860d8a3440000, 0x466e2a0d8a3440000, 0x1680ca60d8a3440000, 0x1610ea60d8a3440000, 0xe101660d8a3440000, 0x140a444cd8a3440000, 0x183d1a14d8a3440000, 0x18050874d8a3440000, 0x14506260d8a3440000, 0x1630ea20d8a3440000, 0x160a1160d8a3440000, 0x14511a0cd8a3440000, 0x2d10a0cd8a3440000, 0x144a1b08d8a3440000, 0x1ca1908d8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 193], checked_children (n := 0) [row646] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324, 274], checked_children (n := 1) [row644, row645, row647, row648, row649, row654, row658, row661, row662, row663, row665, row667, row668, row669, row670] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [row643, row671, row681, row682, row683, row686, row690, row692, row694, row695] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row642, row696, row702, row729, row740] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [row640] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 261], checked_children (n := 1) [row638] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545, 265], checked_children (n := 1) [row636] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [row635, row637] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 261], checked_children (n := 1) [row632] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 265], checked_children (n := 1) [row629, row630] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 266], checked_children (n := 1) [row627] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 268], checked_children (n := 1) [row624, row625] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 289], checked_children (n := 1) [row618, row619, row620, row621, row622] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 290], checked_children (n := 1) [row613, row614, row615, row616] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 515, 265], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 515], checked_children (n := 1) [row611] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 261, 131], checked_leaf (checkRow_sound (codes := [0xe4ba901388b440000, 0xf4c6a01d313440000, 0x16414161388b440000, 0xe0b4181388b440000, 0x121d6201d2d3440000, 0x18596461328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 261], checked_children (n := 0) [row608] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 266, 131], checked_leaf (checkRow_sound (codes := [0xe4d4b01588b440000, 0x12cc5402b2d3440000, 0x12c16a2198d3440000, 0x2cda115468b440000, 0x1650140ab2cb440000, 0x1ad1022198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 266, 133], checked_leaf (checkRow_sound (codes := [0x15c80141d88b440000, 0xe4d4a01d88b440000, 0x12cc550232d3440000, 0x1a495101ba8b440000, 0x17489402b2cb440000, 0x19d82909d88b440000, 0x164a2c09b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 266], checked_children (n := 0) [row605, row606] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 268, 131], checked_leaf (checkRow_sound (codes := [0x16050141eacb440000, 0xe882b81428b440000, 0x121b1601d2d3440000, 0x17471402b28b440000, 0x3495915388b440000, 0x2dca30ac2cb440000, 0x106805a9c2cb440000, 0x3686a21d8d3440000, 0x14552362c28b440000, 0x144d2c0d528b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 268, 133], checked_leaf (checkRow_sound (codes := [0xe882a81c28b440000, 0x121b130352d3440000, 0x1a415462b28b440000, 0x1ac1102298d3440000, 0x369590ab88b440000, 0x160ae00a328b440000, 0x1841448ab28b440000, 0x14552561c28b440000, 0x1441508dd28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 268, 138], checked_leaf (checkRow_sound (codes := [0x348ca16b88b440000, 0x1ad0a509c2cb440000, 0x18512c09c2cb440000, 0x185b1409c2cb440000, 0x2d8e80a328b440000, 0x1a0ae40ab28b440000, 0x10582b0a328b440000, 0x3695320d8d3440000, 0x144b028eb28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 268], checked_children (n := 0) [row601, row602, row603] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289, 131], checked_leaf (checkRow_sound (codes := [0xe4b8b01588b440000, 0x1643436142ab440000, 0x12c14d21a8d3440000, 0x2e8a541c2cb440000, 0xf590381528b440000, 0x1746e202c28b440000, 0x2cda115468b440000, 0x184d05a9c2cb440000, 0x1ad10821a8d3440000, 0x18692d0d428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289, 133], checked_leaf (checkRow_sound (codes := [0x19c16041c28b440000, 0xe4b8a01d88b440000, 0x16434261c2ab440000, 0x17489a02c2cb440000, 0xf590281d28b440000, 0x1ac06622a8d3440000, 0x12d81d09c28b440000, 0x18416569c28b440000, 0x145d220dc28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289, 138], checked_leaf (checkRow_sound (codes := [0x19c14342428b440000, 0xe4c5a02d88b440000, 0x3475020d713440000, 0x17489501c2cb440000, 0x2cd8a16468b440000, 0x185b2209c2cb440000, 0x358c80ab88b440000, 0x14494409b28b440000, 0x1ad10320a8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289, 140], checked_leaf (checkRow_sound (codes := [0x2e52b4242cb440000, 0xf581a82528b440000, 0x17471501c28b440000, 0x2cb2820a8d3440000, 0x3494a15b88b440000, 0x1809606ad30b440000, 0x185b130a42cb440000, 0x3594809b88b440000, 0x184a2089b28b440000, 0x10582c09b28b440000, 0x3686b22a8d3440000, 0x145d150e428b440000, 0x185113ae428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 289], checked_children (n := 0) [row596, row597, row598, row599] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290, 131], checked_leaf (checkRow_sound (codes := [0x12439302b353440000, 0x1ac05022b713440000, 0x160d0141aacb440000, 0x121d1501d2d3440000, 0x17471402b28b440000, 0x1ad96009a2cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290, 133], checked_leaf (checkRow_sound (codes := [0x15c14141c88b440000, 0x12439501b353440000, 0x1748d402a2cb440000, 0x121d1302d2d3440000, 0x1ac05022c8d3440000, 0x1a8b2009b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290, 138], checked_leaf (checkRow_sound (codes := [0x15c00b42c88b440000, 0x12429e02b353440000, 0x2cb5020b713440000, 0x1748a501a2cb440000, 0x16502509a2cb440000, 0x185b2409a2cb440000, 0x26ae40ab28b440000, 0x1468e40ab28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290, 140], checked_leaf (checkRow_sound (codes := [0x16080b432acb440000, 0x1218b302d2d3440000, 0x1748a501b28b440000, 0x2cb5020c8d3440000, 0x2dd1d0a22cb440000, 0x185b1c0a22cb440000, 0x160b0409b28b440000, 0x18596409b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290, 161], checked_leaf (checkRow_sound (codes := [0x2cd2b42328b440000, 0x2ca68213713440000, 0x1748d50222cb440000, 0x2e92b4222cb440000, 0x17471502328b440000, 0x2ca682148d3440000, 0x185b230a22cb440000, 0x1468e50a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521, 290], checked_children (n := 0) [row590, row591, row592, row593, row594] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 521], checked_children (n := 1) [row589, row595, row600, row604, row607, row609] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522, 289, 137], checked_leaf (checkRow_sound (codes := [0x19c14340c88b440000, 0x1a4c5a02c68b440000, 0x3475021d313440000, 0x1ad89600b70b440000, 0x1ac10a16368b440000, 0x146160c8b70b440000, 0x358c80ab88b440000, 0x14494408b68b440000, 0x19d103222313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522, 289], checked_children (n := 0) [row587] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548, 522], checked_children (n := 1) [row586] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [row585, row588, row610, row612, row617, row623, row626, row628, row631, row633] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 261], checked_children (n := 1) [row583] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 289], checked_children (n := 1) [row580, row581] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 259, 137], checked_leaf (checkRow_sound (codes := [0x17554480b4cb440000, 0x15696c00b4cb440000, 0x15416880b4cb440000, 0x185b0580b4cb440000, 0x18542c80b4cb440000, 0x185b14c0b4cb440000, 0x34b14a0b4cb440000, 0x1ac56c00b4cb440000, 0x16e54480b4cb440000, 0x12854580b4cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 259, 161], checked_leaf (checkRow_sound (codes := [0x1b14681234eb440000, 0x1509691234cb440000, 0x1a5a291234cb440000, 0x1a55481234cb440000, 0x1710551234eb440000, 0x1440503234eb440000, 0x1a550b0254cb440000, 0x1b55412234e3440000, 0x1a55290234cb440000, 0x105a502234e3440000, 0x1ac9510234cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 259], checked_children (n := 0) [row570, row571] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x16cd630114cb440000, 0x1951358194cb440000, 0x1541688194cb440000, 0x185b058114cb440000, 0x1ac9438114cb440000, 0x1acb230114cb440000, 0x34b14a194cb440000, 0x1ac56c0194cb440000, 0x16e5448194cb440000, 0x1a89458114cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0x1351054194cb440000, 0x12c9aa0194cb440000, 0x17512a8194cb440000, 0x1ae114a194cb440000, 0x1a2b2c0194cb440000, 0x1ac9428194cb440000, 0x1acb220194cb440000, 0x1b4b508194cb440000, 0x1a89508194cb440000, 0x16512c0994cb440000, 0x1459600994cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x13502b4214cb440000, 0x16eb1a0214cb440000, 0x1951ab8214cb440000, 0x1ae0a3a214cb440000, 0x1951438214cb440000, 0x1a2b630214cb440000, 0x1b55630214cb440000, 0x16e5438214cb440000, 0x180cac1614cb440000, 0x1b40ac1614cb440000, 0x1651630a14cb440000, 0x1651438a14cb440000, 0x12c140aa14cb440000, 0x1a842b8214cb440000, 0x1b0aad8214cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 140], checked_leaf (checkRow_sound (codes := [0x184a22a214cb440000, 0x14415a8214cb440000, 0x146b9a8214cb440000, 0x2eaa0c214cb440000, 0x1ad8a30214cb440000, 0x1a8a838214cb440000, 0x1aab630214cb440000, 0x1acc2a8214cb440000, 0x2d584a214cb440000, 0x1b542d8214cb440000, 0x1451438a14cb440000, 0x145b030a14cb440000, 0x14512c0a14cb440000, 0x2ab2b1214cb440000, 0x1455ae1214cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x1603034214eb440000, 0x1b515a1214cb440000, 0x15096b1214cb440000, 0x1a2b2b0214cb440000, 0x25baa1214cb440000, 0x16015a1214cb440000, 0x1751931214cb440000, 0x1ac1531214cb440000, 0x1a5b2a0214cb440000, 0x1b4a84a214cb440000, 0x34b280a14cb440000, 0x144c0c0a14eb440000, 0x1a0b02a214cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x160a0b4244cb440000, 0x1151331614cb440000, 0x150b438214cb440000, 0x1a2b2b0214cb440000, 0x35b4a8264cb440000, 0x1a5b1a0214cb440000, 0x35aab8214cb440000, 0x1a8883a214cb440000, 0x1265431614cb440000, 0x1b50ad1214cb440000, 0x104b430a14cb440000, 0x1650288a14cb440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 265], checked_children (n := 0) [row563, row564, row565, row566, row567, row568] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x16020b4244eb440000, 0x17521a1254cb440000, 0x15094b1254cb440000, 0x1760b32254e3440000, 0x17485a0254cb440000, 0x1b55432214e3440000, 0x1682832254e3440000, 0x1a554b0244cb440000, 0x1742852244eb440000, 0x184a430a44cb440000, 0x144c090a44eb440000, 0x1688082a44eb440000, 0x105a832214e3440000, 0x1ac88b0254cb440000, 0x165d820654e3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292, 266], checked_children (n := 0) [row561] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 292], checked_children (n := 1) [row560, row562, row569, row572, row573, row574, row575, row576, row577, row578] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552, 517], checked_children (n := 1) [row558] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [row557, row559, row579, row582] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 261], checked_children (n := 1) [row555] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 265], checked_children (n := 1) [row553] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 259, 137], checked_leaf (checkRow_sound (codes := [0x122af500c68b440000, 0xe6b48823293440000, 0x122ced00c68b440000, 0x1340aea0c68b440000, 0x12ccab00c68b440000, 0x160b4ec1c293440000, 0x170909a26693440000, 0x17090b225693440000, 0x12e80b62c293440000, 0x1aca0c11d293440000, 0x16c60e11d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268, 259], checked_children (n := 0) [row547] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 268], checked_children (n := 1) [row546, row548, row549, row550, row551] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 273], checked_children (n := 1) [row544] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 140, 131], checked_leaf (checkRow_sound (codes := [0x164ba500b693440000, 0x16022580b693440000, 0x2cd34a0b693440000, 0x160b0580b693440000, 0x1a0b2880b693440000, 0x1ae92c00b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 140], checked_children (n := 0) [row540] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268, 131], checked_leaf (checkRow_sound (codes := [0x164ba5009693440000, 0x160c25809693440000, 0x2cd34a09693440000, 0x160b05809693440000, 0x160b18809693440000, 0x1ae92c009693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268, 133], checked_leaf (checkRow_sound (codes := [0x12d9a9021693440000, 0x146a45121693440000, 0x12dc00321693440000, 0x1a8d41821693440000, 0x12d118221693440000, 0x1a594d021693440000, 0x128d69121693440000, 0x1aea00321693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268, 137], checked_leaf (checkRow_sound (codes := [0x1669a9021693440000, 0x160c29821693440000, 0x12dca90216a3440000, 0x2e5202216ab440000, 0x144a29121693440000, 0x2d818321693440000, 0x144a19121693440000, 0x128d31a21693440000, 0x168d25221693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268, 138], checked_leaf (checkRow_sound (codes := [0x12d104219693440000, 0x160b01819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289, 268], checked_children (n := 0) [row534, row535, row536, row537] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 289], checked_children (n := 1) [row533, row538, row539, row541, row542] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 138, 133], checked_leaf (checkRow_sound (codes := [0x12c78d02348b440000, 0x12c58d02368b440000, 0x34d48a2348b440000, 0x135831a2348b440000, 0x12d99902348b440000, 0x141d35621a93440000, 0x1ac18582b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 138], checked_children (n := 0) [row528] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 161, 138], checked_leaf (checkRow_sound (codes := [0x175a6602348b440000, 0x2d588a2388b440000, 0x12db8c02348b440000, 0x17078582348b440000, 0x174b8d02348b440000, 0x1069b5a2348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 161, 140], checked_leaf (checkRow_sound (codes := [0x16e38582348b440000, 0x1ad94e02348b440000, 0x35d4882348b440000, 0x358ce16348b440000, 0x17610d16348b440000, 0x12e98d02348b440000, 0x12eb08c2348b440000, 0x146b84a2348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 161], checked_children (n := 0) [row523, row524] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259, 137], checked_leaf (checkRow_sound (codes := [0xf4bac00b48b440000, 0xf4c2d80b48b440000, 0x18cb43621893440000, 0x19c428a0b88b440000, 0xe0a0b82548b440000, 0x12676500b48b440000, 0x1746e400d48b440000, 0x17070d223893440000, 0x12c02b60c48b440000, 0x12c030acc48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259, 138], checked_leaf (checkRow_sound (codes := [0xf4d4c02b48b440000, 0xf4c0d82b48b440000, 0x164c0d82b48b440000, 0x19c401a2b88b440000, 0x14472980ba93440000, 0x17072820b893440000, 0x158d3180ba93440000, 0x1a582921c693440000, 0x2c034d1d48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259, 140], checked_leaf (checkRow_sound (codes := [0xe006382d48b440000, 0x1a5b8881b48b440000, 0x25b0881b48b440000, 0x17472101d48b440000, 0x145861635893440000, 0x17086821b893440000, 0x13414b62c48b440000, 0x1ac16b109693440000, 0x12c14ba0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259, 145], checked_leaf (checkRow_sound (codes := [0xf682ca0b48b440000, 0x1ad02c80b48b440000, 0x17612d80b48b440000, 0x1a576080b48b440000, 0x2576080b48b440000, 0x19d16080b48b440000, 0x2c72880b48b440000, 0x19cb6400b48b440000, 0x12e12d80b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259, 161], checked_leaf (checkRow_sound (codes := [0x12578d01c48b440000, 0x106b8d11c48b440000, 0x12e15911c48b440000, 0x12c668a1c48b440000, 0x12c7a901c48b440000, 0x269a9a1c48b440000, 0x1a8958a1c48b440000, 0x1a4b5901c48b440000, 0x12c7a901c48b440000, 0x1a09a8a1c48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 259], checked_children (n := 0) [row516, row517, row518, row519, row520] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0xf4bac01948b440000, 0x1b442d81968b440000, 0x14c02360d893440000, 0x16442881968b440000, 0xe0a0b82c48b440000, 0x12676501948b440000, 0x1746e402948b440000, 0x17090c22ba93440000, 0x12c02b62148b440000, 0x12c030ae148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0xf4bab02148b440000, 0x174d5881948b440000, 0x24b4861c48b440000, 0x1a495901d48b440000, 0x17489c02968b440000, 0xe0a0d81c48b440000, 0x1a0af581948b440000, 0x19c161a1c48b440000, 0x16415881948b440000, 0x12c02c61948b440000, 0x2ca058d948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x12cd1d01948b440000, 0x174d5881948b440000, 0x1a494b01d48b440000, 0x2456881968b440000, 0x1748a501968b440000, 0x17092520ba93440000, 0x2e806b1948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 140], checked_leaf (checkRow_sound (codes := [0xe005d82c48b440000, 0x1a5b8381948b440000, 0x2cb0861c48b440000, 0x17472501948b440000, 0x24b5881948b440000, 0x170865223a93440000, 0x17511d62148b440000, 0x12c043b8c693440000, 0x12c00538c693440000, 0x12880b14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 145], checked_leaf (checkRow_sound (codes := [0x16e9a500b48b440000, 0x2dd6080b48b440000, 0x1a5d2c00b48b440000, 0x1b0a2580b48b440000, 0x1ae12d80b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x16e62581948b440000, 0x2dd3081948b440000, 0x2e95881948b440000, 0x13595c01948b440000, 0x17562581948b440000, 0x12c7ac01948b440000, 0x24ae881948b440000, 0x1a511d81948b440000, 0x12c7ac01948b440000, 0x160ced81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x174ae881168b440000, 0x24ae881168b440000, 0x1748e501168b440000, 0x125d1d01948b440000, 0x17472501948b440000, 0x24ae881948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 265], checked_children (n := 0) [row508, row509, row510, row511, row512, row513, row514] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266, 131], checked_leaf (checkRow_sound (codes := [0x16498b02b48b440000, 0x1b440b82ba8b440000, 0x1a440b82ba8b440000, 0x1a440182ba8b440000, 0x144729819a93440000, 0x158920219a93440000, 0x170b29819693440000, 0x17682921c693440000, 0x2c034d2b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266, 133], checked_leaf (checkRow_sound (codes := [0x16498d01b48b440000, 0x174d4881b48b440000, 0x24d4881b48b440000, 0x1a494d01b48b440000, 0x1ad89903388b440000, 0x146925609a93440000, 0x2cc06b1b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x12cd1d00b48b440000, 0x174d5880b48b440000, 0x1a494b02b48b440000, 0x24d5880b48b440000, 0x1ad89e00b88b440000, 0x170925219693440000, 0x2e806b0b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x12cd63009693440000, 0x1a4a2b809693440000, 0x176825609893440000, 0x34b03809693440000, 0x1ad923009693440000, 0x1a8160cc9893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x12cc6501b48b440000, 0x2e94881b48b440000, 0x13594c01b48b440000, 0x1a0b0581b48b440000, 0x1a4b4c01b48b440000, 0x12816581b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292, 266], checked_children (n := 0) [row502, row503, row504, row505, row506] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 292], checked_children (n := 1) [row501, row507, row515, row521, row522, row525, row526, row527, row529, row530, row531] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x175a60819693440000, 0x135a60819693440000, 0x174860a19693440000, 0x1a5b0c019693440000, 0x1b4a44a19693440000, 0x185b08819693440000, 0x186b28819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 140], checked_children (n := 0) [row497] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 161, 140], checked_leaf (checkRow_sound (codes := [0x16ea1910c693440000, 0x2ca1910c693440000, 0x17206b10c6ab440000, 0x1b500330c693440000, 0x160b0320c693440000, 0x1a5d0b00c693440000, 0x102d41a0c6a3440000, 0x18590ba0c693440000, 0x145581a0c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 161], checked_children (n := 0) [row494] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 164, 131], checked_leaf (checkRow_sound (codes := [0x16cc6c01a68b440000, 0x17414cc1a68b440000, 0x17414181a68b440000, 0x18514c81a68b440000, 0x185b0cc1a68b440000, 0x34b21a1a68b440000, 0x1a8b0181a68b440000, 0x185b2881a68b440000, 0x1a5b2101a68b440000, 0x145d6081a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 164, 137], checked_leaf (checkRow_sound (codes := [0x1acd6300a68b440000, 0x1ae12b80a68b440000, 0x175123c0a68b440000, 0x17414380a68b440000, 0x165d2300a68b440000, 0x18516380a68b440000, 0x1acb1e00a68b440000, 0x1b4b4380a68b440000, 0x34b23a0a68b440000, 0x1a894380a68b440000, 0x185b2b80a68b440000, 0x1a8dac80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 164, 138], checked_leaf (checkRow_sound (codes := [0x16dc6302268b440000, 0x1ae06b82268b440000, 0x165c6b02268b440000, 0x12e00ba2268b440000, 0x165d0b02268b440000, 0x35b4b82268b440000, 0x34b0ba2268b440000, 0x1661ab12268b440000, 0x1a8da982268b440000, 0x1041a9a2268b440000, 0x170974a2268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 164], checked_children (n := 0) [row490, row491, row492] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261, 131], checked_leaf (checkRow_sound (codes := [0x105344819693440000, 0x1ad344819693440000, 0x12eb0c019693440000, 0x12c3ac019693440000, 0x130a2c819693440000, 0x130b0ca19693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261, 138], checked_leaf (checkRow_sound (codes := [0x105a23809693440000, 0x1ada23809693440000, 0x12eb23009693440000, 0x1a5d04a09693440000, 0x1acd04a09693440000, 0x1ac1a8809693440000, 0x1ac1a8809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261, 145], checked_leaf (checkRow_sound (codes := [0x25343121693440000, 0x1ad343121693440000, 0x166a65021693440000, 0x35b0d121693440000, 0x1ae343121693440000, 0x35943161693440000, 0x1b4a0d121693440000, 0x1a5060a21693440000, 0x135a8d0216a3440000, 0x1acc26a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261, 162], checked_leaf (checkRow_sound (codes := [0x29b03121693440000, 0x165c63021693440000, 0x184c6c161693440000, 0x185a6c121693440000, 0x129ba3021693440000, 0x184a63a21693440000, 0x1a5184a21693440000, 0x1ac070a21693440000, 0x1a5a6c021693440000, 0x135801a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296, 261], checked_children (n := 0) [row485, row486, row487, row488] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 296], checked_children (n := 1) [row484, row489, row493, row495, row496, row498, row499] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 261, 131], checked_leaf (checkRow_sound (codes := [0x16293101d68b440000, 0xe0b4480b293440000, 0x1660a981d68b440000, 0x1a216181d68b440000, 0x16092860b293440000, 0x160b1d80b293440000, 0x146b0c629893440000, 0x184b6460b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 261], checked_children (n := 0) [row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 265, 131], checked_leaf (checkRow_sound (codes := [0x122ba501968b440000, 0xe502b80c293440000, 0x166ab081968b440000, 0x1a4aa101d68b440000, 0x1744e402968b440000, 0x160ba580b293440000, 0x170909a1c693440000, 0x17090b22c693440000, 0x184b6360c293440000, 0x1ac02cb0b293440000, 0x1ac62d10b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 265, 133], checked_leaf (checkRow_sound (codes := [0x122ba302968b440000, 0xe0b4181c293440000, 0x1660ab82968b440000, 0x1a442c62968b440000, 0x16441882968b440000, 0x160ba182b293440000, 0x1741a1a33293440000, 0x1740e422b293440000, 0x184b6161c293440000, 0x16c60032b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 265], checked_children (n := 0) [row478, row479] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 266, 131], checked_leaf (checkRow_sound (codes := [0x160b2b80b293440000, 0x145929819693440000, 0x160908a19693440000, 0x160b18229693440000, 0x12c629a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 266, 133], checked_leaf (checkRow_sound (codes := [0x160b2981b293440000, 0x164108a1b293440000, 0x16415822b293440000, 0x14592b809693440000, 0x1aca0421b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 266, 137], checked_leaf (checkRow_sound (codes := [0x17410ba23293440000, 0x17411d223293440000, 0x17090ba21693440000, 0x17091d221693440000, 0x1688042e3293440000, 0x1288c1163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 266], checked_children (n := 0) [row474, row475, row476] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273, 131], checked_leaf (checkRow_sound (codes := [0x1aab6081968b440000, 0xe6b60819293440000, 0x22b6081968b440000, 0x1acaa401968b440000, 0x1a8b44819293440000, 0x1a550581968b440000, 0x2e908819693440000, 0x1a8b6081968b440000, 0x1a0b6581968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273, 133], checked_leaf (checkRow_sound (codes := [0x1aba2c819293440000, 0xe5025819293440000, 0x1a50e5819293440000, 0x1eb2d819293440000, 0x25928619293440000, 0x26b18819293440000, 0x12d158819293440000, 0x1acae4019293440000, 0x14591d819293440000, 0x19896d819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273, 137], checked_leaf (checkRow_sound (codes := [0x123bac019293440000, 0x16b025819293440000, 0x1a58ec019293440000, 0x2d728819293440000, 0x2eb60819293440000, 0x174d45819293440000, 0x170ba5819293440000, 0x1a0ba5819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273, 138], checked_leaf (checkRow_sound (codes := [0x160b2b809693440000, 0x12d104609693440000, 0x35903809693440000, 0x1a8b03809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 273], checked_children (n := 0) [row469, row470, row471, row472] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 131], checked_leaf (checkRow_sound (codes := [0x164ba500b293440000, 0x16022580b693440000, 0x2cd34a0b293440000, 0x160b0580b293440000, 0x160b1880b293440000, 0x1ae92c00b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 133], checked_leaf (checkRow_sound (codes := [0x1ad22c80b693440000, 0x160a2580b693440000, 0x1a416d80b693440000, 0x2532880b693440000, 0x16414880b693440000, 0x1acb0c00b693440000, 0x36b2d80b693440000, 0x1a096d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 137], checked_leaf (checkRow_sound (codes := [0x1ad34480b693440000, 0x16822580b693440000, 0x1ae88c00b6ab440000, 0x2e95080b68b440000, 0x2532880b693440000, 0x1a4a8580b68b440000, 0x1705a580b68b440000, 0x1a094ca0b693440000, 0x16086d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 138], checked_leaf (checkRow_sound (codes := [0x16414180b693440000, 0x160b0181b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 145], checked_leaf (checkRow_sound (codes := [0x1aab4480b68b440000, 0x162b0580b68b440000, 0x2eb6080b68b440000, 0x1a58ac00b68b440000, 0x2c56880b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289, 266], checked_leaf (checkRow_sound (codes := [0x3b6414180b693440000, 0x3b2894420b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 289], checked_children (n := 0) [row462, row463, row464, row465, row466, row467] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 131], checked_leaf (checkRow_sound (codes := [0x16498d01a68b440000, 0x166b8881a68b440000, 0x26b0881a68b440000, 0x1a4b0d01a68b440000, 0x17452102b68b440000, 0x160d2560d293440000, 0x12cc340cd293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 133], checked_leaf (checkRow_sound (codes := [0x16498b02a68b440000, 0x16614b82a68b440000, 0x1a210b82d68b440000, 0x16440182b68b440000, 0x1608e981d293440000, 0x15c12021d293440000, 0x17416981b293440000, 0x12872962c293440000, 0x12ca0421b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 137], checked_leaf (checkRow_sound (codes := [0x125d2b00a68b440000, 0x166b8380a68b440000, 0x1a4b0b02a68b440000, 0x17452500b68b440000, 0x2456880b68b440000, 0x17412521b293440000, 0x12880435b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 138], checked_leaf (checkRow_sound (codes := [0x16095981d293440000, 0x1640c521d293440000, 0x1ac60ea1c293440000, 0x16c60521c293440000, 0x1688042dc293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 145], checked_leaf (checkRow_sound (codes := [0x12cd6300a68b440000, 0x26b0380a68b440000, 0x1acb2300a68b440000, 0x1a096b80a68b440000, 0x17612560a88b440000, 0x105d6060a88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 161], checked_leaf (checkRow_sound (codes := [0x125c6c01a68b440000, 0x134b4c01a68b440000, 0x2e94881a68b440000, 0x1a414581a68b440000, 0x1a594c01a68b440000, 0x12894581a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 265], checked_leaf (checkRow_sound (codes := [0x2925d2b00a68b440006, 0x4b66b8380a68b440000, 0x59a4b0b02a68b440000, 0x277452500b68b440000, 0x262456880b68b440000, 0x3d7412521d293440000, 0x392e94421d293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290, 273], checked_leaf (checkRow_sound (codes := [0x2b2cd6300a68b440006, 0x6a26b0380a68b440000, 0x6bacb2300a68b440000, 0x2da096b80a68b440001, 0x5d7612560a88b440000, 0x5905d6060a88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 290], checked_children (n := 0) [row453, row454, row455, row456, row457, row458, row459, row460] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 131], checked_leaf (checkRow_sound (codes := [0xe016380d293440000, 0x1a5b8881a68b440000, 0x25b0881a68b440000, 0x17472102a68b440000, 0x14686162d893440000, 0x16085822d693440000, 0x185b2360c293440000, 0x1ac16b10b293440000, 0x12c14ca1b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 133], checked_leaf (checkRow_sound (codes := [0xe016181d293440000, 0x160d4b82a68b440000, 0x1a0b0b82a68b440000, 0x1a416162a68b440000, 0x1640c182a68b440000, 0x14686560d893440000, 0x16031d225693440000, 0x185b2161c293440000, 0x12896162b293440000, 0x16c00332b293440000, 0x16c02322b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 137], checked_leaf (checkRow_sound (codes := [0xe0159825293440000, 0x1a5b8380a68b440000, 0x2cb0862268b440000, 0x17472500a68b440000, 0x24b5880a68b440000, 0x17085d224693440000, 0x185b19624293440000, 0x1ac16911b293440000, 0x2ca2831b293440000, 0x12880c15b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 138], checked_leaf (checkRow_sound (codes := [0x14494b80d693440000, 0x1608c520d693440000, 0x12c14ca1b293440000, 0x16c02521b293440000, 0x2e808b1b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 145], checked_leaf (checkRow_sound (codes := [0xe5b0380e293440000, 0x25b0380a68b440000, 0x2cb2060a68b440000, 0x2c94380a68b440000, 0x2d92060b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 161], checked_leaf (checkRow_sound (codes := [0x16530581a68b440000, 0x12cd4c01a68b440000, 0x24b4881a68b440000, 0x170d0581a68b440000, 0x2cb4881a68b440000, 0x12cd4c01a68b440000, 0x160d4d81a68b440000, 0x10598581a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 162], checked_leaf (checkRow_sound (codes := [0x165c4581a68b440000, 0x2584581a68b440000, 0x17490d01a68b440000, 0x24b4881a68b440000, 0x12894d623293440000, 0x1ac073a23293440000, 0x16c01d223293440000, 0x1a880d623293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 259], checked_leaf (checkRow_sound (codes := [0x3ce016380d293440000, 0x2ba5b8881a68b440000, 0x2a25b0881a68b440000, 0x277472102a68b440000, 0x3d4586162e893440000, 0x596087021d693440000, 0x6b85b2360c293440000, 0x39ac16b10b293440000, 0x632c14ba23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292, 273], checked_leaf (checkRow_sound (codes := [0x1ce5b0380e293440000, 0x2a25b0380a68b440000, 0x2a2cb2060a68b440000, 0x2a2c94380a68b440000, 0x1a2d92060b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 292], checked_children (n := 0) [row443, row444, row445, row446, row447, row448, row449, row450, row451] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 131], checked_leaf (checkRow_sound (codes := [0x1a91a581b293440000, 0x12816380b293440000, 0x1a5b2300b293440000, 0x1a5b0c01b293440000, 0x1b4a44a1b293440000, 0x185b0881b293440000, 0x186b2880b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 133], checked_leaf (checkRow_sound (codes := [0x175a2181b293440000, 0x105a2181b293440000, 0x1a5b2101b293440000, 0x16884581b293440000, 0x1a510421b293440000, 0x12836881b293440000, 0x160b2021b293440000, 0x1aca6501b293440000, 0x184b6981b293440000, 0x174a2981b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 137], checked_leaf (checkRow_sound (codes := [0x16e159823293440000, 0x128159823293440000, 0x1a5b19023293440000, 0x1a5b0b023293440000, 0x34b08a23293440000, 0x12e5690232a3440000, 0x1a5103223293440000, 0x2c36b123293440000, 0x144a03323293440000, 0x1a5a0b123293440000, 0x162c291232ab440000, 0x1ae928223293440000, 0x1b090da23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 138], checked_leaf (checkRow_sound (codes := [0x2532b163293440000, 0x160b03223293440000, 0x35a6b823293440000, 0x35ba9823293440000, 0x1ae028323293440000, 0x1b0b4d823293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 145], checked_leaf (checkRow_sound (codes := [0x175b0380b293440000, 0x135b0380b293440000, 0x1a5b2300b293440000, 0x3596880b293440000, 0x12ea2b80b293440000, 0x166b2300b293440000, 0x185b0380b293440000, 0x184b6b80b293440000, 0x104ba880b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 161], checked_leaf (checkRow_sound (codes := [0x175358123293440000, 0x2ca19123293440000, 0x2eb2b223893440000, 0x6943323293440000, 0x160b03223293440000, 0x1a550b023a8b440000, 0x145843223893440000, 0x14532b223893440000, 0x28dac063893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 162], checked_leaf (checkRow_sound (codes := [0x12dd19023293440000, 0x1acb19023293440000, 0x16632b023293440000, 0x1b522b823293440000, 0x1a5023223293440000, 0x128b43223293440000, 0x1a5363023293440000, 0x13580ba23293440000, 0x17582c223293440000, 0x1b4a0ca23293440000, 0x1a614d123293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 164], checked_leaf (checkRow_sound (codes := [0x2d819123293440000, 0x2dd59123293440000, 0x16832b123293440000, 0x1b0363163293440000, 0x1a8a23223293440000, 0x185981a23293440000, 0x185b4b823293440000, 0x17514b823293440000, 0x1b086ca23293440000, 0x186a0d823293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296, 259], checked_leaf (checkRow_sound (codes := [0x3d75a2380b293440000, 0x3d05a2380b293440000, 0x3ba5b2300b293440000, 0x67b4944a0b293440000, 0x67b4b04a0b293440000, 0x6786b2880b293440000, 0x6786b2880b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524, 296], checked_children (n := 0) [row433, row434, row435, row436, row437, row438, row439, row440, row441] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577, 524], checked_children (n := 1) [row432, row442, row452, row461, row468, row473, row477, row480, row482] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [row431, row483, row500, row532, row543, row545, row552, row554] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 261], checked_children (n := 1) [row428] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 265], checked_children (n := 1) [row425, row426] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266, 261], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 266], checked_children (n := 1) [row420, row421, row422, row423] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 268], checked_children (n := 1) [row415, row416, row417, row418] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 273], checked_children (n := 1) [row409, row410, row411, row412, row413] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 274], checked_children (n := 1) [row407] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 276], checked_children (n := 1) [row404, row405] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 138, 133], checked_leaf (checkRow_sound (codes := [0x12eb0a02368b440000, 0x118b0ea2348b440000, 0x10414aa2368b440000, 0x1a3160a2348b440000, 0x1a5b2902348b440000, 0x10316982348b440000, 0x1a5b0d02348b440000, 0x1a5881a2368b440000, 0x128a0a12368b440000, 0x13596902348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 138], checked_children (n := 0) [row399] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266, 131], checked_leaf (checkRow_sound (codes := [0x175c0b82348b440000, 0x17594b02348b440000, 0x175c0b82348b440000, 0x1309a8a2348b440000, 0x128d6912348b440000, 0x12514ba2348b440000, 0x12b141a2348b440000, 0x1a3941a2348b440000, 0x10616916348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266, 133], checked_leaf (checkRow_sound (codes := [0x175c0c81b48b440000, 0x17594c01b48b440000, 0x175c0c81b48b440000, 0x17416881b48b440000, 0x1a5b2901b48b440000, 0x175c0c81b48b440000, 0x35b0d81b48b440000, 0x1a516881b48b440000, 0x1ad06c81b48b440000, 0x174b2101b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266, 137], checked_leaf (checkRow_sound (codes := [0x1ac96300b48b440000, 0x14512b80b48b440000, 0x1a0963a0b48b440000, 0x2562580b48b440000, 0x1a516b80b48b440000, 0x16c11d80b48b440000, 0x16310580b48b440000, 0x16680580b48b440000, 0x174b2300b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266, 140], checked_leaf (checkRow_sound (codes := [0x17285d02388b440000, 0x175a5c02348b440000, 0x128b84a2348b440000, 0x1ab14582348b440000, 0x2cd0b16348b440000, 0x14514b82348b440000, 0x10562912348b440000, 0x2e90ba2348b440000, 0x14310d12348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266, 145], checked_leaf (checkRow_sound (codes := [0x175c1c80b48b440000, 0x17595c00b48b440000, 0x175c1c80b48b440000, 0x170ba380b48b440000, 0x173a2680b48b440000, 0x1adb2300b48b440000, 0x1a862c80b48b440000, 0x2e96880b48b440000, 0x1ad15c80b48b440000, 0x1a3944a0b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 266], checked_children (n := 0) [row389, row390, row391, row392, row393] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268, 131], checked_leaf (checkRow_sound (codes := [0x17598881b48b440000, 0x145a0c81b48b440000, 0x1a0b21a1b48b440000, 0x13094ca1b48b440000, 0x175b0c01b48b440000, 0x144a0d81b48b440000, 0x170d0581b48b440000, 0x14584581b48b440000, 0x2596981b48b440000, 0x1a4b01a1b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268, 133], checked_leaf (checkRow_sound (codes := [0x175a4312348b440000, 0x17518b12348b440000, 0x128ae912348b440000, 0x13094ba2348b440000, 0x175b0b02348b440000, 0x185a0b82348b440000, 0x135184a2348b440000, 0x1a396902348b440000, 0x10516982348b440000, 0x1b514d82348b440000, 0x185a4382348b440000, 0x164601a2348b440000, 0x1a476902348b440000, 0x1a612916348b440000, 0x100b2916348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268, 137], checked_leaf (checkRow_sound (codes := [0x1ae94380b48b440000, 0x145a2380b48b440000, 0x17472500b48b440000, 0x2cae880b48b440000, 0x1a396c00b48b440000, 0x10516c80b48b440000, 0x1ad16680b48b440000, 0x1a8aec80b48b440000, 0x17512b80b48b440000, 0x12d60580b48b440000, 0x2596b80b48b440000, 0x1a4b03a0b48b440000, 0x16414580b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268, 138], checked_leaf (checkRow_sound (codes := [0x16e06b82348b440000, 0x166a6b02348b440000, 0x128b83a2348b440000, 0x135184a2348b440000, 0x173b0d02348b440000, 0x14410da2348b440000, 0x1a8ae982348b440000, 0x2d70d12348b440000, 0x2cb0ba2348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268, 145], checked_leaf (checkRow_sound (codes := [0x175b0380b48b440000, 0x175b0380b48b440000, 0x130963a0b48b440000, 0x175b2300b48b440000, 0x144a2b80b48b440000, 0x183d2ca0b48b440000, 0x18616580b48b440000, 0x1b516c80b48b440000, 0x14582b80b48b440000, 0x1a476c00b48b440000, 0x1ae94580b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289, 268], checked_children (n := 0) [row383, row384, row385, row386, row387] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 289], checked_children (n := 1) [row382, row388, row394, row395, row396, row397, row398, row400, row401, row402] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x12e8cd02348b440000, 0x186b42a2388b440000, 0x104ccda2348b440000, 0x130d63a2348b440000, 0x1a58e902348b440000, 0x103161a2348b440000, 0x1a58cd02348b440000, 0x23a21a2348b440000, 0x136a0aa2388b440000, 0x1a5819a2348b440000, 0x130b4aa2388b440000, 0x13595902348b440000, 0x123146a2348b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 138], checked_children (n := 0) [row377] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 161, 138], checked_leaf (checkRow_sound (codes := [0x1a405da1c48b440000, 0x1a405da1c48b440000, 0x1a8906a1c48b440000, 0x1a89a3a1c48b440000, 0x1ac94b01c48b440000, 0x16686b01c48b440000, 0x25621a1c48b440000, 0x160621a1c48b440000, 0x1ac80ba1c48b440000, 0x34b88a1c48b440000, 0x1a5988a1c48b440000, 0x17494b01c48b440000, 0x146126a1c48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 161, 140], checked_leaf (checkRow_sound (codes := [0x16dc4481a68b440000, 0x135b4c01a68b440000, 0x2cb4881a68b440000, 0x1b0a6c81a68b440000, 0x1a8c2581a68b440000, 0x1741ad81a68b440000, 0x1a4b4c01a68b440000, 0x1a8b6181a68b440000, 0x12d00d81a68b440000, 0x1a4b4c01a68b440000, 0x130a2d81a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 161], checked_children (n := 0) [row370, row371] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0xedb8480b48b440000, 0xf4b6c00b48b440000, 0x146c2580b48b440000, 0x15c16880b48b440000, 0x1a5aec00b48b440000, 0x14512b80b48b440000, 0x1a8aec80b48b440000, 0x11da0580b48b440000, 0x1688e580b48b440000, 0x1748ec00b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x1ad14c81b48b440000, 0x14590581b48b440000, 0x1ad14c81b48b440000, 0x1a0bad81b48b440000, 0x1ac92901b48b440000, 0x14512981b48b440000, 0x16690d01b48b440000, 0x2d82981b48b440000, 0x2cb4881b48b440000, 0x1a5a2981b48b440000, 0x16890d81b48b440000, 0x17496101b48b440000, 0x16414581b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0xf5c2c80b48b440000, 0x185c2c80b48b440000, 0x170b3580b48b440000, 0x1ad0ec80b48b440000, 0x1ad0ec80b48b440000, 0x170aec80b48b440000, 0x12eaec00b48b440000, 0x2d82b80b48b440000, 0x2cae880b48b440000, 0x19c96c00b48b440000, 0x135a0580b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0xe4c6a023a8b440000, 0xf590d02348b440000, 0x174c0d82348b440000, 0x185906a2348b440000, 0x1a874e12348b440000, 0x16501d12348b440000, 0x18060db2348b440000, 0x1ac72902348b440000, 0x104159a2348b440000, 0x1ad74c02348b440000, 0x2ea1982348b440000, 0x160d0d62648b440000, 0x1351a962448b440000, 0x16870d82348b440000, 0x19ca04a2348b440000, 0x1a014176448b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 261], checked_children (n := 0) [row365, row366, row367, row368] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x12c9ab01168b440000, 0x17592301168b440000, 0x14480e82b48b440000, 0x160b2662948b440000, 0x17472302948b440000, 0x1ad82381168b440000, 0x1688e312948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x1ad94281968b440000, 0x17592201968b440000, 0x1ac94281968b440000, 0x15c16881948b440000, 0x1acad401988b440000, 0x14512b81948b440000, 0x1a8aec81948b440000, 0x135a0281968b440000, 0x1ad82281968b440000, 0x174b2201968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 138], checked_leaf (checkRow_sound (codes := [0x1a5b6301948b440000, 0x14512b81948b440000, 0x1a8ae581948b440000, 0x1a812c61948b440000, 0x2ca2b81948b440000, 0x1a5a2b81948b440000, 0x16891d81948b440000, 0x16c01d81948b440000, 0x17496301948b440000, 0x105b2c0d948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x174d4281968b440000, 0x134b2b01948b440000, 0x1a4b03a1948b440000, 0x17491d01948b440000, 0x2cb5881948b440000, 0x1a4aec01948b440000, 0x14616581948b440000, 0x1a012d81948b440000, 0x1a8b6381948b440000, 0x12d01d81948b440000, 0x1b4a2d81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x175b8480b48b440000, 0x35b8480b48b440000, 0x1a4b6c00b48b440000, 0x1a096cc0b48b440000, 0x1a596c00b48b440000, 0x1b016c80b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 146], checked_leaf (checkRow_sound (codes := [0x134c6a023a8b440000, 0xf591d02148b440000, 0x14407582348b440000, 0x160b3562148b440000, 0x17396302148b440000, 0x1a56ab021a8b440000, 0x10415ba2148b440000, 0x1ad74b02448b440000, 0x2ea1962448b440000, 0x2581ba2148b440000, 0x128b6362148b440000, 0x160b630e148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 148], checked_leaf (checkRow_sound (codes := [0xf5b5c02148b440000, 0x14087512348b440000, 0x17518d12348b440000, 0x158b6312148b440000, 0x16515b12148b440000, 0x170b8d12348b440000, 0x144c2912348b440000, 0x14592b62148b440000, 0x17591302168b440000, 0x144b5c0e148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x16495e01168b440000, 0x14485e81568b440000, 0x17472501948b440000, 0x2cae881168b440000, 0x1a58eb011a8b440000, 0x1ad8ce01c48b440000, 0x2ca2b81948b440000, 0x135a0381168b440000, 0x1688e511948b440000, 0x184b2315168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 265], checked_children (n := 0) [row356, row357, row358, row359, row360, row361, row362, row363] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x16dd0380b48b440000, 0x2cb4380b48b440000, 0x12eb6300b48b440000, 0x134b6300b48b440000, 0x1ada2380b48b440000, 0x1868eca0b48b440000, 0x17612d80b48b440000, 0x1b016580b48b440000, 0x16502b80b48b440000, 0x1a4b5c00b48b440000, 0x1b582d80b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x135a6302348b440000, 0x3584562448b440000, 0x16098d62548b440000, 0x173b0b02448b440000, 0x18566e12348b440000, 0x135c2316348b440000, 0x18014bb2348b440000, 0x1440dd12548b440000, 0x17394b02448b440000, 0x1040cba2548b440000, 0x1b0acba2448b440000, 0x1700cd62448b440000, 0x26959a2348b440000, 0x14687562448b440000, 0x170d0d62448b440000, 0x34ba6a2348b440000, 0x16ec250e448b440000, 0x1a802176448b440000, 0x16062c62548b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x16dc4481b48b440000, 0x135b4c01b48b440000, 0x2cb4881b48b440000, 0x1b0a6c81b48b440000, 0x1a8c2581b48b440000, 0x1741ad81b48b440000, 0x1a4b4c01b48b440000, 0x1a8b6181b48b440000, 0x12d00d81b48b440000, 0x1a4b4c01b48b440000, 0x130a2d81b48b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 268], checked_children (n := 0) [row352, row353, row354] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 131], checked_leaf (checkRow_sound (codes := [0x1ad95881168b440000, 0x2c95881168b440000, 0x34b6061188b440000, 0x1ad92301168b440000, 0x17412061168b440000, 0x1740f382948b440000, 0x1740f382948b440000, 0x12d90362948b440000, 0x1609a662948b440000, 0x1609a561168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 133], checked_leaf (checkRow_sound (codes := [0x1ada2281968b440000, 0x14482a81968b440000, 0x184b6a81968b440000, 0x1a4162a1968b440000, 0x1ae15481968b440000, 0x170aec81948b440000, 0x1acad401988b440000, 0x2d82b81948b440000, 0x2cae881948b440000, 0x19cb2501948b440000, 0x12dc0581948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 137], checked_leaf (checkRow_sound (codes := [0x1ad94281968b440000, 0x2c94281968b440000, 0x1ad92201968b440000, 0x1a0954a1968b440000, 0x1a595401968b440000, 0x1b016c81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 138], checked_leaf (checkRow_sound (codes := [0x1ad15c81948b440000, 0x1ad15c81948b440000, 0x12d94461948b440000, 0x170ae581948b440000, 0x12eb6301948b440000, 0x2d82b81948b440000, 0x2ea2461948b440000, 0x128a2b81948b440000, 0x2cb5881948b440000, 0x2cb5881948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 140], checked_leaf (checkRow_sound (codes := [0x16dd0381948b440000, 0x2cb4381948b440000, 0x12eb6301948b440000, 0x1b596301948b440000, 0x1ada2381948b440000, 0x1868eca1948b440000, 0x17612d81948b440000, 0x1b016581948b440000, 0x16502b81948b440000, 0x1a4b5c01948b440000, 0x1b582d81948b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x1a48c5a1168b440000, 0x2c8c581168b440000, 0x17412561168b440000, 0x1340e5a1948b440000, 0x1340e5a1948b440000, 0x1a08eca1948b440000, 0x1ad8e601948b440000, 0x168c2381948b440000, 0x1609a262968b440000, 0x17413562148b440000, 0x16c80562148b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290, 273], checked_children (n := 0) [row345, row346, row347, row348, row349, row350] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 290], checked_children (n := 1) [row344, row351, row355, row364, row369, row372, row373, row374, row375, row376, row378, row379, row380] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 161, 138], checked_leaf (checkRow_sound (codes := [0x174a6c01a68b440000, 0x175d0581a68b440000, 0x1a894581a68b440000, 0x100b4c81a68b440000, 0x2512981a68b440000, 0x1a816181a68b440000, 0x16080d81a68b440000, 0x1a4a0ca1a68b440000, 0x130b2d81a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 161, 140], checked_leaf (checkRow_sound (codes := [0x174a4382268b440000, 0x1acb0b02268b440000, 0x2e908a2268b440000, 0x145c6b82268b440000, 0x13406ba2268b440000, 0x12dc1ca2268b440000, 0x1a8a1d82268b440000, 0x2dc5812268b440000, 0x128a5d12268b440000, 0x10515912268b440000, 0x1ad10b12268b440000, 0x2db0862268b440000, 0x12cc0ba2268b440000, 0x12e988a2268b440000, 0x146a2462268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 161], checked_children (n := 0) [row333, row334] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 162, 137], checked_leaf (checkRow_sound (codes := [0x17492b00a68b440000, 0x1a592b00a68b440000, 0x2d97080a68b440000, 0x14095d80a68b440000, 0x2c15d80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 162, 145], checked_leaf (checkRow_sound (codes := [0x25b4380a68b440000, 0x128b4380a68b440000, 0x2c15d80a68b440000, 0x12815d80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 162], checked_children (n := 0) [row330, row331] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 259, 137], checked_leaf (checkRow_sound (codes := [0x14480d81a68b440000, 0x1b4b2500a68b440000, 0x1a6b20a0a68b440000, 0x1608c580a68b440000, 0x16016580a68b440000, 0x165d2c00a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 259, 145], checked_leaf (checkRow_sound (codes := [0x14481d80a68b440000, 0x35b2880a68b440000, 0x1a896880a68b440000, 0x185aec80a68b440000, 0x1aea2c80a68b440000, 0x258e880a68b440000, 0x1ac8ec00a68b440000, 0x12894580a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0x12eb4c02268b440000, 0x35b0862288b440000, 0x1745a102568b440000, 0x2d71162588b440000, 0x12815c16268b440000, 0x14500b72288b440000, 0x174c1c16268b440000, 0x12814ca2268b440000, 0x35d5d82268b440000, 0x165ba102268b440000, 0x2d1290e288b440000, 0x145c1d12268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 259], checked_children (n := 0) [row326, row327, row328] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x1748a881968b440000, 0x17452501968b440000, 0x1a5b2201968b440000, 0x1a8b0281968b440000, 0x16016581168b440000, 0x1a6b02a1968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0x16ea8382168b440000, 0x12eb2a02168b440000, 0x1a5d2842168b440000, 0x13516a12168b440000, 0x100ad582168b440000, 0x100aa3a2168b440000, 0x26115a2168b440000, 0x12812aa2168b440000, 0x13512a16168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x100aac81968b440000, 0x1408ad81968b440000, 0x2512a81968b440000, 0x16082a81968b440000, 0x16882409968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 140], checked_leaf (checkRow_sound (codes := [0x17454382168b440000, 0x17292b02168b440000, 0x2dd6042168b440000, 0x12eb1302168b440000, 0x2dd5082168b440000, 0x2d6a016168b440000, 0x2d41896168b440000, 0x12ea8512168b440000, 0x10515a12168b440000, 0x1ad11312168b440000, 0x144a2a12168b440000, 0x12cc32a2168b440000, 0x12e990a2168b440000, 0x16811c0a168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 145], checked_leaf (checkRow_sound (codes := [0x16ea8312168b440000, 0x185c2852168b440000, 0x1408d5a2168b440000, 0x2e15582168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 146], checked_leaf (checkRow_sound (codes := [0x12eb6202168b440000, 0x17090e42568b440000, 0x17456302168b440000, 0x100a9ca2168b440000, 0x1a0aab62188b440000, 0x2c15aa2168b440000, 0x128162a2168b440000, 0x174b1302168b440000, 0x16881c0a168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 148], checked_leaf (checkRow_sound (codes := [0x17694212168b440000, 0x132b2b02168b440000, 0x25d2842168b440000, 0x17091516168b440000, 0x256a812168b440000, 0x16055d12168b440000, 0x1850a89a168b440000, 0x140b2a82168b440000, 0x170b1512168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x17494381168b440000, 0x1a5b2301168b440000, 0x3596881168b440000, 0x100aec81168b440000, 0x2e16581168b440000, 0x2512b81168b440000, 0x1a8b0381168b440000, 0x1a6b03a1168b440000, 0x17094581168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x17492b01168b440000, 0x1a592b01168b440000, 0x2d97081168b440000, 0x14095d81168b440000, 0x2c15d81168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 265], checked_children (n := 0) [row316, row317, row318, row319, row320, row321, row322, row323, row324] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x180ab4a0c68b440000, 0x1ae0ad80c68b440000, 0x1b0aad80c68b440000, 0x1a8a1380c68b440000, 0x105d44a8c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x1b5aa300c68b440000, 0x136b4440c68b440000, 0x180a9ca0c68b440000, 0x360aca0c68b440000, 0x1b00aca0c68b440000, 0x1a8a22a0c68b440000, 0x1acb1300c68b440000, 0x3582c08c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266, 146], checked_leaf (checkRow_sound (codes := [0x16809d12388b440000, 0x2d00b52388b440000, 0x14509d12388b440000, 0x100a8ba2388b440000, 0x2508ba2388b440000, 0x25099a2388b440000, 0x160099a2388b440000, 0x36d62a2388b440000, 0x1ae162a2388b440000, 0x160a290a388b440000, 0x25a290a388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x1b5a6301468b440000, 0x175a83c2468b440000, 0x130b84a1468b440000, 0x180b8ca1468b440000, 0x1b0aa982c68b440000, 0x1b00a9a2468b440000, 0x1a8a0b81468b440000, 0x1acb0b01468b440000, 0x106daca1468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 266], checked_children (n := 0) [row311, row312, row313, row314] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 131], checked_leaf (checkRow_sound (codes := [0x14481d81168b440000, 0x2556881968b440000, 0x1a896881168b440000, 0x105994a1968b440000, 0x175a1481968b440000, 0x258e881168b440000, 0x1758c282968b440000, 0x12894581168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 133], checked_leaf (checkRow_sound (codes := [0x16809d12168b440000, 0x10556b12168b440000, 0x12d00352168b440000, 0x105993a2168b440000, 0x175a1382168b440000, 0x160b6342168b440000, 0x13515382168b440000, 0x1b0b5382168b440000, 0x250a3a2168b440000, 0x1050ea12168b440000, 0x16510262168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 137], checked_leaf (checkRow_sound (codes := [0x14482a81968b440000, 0x2d92041968b440000, 0x18095581968b440000, 0x2c15581968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 138], checked_leaf (checkRow_sound (codes := [0x1059a2a1968b440000, 0x160b6441968b440000, 0x1350ac81968b440000, 0x2c0ad81968b440000, 0x1a816281968b440000, 0x2594281968b440000, 0x1ac96201968b440000, 0x2ca2409968b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 140], checked_leaf (checkRow_sound (codes := [0x1440ea82168b440000, 0x2a903a2168b440000, 0x2d91842168b440000, 0x145cab82168b440000, 0x1340aba2168b440000, 0x12895d42168b440000, 0x2dc9812168b440000, 0x128a9d12168b440000, 0x12855d12168b440000, 0x14072a12168b440000, 0x2db1062168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 161], checked_leaf (checkRow_sound (codes := [0x16c8c581168b440000, 0x1a896b81168b440000, 0x1059a3a1168b440000, 0x175a2381168b440000, 0x13515c81168b440000, 0x2c15d81168b440000, 0x1a816381168b440000, 0x1a496b01168b440000, 0x16510461168b440000, 0x12894381168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273, 162], checked_leaf (checkRow_sound (codes := [0x25b4381168b440000, 0x128b4381168b440000, 0x2c15d81168b440000, 0x12815d81168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292, 273], checked_children (n := 0) [row303, row304, row305, row306, row307, row308, row309] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 292], checked_children (n := 1) [row302, row310, row315, row325, row329, row332, row335, row336, row337, row338, row339, row340, row341, row342] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 138, 133], checked_leaf (checkRow_sound (codes := [0x16e14a81c68b440000, 0x1a5b0a01c68b440000, 0x35b8281c68b440000, 0x144b4141c68b440000, 0x1a0b82a1c68b440000, 0x172b6101c68b440000, 0x1660a1a1c68b440000, 0x1b0aa981c68b440000, 0x2d12951c68b440000, 0x2d52911c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 138], checked_children (n := 0) [row297] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x12eb0b01468b440000, 0x2ca0b81468b440000, 0x1aa90b02c68b440000, 0x1aa90d01c68b440000, 0x12eb1101c68b440000, 0x130b0ba1468b440000, 0x1acb0b01468b440000, 0x3442d81c68b440000, 0x134429a1c68b440000, 0x18442ca1c68b440000, 0x1ad10d11468b440000, 0x1ad11111c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 140], checked_children (n := 0) [row295] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 161, 138], checked_leaf (checkRow_sound (codes := [0x1ae06b82268b440000, 0x1a5a5e02268b440000, 0x145b8382268b440000, 0x1a0b83a2268b440000, 0x1aeb0b02268b440000, 0x16610ba2268b440000, 0x2d1a982268b440000, 0x130da9a2268b440000, 0x2eb0b12268b440000, 0x146b0b12268b440000, 0x26b0ba2268b440000, 0x34b0ba2268b440000, 0x1809aca2268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 161, 140], checked_leaf (checkRow_sound (codes := [0x1adc5c02268b440000, 0x1ac34382268b440000, 0x1acb0b02268b440000, 0x185b4b82268b440000, 0x130a73a2268b440000, 0x1aca5e02268b440000, 0x104c2ba2268b440000, 0x1a8c2b82268b440000, 0x16e14b12268b440000, 0x14600bb2268b440000, 0x12dd4112268b440000, 0x17500b82268b440000, 0x17590b02268b440000, 0x1ad10b12268b440000, 0x168d0b12268b440000, 0x185c24a2268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 161], checked_children (n := 0) [row289, row290] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x16dc0c81a68b440000, 0x1a5b4c01a68b440000, 0x160b4181a68b440000, 0x1b0b4c81a68b440000, 0x35c2581a68b440000, 0x1859ad81a68b440000, 0x1a4b2901a68b440000, 0x1b0b6181a68b440000, 0x12d02981a68b440000, 0x1a4b6101a68b440000, 0x1ac02d81a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162, 137], checked_leaf (checkRow_sound (codes := [0x174d4380a68b440000, 0x1ac91d00a68b440000, 0x134b03a0a68b440000, 0x1a592b00a68b440000, 0x160b4380a68b440000, 0x1ad96300a68b440000, 0x1b0b6380a68b440000, 0x2612d80a68b440000, 0x1b0b6580a68b440000, 0x12d02b80a68b440000, 0x1b582d80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162, 140], checked_leaf (checkRow_sound (codes := [0x1ac85d02268b440000, 0x1ac86b02268b440000, 0x1acb0b02268b440000, 0x1a8a0b82268b440000, 0x13586b02268b440000, 0x3416b82268b440000, 0x13414ba2268b440000, 0x184163a2268b440000, 0x185d6b82268b440000, 0x1a594b02268b440000, 0x16ea0b12268b440000, 0x135c0d12268b440000, 0x1b582116268b440000, 0x1a814b82268b440000, 0x17494b02268b440000, 0x170d2316268b440000, 0x1b516982268b440000, 0x1b5121a2268b440000, 0x1469b4a2268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162, 145], checked_leaf (checkRow_sound (codes := [0x16dd0380a68b440000, 0x1a5b6300a68b440000, 0x128b4380a68b440000, 0x134b2b00a68b440000, 0x175a2380a68b440000, 0x186b6380a68b440000, 0x3616580a68b440000, 0x1b0b2d80a68b440000, 0x16502b80a68b440000, 0x1a4b6300a68b440000, 0x1b4a2d80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 162], checked_children (n := 0) [row284, row285, row286, row287] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164, 131], checked_leaf (checkRow_sound (codes := [0x140b0b11468b440000, 0x14690b15468b440000, 0x16e91101c68b440000, 0x2a92915c68b440000, 0x146b4b11468b440000, 0x140d2b11468b440000, 0x1ad50511c68b440000, 0x185811a1c68b440000, 0x1ad91101c68b440000, 0x1b5504a1c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164, 137], checked_leaf (checkRow_sound (codes := [0x140b1a10c68b440000, 0x14691a14c68b440000, 0x28c2350c68b440000, 0x16e91300c68b440000, 0x2842b94c68b440000, 0x1a88a314c68b440000, 0x12e50314c68b440000, 0x165d0214c68b440000, 0x185813a0c68b440000, 0x175b0408c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164, 138], checked_leaf (checkRow_sound (codes := [0x174a5a02c68b440000, 0x18052b12c68b440000, 0x2810b52c68b440000, 0x180503b2c68b440000, 0x1a8cab12c68b440000, 0x1b054b12c68b440000, 0x1a858b12c68b440000, 0x20d11a2c68b440000, 0x1b542912c68b440000, 0x18408ba2c68b440000, 0x1aca8b02c68b440000, 0x1b052316c68b440000, 0x1a0c01aac68b440000, 0x251290ac68b440000, 0x1a5c2a12c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164, 145], checked_leaf (checkRow_sound (codes := [0x140d5a10c68b440000, 0x2882354c68b440000, 0x2a92b14c68b440000, 0x146b5a10c68b440000, 0x2812b50c68b440000, 0x2eaa018c68b440000, 0x2553614c68b440000, 0x1ad91300c68b440000, 0x1a8a1380c68b440000, 0x2512d08c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 164], checked_children (n := 0) [row279, row280, row281, row282] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 133], checked_leaf (checkRow_sound (codes := [0x17594181a68b440000, 0x14482981a68b440000, 0x1acb2101a68b440000, 0x130961a1a68b440000, 0x17496101a68b440000, 0x35b8481a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 137], checked_leaf (checkRow_sound (codes := [0x17594380a68b440000, 0x2c94380a68b440000, 0x1acb2300a68b440000, 0x1a6960a0a68b440000, 0x1a6b20a0a68b440000, 0x1b0b0580a68b440000, 0x1b0b0580a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 140], checked_leaf (checkRow_sound (codes := [0x12dd0b02268b440000, 0x2ca0b82268b440000, 0x1ad90b02268b440000, 0x1ad90d02268b440000, 0x12eb5102468b440000, 0x130b0ba2268b440000, 0x1acb0b02268b440000, 0x2cc2b82268b440000, 0x134c29a2268b440000, 0x18442ca2668b440000, 0x1ad10d12268b440000, 0x16e11112568b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 145], checked_leaf (checkRow_sound (codes := [0x175a2380a68b440000, 0x185a2380a68b440000, 0x1a596c00a68b440000, 0x1a896880a68b440000, 0x130963a0a68b440000, 0x17496300a68b440000, 0x175b8480a68b440000, 0x174a0580a68b440000, 0x1a8b0580a68b440000, 0x1ac96c00a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 148], checked_leaf (checkRow_sound (codes := [0x14094b12268b440000, 0x1aab4b02468b440000, 0x16e14e12268b440000, 0x146021b2268b440000, 0x1acd0b02268b440000, 0xc095d122a8b440000, 0x16d83112268b440000, 0x1ad70862288b440000, 0x174c2962288b440000, 0x1ac74562288b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 161], checked_leaf (checkRow_sound (codes := [0x12cb8b02268b440000, 0x16014b12268b440000, 0x1ae16912268b440000, 0x1ac16912268b440000, 0x13094ba2268b440000, 0x17494b02268b440000, 0x184946a2268b440000, 0x135801a2268b440000, 0x1b0b01a2268b440000, 0x1ac96902268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259, 164], checked_leaf (checkRow_sound (codes := [0x140b0b12268b440000, 0x14690b16268b440000, 0x16e91102568b440000, 0x2e92916268b440000, 0x146b4b12268b440000, 0x140d2b12268b440000, 0x1ad50512668b440000, 0x106a11a2468b440000, 0x12eb5102468b440000, 0x1b5d04a2268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 259], checked_children (n := 0) [row271, row272, row273, row274, row275, row276, row277] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 131], checked_leaf (checkRow_sound (codes := [0x16cca901c68b440000, 0x1a808d11c68b440000, 0x1a8ba911468b440000, 0x172b2901c68b440000, 0x35d31a1468b440000, 0x35a84a1c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 137], checked_leaf (checkRow_sound (codes := [0x1b40ab14c68b440000, 0x2ea8380c68b440000, 0x1a8baa10c68b440000, 0x185d2840c68b440000, 0x13516a10c68b440000, 0x13695500c68b440000, 0x12e15580c68b440000, 0x130aa6a0c68b440000, 0x12d80540c68b440000, 0x12e802a0c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 138], checked_leaf (checkRow_sound (codes := [0x1ae08ba2468b440000, 0x2eb4ac2468b440000, 0x35a83a2468b440000, 0x106b4142468b440000, 0x130b82a2468b440000, 0x1aeab102468b440000, 0x1b0ab1a2468b440000, 0x1b0ab1a2468b440000, 0x1a8b4842468b440000, 0x170d90a2468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 140], checked_leaf (checkRow_sound (codes := [0x16654b02c68b440000, 0x18614a82c68b440000, 0x180c0ab2c68b440000, 0x130b7112c68b440000, 0x130581a2c68b440000, 0x19594b02c68b440000, 0x3698aa2c68b440000, 0x35423a2c68b440000, 0x106a2142c68b440000, 0x130c22a2c68b440000, 0x1ae8a902c68b440000, 0x13003196c68b440000, 0x1b05a1a2c68b440000, 0x18594842c68b440000, 0x134011a2c68b440000, 0x1a6b5102c68b440000, 0x1b095116c68b440000, 0x130aa616c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 145], checked_leaf (checkRow_sound (codes := [0x175a8310c68b440000, 0x185a83b0c68b440000, 0x130b6850c68b440000, 0x172b2b00c68b440000, 0x35d32a0c68b440000, 0x106b4440c68b440000, 0x105995c0c68b440000, 0x13519580c68b440000, 0x1a8b2840c68b440000, 0x1acd6a00c68b440000, 0x1b0b2a14c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 146], checked_leaf (checkRow_sound (codes := [0x19cc6a02388b440000, 0x1ac50d023a8b440000, 0x170b3142388b440000, 0x186a8b12568b440000, 0x12809d123a8b440000, 0x16602852568b440000, 0x1ad6a902388b440000, 0x130ab1a2468b440000, 0x17070842388b440000, 0x170b1162588b440000, 0x1b5014a2388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 148], checked_leaf (checkRow_sound (codes := [0x2d40ca2388b440000, 0x1aab4c02388b440000, 0x185b0142388b440000, 0x185711a2388b440000, 0x2e68ca2388b440000, 0x2d41ca2388b440000, 0x14581942388b440000, 0x1ae81aa2388b440000, 0x1686a912388b440000, 0x16855912388b440000, 0x1a8811a2388b440000, 0x1a80b4a2388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 161], checked_leaf (checkRow_sound (codes := [0x16cd4b01468b440000, 0x1a806b11468b440000, 0x13516911468b440000, 0x17510bc1468b440000, 0x185d0ba1468b440000, 0x130b84a1468b440000, 0x1add2901468b440000, 0x12e16981468b440000, 0x12e801a1468b440000, 0x1acd6901468b440000, 0x1b0b2915468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 162], checked_leaf (checkRow_sound (codes := [0x16654b02c68b440000, 0x1a8d4b11468b440000, 0x13515112c68b440000, 0x17594b01468b440000, 0x35a23a1468b440000, 0x106ba6a1468b440000, 0x1ae8a902c68b440000, 0x130b31a1468b440000, 0x12e011a2468b440000, 0x1acd5102c68b440000, 0x135026a1468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261, 164], checked_leaf (checkRow_sound (codes := [0x18046b12c68b440000, 0x182b4b12c68b440000, 0x30a0d52c68b440000, 0x130d5112c68b440000, 0x18688b16c68b440000, 0x18056316c68b440000, 0x13016056c68b440000, 0x130ca616c68b440000, 0x1708a91ac68b440000, 0x13053116c68b440000, 0x1b0811a2c68b440000, 0x1300a6a2c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296, 261], checked_children (n := 0) [row260, row261, row262, row263, row264, row265, row266, row267, row268, row269] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 296], checked_children (n := 1) [row259, row270, row278, row283, row288, row291, row292, row293, row294, row296, row298, row299, row300] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 138, 133], checked_leaf (checkRow_sound (codes := [0x15874a12c88b440000, 0x17410842b88b440000, 0x16115022b8a3440000, 0x17060a12b88b440000, 0x15880a12b88b440000, 0x16054b62c88b440000, 0x1ac14142b88b440000, 0x12e15622b8a3440000, 0x12b04222b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 138], checked_children (n := 0) [row254] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 140, 131], checked_leaf (checkRow_sound (codes := [0x19cb8b01488b440000, 0xe814b81488b440000, 0xf550b02c88b440000, 0x35b0861488b440000, 0x17050d63488b440000, 0x17471102b88b440000, 0x145a436118a3440000, 0x143b0d11388b440000, 0x1680cb11488b440000, 0x1450c171488b440000, 0x1450d911488b440000, 0x16e10b61488b440000, 0x128148ad18a3440000, 0x128070ad18a3440000, 0x12d0e92138a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 140], checked_children (n := 0) [row252] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 161, 138], checked_leaf (checkRow_sound (codes := [0x16114321a8a3440000, 0x160d0d15a88b440000, 0x16805d11a88b440000, 0x14380d11a88b440000, 0x173a0d11a88b440000, 0x168d0d11a88b440000, 0x12d17321a8a3440000, 0x2c74505a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 161, 140], checked_leaf (checkRow_sound (codes := [0x15cc5d02288b440000, 0xe8c5d82288b440000, 0x17470d01a88b440000, 0x23b5820a8a3440000, 0x146a1960a8a3440000, 0x160ac320a8a3440000, 0x16077521a8a3440000, 0x1450ca12388b440000, 0x143a0872288b440000, 0x128181aca8a3440000, 0x12d0032ca8a3440000, 0x128a1d21a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 161], checked_children (n := 0) [row246, row247] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162, 133], checked_leaf (checkRow_sound (codes := [0xe5c6a01c88b440000, 0xf4b4a01c88b440000, 0x174c0d81a88b440000, 0x130a7560a8a3440000, 0x11d04521a8a3440000, 0x158b0b12a88b440000, 0x1610e821a8a3440000, 0x15e16e21a8a3440000, 0x160b0b62a88b440000, 0x15d20521a8a3440000, 0x12d0d621d8a3440000, 0x12916821a8a3440000, 0x12d04321a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162, 137], checked_leaf (checkRow_sound (codes := [0x12cd5a00b88b440000, 0x17591a00b88b440000, 0x14407581a88b440000, 0x160b3560a88b440000, 0x17471d00a88b440000, 0x23a6821a8a3440000, 0x1740d3a0c88b440000, 0x160b2b60a88b440000, 0x128b2b0ca88b440000, 0x2c190acc88b440000, 0x1ac8c6a0a88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162, 140], checked_leaf (checkRow_sound (codes := [0x1a5c5a02388b440000, 0xf585d02288b440000, 0x3584562288b440000, 0x16098d62a88b440000, 0x1748cd01a88b440000, 0x23b5820a8a3440000, 0x14586b11a88b440000, 0x16074320a8a3440000, 0x160af521a8a3440000, 0x16622d21a8a3440000, 0x12d14b21a8a3440000, 0x12d01b20a8a3440000, 0x16c0182ca8a3440000, 0x12822835a8a3440000, 0x128a2b21a8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162, 145], checked_leaf (checkRow_sound (codes := [0x1adac280b88b440000, 0x2cac280b88b440000, 0x34b4260c88b440000, 0x1ad91a00b88b440000, 0x17410260b88b440000, 0x158b2b10a88b440000, 0x158b2b10a88b440000, 0x14616870a88b440000, 0x1ac15560c88b440000, 0x16cc4460a8ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 162], checked_children (n := 0) [row241, row242, row243, row244] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164, 131], checked_leaf (checkRow_sound (codes := [0x14405d81388b440000, 0xf5b0b01488b440000, 0x35b0861488b440000, 0x165d1102b88b440000, 0x2d71162c88b440000, 0x1440cd11388b440000, 0x1440e911388b440000, 0x1750d112b88b440000, 0x16810b61488b440000, 0x16514b2138a3440000, 0x1a8101ad488b440000, 0x2d1290d488b440000, 0x12b0e92158a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164, 137], checked_leaf (checkRow_sound (codes := [0x17454380b88b440000, 0xf5b1a00c88b440000, 0x17090e42b88b440000, 0x165d1300b88b440000, 0x2535022b8a3440000, 0x1440ea10b88b440000, 0x16811a60c88b440000, 0x1a8102acc88b440000, 0x2e013acc88b440000, 0x16882308b88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164, 138], checked_leaf (checkRow_sound (codes := [0x14405a11d88b440000, 0x1440ca11d88b440000, 0x17608d11d88b440000, 0x16608d21d8a3440000, 0x12b0ea20d8a3440000, 0x12821321d8a3440000, 0x2e021a9c88b440000, 0x2c82909d88b440000, 0x2cc1305d8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164, 145], checked_leaf (checkRow_sound (codes := [0x1440ea80b88b440000, 0x35b0260c88b440000, 0x2d91840b88b440000, 0x2d71560c88b440000, 0x1440ea10b88b440000, 0x1750d510b88b440000, 0x14581070b88b440000, 0x2d12a0cc88b440000, 0x2ca2308b88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 164], checked_children (n := 0) [row236, row237, row238, row239] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 168, 131], checked_leaf (checkRow_sound (codes := [0x15cb8b01488b440000, 0x2ca0b81388b440000, 0x1acb0b01388b440000, 0x146d0d61488b440000, 0x165d1102b88b440000, 0x1a870161488b440000, 0x146b2911388b440000, 0x17404e1138ab440000, 0x1440683138ab440000, 0x17106e1138ab440000, 0x16618c2138ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 168, 133], checked_leaf (checkRow_sound (codes := [0x15cd4a01c88b440000, 0x3440b82b88b440000, 0x1a574a01c88b440000, 0x184b4141c88b440000, 0x1a828521c8a3440000, 0x16086840b8ab440000, 0x170c50a0b8a3440000, 0x170d5622b8a3440000, 0x17101036b8a3440000, 0x17101522b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 168], checked_children (n := 0) [row233, row234] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 131], checked_leaf (checkRow_sound (codes := [0x170d716118a3440000, 0x1607696118a3440000, 0x170c191518a3440000, 0x17060d1518a3440000, 0x161c331518a3440000, 0x143c331518a3440000, 0x163c311518a3440000, 0x1707198118ab440000, 0x16521d6118a3440000, 0x12876b2118a3440000, 0x12d61d2118a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 133], checked_leaf (checkRow_sound (codes := [0x170d726098a3440000, 0x1631484298a3440000, 0x1630d0a098a3440000, 0x170c1a1498a3440000, 0x17060a1698a3440000, 0x17071a8098ab440000, 0x1291434298a3440000, 0x128190ac98a3440000, 0x12d0c2a098a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 137], checked_leaf (checkRow_sound (codes := [0x1661714198a3440000, 0x1660d1a198a3440000, 0x170c0a1598a3440000, 0x161c321598a3440000, 0x1630023598a3440000, 0x17070a8198ab440000, 0x1291454198a3440000, 0x12876a2198a3440000, 0x12e0d1a198a3440000, 0x1ac382a198a3440000, 0x2c6052998a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 140], checked_leaf (checkRow_sound (codes := [0x142c731598a3440000, 0x160a454198a3440000, 0x160681a198a3440000, 0x17018a1598a3440000, 0x1660721598a3440000, 0x1600c23598a3440000, 0x12d0ea2198a3440000, 0x12d011a198a3440000, 0x1ac216a198a3440000, 0x2ca282998a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 145], checked_leaf (checkRow_sound (codes := [0x170d6a6098a3440000, 0x1631454098a3440000, 0x16076a6098a3440000, 0x14042b7498a3440000, 0x17062a1498a3440000, 0x160c027498a3440000, 0x1660027498a3440000, 0x1281454c98a3440000, 0x128a056898a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 146], checked_leaf (checkRow_sound (codes := [0x170d8a6298a3440000, 0x1630454298a3440000, 0x16074a6298a3440000, 0x1706ca8218ab440000, 0x16521a6298a3440000, 0x12901d4298a3440000, 0x12875a2298a3440000, 0x12d61a2298a3440000, 0x1287830a98a3440000, 0x2c7810a98a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 148], checked_leaf (checkRow_sound (codes := [0x1460ea1498a3440000, 0x17002a7498a3440000, 0x1600327498a3440000, 0x1601827498a3440000, 0x1438f28098ab440000, 0x1650ea6098a3440000, 0x128a1d4098a3440000, 0x1286b3a098a3440000, 0x12dc13a098a3440000, 0x1acc13a098a3440000, 0x128a286898a3440000, 0x2ca1a1498a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 161], checked_leaf (checkRow_sound (codes := [0x1630c1a118a3440000, 0x16074a6298a3440000, 0x14022b7518a3440000, 0x1606033518a3440000, 0x163c0b1518a3440000, 0x12875a2298a3440000, 0x12e0d9a118a3440000, 0x2ca431518a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 162], checked_leaf (checkRow_sound (codes := [0x170a6e6118a3440000, 0x1630c1a118a3440000, 0x160b4a6198a3440000, 0x1708ca8198ab440000, 0x16522a6198a3440000, 0x28b432d18a3440000, 0x12e199a118a3440000, 0x12d62b2118a3440000, 0x12d0c1a118a3440000, 0x1ac383a118a3440000, 0x2ca431518a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 164], checked_leaf (checkRow_sound (codes := [0x14618a1598a3440000, 0x16001a3598a3440000, 0x16608b1598a3440000, 0x1610ea6298a3440000, 0x12e0ab2198a3440000, 0x128c11a198a3440000, 0x2c02b2998a3440000, 0x2cc290998a3440000, 0x2c2321598a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266, 168], checked_leaf (checkRow_sound (codes := [0x158a454218a3440000, 0x158681a218a3440000, 0x143b4a6218a3440000, 0x14e19a1618a3440000, 0x1460833598a3440000, 0x1710b31598a3440000, 0x1690ea6218a3440000, 0x29c10ae18a3440000, 0x128c282998a3440000, 0x2dc290998a3440000, 0x2d2321598a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 266], checked_children (n := 0) [row221, row222, row223, row224, row225, row226, row227, row228, row229, row230, row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 131], checked_leaf (checkRow_sound (codes := [0x19d46883388b440000, 0x14660d81388b440000, 0x13454d01b88b440000, 0x35b886118a3440000, 0x16670d01388b440000, 0x17471102b88b440000, 0x145a436118a3440000, 0x142ccb1698a3440000, 0x1580cd1518a3440000, 0x1600c87518a3440000, 0x1431931498a3440000, 0x15c19e8098ab440000, 0x128148ad18a3440000, 0x128190ac98a3440000, 0x12b14ba118a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 133], checked_leaf (checkRow_sound (codes := [0x17560a82b88b440000, 0x14660a82b88b440000, 0x13454b02b88b440000, 0x130b8a6298a3440000, 0x1a094142b88b440000, 0x11d0852198a3440000, 0x145a426198a3440000, 0x142ccd1598a3440000, 0x160ac84198a3440000, 0x160ad02198a3440000, 0x160d516298a3440000, 0x1580ca1698a3440000, 0x1630017698a3440000, 0x15e159c298a3440000, 0x163c116298a3440000, 0x12d0102d98a3440000, 0x12d0132198a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 137], checked_leaf (checkRow_sound (codes := [0x1ae74280b88b440000, 0x14662a80b88b440000, 0x13456b00b88b440000, 0x1a4543a0b88b440000, 0x2cd2840b88b440000, 0x17471500b88b440000, 0x23b502198a3440000, 0x1465718198ab440000, 0x1403285198ab440000, 0x1407103198ab440000, 0x1741311598b3440000, 0x1431111998ab440000, 0x15c1b18198ab440000, 0x1ac06a1198ab440000, 0x1ab06a1198ab440000, 0x2b8103198ab440000, 0x16e8142198ab440000, 0x12860c0998ab440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 138], checked_leaf (checkRow_sound (codes := [0x142c5d1598a3440000, 0x160a434198a3440000, 0x160a832198a3440000, 0x15806a1598a3440000, 0x1600427598a3440000, 0x1430b11598a3440000, 0x12b14aa198a3440000, 0x12d0132198a3440000, 0x16c0102d98a3440000, 0x2c608a998a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 145], checked_leaf (checkRow_sound (codes := [0x11dcea0098a3440000, 0x1ae54380b88b440000, 0x128d726098a3440000, 0x1a075aa098a3440000, 0x12b15d4098a3440000, 0x145a1a6098a3440000, 0x142cdd1498a3440000, 0x160ac34098a3440000, 0x160d556098a3440000, 0x1580ea1498a3440000, 0x1600c27498a3440000, 0x1630057498a3440000, 0x128142ac98a3440000, 0x1280157498a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 146], checked_leaf (checkRow_sound (codes := [0x12bc6a02388b440000, 0x13446b02b88b440000, 0x106a2a6098a3440000, 0x1a566a02388b440000, 0x34a6842388b440000, 0x17468d02388b440000, 0x146a1a6098a3440000, 0x14679a1498a3440000, 0x1607434098a3440000, 0x160ab56098a3440000, 0x15c0f28098ab440000, 0x163c156098a3440000, 0x128042ae98a3440000, 0x128182ac98a3440000, 0x12b15aa098a3440000, 0x12ec156098a3440000, 0x2c618a898a3440000, 0x12862a6098a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 148], checked_leaf (checkRow_sound (codes := [0x172c4382b88b440000, 0x132a6b02388b440000, 0x35c426298a3440000, 0x23b8aa2388b440000, 0x25a6842388b440000, 0x23a982298a3440000, 0x1586721a98a3440000, 0x1606721a98a3440000, 0x1430887a98a3440000, 0x158cf18218ab440000, 0x16308d6318a3440000, 0x128c720e98a3440000, 0x1280832e98a3440000, 0x12e09b2298a3440000, 0x2c0982e98a3440000, 0x12e0b16298a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 161], checked_leaf (checkRow_sound (codes := [0x19d34681388b440000, 0x14606b81388b440000, 0x17470d01388b440000, 0x23b582118a3440000, 0x146a196118a3440000, 0x160ac32118a3440000, 0x160b8d6118a3440000, 0x1431991518a3440000, 0x14300d7518a3440000, 0x128181ad18a3440000, 0x12d0032d18a3440000, 0x1286296118a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 162], checked_leaf (checkRow_sound (codes := [0x1ab34681388b440000, 0x134a6b01388b440000, 0x106a296118a3440000, 0x16686b01388b440000, 0x1748cd01388b440000, 0x23b582118a3440000, 0x14665d1518a3440000, 0x1607432118a3440000, 0x160b8d6118a3440000, 0x163c0d6118a3440000, 0x12b05aa298a3440000, 0x12d01b2118a3440000, 0x16c0182d18a3440000, 0x12ea316118a3440000, 0x12860d6118a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 164], checked_leaf (checkRow_sound (codes := [0x1b2a4382b88b440000, 0x17386a02388b440000, 0x36a426298a3440000, 0x2e94842388b440000, 0x2e8caa2388b440000, 0x25a982198a3440000, 0x14066a1598a3440000, 0x140c991598a3440000, 0x16000d7598a3440000, 0x160cf18198ab440000, 0x16608d6198a3440000, 0x128ab10e98a3440000, 0x1280832e98a3440000, 0x128a5aa198a3440000, 0x12809d2198a3440000, 0x2c058a998a3440000, 0x12814a6198a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268, 168], checked_leaf (checkRow_sound (codes := [0x163c6a02388b440000, 0x3306a82b88b440000, 0x1a2a6b02388b440000, 0x17386a02388b440000, 0x2ca6842388b440000, 0x1ab88d02388b440000, 0x1da982218a3440000, 0x1456434218a3440000, 0x1456832218a3440000, 0x146a8d6218a3440000, 0x1406427618a3440000, 0x158c991618a3440000, 0x15800d7618a3440000, 0x15e08d6218a3440000, 0x1680982e18a3440000, 0x1a80a97618a3440000, 0x2b058aa18a3440000, 0x16b18a6218a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321, 268], checked_children (n := 0) [row209, row210, row211, row212, row213, row214, row215, row216, row217, row218, row219] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 321], checked_children (n := 1) [row208, row220, row232, row235, row240, row245, row248, row249, row250, row251, row253, row255, row256, row257] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 140, 131], checked_leaf (checkRow_sound (codes := [0x1756cd01488b440000, 0x17568b02c88b440000, 0x17015b81488b440000, 0x18510b61488b440000, 0x12815961488b440000, 0x1a062d81388b440000, 0x16866511388b440000, 0x15d00d81388b440000, 0x16e60bc1488b440000, 0x17562161488b440000, 0x25b5981388b440000, 0x170a0d11388b440000, 0x128a0ca1388b440000, 0x1ada1981388b440000, 0x2e780b1388b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 140], checked_children (n := 0) [row204] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 161, 140], checked_leaf (checkRow_sound (codes := [0x17566a02388b440000, 0x17565d02288b440000, 0x10505d62288b440000, 0x160c2b81a88b440000, 0x13501ba2288b440000, 0x16832b11a88b440000, 0x3574b12a88b440000, 0x175c0d62288b440000, 0x25b4b81a88b440000, 0x2bb4862288b440000, 0x1ada0b81a88b440000, 0x100b4b0e288b440000, 0x12874076288b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 161], checked_children (n := 0) [row200] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164, 131], checked_leaf (checkRow_sound (codes := [0x16c70e01388b440000, 0x14415d81388b440000, 0x185b4b61488b440000, 0x1a515d81388b440000, 0x16060d81388b440000, 0x16062981388b440000, 0x17561182b88b440000, 0x144a0d11388b440000, 0x17074071588b440000, 0x1aea2981388b440000, 0x128a2981388b440000, 0x2ed408d588b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164, 137], checked_leaf (checkRow_sound (codes := [0x1a0a1380b88b440000, 0x144a2a10b88b440000, 0x1aea1380b88b440000, 0x146b530cc88b440000, 0x16c01888b88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164, 138], checked_leaf (checkRow_sound (codes := [0x1b545d01c88b440000, 0x18519aa1c88b440000, 0x170b8b41c88b440000, 0x1ae41ea1c88b440000, 0x1a8c13a1c88b440000, 0x1a805aa1c88b440000, 0x1a80caa1c88b440000, 0x1adaca01c88b440000, 0x3656e81d88b440000, 0x1aea32a1c88b440000, 0x1a8cb3a1c88b440000, 0x1b0b6909c88b440000, 0x1b5a2909c88b440000, 0x146cb3a1c88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164, 145], checked_leaf (checkRow_sound (codes := [0x16c73200b88b440000, 0x185b5a60c88b440000, 0x12d81e40b88b440000, 0x16062a80b88b440000, 0x17561580b88b440000, 0x16501460b88b440000, 0x128a2a80b88b440000, 0x2c94068d88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 164], checked_children (n := 0) [row195, row196, row197, row198] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 168, 133], checked_leaf (checkRow_sound (codes := [0x17574a01c88b440000, 0x1a568d01c88b440000, 0x3442b82b88b440000, 0x144a1941c88b440000, 0x1a8c1aa1c88b440000, 0x16502142b88b440000, 0x3675115c88b440000, 0x176a1162c88b440000, 0x15c01162c88b440000, 0x15c0807ac88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 168], checked_children (n := 0) [row193] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 193, 140], checked_leaf (checkRow_sound (codes := [0x3302b1d88b440000, 0x18a4295d88b440000, 0x20b0855d88b440000, 0x23a8c15d88b440000, 0x30c8876588b440000, 0x2ca4281d88b440000, 0x35b8a81d88b440000, 0x25aca81d88b440000, 0x2ba8862588b440000, 0x35042b1d88b440000, 0x2ba8072588b440000, 0x10506215d88b440000, 0x18008b95d88b440000, 0x100a8c15d88b440000, 0x1461aa11d88b440000, 0x1408ae11d88b440000, 0x146ca911d88b440000, 0x105a8162588b440000, 0x14402989d88b440000, 0x10562a62588b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322, 193], checked_children (n := 0) [row191] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 322], checked_children (n := 1) [row190, row192, row194, row199, row201, row202, row203, row205, row206] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 261, 131], checked_leaf (checkRow_sound (codes := [0x1abb2881328b440000, 0xc592881328b440000, 0x1758e401328b440000, 0x143d4481328b440000, 0x164a2c61328b440000, 0x16c62c81328b440000, 0x1ad70481328b440000, 0x16502461328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 261], checked_children (n := 0) [row187] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 266, 131], checked_leaf (checkRow_sound (codes := [0x2cae081328b440000, 0x16510461328b440000, 0x16510381328b440000, 0x168b2381328b440000, 0x16580381328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 266, 133], checked_leaf (checkRow_sound (codes := [0x1ac95401b28b440000, 0x14511581b28b440000, 0x14511581b28b440000, 0x1a856c81b28b440000, 0x17494441b28b440000, 0x1a516a81b28b440000, 0x16c16281b28b440000, 0x168b2281b28b440000, 0x16c1a041b28b440000, 0x174b2201b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 266], checked_children (n := 0) [row184, row185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 268, 131], checked_leaf (checkRow_sound (codes := [0x1ae8e881328b440000, 0x145ac481328b440000, 0x13456501b28b440000, 0x1a4560a1b28b440000, 0x17472202b28b440000, 0x1750e581328b440000, 0x1aeb0581328b440000, 0x2596b81328b440000, 0x17416581328b440000, 0x166d2881328b440000, 0x1a4b02a1b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 268, 133], checked_leaf (checkRow_sound (codes := [0x1340ea16328b440000, 0x145ac282328b440000, 0x13572a02328b440000, 0x1a0b2842328b440000, 0x128aea12328b440000, 0x1a395502328b440000, 0x10515582328b440000, 0x1060a5a2328b440000, 0x25d15c2328b440000, 0x1340eaa2328b440000, 0x12d80542328b440000, 0x164602a2328b440000, 0x1b51aa82328b440000, 0x100b2a16328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 268, 138], checked_leaf (checkRow_sound (codes := [0x1abaa502328b440000, 0x1440a5a2328b440000, 0x1460ad82328b440000, 0x1a80aca2328b440000, 0x1a8aea82328b440000, 0x2d12852328b440000, 0x2d71512328b440000, 0x1aea2a82328b440000, 0x2cb1aa2328b440000, 0x1b095416328b440000, 0x105144aa328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 268], checked_children (n := 0) [row180, row181, row182] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273, 131], checked_leaf (checkRow_sound (codes := [0x1abb2881168b440000, 0x15890581168b440000, 0x2b92881168b440000, 0x1ad8e401168b440000, 0x176a2c81168b440000, 0x2eb2881168b440000, 0x1ad16081168b440000, 0x160b6081168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273, 133], checked_leaf (checkRow_sound (codes := [0x12b97202168b440000, 0x15d01512168b440000, 0x12b02a12168b440000, 0x12ba0052168b440000, 0x1a072aa2168b440000, 0x133a2a82168b440000, 0x1a572a02168b440000, 0x1b316a82168b440000, 0x1a8b7282168b440000, 0x1a594042168b440000, 0x128baa12168b440000, 0x135a2042168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273, 138], checked_leaf (checkRow_sound (codes := [0x17075582168b440000, 0x183154a2168b440000, 0x1ac75502168b440000, 0x2ec1582168b440000, 0x35a2052168b440000, 0x25d02a2168b440000, 0x1ad14282168b440000, 0x1ac16542168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273, 140], checked_leaf (checkRow_sound (codes := [0x15c9aa02168b440000, 0x15882a82168b440000, 0x1ad52502168b440000, 0x2bb2042168b440000, 0x1aba1512168b440000, 0x33b5012168b440000, 0x12b15512168b440000, 0x135ab012168b440000, 0x1849aaa2168b440000, 0x1aca0542168b440000, 0x1ada2212168b440000, 0x128942a2168b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 273], checked_children (n := 0) [row175, row176, row177, row178] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274, 131], checked_leaf (checkRow_sound (codes := [0x16398d01468b440000, 0xf58a302c28b440000, 0x14380d81468b440000, 0x160da1614a8b440000, 0x1746e202c28b440000, 0x1ad14b61488b440000, 0x12856c61c28b440000, 0x16502361428b440000, 0x1461620dc28b440000, 0x1ad8210d4c8b440000, 0x17476301428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274, 133], checked_leaf (checkRow_sound (codes := [0x16398a02c68b440000, 0xf58a501c28b440000, 0x1ab94281c28b440000, 0x198b2041c28b440000, 0x1a5ad501c28b440000, 0x104153a1c28b440000, 0x1adad101c88b440000, 0x2ca1161c88b440000, 0x2ea8861c88b440000, 0x135a0142468b440000, 0x1ad62281c28b440000, 0x16502261c28b440000, 0x1ad0e041c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274, 138], checked_leaf (checkRow_sound (codes := [0x1a5aab01c28b440000, 0x104153a1c28b440000, 0x1ada8b01c88b440000, 0x2ea1161c88b440000, 0x25813a1c28b440000, 0x35d4b41c88b440000, 0x168b1a81c28b440000, 0x1ad10341c28b440000, 0x14511a11c28b440000, 0x16870409c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274, 140], checked_leaf (checkRow_sound (codes := [0x15cc6a02468b440000, 0x13576201c28b440000, 0x17050e624a8b440000, 0x17310d42468b440000, 0x17471501c28b440000, 0x1756ab02428b440000, 0x10409ba2c28b440000, 0x1ad0ab62428b440000, 0x17009962c88b440000, 0x268eaa1c28b440000, 0x2c55862428b440000, 0x13500c42c68b440000, 0x135162a1c28b440000, 0x1ad10a0e4c8b440000, 0x174b1a01c28b440000, 0x16861c0a428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274, 145], checked_leaf (checkRow_sound (codes := [0x1639aa00c68b440000, 0x2b94280c68b440000, 0x1ad8a500c68b440000, 0x2bb2040c68b440000, 0x146cd3a0c88b440000, 0x1adad300c88b440000, 0x2ca1360c88b440000, 0x2ea1360c88b440000, 0x2ea9860c88b440000, 0x135a0440c68b440000, 0x16e1a540c68b440000, 0x176a2a0cc88b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 274], checked_children (n := 0) [row169, row170, row171, row172, row173] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 131], checked_leaf (checkRow_sound (codes := [0x16392b03228b440000, 0xe893382a28b440000, 0x14390e82a68b440000, 0x1746e402a28b440000, 0x12d82b61428b440000, 0x16c62382a28b440000, 0x16511881328b440000, 0x14612c0da28b440000, 0x17476401a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 133], checked_leaf (checkRow_sound (codes := [0x1abb4481a28b440000, 0xc590581a28b440000, 0x1ab90581a28b440000, 0x1a8b1d81a28b440000, 0x1ac95c01a28b440000, 0x14511d81a28b440000, 0x1a877481a28b440000, 0x1a416c61a28b440000, 0x24b6061a28b440000, 0x135ac081a28b440000, 0x16c62581a28b440000, 0x174b1c01a28b440000, 0x100b2c0da28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 138], checked_leaf (checkRow_sound (codes := [0x1ac96301a28b440000, 0x14512b81a28b440000, 0x1a856581b28b440000, 0x2ca1581b28b440000, 0x1a516b81a28b440000, 0x2cb0281b28b440000, 0x16510281b28b440000, 0x16680581a28b440000, 0x174b2301a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 140], checked_leaf (checkRow_sound (codes := [0x1ae94281b28b440000, 0x145a2381a28b440000, 0x17472501a28b440000, 0x2cae881a28b440000, 0x1a396c01a28b440000, 0x10516c81a28b440000, 0x1ad16681a28b440000, 0x1a8aec81a28b440000, 0x17512a81b28b440000, 0x12d60581a28b440000, 0x2596b81a28b440000, 0x1a4b03a1a28b440000, 0x16414581a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 145], checked_leaf (checkRow_sound (codes := [0x1abb4480a68b440000, 0x15d90580a68b440000, 0x33b4480a68b440000, 0x1a072ca0a68b440000, 0x18312d80a68b440000, 0x1a572c00a68b440000, 0x2b82d80a68b440000, 0x36b2880a68b440000, 0x2eb4480a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 146], checked_leaf (checkRow_sound (codes := [0x16386e02268b440000, 0x14387582268b440000, 0x1746e502228b440000, 0x1a5aeb02228b440000, 0x1adacb02288b440000, 0x2ca0b62288b440000, 0x25813a2328b440000, 0x2ea5862288b440000, 0x1461630e228b440000, 0x17476302228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 266], checked_leaf (checkRow_sound (codes := [0x2bac96301a28b440000, 0x294512b81a28b440000, 0x2ba0963a1a28b440000, 0x262562581a28b440000, 0x2da516b81a28b440000, 0x2d6c11d81a28b440000, 0x276310581a28b440000, 0x276680581a28b440000, 0x2b74b2301a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289, 274], checked_leaf (checkRow_sound (codes := [0x356386e02268b440006, 0x354387582268b440006, 0x27746e502228b440000, 0x29a5aeb02228b440000, 0x2badacb02288b440000, 0x2a2ca0b62288b440000, 0x262c62ba2228b440000, 0x2c2595862228b440000, 0x2b461630e228b440000, 0x2b7476302228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 289], checked_children (n := 0) [row160, row161, row162, row163, row164, row165, row166, row167] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 131], checked_leaf (checkRow_sound (codes := [0x12c9ab01328b440000, 0x17592301328b440000, 0x14480d81368b440000, 0x160b2662a28b440000, 0x17472302a28b440000, 0x1ad82381328b440000, 0x1688e312a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 133], checked_leaf (checkRow_sound (codes := [0x1ad94281b28b440000, 0x17592201b28b440000, 0x1ac94281b28b440000, 0x15c16881a28b440000, 0x1acad401c28b440000, 0x14512b81a28b440000, 0x1a8aec81a28b440000, 0x135a0281b28b440000, 0x1ad82281b28b440000, 0x174b2201b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 138], checked_leaf (checkRow_sound (codes := [0x1a5b6301a28b440000, 0x14512b81a28b440000, 0x1a8ae581a28b440000, 0x1a812c61a28b440000, 0x2ca2b81a28b440000, 0x1a5a2b81a28b440000, 0x16891d81a28b440000, 0x16c01d81a28b440000, 0x17496301a28b440000, 0x105b2c0da28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 140], checked_leaf (checkRow_sound (codes := [0x174d4281b28b440000, 0x134b2b01a28b440000, 0x1a4b03a1a28b440000, 0x17491d01a28b440000, 0x2cb5881a28b440000, 0x1a4aec01a28b440000, 0x14616581a28b440000, 0x1a012d81a28b440000, 0x1a8b6381a28b440000, 0x12d01d81a28b440000, 0x1b4a2d81a28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 145], checked_leaf (checkRow_sound (codes := [0x1ad94280b68b440000, 0x2c94280b68b440000, 0x1ad92200b68b440000, 0x1a0954a0b68b440000, 0x1a595400b68b440000, 0x1b016c80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 146], checked_leaf (checkRow_sound (codes := [0x164c6a02368b440000, 0xf591d02228b440000, 0x14406a82368b440000, 0x160b3562228b440000, 0x17396302228b440000, 0x1a56ab02528b440000, 0x10415ba2228b440000, 0x1ad74b02288b440000, 0x2ea1962288b440000, 0x2581ba2228b440000, 0x128b6362228b440000, 0x160b630e228b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 161], checked_leaf (checkRow_sound (codes := [0x16495e01328b440000, 0x14487581368b440000, 0x17472501a28b440000, 0x2cae881328b440000, 0x1a58eb01528b440000, 0x1ad8ce01a88b440000, 0x2ca2b81a28b440000, 0x135a0381328b440000, 0x1688e511a28b440000, 0x184b2315328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290, 273], checked_leaf (checkRow_sound (codes := [0x4dad94280b68b440000, 0x5c2c94280b68b440000, 0x6bad92200b68b440000, 0x2ba0954a0b68b440000, 0x2ba595400b68b440000, 0x35b016c80a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 290], checked_children (n := 0) [row151, row152, row153, row154, row155, row156, row157, row158] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 131], checked_leaf (checkRow_sound (codes := [0x1748a881b28b440000, 0x17452501b28b440000, 0x1a5b2201b28b440000, 0x1a8b0281b28b440000, 0x16016581328b440000, 0x1a6b02a1b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 133], checked_leaf (checkRow_sound (codes := [0x16808d12368b440000, 0x12eb2a02328b440000, 0x12d00152368b440000, 0x13516a12328b440000, 0x13515182368b440000, 0x100aa3a2328b440000, 0x1b0b5182368b440000, 0x12812aa2328b440000, 0x13512a16328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 138], checked_leaf (checkRow_sound (codes := [0x100aac81b28b440000, 0x1408ad81b28b440000, 0x2512a81b28b440000, 0x16082a81b28b440000, 0x16882409b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 140], checked_leaf (checkRow_sound (codes := [0x17454382328b440000, 0x17292b02328b440000, 0x2dd6042328b440000, 0x12eb1302328b440000, 0x2dd5082328b440000, 0x2dc8812368b440000, 0x2d41896328b440000, 0x128a8d12368b440000, 0x10515a12328b440000, 0x1ad11312328b440000, 0x144a2a12328b440000, 0x12cc32a2328b440000, 0x12e990a2328b440000, 0x16811c0a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 145], checked_leaf (checkRow_sound (codes := [0x14482a80b68b440000, 0x2d92040b68b440000, 0x18095580b68b440000, 0x2c15580b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 146], checked_leaf (checkRow_sound (codes := [0x12eb6202328b440000, 0x17090d42368b440000, 0x17456302328b440000, 0x100a9ca2328b440000, 0x2d08b62488b440000, 0x2c15aa2328b440000, 0x128162a2328b440000, 0x174b1302328b440000, 0x16881c0a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 161], checked_leaf (checkRow_sound (codes := [0x17494381328b440000, 0x1a5b2301328b440000, 0x3596881328b440000, 0x13514c81368b440000, 0x2c14d81368b440000, 0x2512b81328b440000, 0x1a8b0381328b440000, 0x1a6b03a1328b440000, 0x17094581328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 162], checked_leaf (checkRow_sound (codes := [0x17492b01328b440000, 0x1a592b01328b440000, 0x2d97081328b440000, 0x14095d81328b440000, 0x2c15d81328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 259], checked_leaf (checkRow_sound (codes := [0x3d4480d81368b440000, 0x67b4b2501328b440000, 0x67a6b20a1328b440000, 0x57608c581328b440000, 0x676016581328b440000, 0x5765d2c01328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 266], checked_leaf (checkRow_sound (codes := [0x2780ab4a2328b440000, 0x35ae0ad82328b440000, 0x35b0aad82328b440000, 0x2ba8a1382328b440000, 0x6705d44aa328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292, 273], checked_leaf (checkRow_sound (codes := [0x3d4482a80b68b440000, 0x3a2d92040b68b440000, 0x298095580b68b440000, 0x282c15580b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 292], checked_children (n := 0) [row139, row140, row141, row142, row143, row144, row145, row146, row147, row148, row149] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 131], checked_leaf (checkRow_sound (codes := [0x19598581b28b440000, 0x2c94381328b440000, 0x1acb2301328b440000, 0x134560a1b28b440000, 0x1a5b2201b28b440000, 0x1b0b0581328b440000, 0x1a8b0281b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 133], checked_leaf (checkRow_sound (codes := [0x17594281b28b440000, 0x2c94281b28b440000, 0x1acb2201b28b440000, 0x18592041b28b440000, 0x160aa881b28b440000, 0x1aab2c01b28b440000, 0x1a895581b28b440000, 0x1b0aac81b28b440000, 0x164a0441b28b440000, 0x12ea0281b28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 138], checked_leaf (checkRow_sound (codes := [0x1aab6302328b440000, 0x1a0aa3a2328b440000, 0x1b0aab82328b440000, 0x2e0aca2328b440000, 0x1b0aad82328b440000, 0x2d12852328b440000, 0x2d52b12328b440000, 0x26b32a2328b440000, 0x26b13a2328b440000, 0x1b415416328b440000, 0x100d44aa328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 140], checked_leaf (checkRow_sound (codes := [0x12dd1a02328b440000, 0x2ca1a82328b440000, 0x1aa91d02328b440000, 0x132b03a2328b440000, 0x18590342328b440000, 0x12eb1302328b440000, 0x35b5082328b440000, 0x155d6302328b440000, 0x146083b2328b440000, 0x16e54312328b440000, 0x18543416328b440000, 0x12dd4212328b440000, 0x16502342328b440000, 0x17501382328b440000, 0x1ad13212328b440000, 0x1ad11312328b440000, 0x1b50ad82328b440000, 0x1359450a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 145], checked_leaf (checkRow_sound (codes := [0x125b9a02328b440000, 0x12815a12328b440000, 0x1ae42b12328b440000, 0x1a500352328b440000, 0x1aab2b02328b440000, 0x1a0b13a2328b440000, 0x2e0aca2328b440000, 0x164a0342328b440000, 0x1b0b02a2328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 146], checked_leaf (checkRow_sound (codes := [0x19cc6a02468b440000, 0x1ac51d02328b440000, 0x146d0a624a8b440000, 0x158d0d42468b440000, 0x17456302328b440000, 0x1ad6ab02428b440000, 0x1b08aba2328b440000, 0x3509962588b440000, 0x2b15aa2428b440000, 0x13500c42568b440000, 0x174b440a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 161], checked_leaf (checkRow_sound (codes := [0x16e94381328b440000, 0x2ea2381328b440000, 0x1a5b2301328b440000, 0x3596881328b440000, 0x1aeb2301328b440000, 0x1a896b81328b440000, 0x2d1ac81328b440000, 0x12ea0381328b440000, 0x1a8b0381328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 162], checked_leaf (checkRow_sound (codes := [0x174d4381328b440000, 0x1ac91d01328b440000, 0x134b03a1328b440000, 0x1a592b01328b440000, 0x160b4381328b440000, 0x1ad96301328b440000, 0x1b0b6381328b440000, 0x2612d81328b440000, 0x1b0b6581328b440000, 0x12d02b81328b440000, 0x1b582d81328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 164], checked_leaf (checkRow_sound (codes := [0x140b1a12328b440000, 0x14691a16328b440000, 0x2880b56388b440000, 0x16e91302328b440000, 0x2842b96328b440000, 0x1a8ab312328b440000, 0x12e50316328b440000, 0x165d0216328b440000, 0x185813a2328b440000, 0x175b040a328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296, 259], checked_leaf (checkRow_sound (codes := [0x3d7594381328b440000, 0x3c2c94381328b440000, 0x3bacb2301328b440000, 0x67a6960a1328b440000, 0x67a6b20a1328b440000, 0x67b0b0581328b440000, 0x67b0b0581328b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 296], checked_children (n := 0) [row128, row129, row130, row131, row132, row133, row134, row135, row136, row137] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 131], checked_leaf (checkRow_sound (codes := [0x12b9ab01428b440000, 0xe882b81428b440000, 0x1758e301428b440000, 0x14380d81468b440000, 0x160da1614a8b440000, 0x1746e202c28b440000, 0x140b4371428b440000, 0x16874311428b440000, 0x14581871428b440000, 0x14581b11428b440000, 0x16056561c28b440000, 0x16502361428b440000, 0x1285650dc28b440000, 0x1a98250d42ab440000, 0x12e82d0d428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 133], checked_leaf (checkRow_sound (codes := [0x1abb4281c28b440000, 0xc594281c28b440000, 0x1758e201c28b440000, 0x1ab94281c28b440000, 0x198b2041c28b440000, 0x16305022c6a3440000, 0x140b4271c28b440000, 0x15816051c28b440000, 0x17411aa1c28b440000, 0x16874211c28b440000, 0x168b1a81c28b440000, 0x16502261c28b440000, 0x12d05841c2a3440000, 0x1ac0e2a1c28b440000, 0x12d100adc28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 138], checked_leaf (checkRow_sound (codes := [0x17014351c28b440000, 0x174113a1c28b440000, 0x168a1a11c28b440000, 0x14580271c28b440000, 0x14581a11c28b440000, 0x168b1a81c28b440000, 0x12d04341c2a3440000, 0x128a5aa1c2a3440000, 0x1ac113a1c28b440000, 0x12ed02a1c28b440000, 0x16870409c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 140], checked_leaf (checkRow_sound (codes := [0x11cd5a02c28b440000, 0xe815a82428b440000, 0xf551d02428b440000, 0x17050e624a8b440000, 0x17310d42468b440000, 0x17471501c28b440000, 0x23b5020c6a3440000, 0x1457aa81c28b440000, 0x140b0551c28b440000, 0x140710b1c28b440000, 0x17413215c28b440000, 0x14411a15c28b440000, 0x17416a81c28b440000, 0x1ac142b1c28b440000, 0x1ad15311c28b440000, 0x2d810b1c28b440000, 0x12ec14a1c28b440000, 0x128a2c09c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 145], checked_leaf (checkRow_sound (codes := [0x1abb4280c68b440000, 0x15882a80c68b440000, 0x2b94280c68b440000, 0x1ad8e200c68b440000, 0x2bb2040c68b440000, 0x1add4210c68b440000, 0x18516050c68b440000, 0x2eb4280c68b440000, 0x1ad94210c68b440000, 0x35b0050c68b440000, 0x144b4210c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 146], checked_leaf (checkRow_sound (codes := [0x12bd5a02428b440000, 0xf589d02428b440000, 0x14306a82468b440000, 0x160d8a624a8b440000, 0x17310d42468b440000, 0x1746d502428b440000, 0x140a1a72c28b440000, 0x15810352c28b440000, 0x16052b62c28b440000, 0x16501a62428b440000, 0x12d0c340c2a3440000, 0x12852b0ec28b440000, 0x1a982a0e42ab440000, 0x1ad8150e428b440000, 0x1687030a428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 161], checked_leaf (checkRow_sound (codes := [0x16395e01428b440000, 0xe899d81428b440000, 0x14387581468b440000, 0x1746e501428b440000, 0x23a682146a3440000, 0x14081d75428b440000, 0x17411ba1428b440000, 0x16861d11428b440000, 0x14581a11c28b440000, 0x1285630ec28b440000, 0x2c1a0ad428b440000, 0x1ad8250d428b440000, 0x2dd00ad428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 162], checked_leaf (checkRow_sound (codes := [0x12cd5a01c28b440000, 0x17591a01c28b440000, 0x14406a81c68b440000, 0x160b3561428b440000, 0x17471d01428b440000, 0x23a682146a3440000, 0x1740d3a2428b440000, 0x160b2b61428b440000, 0x128b2b0d428b440000, 0x2c190ae428b440000, 0x1ac8c6a1428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 164], checked_leaf (checkRow_sound (codes := [0x17454381c28b440000, 0xf5b1a02428b440000, 0x17090d41c68b440000, 0x165d1301c28b440000, 0x2535021c6a3440000, 0x1440ea11c28b440000, 0x16811a62428b440000, 0x1a8102ae428b440000, 0x2e013ae428b440000, 0x16882309c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 168], checked_leaf (checkRow_sound (codes := [0x15cd5a02428b440000, 0x2ca1a81c28b440000, 0x1acb1a01c28b440000, 0x146d0a624a8b440000, 0x158d0d42468b440000, 0x165d1301c28b440000, 0x1d3502246a3440000, 0x140b0351c28b440000, 0x140503b1c28b440000, 0x16613215c28b440000, 0x16611315c28b440000, 0x1acc14a1c28b440000, 0x2c034a9c28b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321, 290], checked_leaf (checkRow_sound (codes := [0x4b2cd5a01c28b440006, 0x6b7591a01c28b440000, 0x5d4406a81c68b440000, 0x3560b3561428b440000, 0x357471d01428b440000, 0x3423a682146a3440000, 0x355c1b3a1428b440000, 0x6560b2b61428b440000, 0x6528b2b0d428b440000, 0x442e0d8b1428b440000, 0x35ac8c6a1428b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521, 321], checked_children (n := 0) [row116, row117, row118, row119, row120, row121, row122, row123, row124, row125, row126] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 521], checked_children (n := 1) [row115, row127, row138, row150, row159, row168, row174, row179, row183, row186, row188] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a552c00b68b440000, 0x10616c80b68b440000, 0x1a052ca0b68b440000, 0x2ca1580b68b440000, 0x1aca8580b68b440000, 0x2cb0280b68b440000, 0x16510280b68b440000, 0x16580280b68b440000, 0x1358ac00b68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 266], checked_children (n := 0) [row113] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 131], checked_leaf (checkRow_sound (codes := [0x15db8882268b440000, 0x25b88a2268b440000, 0x13576902268b440000, 0x1a0970a2268b440000, 0x1750cd82268b440000, 0x1750cd82268b440000, 0x128943a2268b440000, 0x128ae912268b440000, 0x120ae916268b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 137], checked_leaf (checkRow_sound (codes := [0x15db8480a68b440000, 0x2ed0580a68b440000, 0x13576c00a68b440000, 0x2cae880a68b440000, 0x1a58ec00a68b440000, 0x1a08eca0a68b440000, 0x2ca2b80a68b440000, 0x12ba0580a68b440000, 0x16c0c580a68b440000, 0x1358ec00a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 138], checked_leaf (checkRow_sound (codes := [0x17506c81a68b440000, 0x17506c81a68b440000, 0x160b0581a68b440000, 0x170d2d81a68b440000, 0x1a594c01a68b440000, 0x1a586c01a68b440000, 0x2ca2981a68b440000, 0x128a2981a68b440000, 0x1aca0d81a68b440000, 0x2cb4881a68b440000, 0x16c00d81a68b440000, 0x13594c01a68b440000, 0x10516581a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 145], checked_leaf (checkRow_sound (codes := [0x19dd4480a68b440000, 0x35d4480a68b440000, 0x1a8b3580a68b440000, 0x1750ec80a68b440000, 0x1750ec80a68b440000, 0x1308eca0a68b440000, 0x1a58ec00a68b440000, 0x128a2b80a68b440000, 0x2cae880a68b440000, 0x1a396c00a68b440000, 0x174a0580a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 265], checked_leaf (checkRow_sound (codes := [0x355db8480a68b440000, 0x342ed0580a68b440000, 0x353576c00a68b440000, 0x342cae880a68b440000, 0x55a58ec00a68b440000, 0x55a08eca0a68b440000, 0x442ca2b80a68b440000, 0x352ba0580a68b440000, 0x656c0c580a68b440000, 0x55358ec00a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290, 273], checked_leaf (checkRow_sound (codes := [0x359dd4480a68b440000, 0x3435d4480a68b440000, 0x35a8b3580a68b440000, 0x65750ec80a68b440000, 0x65750ec80a68b440000, 0x55308eca0a68b440000, 0x55a58ec00a68b440000, 0x4528a2b80a68b440000, 0x642cae880a68b440000, 0x35a396c00a68b440000, 0x3574a0580a68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 290], checked_children (n := 0) [row106, row107, row108, row109, row110, row111] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 131], checked_leaf (checkRow_sound (codes := [0xecb8c01468b440000, 0x2380da1468b440000, 0x183b21a1468b440000, 0x34ba1a1468b440000, 0x1758cc01468b440000, 0x17394c01468b440000, 0x18594381468b440000, 0x358e1a1468b440000, 0x1688c181468b440000, 0x16cce101468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 137], checked_leaf (checkRow_sound (codes := [0xecd6200c68b440000, 0x2382aa0c68b440000, 0x1ab52500c68b440000, 0x356a880c68b440000, 0x1728ec00c68b440000, 0x2c76810c68b440000, 0x140a8394c68b440000, 0x19d40580c68b440000, 0x1688c280c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 138], checked_leaf (checkRow_sound (codes := [0x17586201c68b440000, 0x185862a1c68b440000, 0x14588581c68b440000, 0x170b04c1c68b440000, 0x2a98c15c68b440000, 0x16e14c19c68b440000, 0x2d0a981c68b440000, 0x2d8a911c68b440000, 0x1ac40ca1c68b440000, 0x2a908a1c68b440000, 0x16880a81c68b440000, 0x16cd0a01c68b440000, 0x2d81415c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 140], checked_leaf (checkRow_sound (codes := [0x165c6201c68b440000, 0x2406aa1c68b440000, 0x1aa90d01c68b440000, 0x3554881c68b440000, 0x130a62a1c68b440000, 0x174a6201c68b440000, 0x144c2a81c68b440000, 0x170c2d81c68b440000, 0x194b4c01c68b440000, 0x2cb4811c68b440000, 0x1ad54111c68b440000, 0x1aa00d81c68b440000, 0x17290d01c68b440000, 0x2cb4a81c68b440000, 0x1b580ca1c68b440000, 0x1a8ca415c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 145], checked_leaf (checkRow_sound (codes := [0xecba200c68b440000, 0x239aaa0c68b440000, 0x34ba2a0c68b440000, 0x1758e200c68b440000, 0x17396200c68b440000, 0x1aa8c414c68b440000, 0x2c74812c68b440000, 0x2d8ab10c68b440000, 0x2a8e0a0c68b440000, 0x15e52500c68b440000, 0x16cce200c68b440000, 0x1b5104a0c68b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 146], checked_leaf (checkRow_sound (codes := [0xec3aa02468b440000, 0x17350d02468b440000, 0x146d02a2468b440000, 0x18666a12568b440000, 0x175a1a1a468b440000, 0x17274c02468b440000, 0x24099a2568b440000, 0x176099a2468b440000, 0x143d0a624a8b440000, 0x13058d62588b440000, 0x146784a2468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 162], checked_leaf (checkRow_sound (codes := [0xe6065a1468b440000, 0x1abb4c01468b440000, 0x3574881468b440000, 0x184b84a1468b440000, 0x1b566c01468b440000, 0x14581d81468b440000, 0x17077581468b440000, 0x17474c01468b440000, 0x140a1995468b440000, 0x2d95911468b440000, 0x19d00d81468b440000, 0x2c708a1468b440000, 0x15e90d01468b440000, 0x1a87a415468b440000, 0x2d81c15468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296, 259], checked_leaf (checkRow_sound (codes := [0x56ecb8c01468b440006, 0x3c2380da1468b440000, 0x3d83b21a1468b440000, 0x3c34ba1a1468b440000, 0x3b758cc01468b440001, 0x3b7394c01468b440000, 0x638594381468b440000, 0x3d858e1a1468b440001, 0x6b688c181468b440000, 0x4b6cce101468b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545, 296], checked_children (n := 0) [row97, row98, row99, row100, row101, row102, row103, row104] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580, 545], checked_children (n := 1) [row96, row105, row112] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [row95, row114, row189, row207, row258, row301, row343, row381, row403, row406, row408, row414, row419, row424, row427, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 261], checked_children (n := 1) [row93] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 265], checked_children (n := 1) [row91] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 259, 137], checked_leaf (checkRow_sound (codes := [0x17222609d323440000, 0x15dc1181d313440000, 0x15da8809e323440000, 0x19d45401d323440000, 0x29c8511c313440000, 0x16ec1111d313440000, 0x16bc1611d313440000, 0x98a4511a323440000, 0x16844441d323440000, 0x12b47201d323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0x1422e009d323440000, 0x15dd0809d323440000, 0x150c0895a323440000, 0x15808c09d323440000, 0x1452ab11c313440000, 0x15808c11d313440000, 0x144a8861c313440000, 0x146c9881d313440000, 0x16b10a81d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268, 259], checked_children (n := 0) [row84, row85] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 268], checked_children (n := 1) [row83, row86, row87, row88, row89] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 140, 131], checked_leaf (checkRow_sound (codes := [0xee815a19313440000, 0x19da15819313440000, 0x19db15019313440000, 0x1dba0a19313440000, 0x145543621313440000, 0x146ad3a21313440000, 0x158154119313440000, 0x1680d0729313440000, 0x1ac1550e1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 140], checked_children (n := 0) [row79] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 268, 131], checked_leaf (checkRow_sound (codes := [0x142a6009b323440000, 0x175c580ab323440000, 0x195b1d01330b440000, 0x1280a909b323440000, 0x1550ea12330b440000, 0x1316a12330b440000, 0x1a805411b313440000, 0x14546841b323440000, 0x16850541b30b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 268, 133], checked_leaf (checkRow_sound (codes := [0x173a600ab323440000, 0x142c580ab323440000, 0x16a11d0a330b440000, 0x102ac50a330b440000, 0x1550ec11330b440000, 0x1316c11330b440000, 0x168850623313440000, 0x17551302330b440000, 0x1a8053123313440000, 0x170aaa12330b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 268, 138], checked_leaf (checkRow_sound (codes := [0x142b0308b323440000, 0x175cc508b323440000, 0x1280ab08b323440000, 0x128b4068b323440000, 0x173b0508b323440000, 0x142cc508b323440000, 0x1320ed08b323440000, 0x1ae02088b32b440000, 0x2b0ac10b313440000, 0x16888460b313440000, 0x1a80a310b313440000, 0x14554340b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273, 268], checked_children (n := 0) [row75, row76, row77] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 273], checked_children (n := 1) [row74, row78, row80, row81] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 138, 133], checked_leaf (checkRow_sound (codes := [0xec0a5a19313440000, 0x1ac0e1a1d313440000, 0x1abaa5019313440000, 0x2c0eca19313440000, 0x142c2c159313440000, 0x170086b19313440000, 0x143aae119313440000, 0x1a8a85819313440000, 0x1686b5819313440000, 0x2c01a959313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 138], checked_children (n := 0) [row69] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 140, 131], checked_leaf (checkRow_sound (codes := [0x2eaae80b313440000, 0x16629813323440000, 0x1568f101332b440000, 0x12e42d08b323440000, 0x1a8aac10b313440000, 0x30a86b0b313440000, 0x1aaa2a10b323440000, 0x14688182b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 140], checked_children (n := 0) [row67] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 145, 138], checked_leaf (checkRow_sound (codes := [0x1734b300c323440000, 0x16a0e909c323440000, 0x15da8308c323440000, 0x143b4340c323440000, 0x1426c508c323440000, 0x16b18b0ac323440000, 0x142ac308c323440000, 0x176ac308c323440000, 0x1704c068c323440000, 0x16a1360c323440000, 0x190a2a60c323440000, 0xe842b40c323440000, 0x1aa42e60c323440000, 0x15502b40c323440000, 0x17214068c323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 145], checked_children (n := 0) [row65] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 265, 131], checked_leaf (checkRow_sound (codes := [0x158c740ab323440000, 0x158c818ab323440000, 0x1b216c08b323440000, 0x19db1500b313440000, 0x14554410b313440000, 0x16844442b323440000, 0x15314210b323440000, 0x1db1414b313440000, 0x145b1080b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 265, 133], checked_leaf (checkRow_sound (codes := [0x1720660ab323440000, 0x16a0e90b3323440000, 0x193a5402b323440000, 0x143b10163313440000, 0x145541123313440000, 0x153141113323440000, 0x1db11163313440000, 0x15504442b323440000, 0x11567202b323440000, 0x103b96a23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 265, 138], checked_leaf (checkRow_sound (codes := [0x158da508b323440000, 0x1580b508b323440000, 0x1b2b6008b323440000, 0x1ab1ac08b323440000, 0x1ab15408b323440000, 0x17213508b323440000, 0x16a0ee08b323440000, 0x193aa500b323440000, 0x2d0ec40b323440000, 0x14642510b313440000, 0x16842540b323440000, 0x15301510b323440000, 0x15502540b323440000, 0x11579500b323440000, 0x12d080a8b323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276, 265], checked_children (n := 0) [row60, row61, row62] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 276], checked_children (n := 1) [row59, row63, row64, row66, row68, row70, row71, row72] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 140, 131], checked_leaf (checkRow_sound (codes := [0xec225a19513440000, 0x19da0d819513440000, 0x19db0d019513440000, 0x144443629913440000, 0x2b156119b13440000, 0x16e0560e9913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 140], checked_children (n := 0) [row55] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 145, 140], checked_leaf (checkRow_sound (codes := [0x142a43099923440000, 0x175c45099723440000, 0x195b2a01970b440000, 0x2cb5409970b440000, 0x173a45099923440000, 0x142c45099723440000, 0x1aa96809970b440000, 0x15515411970b440000, 0x17551401970b440000, 0x170aac11950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 145], checked_children (n := 0) [row53] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 148, 137], checked_leaf (checkRow_sound (codes := [0x158046959513440000, 0x142d41099923440000, 0x19db29019513440000, 0x2c019959513440000, 0x16b06c819513440000, 0x193a65019523440000, 0x143b04159513440000, 0x145421119b13440000, 0x115675019523440000, 0x1b3b50819b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 148], checked_children (n := 0) [row51] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 131], checked_leaf (checkRow_sound (codes := [0x16b22b821513440000, 0x19dae5009513440000, 0x19ca6b021513440000, 0x144543609913440000, 0x2b153109b13440000, 0x16e1150c9913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 133], checked_leaf (checkRow_sound (codes := [0x2eacd819513440000, 0x2c0cda19513440000, 0x16c10d619513440000, 0x144541619913440000, 0x1a8ad0219913440000, 0x1a8711a19913440000, 0xe8810b99913440000, 0x1688102d9913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 137], checked_leaf (checkRow_sound (codes := [0x16b22c819513440000, 0x15ea29819513440000, 0x19d465019523440000, 0x2cb58219513440000, 0x143206959513440000, 0x143a04959513440000, 0x142c45099923440000, 0x28708959513440000, 0x29c2c119513440000, 0x175604219513440000, 0x170a01b19513440000, 0x133569019523440000, 0x16b082219923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 138], checked_leaf (checkRow_sound (codes := [0x142b01099723440000, 0x175b01099723440000, 0x128a10299723440000, 0x176305099723440000, 0x142a43099923440000, 0x128408a99723440000, 0x168884219713440000, 0x146a81819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 145], checked_leaf (checkRow_sound (codes := [0x2e0ec809513440000, 0x19caec009513440000, 0x19ca5c029513440000, 0x12bd41629513440000, 0x1acaeb009513440000, 0x2b15c809513440000, 0x16c12b609513440000, 0x14441d609913440000, 0x1a8954609b13440000, 0x2b014709b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 146], checked_leaf (checkRow_sound (codes := [0x16b15c809513440000, 0x19db2b009513440000, 0x2bb64609513440000, 0x1ac72b009513440000, 0x16c06b621513440000, 0x14572b809513440000, 0x142a19621913440000, 0x1a888c629b13440000, 0x16e0a90e1913440000, 0x18562a609913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268, 148], checked_leaf (checkRow_sound (codes := [0x19d66c021513440000, 0x19d35c021513440000, 0x2bb03221513440000, 0x143b01621513440000, 0x1a866ba21513440000, 0x1a8a6b621513440000, 0x143a8d621913440000, 0x1680832e1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 268], checked_children (n := 0) [row43, row44, row45, row46, row47, row48, row49] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 131], checked_leaf (checkRow_sound (codes := [0x1a3a65019513440000, 0x2e829619513440000, 0x19db2b009513440000, 0x14342c109713440000, 0x16e0d5109713440000, 0x2c1540c9b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 133], checked_leaf (checkRow_sound (codes := [0xec065a19513440000, 0x1acae1019513440000, 0x2c161619513440000, 0x143429159913440000, 0xec010399b13440000, 0x1a8791a19913440000, 0x168710219913440000, 0x2c0118d9b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 137], checked_leaf (checkRow_sound (codes := [0x1a3a63029513440000, 0x2e82b609513440000, 0x1a3b2b009513440000, 0x15cd41829513440000, 0xee16b809513440000, 0x1acae3009513440000, 0x2c163609513440000, 0x143425109713440000, 0x1a8753809b13440000, 0x2c0138c9b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 138], checked_leaf (checkRow_sound (codes := [0x1a3b2b009513440000, 0x16c12b609513440000, 0x144b5b809513440000, 0xee14b829513440000, 0x1acb0b019513440000, 0x2d8ec609513440000, 0x142161119713440000, 0x16e0a9119713440000, 0x1a868b829b13440000, 0x3582a109713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 140], checked_leaf (checkRow_sound (codes := [0x2eb4b819513440000, 0x16680b159513440000, 0x1440e9959513440000, 0x1060e8359513440000, 0x5c0c959513440000, 0x102a0d099723440000, 0x5a84319713440000, 0x144a8d819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276, 145], checked_leaf (checkRow_sound (codes := [0x17358b021523440000, 0x16c06b621513440000, 0x17540d621523440000, 0x144758221513440000, 0x16acc80a1723440000, 0x144046761513440000, 0x144a03761513440000, 0x1408c1761513440000, 0x195a43621523440000, 0x1aa541621b23440000, 0x1ab082221b23440000, 0x16a603221523440000, 0x1744290e152b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289, 276], checked_children (n := 0) [row36, row37, row38, row39, row40, row41] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 289], checked_children (n := 1) [row35, row42, row50, row52, row54, row56, row57] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [row34, row58, row73, row82, row90, row92] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row33, row94, row430, row556, row584, row634, row639] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row24, row25, row26, row27, row28, row29, row30, row31] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row20, row21, row22] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row19, row23, row32, row641, row742, row1170, row1173, row1206] ?_⟩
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
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row18, row1209, row1414] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row1417, row1453] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
