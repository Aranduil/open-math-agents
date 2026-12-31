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
  decide ((prefixKey xs ≤ 583357320076071464) ∧ xs[1]?.getD 0 = 2054)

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
private def row892 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row891 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row892] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row890 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row889 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row888 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row889, row890] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row887 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row886 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row887] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row885 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row884 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row883 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row882 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row883, row884, row885] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row881 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row880 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row881] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row879 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row880, row882, row886] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row878 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row877 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row876 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row877, row878] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row875 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row876] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row874 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row873 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row874] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row872 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row871 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row870 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row869 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row868 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row867 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row868, row869, row870, row871, row872] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row866 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row865 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row864 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row863 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row862 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row863, row864, row865, row866] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row861 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row860 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row859 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row858 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row857 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row858, row859, row860, row861] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row856 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row857, row862, row867, row873] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row855 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row856, row875, row879, row888] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row854 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row853 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row854] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row852 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row853] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row851 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row850 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row849 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row848 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row849, row850] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row847 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row846 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row845 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row846, row847] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row844 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row843 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row842 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row843, row844] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row841 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row840 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row839 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row838 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row837 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row838, row839, row840, row841] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row836 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row835 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row834 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row833 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row832 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row833, row834, row835, row836] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row831 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row830 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row829 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row828 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row827 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row826 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row825 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row824 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row825, row826, row827, row828, row829, row830, row831] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row823 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row822 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row821 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row820 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row821, row822, row823] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row819 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row818 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row817 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row816 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row815 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row816, row817, row818, row819] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row814 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row815, row820, row824, row832, row837, row842, row845, row848, row851] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row813 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row812 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row813] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row811 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row810 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row809 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row808 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row807 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row806 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row805 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row804 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row805, row806, row807, row808, row809, row810, row811] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row803 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row802 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row803] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row801 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row800 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row799 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row798 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row797 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row796 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row795 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row789, row790, row791, row792, row793, row794, row795, row796, row797, row798, row799, row800, row801] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row783, row784, row785, row786, row787] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row775, row776, row777, row778, row779, row780, row781] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row766, row767, row768, row769, row770, row771, row772, row773] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row762, row763, row764] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row761, row765, row774, row782, row788, row802, row804, row812] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529, 261], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 2) [row759] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273], checked_children (n := 1) [row756, row757] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 2) [row755] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 3) [row754, row758] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 2) [row752] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 261], checked_children (n := 1) [row750] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 265], checked_children (n := 1) [row748] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 2) [row747, row749] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 265], checked_children (n := 1) [row745] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 266], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 2) [row743, row744] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552, 261], checked_children (n := 1) [row741] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 2) [row740] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 261], checked_children (n := 1) [row738] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 265], checked_children (n := 1) [row736] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268], checked_children (n := 1) [row733, row734] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 273], checked_children (n := 1) [row731] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289], checked_children (n := 1) [row726, row727, row728, row729] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292], checked_children (n := 1) [row719, row720, row721, row722, row723, row724] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296], checked_children (n := 1) [row714, row715, row716, row717] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 2) [row713, row718, row725, row730, row732, row735, row737] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 265], checked_children (n := 1) [row711] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 266], checked_children (n := 1) [row709] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273], checked_children (n := 1) [row704, row705, row706, row707] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 274], checked_children (n := 1) [row702] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 276], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289], checked_children (n := 1) [row695, row696, row697, row698, row699] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296], checked_children (n := 1) [row684, row685, row686, row687, row688, row689, row690, row691, row692, row693] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321], checked_children (n := 1) [row676, row677, row678, row679, row680, row681, row682] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 2) [row675, row683, row694, row700, row701, row703, row708, row710] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 261], checked_children (n := 1) [row673] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273], checked_children (n := 1) [row670, row671] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 138], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 140], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276], checked_children (n := 1) [row663, row664, row665, row666, row667, row668] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289], checked_children (n := 1) [row659, row660, row661] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292], checked_children (n := 1) [row651, row652, row653, row654, row655, row656, row657] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 168], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304], checked_children (n := 1) [row646, row647, row648, row649] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321], checked_children (n := 1) [row639, row640, row641, row642, row643, row644] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 164], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 193], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324], checked_children (n := 1) [row627, row628, row629, row630, row631, row632, row633, row634, row635, row636, row637] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 2) [row626, row638, row645, row650, row658, row662, row669, row672] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 515], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545, 265, 131], checked_leaf (checkRow_sound (codes := [0xd0c7082c45b440000, 0x12c47102569b440000, 0x1a956880b51b440000, 0x111b3101571b440000, 0xd0a7080d51b440000, 0x16952082969b440000, 0x195a4581171b440000, 0x15584482b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545, 265], checked_children (n := 0) [row622] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545], checked_children (n := 1) [row621, row623] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 265, 131], checked_leaf (checkRow_sound (codes := [0x16890580b49b440000, 0x1a1a24a0b49b440000, 0x12993500b49b440000, 0x16cc6400b49b440000, 0x1a992880b49b440000, 0x181b0480b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 265], checked_children (n := 0) [row618] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 266, 131], checked_leaf (checkRow_sound (codes := [0x16842b82145b440000, 0x1a916b12149b440000, 0x1aca1562145b440000, 0x195a1d82145b440000, 0xd0968a2145b440000, 0x156a1982155b440000, 0x130a0172149b440000, 0x17115382155b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 266], checked_children (n := 0) [row616] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 289, 131], checked_leaf (checkRow_sound (codes := [0x165d4480b49b440000, 0x1a1944a0b49b440000, 0x16990580b49b440000, 0x161d6400b49b440000, 0x16982c80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 289, 137], checked_leaf (checkRow_sound (codes := [0x2586d80b49b440000, 0x16992880b49b440000, 0x1ac36400b49b440000, 0x126344a0b49b440000, 0x16990580b49b440000, 0x16406d80b49b440000, 0x1a406ca0b49b440000, 0x16cc6400b49b440000, 0x1a4b4080b49b440000, 0x12e224a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 289, 138], checked_leaf (checkRow_sound (codes := [0x2594d80b49b440000, 0x165a6080b49b440000, 0x2cd14a0b45b440000, 0x195a2c80b45b440000, 0x156a0c80b55b440000, 0x1aa06580b55b440000, 0x17214c80b55b440000, 0x1acb0c00b49b440000, 0x1ad81080b45b440000, 0x16e91400b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 289], checked_children (n := 0) [row612, row613, row614] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 521], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546], checked_children (n := 1) [row610, row611, row615, row617, row619] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 265, 131], checked_leaf (checkRow_sound (codes := [0x12533501345b440000, 0x16598c01345b440000, 0x1a532881345b440000, 0x16890581345b440000, 0x1a890ca1345b440000, 0x1ac00c81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 265], checked_children (n := 0) [row607] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 266, 131], checked_leaf (checkRow_sound (codes := [0x1259ab01145b440000, 0x12dd2301145b440000, 0x1ad12061145b440000, 0x17591c01145b440000, 0xf592881145b440000, 0x1a514461145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 266, 137], checked_leaf (checkRow_sound (codes := [0x1ac16041945b440000, 0x164d2a01945b440000, 0x16696201945b440000, 0x1ac56881945b440000, 0x2c994a1945b440000, 0x164a2c09945b440000, 0x164a2c09945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 266], checked_children (n := 0) [row604, row605] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 268, 131], checked_leaf (checkRow_sound (codes := [0x16882b81445b440000, 0x168c5382c45b440000, 0x16885462c45b440000, 0x168c5d81445b440000, 0xe882981445b440000, 0x12885da1445b440000, 0x28c6571445b440000, 0x14585312c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 268], checked_children (n := 0) [row602] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289, 131], checked_leaf (checkRow_sound (codes := [0x1a4344a1345b440000, 0x16530581345b440000, 0x165d4481345b440000, 0x17590c01345b440000, 0x160b4c81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289, 137], checked_leaf (checkRow_sound (codes := [0x12e14842345b440000, 0x1643aa02345b440000, 0x242a8a2345b440000, 0x1acb0a02345b440000, 0x1a0baa82345b440000, 0x36962a2345b440000, 0x1aca088a345b440000, 0x1709480a345b440000, 0x134150a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289, 138], checked_leaf (checkRow_sound (codes := [0x12e14440b45b440000, 0x164d6200b45b440000, 0x1acb1400b45b440000, 0x17592200b45b440000, 0x16415080b45b440000, 0x1a8b2008b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289, 140], checked_leaf (checkRow_sound (codes := [0x16897282345b440000, 0x1ad116a2345b440000, 0x168c6a82345b440000, 0x12886aa2345b440000, 0x17508182345b440000, 0x2d06e8a345b440000, 0x128a430a545b440000, 0x170b9612345b440000, 0x1a8b9382545b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289, 266], checked_leaf (checkRow_sound (codes := [0x4b2e14440b45b440000, 0x6b64d6200b45b440006, 0x2bacb1400b45b440000, 0x6b7592200b45b440000, 0x556415080b45b440000, 0x4ba8b2008b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289], checked_children (n := 0) [row596, row597, row598, row599, row600] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290, 131], checked_leaf (checkRow_sound (codes := [0x1a636301445b440000, 0x2e36c61445b440000, 0x16e86301445b440000, 0x1a886561445b440000, 0xc4b4811445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290, 137], checked_leaf (checkRow_sound (codes := [0x29a1c50c55b440000, 0x1653a201c45b440000, 0x35d5521c51b440000, 0x16e86201c45b440000, 0x15d05022c51b440000, 0x1989480a445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290, 138], checked_leaf (checkRow_sound (codes := [0x15c00c40c55b440000, 0x170b5a10c45b440000, 0x14d1a210c55b440000, 0x146a9d10c45b440000, 0xec02a10c45b440000, 0x14095310c45b440000, 0x12d22b08c51b440000, 0x16098108c55b440000, 0x1758140cc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290, 140], checked_leaf (checkRow_sound (codes := [0x16e31a02445b440000, 0x1a832a62445b440000, 0x15d08520c51b440000, 0xc4a4212c45b440000, 0x30a8334c51b440000, 0x1988440ac45b440000, 0x28a446a445b440000, 0x1182ad22c51b440000, 0x20b422cc51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290, 161], checked_leaf (checkRow_sound (codes := [0x14606551c45b440000, 0x146a5511c45b440000, 0x140444b1c45b440000, 0x2e85421c55b440000, 0x14095111c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290], checked_children (n := 0) [row590, row591, row592, row593, row594] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548], checked_children (n := 1) [row589, row595, row601, row603, row606, row608] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 289, 131], checked_leaf (checkRow_sound (codes := [0x31ba812265b440000, 0x1723a812265b440000, 0xb538582265b440000, 0x86985a2265b440000, 0x162c6d02265b440000, 0xb4b4d02265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 289, 137], checked_leaf (checkRow_sound (codes := [0x1a5108a2265b440000, 0xb1b7082265b440000, 0x1aa37082265b440000, 0x1ac50d02265b440000, 0xb4385a2265b440000, 0x86b8582265b440000, 0x190966a2265b440000, 0x156b0d02265b440000, 0x19614d82265b440000, 0x1594d12265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 289], checked_children (n := 0) [row585, row586] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290, 131], checked_leaf (checkRow_sound (codes := [0x135b8480a69b440000, 0x10e96c00a69b440000, 0x18db8480a69b440000, 0x12e32c00a69b440000, 0x10eb2c00a69b440000, 0x10534480a69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290, 137], checked_leaf (checkRow_sound (codes := [0x1a536880a69b440000, 0x14ed4480a69b440000, 0x1a5320a0a69b440000, 0x1a1b2500a69b440000, 0x1a9b8480a69b440000, 0x131b6c00a69b440000, 0x16616880a69b440000, 0x1a532c00a69b440000, 0x16522c80a69b440000, 0x1a5a0580a69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290, 138], checked_leaf (checkRow_sound (codes := [0x1ac00d80a69b440000, 0x12ea6080a69b440000, 0x12e8a500a65b440000, 0x1a58ac00a65b440000, 0x1ad14c80a69b440000, 0x8590580a65b440000, 0x3436d80a69b440000, 0x170b4c80a69b440000, 0x13522d80a69b440000, 0x1ac0a880a65b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290, 161], checked_leaf (checkRow_sound (codes := [0x2996912269b440000, 0x161c6812269b440000, 0x141b9112275b440000, 0x14112832269b440000, 0x14dc6812269b440000, 0x17036912269b440000, 0x10e96902269b440000, 0x1a506c22269b440000, 0x1a532902269b440000, 0x1a112822269b440000, 0x129d01a2269b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290], checked_children (n := 0) [row580, row581, row582, row583] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 131], checked_leaf (checkRow_sound (codes := [0x171b8481265b440000, 0x125c6c01265b440000, 0x135b8481265b440000, 0x1a586c01265b440000, 0x1ac86c01265b440000, 0x105a0c81265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 137], checked_leaf (checkRow_sound (codes := [0x12836842265b440000, 0x169d4282265b440000, 0x125c6a02265b440000, 0x1a435502265b440000, 0x1a585502265b440000, 0x105c2a82265b440000, 0x105872a2265b440000, 0x1b4a50a2265b440000, 0x1a0b10a2265b440000, 0x1650688a265b440000, 0x184b080a265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 138], checked_leaf (checkRow_sound (codes := [0x130b4440a65b440000, 0x16ea2280a65b440000, 0x126b6200a65b440000, 0x1ae884a0a65b440000, 0x1a58ac00a65b440000, 0x1ac96200a65b440000, 0x1ac94280a65b440000, 0x1b4a8580a65b440000, 0x1a888580a65b440000, 0x14596008a65b440000, 0x16516408a65b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 140], checked_leaf (checkRow_sound (codes := [0x14612aa2265b440000, 0x1453aa82265b440000, 0x1b528582265b440000, 0x1a8a8582265b440000, 0x1463aa82265b440000, 0x14414a82265b440000, 0x1a846d82265b440000, 0x1a840d82265b440000, 0x1453600a265b440000, 0x145a088a265b440000, 0x145cae12265b440000, 0x14594a12265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 161], checked_leaf (checkRow_sound (codes := [0x2532856265b440000, 0x1a9d4212265b440000, 0x1a4a5502265b440000, 0x24a5516265b440000, 0x25d4212265b440000, 0x1ac15512265b440000, 0x1a586a02265b440000, 0x1a8881a2265b440000, 0x104a680a265b440000, 0x12c086a2265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292, 162], checked_leaf (checkRow_sound (codes := [0x16020c42275b440000, 0x129d2a02265b440000, 0x175c8522271b440000, 0x14d08422275b440000, 0x17432a02265b440000, 0x16828522271b440000, 0x25a4212265b440000, 0x17028036271b440000, 0x184a440a265b440000, 0x12902a22271b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292], checked_children (n := 0) [row573, row574, row575, row576, row577, row578] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552], checked_children (n := 1) [row571, row572, row579, row584, row587] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 265, 131], checked_leaf (checkRow_sound (codes := [0x2a6896345b440000, 0x114a7502345b440000, 0x175a8812345b440000, 0x115a6812345b440000, 0x1b546882345b440000, 0x130970a2345b440000, 0x13296902345b440000, 0x1a844582345b440000, 0x105a6812345b440000, 0x186a7582345b440000, 0x185a8882345b440000, 0x12a801a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 265], checked_children (n := 0) [row568] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 266, 131], checked_leaf (checkRow_sound (codes := [0x2b4396145b440000, 0x156ae812145b440000, 0x1340ab16145b440000, 0x1840a876145b440000, 0x1280a872145b440000, 0x104ae8a2145b440000, 0x10296d62145b440000, 0x1340aba2145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 266, 137], checked_leaf (checkRow_sound (codes := [0x16a02c81945b440000, 0x1159a501945b440000, 0x1ae8a881945b440000, 0x1a2b04a1945b440000, 0x35914a1945b440000, 0x1ad83581945b440000, 0x24b5581945b440000, 0x185b7481945b440000, 0x1750a581945b440000, 0x16583081945b440000, 0x17591401945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 266], checked_children (n := 0) [row565, row566] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 268, 131], checked_leaf (checkRow_sound (codes := [0x16a3ab02445b440000, 0x1a8cc5a2445b440000, 0xee08ea2445b440000, 0x12a14d62445b440000, 0x1a82e8a2445b440000, 0x1a846d62445b440000, 0x182d4d62445b440000, 0x1aac0ba2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 268, 137], checked_leaf (checkRow_sound (codes := [0x16a33501c45b440000, 0x16a03581c45b440000, 0x16a18d81c45b440000, 0x1ad40d81c45b440000, 0x1ad420a1c45b440000, 0x2c328a1c45b440000, 0x1ad18d81c45b440000, 0x2d88ca1c45b440000, 0x142b0d11c45b440000, 0x1ae424a1c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 268, 138], checked_leaf (checkRow_sound (codes := [0x2c56060c45b440000, 0x359a3a0c45b440000, 0x2d8a3a0c45b440000, 0x2a12074c45b440000, 0x105420acc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 268], checked_children (n := 0) [row561, row562, row563] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 273, 131], checked_leaf (checkRow_sound (codes := [0x18231816c45b440000, 0x11685816c45b440000, 0x15087316c45b440000, 0x16008c16c45b440000, 0x1b4443a2c45b440000, 0x182d5812c45b440000, 0x16844382c45b440000, 0x16e11162c45b440000, 0x1a505882c45b440000, 0x1ac88862c45b440000, 0x14585882c45b440000, 0x142b2162c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 273], checked_children (n := 0) [row559] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 131], checked_leaf (checkRow_sound (codes := [0x18236812345b440000, 0x156a6812345b440000, 0x115a4512345b440000, 0x1b4445a2345b440000, 0x1a8d05a2345b440000, 0x1b544582345b440000, 0x184a4516345b440000, 0x104a68a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 137], checked_leaf (checkRow_sound (codes := [0x162c6882345b440000, 0x15487502345b440000, 0x14868a2345b440000, 0x12eb1102345b440000, 0x1b544582345b440000, 0x1a0d4582345b440000, 0x1b4445a2345b440000, 0x1341aaa2345b440000, 0x18584512345b440000, 0x1ad11112345b440000, 0x16504512345b440000, 0x12cc11a2345b440000, 0x1b052ca2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 138], checked_leaf (checkRow_sound (codes := [0x162d6080b45b440000, 0x1549a500b45b440000, 0x12eb1400b45b440000, 0x1ad81080b45b440000, 0x14590580b45b440000, 0x12cc14a0b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 140], checked_leaf (checkRow_sound (codes := [0x16a37402345b440000, 0x1aa1aca2345b440000, 0x1ad426a2345b440000, 0x2c358a2445b440000, 0x2d88ba2445b440000, 0x3588ca2345b440000, 0x17642416345b440000, 0x1ae423a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x142c4512345b440000, 0x11684516345b440000, 0x15a6882345b440000, 0x2ab6112345b440000, 0x1b544512345b440000, 0x182d4512345b440000, 0x1b546812345b440000, 0x1a504582345b440000, 0x1ad91102345b440000, 0x14584582345b440000, 0x36564a2345b440000, 0x28b1112345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289, 266], checked_leaf (checkRow_sound (codes := [0x5d62d6080b45b440000, 0x55549a500b45b440006, 0x6b2eb1400b45b440000, 0x6bad81080b45b440000, 0x2d4590580b45b440000, 0x4d2cc14a0b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289], checked_children (n := 0) [row552, row553, row554, row555, row556, row557] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 131], checked_leaf (checkRow_sound (codes := [0x1ae34382245b440000, 0x175a4312245b440000, 0x105a4072245b440000, 0x1b534382245b440000, 0x13094ba2245b440000, 0x1a822b82245b440000, 0x130b0862245b440000, 0x105a4072245b440000, 0x185a4382245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 137], checked_leaf (checkRow_sound (codes := [0x16822c81a45b440000, 0x17598881a45b440000, 0x1a5908a1a45b440000, 0x1b534481a45b440000, 0x13094ca1a45b440000, 0x16822581a45b440000, 0x17682881a45b440000, 0x24b4d81a45b440000, 0x14584581a45b440000, 0x17590c01a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 138], checked_leaf (checkRow_sound (codes := [0x1b5a1c80a45b440000, 0xee96880a45b440000, 0x2696060a45b440000, 0x1a591d00a45b440000, 0x2c96060a45b440000, 0x1ad81880a45b440000, 0x17511d80a45b440000, 0x1a5823a0a45b440000, 0x14612c0ca45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 140], checked_leaf (checkRow_sound (codes := [0x169d5c02245b440000, 0x1aa05ea2445b440000, 0x16a06562445b440000, 0x1ad403a2445b440000, 0x2ca6062245b440000, 0x2d863a2245b440000, 0x3585ca2245b440000, 0x15856112545b440000, 0x105421ce545b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 145], checked_leaf (checkRow_sound (codes := [0x1ae35812245b440000, 0x25a6062245b440000, 0x1a8b4b12245b440000, 0x1b535812245b440000, 0x1b52e812245b440000, 0x34a0872245b440000, 0x25a6062245b440000, 0x1ad90b02245b440000, 0x28b0b12245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 161], checked_leaf (checkRow_sound (codes := [0x16636081a45b440000, 0x1acb0c01a45b440000, 0x1acb4881a45b440000, 0x1b422ca1a45b440000, 0x1b522c81a45b440000, 0x1751a581a45b440000, 0x1ad80881a45b440000, 0x1ad90c01a45b440000, 0x12cc0ca1a45b440000, 0x12ca0881a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290, 265], checked_leaf (checkRow_sound (codes := [0x2d6822c81a45b440001, 0x2b7598881a45b440001, 0x69a5908a1a45b440000, 0x5db534481a45b440000, 0x5d3094ca1a45b440000, 0x4d6822581a45b440000, 0x1b7682881a45b440000, 0x2c24b4d81a45b440001, 0x694584581a45b440000, 0x6b7590c01a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290], checked_children (n := 0) [row544, row545, row546, row547, row548, row549, row550] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 131], checked_leaf (checkRow_sound (codes := [0x1752e812245b440000, 0x1b544312545b440000, 0x12d34312245b440000, 0x13544072545b440000, 0x1ae8c5a2245b440000, 0x134b4b02245b440000, 0x13594862245b440000, 0x104b4d62245b440000, 0x12c00ba2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 137], checked_leaf (checkRow_sound (codes := [0x12c3a501a45b440000, 0x1acb8881a45b440000, 0x2d36081a45b440000, 0x1a586c01a45b440000, 0x1ac80ca1a45b440000, 0x17598581a45b440000, 0x134b4c01a45b440000, 0x1ad10d81a45b440000, 0x1a416881a45b440000, 0x16500d81a45b440000, 0x1b416d81a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 138], checked_leaf (checkRow_sound (codes := [0x12cd1d00a45b440000, 0xf4d6880a45b440000, 0x34d6060a45b440000, 0x1a5823a0a45b440000, 0x13595c00a45b440000, 0x104b6c60a45b440000, 0x16096c0ca45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 140], checked_leaf (checkRow_sound (codes := [0x16819d82245b440000, 0x168c5d82245b440000, 0x128a6c62245b440000, 0x1ad06b82245b440000, 0x19d14582245b440000, 0x2886076245b440000, 0x17611c16245b440000, 0x14585d12245b440000, 0x158b2912245b440000, 0x1ae123a2245b440000, 0x105101ae245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 145], checked_leaf (checkRow_sound (codes := [0x1342c516245b440000, 0x2d35882245b440000, 0x2d46062445b440000, 0x170c6b12245b440000, 0x2db0b12245b440000, 0x186ac512245b440000, 0x3508872445b440000, 0x17614b12245b440000, 0x14590d62245b440000, 0x36b23a2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 161], checked_leaf (checkRow_sound (codes := [0x1643a501a45b440000, 0x2d32881a45b440000, 0x1acb0c01a45b440000, 0x12da0881a45b440000, 0x1a6a2581a45b440000, 0x36b2d81a45b440000, 0x3696d81a45b440000, 0x1b0b2d81a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292, 162], checked_leaf (checkRow_sound (codes := [0x16e21d12245b440000, 0x145c6072245b440000, 0x174a5c02245b440000, 0x2da5c12245b440000, 0x17585d02245b440000, 0x174a4562245b440000, 0x3695ca2245b440000, 0x11d801a2245b440000, 0x1609690e245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292], checked_children (n := 0) [row536, row537, row538, row539, row540, row541, row542] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 131], checked_leaf (checkRow_sound (codes := [0x18538582345b440000, 0xb52e812545b440000, 0x16558b02445b440000, 0x12a3ab02445b440000, 0x144cc5a2445b440000, 0x194b4b02445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 137], checked_leaf (checkRow_sound (codes := [0x111ba882345b440000, 0xb53a882345b440000, 0x12e50d02345b440000, 0x19486d02345b440000, 0x13588d02345b440000, 0x1aa38582345b440000, 0x106b8582345b440000, 0x194b0d02345b440000, 0x1b0948a2345b440000, 0x1a2160a2345b440000, 0x1a886d12345b440000, 0x1a888d12345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 138], checked_leaf (checkRow_sound (codes := [0x116d6080b45b440000, 0xb5d6080b45b440000, 0x12e52500b45b440000, 0x195d04a0b45b440000, 0x1358ac00b45b440000, 0x1ac1a880b45b440000, 0x1ac0a880b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 140], checked_leaf (checkRow_sound (codes := [0x191c2ca2345b440000, 0x146c2ca2345b440000, 0x195a6c02345b440000, 0x1b0a4582345b440000, 0x1aa14582345b440000, 0x2ea7582345b440000, 0x2e47582345b440000, 0x2c474a2345b440000, 0x17213416345b440000, 0x142b2912345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 145], checked_leaf (checkRow_sound (codes := [0x19537012345b440000, 0xb42c516445b440000, 0x150a7512345b440000, 0x15b0d12345b440000, 0x1aa37012345b440000, 0x15cc512545b440000, 0x16a18d12345b440000, 0x1a5060a2345b440000, 0x1a5a8b02445b440000, 0x1aac23a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 161], checked_leaf (checkRow_sound (codes := [0x15437012345b440000, 0xa438516345b440000, 0x17488d02345b440000, 0x1494d16345b440000, 0x1aa37012345b440000, 0x14b8512345b440000, 0x1aa82d12345b440000, 0x1ac088a2345b440000, 0x1ac88d02345b440000, 0x1aa826a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 162], checked_leaf (checkRow_sound (codes := [0x10dd6081345b440000, 0x12e86501345b440000, 0x1a586c01345b440000, 0x1a5a6881345b440000, 0x171c2c81345b440000, 0x1a886cc1345b440000, 0x1b510581345b440000, 0x1ac06881345b440000, 0x1ac86c01345b440000, 0x166a0181345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 164], checked_leaf (checkRow_sound (codes := [0x1a9d6081345b440000, 0x134360a1345b440000, 0x1a436c01345b440000, 0x1a586c01345b440000, 0x12d06881345b440000, 0x135c2581345b440000, 0x1aca6c01345b440000, 0x1b584581345b440000, 0x1a894581345b440000, 0x184b7581345b440000, 0x16502981345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296, 259], checked_leaf (checkRow_sound (codes := [0x6611ba812345b440000, 0x26b53a812345b440000, 0x276654d02345b440001, 0x577238582345b440000, 0x1746985a2345b440000, 0x279594d02345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296], checked_children (n := 0) [row526, row527, row528, row529, row530, row531, row532, row533, row534] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522, 259], checked_leaf (checkRow_sound (codes := [0x2c02b4396145b440001, 0x2d56ae812145b440000, 0x6b340ab16145b440000, 0x6b840a876145b440000, 0x6b280a872145b440000, 0x2d04ae8a2145b440000, 0x2d0296d62145b440000, 0x6b340aba2145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522, 265], checked_leaf (checkRow_sound (codes := [0x2d6a02c81945b440001, 0x45159a501945b440006, 0x6bae8a881945b440000, 0x2da2b04a1945b440000, 0x2c35914a1945b440001, 0x2dad83581945b440000, 0x2c24b5581945b440001, 0x6585b7481945b440006, 0x69750a581945b440000, 0x2b6583081945b440000, 0x6b7591401945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522, 273], checked_leaf (checkRow_sound (codes := [0x4db2b5812145b440000, 0x2d168c516145b440000, 0x6a25a8862445b440000, 0x2b7218b16445b440000, 0x6a25a8862445b440000, 0x279ca08a2445b440000, 0x2d458c582145b440000, 0x2d42b2562145b440000, 0x2b4510b12545b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522, 289], checked_leaf (checkRow_sound (codes := [0x5d62d6081945b440000, 0x55549a501945b440006, 0x6b2eb1401945b440000, 0x6bad81081945b440000, 0x2d4590581945b440000, 0x4d2cc14a1945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522, 292], checked_leaf (checkRow_sound (codes := [0x452cd1d01145b440006, 0x26f4d6881145b440000, 0x2a34d6061145b440000, 0x2da5823a1145b440000, 0x2b3595c01145b440000, 0x2d04b6c61145b440000, 0x296096c0d145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522], checked_children (n := 0) [row520, row521, row522, row523, row524] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 524, 273], checked_leaf (checkRow_sound (codes := [0x4db221da2445b440000, 0x1baa01ea2445b440000, 0x2d6a10d62445b440000, 0x2c3654ba2445b440000, 0x2a2c398a2445b440000, 0x6a2c54862445b440000, 0x2d76843a2445b440000, 0x2c3588ba2445b440001, 0x2d42b0d62445b440000, 0x1c36563a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 524, 289], checked_leaf (checkRow_sound (codes := [0x2b6a37401c45b440006, 0x63aa1aca1c45b440006, 0x19ad426a1c45b440000, 0x2c2c358a2445b440000, 0x2c2d88ba2445b440001, 0x2c3588ca1c45b440001, 0x1b7642415c45b440000, 0x1dae423a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 524, 290], checked_leaf (checkRow_sound (codes := [0x2b69d5c01445b440006, 0x29aa05ea2445b440000, 0x2d6a06562445b440000, 0x19ad403a2445b440000, 0x6a2ca6061445b440000, 0x2c2d863a1445b440001, 0x2c3585ca1445b440001, 0x275856112c45b440000, 0x2905421cec45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 524], checked_children (n := 0) [row516, row517, row518] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577], checked_children (n := 1) [row515, row519, row525, row535, row543, row551, row558, row560, row564, row567, row569] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 265, 131], checked_leaf (checkRow_sound (codes := [0x17090580b49b440000, 0x1a9b0580b49b440000, 0x161d6400b49b440000, 0x1a914480b49b440000, 0x161a2c80b49b440000, 0x1a9a2c80b49b440000, 0x141b0480b49b440000, 0x14586c80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 265], checked_children (n := 0) [row512] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 266, 131], checked_leaf (checkRow_sound (codes := [0xf508d12159b440000, 0x175ac812149b440000, 0x114d6b02145b440000, 0x105a0172149b440000, 0x1b5a1982149b440000, 0x13295d02145b440000, 0xf0970a2145b440000, 0x1a815982149b440000, 0x128a0172149b440000, 0x185ac882149b440000, 0x13580162149b440000, 0x181d6b82149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 266, 137], checked_leaf (checkRow_sound (codes := [0x145a8481945b440000, 0x1758b081945b440000, 0x115d2501945b440000, 0x1acb2101949b440000, 0x35922a1945b440000, 0x1ad94181949b440000, 0x24b6a81945b440000, 0x17514c81949b440000, 0x181bac81949b440000, 0x16580181949b440000, 0x17592201945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 266], checked_children (n := 0) [row509, row510] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 268, 131], checked_leaf (checkRow_sound (codes := [0x166b1c00949b440000, 0x174b1c00949b440000, 0xe0b4480949b440000, 0x1a0a1c80949b440000, 0x1a5ae080949b440000, 0x164a0460949b440000, 0x104b6c60949b440000, 0x14596380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 268, 137], checked_leaf (checkRow_sound (codes := [0x2d94881949b440000, 0x12da0181949b440000, 0x135a0421949b440000, 0x14596181949b440000, 0x1aca0421949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 268, 138], checked_leaf (checkRow_sound (codes := [0x166ae102149b440000, 0x174ae102149b440000, 0xe0b4182149b440000, 0x11c141a2149b440000, 0x19ca0422149b440000, 0x140b0172149b440000, 0x2db0b12149b440000, 0x1a811832149b440000, 0x184b6162149b440000, 0x1458042e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 268], checked_children (n := 0) [row505, row506, row507] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273, 131], checked_leaf (checkRow_sound (codes := [0x17501e12149b440000, 0x17535812149b440000, 0x128a1d12149b440000, 0x105a0872149b440000, 0x1b5a0b82149b440000, 0x13586b02149b440000, 0x1a814b82149b440000, 0x120a43a2149b440000, 0x129a2b12149b440000, 0x128a0872149b440000, 0x18535882149b440000, 0x13580862149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273, 137], checked_leaf (checkRow_sound (codes := [0x17034481949b440000, 0x17530581949b440000, 0x1ac10581949b440000, 0x1acb0c01949b440000, 0x29b2881949b440000, 0x12d34081949b440000, 0x17522c81949b440000, 0x16580881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273, 138], checked_leaf (checkRow_sound (codes := [0x1758f080949b440000, 0x1758f080949b440000, 0x25b2060949b440000, 0x1acb2300949b440000, 0x1b5a1c80949b440000, 0x13095ca0949b440000, 0x16811d80949b440000, 0x15e12880949b440000, 0x2cb2060949b440000, 0x1ad94380949b440000, 0x1458c580949b440000, 0x13580460949b440000, 0x16580380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273, 140], checked_leaf (checkRow_sound (codes := [0xee16c80949b440000, 0x13595c00949b440000, 0x16881d80949b440000, 0x15d10580949b440000, 0x2d95880949b440000, 0x2d9a060949b440000, 0x12da0380949b440000, 0x166b2300949b440000, 0x12e94460949b440000, 0x1a896b80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273], checked_children (n := 0) [row500, row501, row502, row503] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 274, 131], checked_leaf (checkRow_sound (codes := [0x105a83a2145b440000, 0x195a2b12145b440000, 0x115b8312145b440000, 0x15416862145b440000, 0x1a915d82149b440000, 0xea105a2145b440000, 0x1a815582145b440000, 0x12a11da2145b440000, 0x105a8312145b440000, 0x105a2872145b440000, 0x185a2982149b440000, 0x1a2a2ba2145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 274], checked_children (n := 0) [row498] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 131], checked_leaf (checkRow_sound (codes := [0x145d4480b49b440000, 0x1a9b4480b49b440000, 0x1a9b0580b49b440000, 0x161d6400b49b440000, 0x174a6400b49b440000, 0x1a812d80b49b440000, 0x16034480b49b440000, 0x1a1b6080b49b440000, 0x181b2880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 137], checked_leaf (checkRow_sound (codes := [0x18590182b49b440000, 0x1ae32881a45b440000, 0x1433082b45b440000, 0x1a580ca1a45b440000, 0x2536081a45b440000, 0x15c30022549b440000, 0x17522581a45b440000, 0x17590c01a45b440000, 0x16580822b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 138], checked_leaf (checkRow_sound (codes := [0xf587080a55b440000, 0x17599880a45b440000, 0x19d92500a45b440000, 0x1b5a0c80b49b440000, 0x13296c00b45b440000, 0x1681a580a45b440000, 0x15e82880a45b440000, 0x1a4b4380a45b440000, 0x185a4480b49b440000, 0x17592300a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 140], checked_leaf (checkRow_sound (codes := [0x168d2980b49b440000, 0x174b2100b49b440000, 0x1a0a2180b49b440000, 0x1ad80420b49b440000, 0x17694180b49b440000, 0x1ac80420b49b440000, 0x12e96900b49b440000, 0x1a896980b49b440000, 0x12ca0420b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 145], checked_leaf (checkRow_sound (codes := [0x17536080b49b440000, 0x17536080b49b440000, 0x2cb2880b49b440000, 0x12ea3580b49b440000, 0x1b5a0c80b49b440000, 0x13586c00b49b440000, 0x16810d80b49b440000, 0x16884580b49b440000, 0x29b2880b49b440000, 0x16636400b49b440000, 0x14530580b49b440000, 0x1a894d80b49b440000, 0x12cb4080b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 146], checked_leaf (checkRow_sound (codes := [0xc5a3480a45b440000, 0x15b3080b45b440000, 0x19d82880a45b440000, 0x1a916c80b49b440000, 0x1a816c80a45b440000, 0x16216580b45b440000, 0x25b1880a45b440000, 0x1a436c00b49b440000, 0x1ae94580a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 266], checked_leaf (checkRow_sound (codes := [0x46f587080a55b440000, 0x6b7599880a45b440000, 0x579d92500a45b440000, 0x6bb5a0c80b49b440000, 0x553296c00b45b440000, 0x47681a580a45b440000, 0x575e82880a45b440000, 0x6ba4b4380a45b440000, 0x5d85a4480b49b440000, 0x6b7592300a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289, 268], checked_leaf (checkRow_sound (codes := [0x5968d2980b49b440000, 0x6b74b2100b49b440000, 0x6ba0a2180b49b440000, 0x59ad80420b49b440000, 0x5d7694180b49b440000, 0x6bac80420b49b440000, 0x192e96900b49b440000, 0x1da896980b49b440000, 0x4b2ca0420b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289], checked_children (n := 0) [row489, row490, row491, row492, row493, row494, row495, row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 131], checked_leaf (checkRow_sound (codes := [0x1a816310c49b440000, 0x1a9a2b10c49b440000, 0x29a0470c49b440000, 0x1a1a1c14c49b440000, 0xc586810c49b440000, 0x1a915d10c49b440000, 0x161a0460c49b440000, 0x101a2ba0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 137], checked_leaf (checkRow_sound (codes := [0x1a816111c49b440000, 0x1a9a2911c49b440000, 0x2ea0333449b440000, 0x15c20522449b440000, 0x101a29a1c49b440000, 0x17586201c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 138], checked_leaf (checkRow_sound (codes := [0x16d51810c45b440000, 0x154d1d00c45b440000, 0x2cb0860c49b440000, 0x158d9510c45b440000, 0xf5b4810c49b440000, 0xea83510c45b440000, 0x16c0cd10c49b440000, 0x15e12a10c45b440000, 0x2cb0860c49b440000, 0x1ad813a0c45b440000, 0x181d1da0c49b440000, 0x17591300c45b440000, 0x1450640cc49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 140], checked_leaf (checkRow_sound (codes := [0x1a9ae810c49b440000, 0xc594110c49b440000, 0x30b0330c49b440000, 0x21b6060c49b440000, 0x15c02c20c49b440000, 0x1ac35c00c49b440000, 0x158a6c22449b440000, 0x28b042cc49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 145], checked_leaf (checkRow_sound (codes := [0x1a815912449b440000, 0x1536862445b440000, 0x32a73a2445b440000, 0xec39502445b440000, 0x16c05d10c49b440000, 0x2136862449b440000, 0x1ac26b02449b440000, 0x165803a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 146], checked_leaf (checkRow_sound (codes := [0xedd0810c49b440000, 0x19411d14c45b440000, 0x15b6060c45b440000, 0x19d15410c45b440000, 0x1a9ae810c49b440000, 0xc294510c45b440000, 0x1acaa810c45b440000, 0x21b6060c49b440000, 0x1ac35c00c49b440000, 0x18410da0c49b440000, 0x1dd0ca0c49b440000, 0x1a6a14a0c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290, 161], checked_leaf (checkRow_sound (codes := [0x1a812911c49b440000, 0x2ea0631c49b440000, 0x2aa6c11c45b440000, 0x1a936811c49b440000, 0x16cc4511445b440000, 0x30b0831c49b440000, 0x15c20422c49b440000, 0x1ac26c01c49b440000, 0x17586301445b440000, 0x16c20421455b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290], checked_children (n := 0) [row481, row482, row483, row484, row485, row486, row487] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 131], checked_leaf (checkRow_sound (codes := [0x171ce812245b440000, 0x1ad22b12245b440000, 0x129d4312245b440000, 0x1a0a6862245b440000, 0x134a5d02245b440000, 0xe880da2245b440000, 0x12885da2245b440000, 0x12c04562245b440000, 0x1a506ba2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 137], checked_leaf (checkRow_sound (codes := [0x1719a881a45b440000, 0x164c6501a45b440000, 0x29d6081a45b440000, 0x1a436501a45b440000, 0x1ac860a1a45b440000, 0x1ac06581a45b440000, 0x1b510581a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 138], checked_leaf (checkRow_sound (codes := [0x174d5880a45b440000, 0x12e91d00a45b440000, 0x3592860a45b440000, 0x1a5903a0a45b440000, 0x1a4b1d00a45b440000, 0x134aec00a45b440000, 0xf598580a45b440000, 0x19e94580a45b440000, 0x16414380a45b440000, 0x12c02c60a45b440000, 0x1758240ca45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 140], checked_leaf (checkRow_sound (codes := [0x1682f582245b440000, 0xe818d82245b440000, 0x1282eca2245b440000, 0x19d06d82245b440000, 0x17500b82245b440000, 0x2832872245b440000, 0x17611d12245b440000, 0x14631e16245b440000, 0x15e10c16245b440000, 0x128d33a2245b440000, 0x10500cae245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 145], checked_leaf (checkRow_sound (codes := [0x169cc512245b440000, 0x29b9882245b440000, 0x2d32862245b440000, 0x17036b12245b440000, 0x2d86b12245b440000, 0x17585d02245b440000, 0x160a5d82245b440000, 0x1cd4ca2245b440000, 0x16504562245b440000, 0x1a4a03a2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 146], checked_leaf (checkRow_sound (codes := [0x16691d00a45b440000, 0x2eb1880a45b440000, 0x2592860a45b440000, 0x1a4b2b00a45b440000, 0x12d15880a45b440000, 0xe0a2580a45b440000, 0x160ae580a45b440000, 0x19d12d80a45b440000, 0x1ac11d80a45b440000, 0x1e96d80a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 161], checked_leaf (checkRow_sound (codes := [0x169ba081a45b440000, 0x29d2881a45b440000, 0x1ac86c01a45b440000, 0x12d06881a45b440000, 0x134a6c01a45b440000, 0x160a6581a45b440000, 0x16414181a45b440000, 0x1ad80581a45b440000, 0x17510581a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 162], checked_leaf (checkRow_sound (codes := [0x18d19916251b440000, 0x29b6062245b440000, 0x2dd7322251b440000, 0x29b9c22255b440000, 0xc4a4512245b440000, 0x30a4336251b440000, 0x11836d22251b440000, 0x20a452e251b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 265], checked_leaf (checkRow_sound (codes := [0x55719a881a45b440000, 0x5564c6501a45b440001, 0x5429d6081a45b440000, 0x45a436501a45b440000, 0x65ac860a1a45b440000, 0x65ac06581a45b440000, 0x15b510581a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292, 273], checked_leaf (checkRow_sound (codes := [0x4569cc512245b440000, 0x5429b9882245b440000, 0x642d32862245b440000, 0x457036b12245b440000, 0x542d86b12245b440000, 0x457585d02245b440000, 0x6560a5d82245b440000, 0x641cd4ca2245b440000, 0x456504562245b440000, 0x15a4a03a2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292], checked_children (n := 0) [row470, row471, row472, row473, row474, row475, row476, row477, row478, row479] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 131], checked_leaf (checkRow_sound (codes := [0x35b8480b49b440000, 0x14db8480b49b440000, 0x10e96c00b49b440000, 0x10eb2c00b49b440000, 0x16632c00b49b440000, 0x10534480b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 137], checked_leaf (checkRow_sound (codes := [0xdd4480b49b440000, 0x14d9a880b49b440000, 0x12e32500b49b440000, 0x12e32500b49b440000, 0x129d20a0b49b440000, 0x1ac20580b49b440000, 0x1acc0580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 138], checked_leaf (checkRow_sound (codes := [0x175c6080b49b440000, 0x175c6080b49b440000, 0xad96600b45b440000, 0x1a594c00b49b440000, 0x1ac95400b45b440000, 0x1a8b4c80b49b440000, 0x194bac00b45b440000, 0x18598580b45b440000, 0x17094180b49b440000, 0x17414280b45b440000, 0x1a5b4880b49b440000, 0x1a5b5080b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 140], checked_leaf (checkRow_sound (codes := [0x12e92900b49b440000, 0x1ac92900b49b440000, 0x105a2180b49b440000, 0x16882980b49b440000, 0x1a502420b49b440000, 0x1a6b4880b49b440000, 0x1a596020b49b440000, 0x1a596100b49b440000, 0x174a2980b49b440000, 0x184b4d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 145], checked_leaf (checkRow_sound (codes := [0x171ba080b49b440000, 0x171ba080b49b440000, 0x1a586c00b49b440000, 0x1a5a2880b49b440000, 0x1a8a6c80b49b440000, 0x1a536c00b49b440000, 0x17094180b49b440000, 0x1a5a6880b49b440000, 0x1a1b2c00b49b440000, 0x174a0580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 146], checked_leaf (checkRow_sound (codes := [0x2dc0c80b49b440000, 0x12e90d00b49b440000, 0x1ac92900b49b440000, 0x1ac15080b45b440000, 0x170aac80b45b440000, 0x110a2580b45b440000, 0x3586d80b49b440000, 0x1ac02980b49b440000, 0x1a595400b45b440000, 0x26a6d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 161], checked_leaf (checkRow_sound (codes := [0x18dba081345b440000, 0x1a9ba081345b440000, 0x1ac86c01345b440000, 0x1ac06881345b440000, 0x16636c01345b440000, 0x1a0a6cc1345b440000, 0x17414181345b440000, 0x1a5a6881345b440000, 0x1a586c01345b440000, 0x17580581345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 162], checked_leaf (checkRow_sound (codes := [0x14e52812345b440000, 0x14d1a912349b440000, 0x2ed9522351b440000, 0x2c316a2345b440000, 0x171aa812345b440000, 0x2c34112349b440000, 0x5c4236351b440000, 0x12901522351b440000, 0x1a535402345b440000, 0x14532c22349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 164], checked_leaf (checkRow_sound (codes := [0x66129a2349b440000, 0x16c36601345b440000, 0x161b7401345b440000, 0x16437401345b440000, 0x12837081345b440000, 0x1a53ac01345b440000, 0x10506581345b440000, 0x2e86d81345b440000, 0x1a880d81345b440000, 0x1ac03581345b440000, 0x34b4d81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296, 259], checked_leaf (checkRow_sound (codes := [0x4635b8480b49b440000, 0x674db8480b49b440000, 0x570e96c00b49b440001, 0x570eb2c00b49b440001, 0x576632c00b49b440000, 0x670534480b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296], checked_children (n := 0) [row459, row460, row461, row462, row463, row464, row465, row466, row467, row468] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 131], checked_leaf (checkRow_sound (codes := [0x17082b80c49b440000, 0x1a9a2b80c49b440000, 0x161d6300c49b440000, 0x29dab80c49b440000, 0x12916060c49b440000, 0x141b4310c49b440000, 0x14116070c49b440000, 0x1a9b4310c49b440000, 0x14530070c49b440000, 0x141b0380c49b440000, 0x14586b80c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 137], checked_leaf (checkRow_sound (codes := [0x18594181c49b440000, 0x1ae2a881c45b440000, 0x161d6101c49b440000, 0x143a881c45b440000, 0x1acb0901c49b440000, 0x3590aa1c45b440000, 0x1442c514c49b440000, 0x2d36111c49b440000, 0x14093314c49b440000, 0x1410c694c49b440000, 0x141b0181c49b440000, 0x14586981c49b440000, 0x14510911c49b440000, 0x28383b0c49b440000, 0x128a63a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 138], checked_leaf (checkRow_sound (codes := [0x185a1982449b440000, 0x1ae55880c45b440000, 0xe1d6902449b440000, 0x14a6862445b440000, 0x1acb0b00c49b440000, 0x19d91500c45b440000, 0x14410574c45b440000, 0x1ad14b10c49b440000, 0x14091314c45b440000, 0x14564580c49b440000, 0x146b0d10c49b440000, 0x145b1e80c45b440000, 0x14510b10c49b440000, 0x1a835310c55b440000, 0x1a8a64a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 140], checked_leaf (checkRow_sound (codes := [0x145a1910c49b440000, 0x14512910c49b440000, 0x2db0b10c49b440000, 0x15812830c49b440000, 0x170a5d10c49b440000, 0x14693114c49b440000, 0x158d6910c49b440000, 0x14595980c49b440000, 0x158a6522449b440000, 0x1a896b20c49b440000, 0x1a896c20c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 145], checked_leaf (checkRow_sound (codes := [0x1752f080c49b440000, 0x1752f080c49b440000, 0x2cae880c49b440000, 0x25b0860c49b440000, 0x1acb0b00c49b440000, 0x19d900a0c49b440000, 0x29b5880c49b440000, 0x2cb0860c49b440000, 0x2d36310c49b440000, 0x1583ad10c49b440000, 0x17535810c49b440000, 0x3510870c49b440000, 0x158d4d10c49b440000, 0x14510b10c49b440000, 0x28b6310c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 146], checked_leaf (checkRow_sound (codes := [0xecd4880c49b440000, 0x129d5902449b440000, 0x2c55880c45b440000, 0x14b2860c45b440000, 0x19ca4d02449b440000, 0x17421822449b440000, 0x141a1912c49b440000, 0x141d3510c49b440000, 0x1ad12b10c45b440000, 0x17035d10c49b440000, 0x141a1982449b440000, 0x1aa81d80c45b440000, 0x19d84522449b440000, 0x14504b12449b440000, 0x28d5510c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 161], checked_leaf (checkRow_sound (codes := [0x18582981c49b440000, 0x1ae35881445b440000, 0x143a881c45b440000, 0x19d90d01445b440000, 0x17422021c49b440000, 0x141a1912c49b440000, 0x17022031c49b440000, 0x17034d11c49b440000, 0x14524581c49b440000, 0x158ba511445b440000, 0x28d4331455b440000, 0x28d4d11445b440000, 0x1a894b22c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 162], checked_leaf (checkRow_sound (codes := [0xce5a8a2445b440000, 0x191d5902455b440000, 0x2ca4862449b440000, 0x17285d02445b440000, 0x19d20522449b440000, 0x2c36862445b440000, 0x2d853a2445b440000, 0x1d856a2445b440000, 0x18420da2449b440000, 0x158a6522449b440000, 0x17585302445b440000, 0x17539822449b440000, 0x1a8a61a2449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 164], checked_leaf (checkRow_sound (codes := [0x171d5881445b440000, 0xcdd2902449b440000, 0x21d5881445b440000, 0x2532861445b440000, 0x19d84d02449b440000, 0x19da5502445b440000, 0x17111822449b440000, 0x14684d12c49b440000, 0x158b2e11445b440000, 0x1ac05d81445b440000, 0x19d22c22449b440000, 0x1a8a6b22449b440000, 0x128c6c21455b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 168], checked_leaf (checkRow_sound (codes := [0x14cd4881c49b440000, 0xb1d5882c45b440000, 0x14e95902449b440000, 0x1aca4b02449b440000, 0x1ac85501c45b440000, 0x1a911822449b440000, 0x1a832911c49b440000, 0x14112831c49b440000, 0x141b9111c55b440000, 0x146a6911c49b440000, 0x1ac22c21c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321, 268], checked_leaf (checkRow_sound (codes := [0x4d45a1910c49b440000, 0x674512910c49b440000, 0x1a2db0b10c49b440000, 0x575812830c49b440000, 0x4370a5d10c49b440000, 0x674693114c49b440000, 0x1758d6910c49b440000, 0x6b4595980c49b440000, 0x6398b21a0c49b440000, 0x4da896b20c49b440000, 0x67a896c20c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321], checked_children (n := 0) [row447, row448, row449, row450, row451, row452, row453, row454, row455, row456, row457] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 268], checked_leaf (checkRow_sound (codes := [0x1c2d94880b49b440000, 0x1b2da0180b49b440000, 0x4b35a0420b49b440000, 0x6b4596180b49b440000, 0x4baca0420b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 273], checked_leaf (checkRow_sound (codes := [0x5d7034480b49b440000, 0x1d7530580b49b440001, 0x1dac10580b49b440000, 0x6bacb0c00b49b440000, 0x1c29b2880b49b440000, 0x1b2d34080b49b440000, 0x5d7522c80b49b440000, 0x6b6580880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 274], checked_leaf (checkRow_sound (codes := [0x66c5b8480949b440000, 0x16e5d2500949b440001, 0x5415ba080b45b440000, 0x45a296500b45b440000, 0x5c25aa080b45b440000, 0x55ad80580b45b440000, 0x6785a2c80949b440000, 0x65aa82580b45b440000, 0x65a594580b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 289], checked_leaf (checkRow_sound (codes := [0x1d8590182b49b440001, 0x5dae32881345b440000, 0x541433082b45b440000, 0x4da580ca1345b440000, 0x5c2536081345b440000, 0x575c30022c49b440000, 0x4d7522581345b440000, 0x6b7590c01345b440000, 0x596580821d49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 296], checked_leaf (checkRow_sound (codes := [0x660dd4481949b440000, 0x174d9a881949b440000, 0x172e32501949b440001, 0x572e32501949b440000, 0x1729d20a1949b440000, 0x57ac20581949b440000, 0x17acc0581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521, 321], checked_leaf (checkRow_sound (codes := [0x1d8594182349b440001, 0x5dae2a882345b440000, 0x6b61d6102349b440001, 0x54143a882345b440000, 0x6bacb0902349b440000, 0x2c3590aa2345b440001, 0x4d442c516149b440000, 0x1a2d36112349b440000, 0x1b4093316149b440000, 0x1b410c696149b440000, 0x6b41b0182349b440000, 0x6b4586982349b440000, 0x6b4510912349b440000, 0x1c28383b2149b440000, 0x1d28a63a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521], checked_children (n := 0) [row440, row441, row442, row443, row444, row445] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578], checked_children (n := 1) [row439, row446, row458, row469, row480, row488, row497, row499, row504, row508, row511, row513] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x1ad30581345b440000, 0x17090581345b440000, 0x1ae90c01345b440000, 0x18534481345b440000, 0x1ad22c81345b440000, 0x16c22c81345b440000, 0x168b0c81345b440000, 0x16c00c81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 265], checked_children (n := 0) [row436] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 266, 131], checked_leaf (checkRow_sound (codes := [0x16695c01145b440000, 0x17591c01145b440000, 0xc592881145b440000, 0x1aca1c81145b440000, 0x12896c61145b440000, 0x1acae081145b440000, 0x16510461145b440000, 0x168b2381145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x1ac95401945b440000, 0x14511581945b440000, 0x14511581945b440000, 0x1a856c81945b440000, 0x17494441945b440000, 0x1a516a81945b440000, 0x16c16281945b440000, 0x168b2281945b440000, 0x16c1a041945b440000, 0x174b2201945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 266], checked_children (n := 0) [row433, row434] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0x161ca302c45b440000, 0x17082b81445b440000, 0x145c6b81445b440000, 0x105a6061445b440000, 0x174a5c01445b440000, 0x17585c01445b440000, 0xc594181445b440000, 0x18581ca1445b440000, 0x21d2ba1445b440000, 0x16520461445b440000, 0x16806511445b440000, 0x16884311445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 268, 137], checked_leaf (checkRow_sound (codes := [0x161ca501c45b440000, 0x14588581c45b440000, 0x145c6a81c45b440000, 0x128a6041c45b440000, 0x128da2a1c45b440000, 0x2ac7511c45b440000, 0x14505581c45b440000, 0x1450a981c45b440000, 0x12d05511c45b440000, 0x21aa0a1c45b440000, 0x2ca6c41c45b440000, 0x2dc7281c45b440000, 0x16884211c45b440000, 0x12d102a1c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 268, 138], checked_leaf (checkRow_sound (codes := [0x174ae200c45b440000, 0xf58a500c45b440000, 0xc594280c45b440000, 0x198b0440c45b440000, 0x19d14280c45b440000, 0x174aa300c45b440000, 0x1450ab80c45b440000, 0x1450ab80c45b440000, 0x12d0b560c45b440000, 0x22b6060c45b440000, 0x174a2340c45b440000, 0x1adc1380c45b440000, 0x16812a10c45b440000, 0x12d014a0c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 268], checked_children (n := 0) [row429, row430, row431] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x1ad35811445b440000, 0x1a502b11445b440000, 0x1ad01d11445b440000, 0x160a0871445b440000, 0x1aea6301445b440000, 0x17590b01445b440000, 0x1aca0b81445b440000, 0x170b4b81445b440000, 0x2d3ab81445b440000, 0x12d84061445b440000, 0x1ac35881445b440000, 0x16510861445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x1ad35011c45b440000, 0x16501511c45b440000, 0x1ad01611c45b440000, 0x2ca0851c45b440000, 0x1ac94a01c45b440000, 0x10414aa1c45b440000, 0x1ada6201c45b440000, 0x2ea0a81c45b440000, 0x2e35081c45b440000, 0x17484041c45b440000, 0x16c22a81c45b440000, 0x1ad80841c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273, 138], checked_leaf (checkRow_sound (codes := [0x1aea5a02445b440000, 0xf591500c45b440000, 0x1aca1a80c45b440000, 0x198b2040c45b440000, 0x1ac95300c45b440000, 0x104153a0c45b440000, 0x1ada5302445b440000, 0x2ca1162445b440000, 0x176a4262445b440000, 0x17494340c45b440000, 0x1acac280c45b440000, 0x16510260c45b440000, 0x1ad80340c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a1a1aa2445b440000, 0xf0a32a2445b440000, 0x1a886a62445b440000, 0x1a8a6b42445b440000, 0x174a5a02445b440000, 0xf585502445b440000, 0x18581aa2445b440000, 0x198b0142445b440000, 0x174a5302445b440000, 0x146053a2445b440000, 0x1b0a53a2445b440000, 0x1ad0a962445b440000, 0x21a98a2445b440000, 0x16520262445b440000, 0x17420342445b440000, 0x19ca6a02445b440000, 0x17584262445b440000, 0x19eb02a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273], checked_children (n := 0) [row424, row425, row426, row427] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274, 131], checked_leaf (checkRow_sound (codes := [0x1ad82b81145b440000, 0x1ae92301145b440000, 0x2dce581145b440000, 0x144b2061145b440000, 0x1aeb1c01145b440000, 0xf0b4481145b440000, 0x14415c81145b440000, 0x184b5d81145b440000, 0x2dd6381145b440000, 0x12d80461145b440000, 0x1aca2b81145b440000, 0x16c02381145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274, 137], checked_leaf (checkRow_sound (codes := [0x1ad82a81945b440000, 0x1ae92201945b440000, 0x18582a81945b440000, 0x128b2041945b440000, 0x184954a1945b440000, 0x175c1481945b440000, 0x1adb1401945b440000, 0x2d81581945b440000, 0x2d8a881945b440000, 0x17480441945b440000, 0x16ea2281945b440000, 0x16c02281945b440000, 0x16c12041945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274, 138], checked_leaf (checkRow_sound (codes := [0x1ad0ea82145b440000, 0xe0b42a2145b440000, 0x1050eaa2145b440000, 0x15c16c42145b440000, 0x170aab82145b440000, 0x175c1382145b440000, 0x1adaa302145b440000, 0x2ca1462145b440000, 0x140b0272145b440000, 0x17010352145b440000, 0x160d1a16145b440000, 0x16c10342145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274, 140], checked_leaf (checkRow_sound (codes := [0x16651d02145b440000, 0x145d5a82145b440000, 0x105b0262145b440000, 0x128b0342145b440000, 0xf4b6202145b440000, 0xe882a82145b440000, 0x1858e2a2145b440000, 0x19d12c42145b440000, 0x1ac0a316145b440000, 0x1850ab82145b440000, 0x12d0ab12145b440000, 0x1350ad62145b440000, 0x25518a2145b440000, 0x16502262145b440000, 0x17402342145b440000, 0x15e91502145b440000, 0x16881a12145b440000, 0x15e19416145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274, 145], checked_leaf (checkRow_sound (codes := [0x1ad09e12145b440000, 0x1aa0f512145b440000, 0x160a0272145b440000, 0x2ca0352145b440000, 0x1aeb1a02145b440000, 0x14415a82145b440000, 0x170b5a82145b440000, 0x15c16c42145b440000, 0x184953a2145b440000, 0x1adb1302145b440000, 0x2ea1382145b440000, 0x2ca1462145b440000, 0x2ea9882145b440000, 0x12d80262145b440000, 0x17480342145b440000, 0x19c96a02145b440000, 0x16880352145b440000, 0x3596a12145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274], checked_children (n := 0) [row418, row419, row420, row421, row422] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0x1a812b11445b440000, 0xe8c6e11445b440000, 0x171b0311445b440000, 0x14586061445b440000, 0x1a8a5d11445b440000, 0xe812911445b440000, 0x14435811445b440000, 0x14605895445b440000, 0x1a98e8a1445b440000, 0x16884561445b440000, 0x2e323a1445b440000, 0x16806381445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 276], checked_children (n := 0) [row416] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 131], checked_leaf (checkRow_sound (codes := [0x1ad34481345b440000, 0x145d4481345b440000, 0x1ad30581345b440000, 0x1aea6401345b440000, 0x17590c01345b440000, 0x1aca0c81345b440000, 0x184b4581345b440000, 0x1a832881345b440000, 0x1ac36081345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 137], checked_leaf (checkRow_sound (codes := [0x1ad34481a45b440000, 0x14590581a45b440000, 0x1ad34481a45b440000, 0x1a0bad81a45b440000, 0x1ac94c01a45b440000, 0x14510d81a45b440000, 0x1ada6401a45b440000, 0x2d80d81a45b440000, 0x2d32881a45b440000, 0x1a514d81a45b440000, 0x16c22581a45b440000, 0x174b0c01a45b440000, 0x16416881a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 138], checked_leaf (checkRow_sound (codes := [0x16696200b45b440000, 0xf592500a45b440000, 0x1aca2280b45b440000, 0x15c16880a45b440000, 0x1ac96300a45b440000, 0x14512b80a45b440000, 0x1b056580b45b440000, 0x135a8380d45b440000, 0x1acb0280b45b440000, 0x174b2300a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 140], checked_leaf (checkRow_sound (codes := [0x161d1d02245b440000, 0x18582a82345b440000, 0x198b6e82245b440000, 0x174a6202345b440000, 0xf586502245b440000, 0x185822a2345b440000, 0x19d14182245b440000, 0x174a6302245b440000, 0x14506b82245b440000, 0x12d06b12245b440000, 0x21b18a2245b440000, 0x1adc0382245b440000, 0x15e86502245b440000, 0x15d1a512245b440000, 0x12d103a2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 145], checked_leaf (checkRow_sound (codes := [0x1ad21e12245b440000, 0x1a502a12345b440000, 0x1aa03512345b440000, 0x1aea6202345b440000, 0xf590d02245b440000, 0x1aca0a82345b440000, 0x170b4a82345b440000, 0x1ac94b02245b440000, 0x10414ba2245b440000, 0x1ada6302245b440000, 0x2ea0b82245b440000, 0x2e35882245b440000, 0x19c94d02245b440000, 0x1ac34282345b440000, 0x19ca20a2245b440000, 0x3594d12245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 146], checked_leaf (checkRow_sound (codes := [0x1a482aa0b45b440000, 0x1ada1c80a45b440000, 0x1aeb2200b45b440000, 0x14416280b45b440000, 0x184b6a80b45b440000, 0x184963a0a45b440000, 0x1adb2300a45b440000, 0x2d82b80a45b440000, 0x2d95880a45b440000, 0x19c96c00a45b440000, 0x1acc8580b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 148], checked_leaf (checkRow_sound (codes := [0x1a815a12445b440000, 0x171a3212345b440000, 0x170aab12445b440000, 0x1a8a6a12345b440000, 0x14434212345b440000, 0x14604296345b440000, 0x158b6112245b440000, 0x16506b12245b440000, 0x17634312245b440000, 0x140a4396245b440000, 0x1a9942a2345b440000, 0x19d14582245b440000, 0x17586302245b440000, 0x17046882345b440000, 0x140b6312245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 266], checked_leaf (checkRow_sound (codes := [0x6b6696200b45b440001, 0x26f592500a45b440000, 0x6baca2280b45b440000, 0x275c16880a45b440000, 0x2bac96300a45b440000, 0x294512b80a45b440000, 0x45b056580b45b440000, 0x6535a8380d45b440000, 0x5dacb0280b45b440000, 0x2b74b2300a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 268], checked_leaf (checkRow_sound (codes := [0x5561d1d02245b440006, 0x1d8582a82345b440000, 0x1798b6e82245b440000, 0x6b74a6202345b440001, 0x26f586502245b440000, 0x1b85822a2345b440000, 0x279d14182245b440000, 0x2b74a6302245b440000, 0x294506b82245b440000, 0x2d2d06b12245b440000, 0x2c21b18a2245b440000, 0x1badc0382245b440000, 0x275e86502245b440000, 0x175d1a512245b440000, 0x192d103a2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289, 274], checked_leaf (checkRow_sound (codes := [0x5da482aa0b45b440000, 0x2dada1c80a45b440000, 0x4baeb2200b45b440001, 0x6b4416280b45b440000, 0x6984b6a80b45b440000, 0x2b84963a0a45b440000, 0x2badb2300a45b440000, 0x282d82b80a45b440000, 0x2c2d95880a45b440000, 0x279c96c00a45b440000, 0x55acc8580b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289], checked_children (n := 0) [row405, row406, row407, row408, row409, row410, row411, row412, row413, row414] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 131], checked_leaf (checkRow_sound (codes := [0x171b8382245b440000, 0x17586b02245b440000, 0x171b8382245b440000, 0x10586862245b440000, 0x1ad05d82245b440000, 0xc4b41a2245b440000, 0x1a505da2245b440000, 0x100a6872245b440000, 0x120a6ba2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 137], checked_leaf (checkRow_sound (codes := [0x171b8481a45b440000, 0x17586c01a45b440000, 0x171b8481a45b440000, 0x17416881a45b440000, 0x1a5a6c01a45b440000, 0x175c0c81a45b440000, 0x3536c81a45b440000, 0x1a5a0581a45b440000, 0x1a836c81a45b440000, 0x17486c01a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 138], checked_leaf (checkRow_sound (codes := [0x1ad0ec80a45b440000, 0xc590580a45b440000, 0x1ac0e580a45b440000, 0x1a8b2b80a45b440000, 0x1a5b6300a45b440000, 0x14512b80a45b440000, 0x1b0ae580a45b440000, 0x1a416c60a45b440000, 0x24b6060a45b440000, 0x13515880a45b440000, 0x16891d80a45b440000, 0x17495c00a45b440000, 0x100b2c0ca45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 140], checked_leaf (checkRow_sound (codes := [0x14e51d02445b440000, 0x14539d82245b440000, 0x18530262445b440000, 0x19d14682245b440000, 0x16e2e202445b440000, 0xc580d82245b440000, 0x1a8b4b82245b440000, 0x1752a302445b440000, 0x14514b82245b440000, 0x13506d62245b440000, 0x16102562245b440000, 0x1a835882245b440000, 0x15e31502445b440000, 0x15e18c16245b440000, 0x12d00ca2245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x1a915e12245b440000, 0x17019d12245b440000, 0x1a500572245b440000, 0x165c5a02445b440000, 0x1ac05d82245b440000, 0x1aca5302445b440000, 0x1a535302445b440000, 0x2ca0c62245b440000, 0x12d20262445b440000, 0x19c86a02545b440000, 0x17086b12245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0x175c1c80a45b440000, 0x17595c00a45b440000, 0x175c1c80a45b440000, 0x10594460a45b440000, 0x1a6aec00a45b440000, 0xf0ba580a45b440000, 0x186aec80a45b440000, 0x184ba3a0a45b440000, 0x175c2380a45b440000, 0x35b6380a45b440000, 0x2ca2460a45b440000, 0x24b6060a45b440000, 0x1ac95c00a45b440000, 0x1a8b5c80a45b440000, 0x19d80580a45b440000, 0x1acc1d80a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 148], checked_leaf (checkRow_sound (codes := [0x1a839d12245b440000, 0x14e81d12245b440000, 0x14534462245b440000, 0x170b6312245b440000, 0xe818d12245b440000, 0x141cc512245b440000, 0x158b4a12445b440000, 0x16514b12245b440000, 0x171b8312245b440000, 0x170a4072245b440000, 0x10535ca2245b440000, 0x19d00d82245b440000, 0x17435c02245b440000, 0x17035882245b440000, 0x140b4c0e245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 161], checked_leaf (checkRow_sound (codes := [0x1a1c2ca1a45b440000, 0x1a9c2c81a45b440000, 0x170d3581a45b440000, 0x1ad06c81a45b440000, 0x1853ac81a45b440000, 0x1a8b2981a45b440000, 0x170c6c81a45b440000, 0x1ac3ac01a45b440000, 0x13506881a45b440000, 0x1ac86c01a45b440000, 0x1ac844a1a45b440000, 0x1acc0581a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 265], checked_leaf (checkRow_sound (codes := [0x5571b8481a45b440000, 0x557586c01a45b440000, 0x5571b8481a45b440000, 0x157416881a45b440000, 0x45a5a6c01a45b440000, 0x5575c0c81a45b440000, 0x443536c81a45b440000, 0x15a5a0581a45b440000, 0x65a836c81a45b440000, 0x557486c01a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290, 273], checked_leaf (checkRow_sound (codes := [0x5571b9812245b440000, 0x5571b9812245b440000, 0x542506872245b440000, 0x65a405da2245b440000, 0x65ac05d82245b440000, 0x45a5a6b02245b440000, 0x443536b82245b440000, 0x542ca0c62245b440000, 0x6424a6862245b440000, 0x55ac86b02245b440000, 0x557086b12245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290], checked_children (n := 0) [row394, row395, row396, row397, row398, row399, row400, row401, row402, row403] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x1a816311445b440000, 0x1a8a6b11445b440000, 0x28a4471445b440000, 0x1a885c15445b440000, 0xe816111445b440000, 0x185a5d11445b440000, 0x16884461445b440000, 0x12806ba1445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 137], checked_leaf (checkRow_sound (codes := [0x1680a511c45b440000, 0x1a8a6a11c45b440000, 0x2d04451c45b440000, 0x3508595c45b440000, 0x12d05415c45b440000, 0x1750b111c45b440000, 0x160a5415c45b440000, 0x12806aa1c45b440000, 0x160b4281c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 138], checked_leaf (checkRow_sound (codes := [0x1a88e214c45b440000, 0xe816210c45b440000, 0x1d00c56445b440000, 0x1d02a94c45b440000, 0x12d0a314c45b440000, 0x1750b310c45b440000, 0x2d08c62445b440000, 0x16882260c45b440000, 0x251508cc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 140], checked_leaf (checkRow_sound (codes := [0x18511aa2c45b440000, 0xc6332a2c45b440000, 0x14636262c45b440000, 0x17036342c45b440000, 0x17054382c45b440000, 0x1842e2a2c45b440000, 0xc510aa2c45b440000, 0x1852ea12c45b440000, 0x158a6442c45b440000, 0x158a0a82c45b440000, 0x1002a3a2c45b440000, 0x10050ba2c45b440000, 0x1602a316c45b440000, 0x17046462c45b440000, 0x10036216c45b440000, 0x19895416c45b440000, 0x10521a16c45b440000, 0x198a8c16c45b440000, 0x160a1382c45b440000, 0x16008d82c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 145], checked_leaf (checkRow_sound (codes := [0x1a815a12445b440000, 0x14504272445b440000, 0x2d04352445b440000, 0x18585aa2445b440000, 0x18685aa2445b440000, 0x158b4c42445b440000, 0x100a53a2445b440000, 0x25053a2445b440000, 0x2d08c62445b440000, 0x16884262445b440000, 0x19d102a2445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x1a8b5a10c45b440000, 0x28a2270c45b440000, 0x2d02350c45b440000, 0xe81aa10c45b440000, 0x185aea10c45b440000, 0x1d02454c45b440000, 0x1ad0a314c45b440000, 0x160aa314c45b440000, 0x2d0a460c45b440000, 0x12815aa0c45b440000, 0x19d01580c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x180b1a12c45b440000, 0x18535a12c45b440000, 0x522272c45b440000, 0x2822352c45b440000, 0x3042b96c45b440000, 0x1842e216c45b440000, 0xc0b0a12c45b440000, 0x1802c2b2c45b440000, 0x1806456c45b440000, 0x1814a96c45b440000, 0x1282a316c45b440000, 0x17058b12c45b440000, 0x202a3a2c45b440000, 0x2846462c45b440000, 0x14422262c45b440000, 0x198814a2c45b440000, 0x10035aa2c45b440000, 0x19808d82c45b440000, 0x2015396c45b440000, 0x20a888ec45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 161], checked_leaf (checkRow_sound (codes := [0x1a812a11c45b440000, 0x3508396c45b440000, 0x1a886215c45b440000, 0x185a6a11c45b440000, 0x1d02995445b440000, 0x12d06315445b440000, 0x160a6315445b440000, 0x19d104a1445b440000, 0x160b4381445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292, 162], checked_leaf (checkRow_sound (codes := [0x16839d11445b440000, 0x2836071445b440000, 0x3502b95445b440000, 0xe810d11445b440000, 0x3500b95445b440000, 0x17518b11445b440000, 0x2d06461445b440000, 0x19d00d81445b440000, 0x251488d445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292], checked_children (n := 0) [row384, row385, row386, row387, row388, row389, row390, row391, row392] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x169b8481345b440000, 0x35b8481345b440000, 0x1a586c01345b440000, 0x12cc6c01345b440000, 0x1ac86c01345b440000, 0x14482981345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 137], checked_leaf (checkRow_sound (codes := [0x169b8282345b440000, 0x35b8282345b440000, 0x1a586a02345b440000, 0x144a6842345b440000, 0x1a0ab0a2345b440000, 0x17585502345b440000, 0x1b0a5582345b440000, 0x1660a1a2345b440000, 0x2ca6852345b440000, 0x2ca6a12345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x134b6200b45b440000, 0x1ac8a500b45b440000, 0x2c94280b45b440000, 0x18590440b45b440000, 0x160b4280b45b440000, 0x1ad8ac00b45b440000, 0x1b0aac80b45b440000, 0x1a88ad80b45b440000, 0x128b6040b45b440000, 0x128b5080b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x10cc2aa2345b440000, 0x2cc2a82345b440000, 0x1ac32a02345b440000, 0x10530542345b440000, 0x1a858582345b440000, 0x16636202345b440000, 0x1ac2a502345b440000, 0x2ca0a82345b440000, 0x18580c42345b440000, 0x1a8a0a82345b440000, 0x16e2a812345b440000, 0x16e2a812345b440000, 0x146408b2345b440000, 0x14432842345b440000, 0x18535082345b440000, 0x17431502345b440000, 0x168d1512345b440000, 0x170c8c16345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 145], checked_leaf (checkRow_sound (codes := [0x17117212345b440000, 0x1281aa12345b440000, 0x2504552345b440000, 0x165c5a02445b440000, 0x1ac85502345b440000, 0x18590142345b440000, 0x1aaa6b02445b440000, 0x120c55a2345b440000, 0x1ac20342445b440000, 0x1a4a6a02345b440000, 0x1a5102a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x16dc2280b45b440000, 0x1a596200b45b440000, 0x144b4440b45b440000, 0x134b6200b45b440000, 0x185a2280b45b440000, 0x160b6440b45b440000, 0x186aac80b45b440000, 0x1b50a580b45b440000, 0x130b6040b45b440000, 0x1a4b5400b45b440000, 0x1ac01580b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x140d6216345b440000, 0x1463aa12345b440000, 0x14534442345b440000, 0x145d5612345b440000, 0x1453aa12345b440000, 0x14094a12345b440000, 0x145a4052345b440000, 0x145b0a12345b440000, 0x1682ab12445b440000, 0x1a854d12345b440000, 0x1a8a1582345b440000, 0x1a808d82345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 161], checked_leaf (checkRow_sound (codes := [0x1a9c2c81345b440000, 0x35c2581345b440000, 0x18597581345b440000, 0x16e06c81345b440000, 0x1a5a6c01345b440000, 0x160b4181345b440000, 0x17586c01345b440000, 0x1b0a6c81345b440000, 0x128a6881345b440000, 0x1a4a6c01345b440000, 0x1ac14581345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 162], checked_leaf (checkRow_sound (codes := [0x10e12aa2345b440000, 0x1ac3ac01345b440000, 0x1a898581345b440000, 0x131bac01345b440000, 0x2c80d81345b440000, 0x3594d81345b440000, 0x1ac3ac01345b440000, 0x12e14d81345b440000, 0x1283a881345b440000, 0x1643ac01345b440000, 0x1ac00d81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 164], checked_leaf (checkRow_sound (codes := [0x140d2a12345b440000, 0x1453aa12345b440000, 0x2822552345b440000, 0x28c1696345b440000, 0x1443a216345b440000, 0x140b0a12345b440000, 0x2806456345b440000, 0x2814a96345b440000, 0x12e2a016345b440000, 0x1a858d12345b440000, 0x1a8814a2345b440000, 0x1a808d82345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296, 259], checked_leaf (checkRow_sound (codes := [0x4769b8481345b440000, 0x1635b8481345b440000, 0x57a586c01345b440000, 0x572cc6c01345b440001, 0x57ac86c01345b440000, 0x674482981345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296], checked_children (n := 0) [row372, row373, row374, row375, row376, row377, row378, row379, row380, row381, row382] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 131], checked_leaf (checkRow_sound (codes := [0x1ad22b81445b440000, 0x17082b81445b440000, 0x1ae90b01445b440000, 0x353ab81445b440000, 0x144b0861445b440000, 0x1ad34311445b440000, 0x2d06071445b440000, 0x16834311445b440000, 0x14580871445b440000, 0x168b0b81445b440000, 0x16c00b81445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x1ad22a81c45b440000, 0x14588581c45b440000, 0x1ae90a01c45b440000, 0x18522a81c45b440000, 0x128b0841c45b440000, 0x135110a1c45b440000, 0x1ad34211c45b440000, 0x17006051c45b440000, 0x35a8d11c45b440000, 0x16834211c45b440000, 0x168b0a81c45b440000, 0x16c00a81c45b440000, 0x1ad10841c45b440000, 0x185a8d11c45b440000, 0x14096a11c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x2d04272445b440000, 0x17004352445b440000, 0x35aab10c45b440000, 0x168a1a10c45b440000, 0x14580270c45b440000, 0x168b1a80c45b440000, 0x1ad10340c45b440000, 0x185a9d10c45b440000, 0x100b2a0cc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 140], checked_leaf (checkRow_sound (codes := [0x161d5a02445b440000, 0x17015a82445b440000, 0xf586a02445b440000, 0x105a4262445b440000, 0x128a4342445b440000, 0x135083a2445b440000, 0x181742a2445b440000, 0x2a86862445b440000, 0x15886842445b440000, 0x158850a2445b440000, 0x19d85502445b440000, 0x14504272445b440000, 0x19d15512445b440000, 0x1b505aa2445b440000, 0x19ea11a2445b440000, 0x12d193a2445b440000, 0x100b510e445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x1ad21a82c45b440000, 0x1a881a82c45b440000, 0x10621aa2c45b440000, 0x34b0a62c45b440000, 0x13510b42c45b440000, 0x2d29882c45b440000, 0x2550862c45b440000, 0x15c10842c45b440000, 0x19cb0a02c45b440000, 0x1b52c282c45b440000, 0x1ac14a62c45b440000, 0x19d12a12c45b440000, 0x100a6316c45b440000, 0x1b0a8b12c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0x1ad15a80c45b440000, 0x1ae91a00c45b440000, 0x35d5a80c45b440000, 0x144b0260c45b440000, 0x128b0340c45b440000, 0x1ada1a10c45b440000, 0x2d10270c45b440000, 0x17010350c45b440000, 0x19cb1500c45b440000, 0x16ea1a80c45b440000, 0x16c01a80c45b440000, 0x19d802a0c45b440000, 0x1ad04342445b440000, 0x1b0a9d10c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0x10662aa2445b440000, 0x18585aa2445b440000, 0x21d5aa2445b440000, 0x14584262445b440000, 0x160a4342445b440000, 0x1a8d13a2445b440000, 0x1a9742a2445b440000, 0x1a8a6a62445b440000, 0x1dd96a2445b440000, 0x2e31aa2445b440000, 0x16805a82445b440000, 0x19d011a2445b440000, 0x16830342445b440000, 0x1a8853a2445b440000, 0x170850a2445b440000, 0x140b5312445b440000, 0x140b510e445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 161], checked_leaf (checkRow_sound (codes := [0x1a422aa1c45b440000, 0x18582a81c45b440000, 0x1ad22a81c45b440000, 0x1a89a3a1445b440000, 0x1ad21a12c45b440000, 0x35a8b12c45b440000, 0x19cb0d01445b440000, 0x16821d11445b440000, 0x19d12d11445b440000, 0x185a8d11c45b440000, 0x1b0a8d11c45b440000, 0x14096b11445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 162], checked_leaf (checkRow_sound (codes := [0x161d5a02445b440000, 0xee86a02445b440000, 0x171c1d81445b440000, 0x144a4262445b440000, 0x135103a1445b440000, 0x14030571445b440000, 0x35a6b11445b440000, 0x19ca5502445b440000, 0x16885d81445b440000, 0x19d801a1445b440000, 0x185a5d11445b440000, 0x1b0a5d11445b440000, 0x100b290d445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 164], checked_leaf (checkRow_sound (codes := [0x18519aa2445b440000, 0x1b545d02445b440000, 0x185a6a62445b440000, 0x170a7342445b440000, 0x1a8c83a2445b440000, 0x1b0a6a62445b440000, 0x1dd96a2445b440000, 0x1a805aa2445b440000, 0x19d011a2445b440000, 0x1a8d93a2445b440000, 0x1b51510e445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 168], checked_leaf (checkRow_sound (codes := [0x169d5a02445b440000, 0x2cc2a81c45b440000, 0x1a5a5a02445b440000, 0x144a4342445b440000, 0x1a8c83a2445b440000, 0x180a4551c45b440000, 0x2d46e11c45b440000, 0x1a585501c45b440000, 0x1a895511c45b440000, 0x1ac011a1c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 266], checked_leaf (checkRow_sound (codes := [0x4a2e14270c45b440000, 0x4b7014350c45b440000, 0x4435aab10c45b440000, 0x5d68a1a10c45b440000, 0x6b4580270c45b440000, 0x6b68b1a80c45b440000, 0x6bad10340c45b440000, 0x4585a9d10c45b440000, 0x4500b2a0cc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321, 268], checked_leaf (checkRow_sound (codes := [0x6929d5a02c45b440006, 0x1b04c1aa2c45b440000, 0x4d04c5aa2c45b440000, 0x6b4484262c45b440000, 0x4b6084342c45b440000, 0x159c086a2c45b440000, 0x2c2955882c45b440000, 0x642a86862c45b440000, 0x4c2586b42c45b440001, 0x443546b12c45b440000, 0x279d85502c45b440000, 0x4c34a6a62c45b440000, 0x179e15512c45b440000, 0x6404a5896c45b440000, 0x459c15116c45b440000, 0x1b4095312c45b440000, 0x45409510ec45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321], checked_children (n := 0) [row358, row359, row360, row361, row362, row363, row364, row365, row366, row367, row368, row369, row370] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 131], checked_leaf (checkRow_sound (codes := [0x1ad05d81445b440000, 0x1ae85c01445b440000, 0xc594181445b440000, 0x1ad05c81445b440000, 0x106215a0c51b440000, 0x14d0cc11455b440000, 0x16520461445b440000, 0x1a9ae081445b440000, 0x16504461445b440000, 0x16d04311445b440000, 0x16884311445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x14d0ca12455b440000, 0x17420441c45b440000, 0x161a0221c51b440000, 0x16916281c45b440000, 0x16d04211c45b440000, 0x16884211c45b440000, 0x12d04141c51b440000, 0x12e443a2445b440000, 0x12d04221c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 138], checked_leaf (checkRow_sound (codes := [0x1ad0ea80c45b440000, 0x1ae8e200c45b440000, 0xc594280c45b440000, 0x1ad0e280c45b440000, 0x198b0440c45b440000, 0x11d102a0c45b440000, 0x14502a70c45b440000, 0x17002b50c45b440000, 0x1db5410c45b440000, 0x1ad70280c45b440000, 0x16502260c45b440000, 0x16d01a10c45b440000, 0x12d00b40c51b440000, 0x185b5310c45b440000, 0x100b150cc45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x1752e202445b440000, 0xee2a502445b440000, 0xc5a0a82445b440000, 0x1050caa0c51b440000, 0x198a0c42445b440000, 0x11d02a20c51b440000, 0x170c5a14c51b440000, 0x17500a60c51b440000, 0x16500b40c51b440000, 0x16501320c51b440000, 0x172a1c22455b440000, 0x16e22262445b440000, 0x19e21522c51b440000, 0x17021a14c51b440000, 0x15828032455b440000, 0x12d01320c51b440000, 0x12d0802cc51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0x1ad05a82c45b440000, 0x1ae85a02445b440000, 0x1ad05a82445b440000, 0x106211a2c51b440000, 0x198b0142445b440000, 0x14d0e210c55b440000, 0x16520262445b440000, 0x17420342445b440000, 0x16658322c51b440000, 0x1a9ac282445b440000, 0x16504262445b440000, 0x15d20222c51b440000, 0x12d04340c51b440000, 0x129a0222c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 146], checked_leaf (checkRow_sound (codes := [0xf0baa80c45b440000, 0xe882a80c45b440000, 0x140ae280c45b440000, 0x358e2a0c45b440000, 0x19d12c40c45b440000, 0x170d5a10c45b440000, 0x16502260c45b440000, 0x17402340c45b440000, 0x19cb5400c45b440000, 0x14601a94c45b440000, 0x16881a10c45b440000, 0x19d11510c45b440000, 0x16802350c45b440000, 0x35b5410c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0x1ac2e203445b440000, 0xc4a0a82c45b440000, 0x31ae282c45b440000, 0x1060a9a0c51b440000, 0x19880c42c45b440000, 0x1182ad22c51b440000, 0x18d70282c45b440000, 0x16022262c45b440000, 0x15d01520c51b440000, 0x16821a12c45b440000, 0x16c21a13445b440000, 0x15e08034c51b440000, 0x12822b40c51b440000, 0x12a233a0c51b440000, 0x12d01520c51b440000, 0x12e21322c51b440000, 0x1282802ec51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x1ad06a81c45b440000, 0x1ae86201c45b440000, 0x1ad06281c45b440000, 0x106229a1451b440000, 0x11d04521451b440000, 0x14d06211c55b440000, 0x161a0321451b440000, 0x16658521c51b440000, 0x1a9b0281c45b440000, 0x15d20521451b440000, 0x12e444a1c45b440000, 0x129a0521451b440000, 0x12d04321451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 162], checked_leaf (checkRow_sound (codes := [0x108af1a1451b440000, 0xc580d81445b440000, 0x1a82e581445b440000, 0x1a506b21451b440000, 0x14d02161455b440000, 0x16102b21451b440000, 0x166c1d21451b440000, 0x16821d11445b440000, 0x15e20035451b440000, 0x12e21ca1445b440000, 0x12901d21451b440000, 0x12d0402d451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0x1852e2a2445b440000, 0xc606aa2445b440000, 0x1862e2a2445b440000, 0x198b4c42445b440000, 0x198a0aa2445b440000, 0x16822262445b440000, 0x19d014a2445b440000, 0x1a835aa2445b440000, 0x1dc8ea2445b440000, 0x1b0a13a2445b440000, 0x1b508d0e445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 168], checked_leaf (checkRow_sound (codes := [0x1683aa81c45b440000, 0x1743a201c45b440000, 0x2ca0a81c45b440000, 0x18580c41c45b440000, 0x12822a21c51b440000, 0x16102141c55b440000, 0x14d01421c55b440000, 0x175c1521c51b440000, 0x16901521c51b440000, 0x17108035c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x21518a2c45b440000, 0x22a6062c45b440000, 0x3436316c45b440000, 0x1da5412c45b440000, 0x1e19036c51b440000, 0x29d1a82c45b440000, 0x3586262c45b440000, 0x1835036c51b440000, 0x2dc5a82c45b440000, 0x5858b2c45b440000, 0x1e35522c51b440000, 0x14036312c45b440000, 0x185a5312c45b440000, 0x10115036c51b440000, 0x100b1316c45b440000, 0x100b110ec45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322], checked_children (n := 0) [row345, row346, row347, row348, row349, row350, row351, row352, row353, row354, row355, row356] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 259], checked_leaf (checkRow_sound (codes := [0x4dad30581345b440000, 0x1d7090581345b440000, 0x6bae90c01345b440000, 0x4d8534481345b440000, 0x4dad22c81345b440001, 0x5d6c22c81345b440000, 0x6b68b0c81345b440000, 0x6b6c00c81345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 266], checked_leaf (checkRow_sound (codes := [0x2bac95400b45b440000, 0x294511580b45b440000, 0x454511580b45b440000, 0x45a856c80b45b440000, 0x6b7494440b45b440000, 0x2da516a80b45b440000, 0x5d6c16280b45b440000, 0x6b68b2280b45b440000, 0x4b6c1a040b45b440000, 0x2b74b2200b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 268], checked_leaf (checkRow_sound (codes := [0x5561ca502345b440006, 0x1d4588582345b440000, 0x4d45c6a82345b440000, 0x4b28a6042345b440000, 0x1d28da2a2345b440000, 0x542ac7512345b440000, 0x294505582345b440000, 0x45450a982345b440000, 0x2d2d05512345b440000, 0x2c21aa0a2345b440000, 0x5c2ca6c42345b440001, 0x2a2dc7282345b440000, 0x6b6884212345b440000, 0x192d102a2345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 273], checked_leaf (checkRow_sound (codes := [0x2dad35012345b440000, 0x1d6501512345b440000, 0x1bad01612345b440000, 0x6a2ca0852345b440000, 0x2bac94a02345b440000, 0x2b0414aa2345b440000, 0x2bada6202345b440000, 0x2a2ea0a82345b440000, 0x2c2e35082345b440000, 0x6b7484042345b440000, 0x5d6c22a82345b440000, 0x6bad80842345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 274], checked_leaf (checkRow_sound (codes := [0x4dad82a80b45b440000, 0x6bae92200b45b440000, 0x4d8582a80b45b440000, 0x4b28b2040b45b440000, 0x2b84954a0b45b440000, 0x5575c1480b45b440000, 0x2badb1400b45b440000, 0x282d81580b45b440000, 0x2c2d8a880b45b440000, 0x6b7480440b45b440000, 0x4b6ea2280b45b440000, 0x6b6c02280b45b440000, 0x6b6c12040b45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 276], checked_leaf (checkRow_sound (codes := [0x1d280ac16345b440000, 0x55a846e12345b440000, 0x5d71b0212345b440000, 0x4b60a6042345b440000, 0x1570aac12345b440000, 0x2d6505512345b440000, 0x65650a912345b440000, 0x2b7635012345b440000, 0x2940a5096345b440000, 0x4d2912aa2345b440000, 0x6a2e322a2345b440001, 0x6b6806282345b440000, 0x6b6832042345b440000, 0x2b7586202345b440000, 0x1b40b6212345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 289], checked_leaf (checkRow_sound (codes := [0x2dad34481345b440000, 0x1d4590581345b440000, 0x2dad34481345b440000, 0x1da0bad81345b440000, 0x2bac94c01345b440000, 0x294510d81345b440000, 0x2bada6401345b440000, 0x282d80d81345b440000, 0x2c2d32881345b440000, 0x2da514d81345b440000, 0x2d6c22581345b440000, 0x2b74b0c01345b440000, 0x1b6416881345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 290], checked_leaf (checkRow_sound (codes := [0x5571b8481345b440000, 0x557586c01345b440000, 0x5571b8481345b440000, 0x157416881345b440000, 0x45a5a6c01345b440000, 0x5575c0c81345b440000, 0x443536c81345b440000, 0x15a5a0581345b440000, 0x65a836c81345b440000, 0x557486c01345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 296], checked_leaf (checkRow_sound (codes := [0x6969ba202345b440006, 0x1c25a84a2345b440000, 0x4c25c62a2345b440000, 0x4b44a6042345b440000, 0x1d46baa82345b440000, 0x2c2dc5512345b440000, 0x2d6c05512345b440000, 0x656c0a912345b440000, 0x4c2ca6c42345b440001, 0x2c2ea6a82345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521, 321], checked_leaf (checkRow_sound (codes := [0x4dad22a82345b440000, 0x1d4588582345b440000, 0x6bae90a02345b440000, 0x4d8522a82345b440000, 0x4b28b0842345b440000, 0x1535110a2345b440000, 0x4dad34212345b440000, 0x6b7006052345b440000, 0x4435a8d12345b440000, 0x5d6834212345b440000, 0x6b68b0a82345b440000, 0x6b6c00a82345b440000, 0x6bad10842345b440000, 0x4585a8d12345b440000, 0x1b4096a12345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521], checked_children (n := 0) [row334, row335, row336, row337, row338, row339, row340, row341, row342, row343] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 265], checked_leaf (checkRow_sound (codes := [0x2dad35011c45b440000, 0x1d6501511c45b440000, 0x1bad01611c45b440000, 0x6a2ca0851c45b440000, 0x2bac94a01c45b440000, 0x2b0414aa1c45b440000, 0x2bada6201c45b440000, 0x2a2ea0a81c45b440000, 0x2c2e35081c45b440000, 0x6b7484041c45b440000, 0x5d6c22a81c45b440000, 0x6bad80841c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 266], checked_leaf (checkRow_sound (codes := [0x4baea5a02445b440001, 0x26f591500c45b440000, 0x6baca1a80c45b440000, 0x5798b2040c45b440000, 0x2bac95300c45b440000, 0x2b04153a0c45b440000, 0x2bada5302445b440000, 0x542ca1162445b440000, 0x4b76a4262445b440001, 0x6b7494340c45b440000, 0x5dacac280c45b440000, 0x6b6510260c45b440000, 0x6bad80340c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 274], checked_leaf (checkRow_sound (codes := [0x2bad09e10c45b440000, 0x65aa0f510c45b440000, 0x6b60a0270c45b440000, 0x6a2ca0350c45b440000, 0x4baeb1a00c45b440001, 0x6b4415a80c45b440000, 0x6b70b5a80c45b440000, 0x675c16c40c45b440000, 0x2b84953a0c45b440000, 0x2badb1300c45b440000, 0x2a2ea1380c45b440000, 0x542ca1460c45b440000, 0x2c2ea9880c45b440000, 0x6b2d80260c45b440000, 0x6b7480340c45b440000, 0x279c96a00c45b440000, 0x6b6880350c45b440000, 0x263596a10c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 276], checked_leaf (checkRow_sound (codes := [0x1da015a12c45b440000, 0x6829b9a82c45b440006, 0x6a20a4272c45b440000, 0x6a2c04352c45b440000, 0x5da085a16c45b440000, 0x6a2635a82c45b440001, 0x6a2685aa2c45b440000, 0x561c00c56c45b440000, 0x2d2c05316c45b440000, 0x443236b82c45b440000, 0x2a24053a2c45b440000, 0x542c08c62c45b440000, 0x5da1ac282c45b440000, 0x6b6084262c45b440000, 0x179c102a2c45b440000, 0x6a2c20352c45b440000, 0x2634a6a12c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 289], checked_leaf (checkRow_sound (codes := [0x2bad21e11445b440000, 0x1da502a11c45b440000, 0x15aa03511c45b440000, 0x4baea6201c45b440001, 0x26f590d01445b440000, 0x6baca0a81c45b440000, 0x6b70b4a81c45b440000, 0x2bac94b01445b440000, 0x2b0414ba1445b440000, 0x2bada6301445b440000, 0x2a2ea0b81445b440000, 0x2c2e35881445b440000, 0x279c94d01445b440000, 0x5dac34281c45b440000, 0x179ca20a1445b440000, 0x263594d11445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 296], checked_leaf (checkRow_sound (codes := [0x577117211c45b440000, 0x17281aa11c45b440000, 0x562504551c45b440000, 0x4b65c5a02445b440001, 0x27ac85501c45b440000, 0x578590141c45b440000, 0x45aaa6b02445b440000, 0x2720c55a1c45b440000, 0x6bac20342445b440000, 0x27a4a6a01c45b440000, 0x17a5102a1c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529, 321], checked_leaf (checkRow_sound (codes := [0x4dad21a82545b440000, 0x1da881a82545b440000, 0x4d0621aa2545b440000, 0x5c34b0a62545b440000, 0x4d3510b42545b440000, 0x2c2d29882545b440000, 0x642550862545b440000, 0x575c10842545b440000, 0x279cb0a02545b440000, 0x4db52c282545b440000, 0x4dac14a62545b440000, 0x179d12a12545b440000, 0x6500a6316545b440000, 0x45b0a8b12545b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529], checked_children (n := 0) [row326, row327, row328, row329, row330, row331, row332] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580], checked_children (n := 1) [row325, row333, row344, row357, row371, row383, row393, row404, row415, row417, row423, row428, row432, row435, row437] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 265, 131], checked_leaf (checkRow_sound (codes := [0x2d2a812385b440000, 0xad22911391b440000, 0xaea0811385b440000, 0xa8d4811385b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 265], checked_children (n := 0) [row322] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 266, 131], checked_leaf (checkRow_sound (codes := [0x142a0172189b440000, 0xad14b11191b440000, 0xa514461185b440000, 0xaea0311185b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 266, 137], checked_leaf (checkRow_sound (codes := [0x17040195989b440000, 0x16a82509985b440000, 0x16a82509985b440000, 0x156d1101991b440000, 0x17056911989b440000, 0x1705aa11985b440000, 0x1aaa8811991b440000, 0xaea0211985b440000, 0x115a0141991b440000, 0x195a8581985b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 266], checked_children (n := 0) [row319, row320] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 268, 131], checked_leaf (checkRow_sound (codes := [0x15514b12189b440000, 0x154a0460989b440000, 0x1542870991b440000, 0x1a854310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 268, 137], checked_leaf (checkRow_sound (codes := [0x16ca3109991b440000, 0x16a00189991b440000, 0x142b0809991b440000, 0x102a6809991b440000, 0x15514c11989b440000, 0x15580141991b440000, 0x16a80221991b440000, 0x1a854111989b440000, 0x1ac08521989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 268, 138], checked_leaf (checkRow_sound (codes := [0x2a3ab82989b440000, 0x1508b82991b440000, 0x3508b82989b440000, 0x16c08c62989b440000, 0x1423ac12989b440000, 0xd094842991b440000, 0xe84a822991b440000, 0x2556162989b440000, 0x16a02222991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 268], checked_children (n := 0) [row315, row316, row317] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273, 131], checked_leaf (checkRow_sound (codes := [0x14aa2b12189b440000, 0x14ad4062189b440000, 0xad22b11191b440000, 0x17408862189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273, 137], checked_leaf (checkRow_sound (codes := [0x3554d81989b440000, 0x1506a81991b440000, 0x156d0a01991b440000, 0x12a06d09991b440000, 0x14aa2c11989b440000, 0x35408b1989b440000, 0xae35011991b440000, 0x115a0841991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a856b80989b440000, 0x16a82308d85b440000, 0x156d1300991b440000, 0x16a1460991b440000, 0x142a0470989b440000, 0x1a8403b0989b440000, 0xaea9810991b440000, 0xa514260c85b440000, 0x115a0340991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273, 140], checked_leaf (checkRow_sound (codes := [0x1aca2b08991b440000, 0x16a00388991b440000, 0x12a16b08991b440000, 0x2b6068991b440000, 0x15515c10989b440000, 0x154a0160c89b440000, 0x15580340991b440000, 0x18551314991b440000, 0xa8a0270991b440000, 0x142b5310991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273], checked_children (n := 0) [row310, row311, row312, row313] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274, 131], checked_leaf (checkRow_sound (codes := [0x2d54312185b440000, 0x14aa0562189b440000, 0xa8d6b11185b440000, 0xa8d4311185b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274, 137], checked_leaf (checkRow_sound (codes := [0x16983509991b440000, 0x142a6009991b440000, 0x17146015c89b440000, 0x102a6809991b440000, 0x2d54411985b440000, 0x16940581989b440000, 0x17655011985b440000, 0xa8d4211985b440000, 0x15106841c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274, 138], checked_leaf (checkRow_sound (codes := [0xd5c8814c91b440000, 0xea22d08c91b440000, 0x17150314c89b440000, 0x16a20068c91b440000, 0xaea2a60c85b440000, 0xd514840c91b440000, 0x18849da0c91b440000, 0x15114340c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274, 140], checked_leaf (checkRow_sound (codes := [0x1ac14b08d91b440000, 0x142b0308991b440000, 0x102b4308991b440000, 0x1b0b0068991b440000, 0x16a1c10989b440000, 0x15402560989b440000, 0x15502b40991b440000, 0x18549914c91b440000, 0x1a841d10989b440000, 0xf0aad10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274, 145], checked_leaf (checkRow_sound (codes := [0x16e8330a185b440000, 0x15645d00c91b440000, 0x16a05d08c91b440000, 0x1721606a185b440000, 0xad09c12985b440000, 0xad80262185b440000, 0x195a0342185b440000, 0xf5a9502185b440000, 0x156a4340c91b440000, 0x1b1a8322c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274], checked_children (n := 0) [row304, row305, row306, row307, row308] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x14554310991b440000, 0xa8a4561191b440000, 0x15518310989b440000, 0x3556b10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 137], checked_leaf (checkRow_sound (codes := [0x17206609995b440000, 0x16a12909991b440000, 0x15685601991b440000, 0x10226809d91b440000, 0x14554111991b440000, 0x15518111989b440000, 0x3556911989b440000, 0x11504541991b440000, 0x19544581d85b440000, 0x16e28322c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x16a12b08c85b440000, 0x16a12b08c85b440000, 0x1568b300991b440000, 0x150a560991b440000, 0x86a1a10991b440000, 0xa0a2260d85b440000, 0x17201d10989b440000, 0x11502b40991b440000, 0x19542b80d85b440000, 0x141508cd85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0x2ed0ba0c89b440000, 0x1a846ba0c89b440000, 0x1a832ba0c89b440000, 0x1a846d60c89b440000, 0x2ab4c60c89b440000, 0xf5421a0c89b440000, 0x3235ca0c89b440000, 0xee08ea0c89b440000, 0x1b541d20c89b440000, 0x1685002cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 145], checked_leaf (checkRow_sound (codes := [0x1ac05da2189b440000, 0x15685303191b440000, 0x18231d08d91b440000, 0x2c0a962189b440000, 0x155cc812989b440000, 0x16054162189b440000, 0x16c08322189b440000, 0x11504342991b440000, 0x16a80322189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0xc2b410a191b440000, 0x17230316189b440000, 0x10234308d91b440000, 0x16a0086a191b440000, 0x17229812999b440000, 0x3555912989b440000, 0xf501222191b440000, 0x15034342191b440000, 0x16849822191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276], checked_children (n := 0) [row297, row298, row299, row300, row301, row302] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 131], checked_leaf (checkRow_sound (codes := [0x2d28312585b440000, 0xad20d11391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 137], checked_leaf (checkRow_sound (codes := [0xf544614c89b440000, 0xf0340d4c89b440000, 0x156d0901a91b440000, 0x102a480ab91b440000, 0x2d28411d85b440000, 0xc5a8698d89b440000, 0x1aa34811a91b440000, 0x195a8881d85b440000, 0x16c05022b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 138], checked_leaf (checkRow_sound (codes := [0x15018394a85b440000, 0x154a2314a85b440000, 0x156d0b00a91b440000, 0x1705ab10a85b440000, 0x1aaa5810a91b440000, 0x195a8380d85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 140], checked_leaf (checkRow_sound (codes := [0x1aca0d08b91b440000, 0x1b0a0588b91b440000, 0x102a4508b91b440000, 0x15506c10b89b440000, 0x16a80320a91b440000, 0x18551114b91b440000, 0x142b5110b91b440000, 0x1ac08320d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 145], checked_leaf (checkRow_sound (codes := [0x1a952b00c89b440000, 0x2e07580b89b440000, 0x156d0b00a91b440000, 0x16a06508b91b440000, 0x14aa2c10b89b440000, 0x181aa214b91b440000, 0xae35810a91b440000, 0x142a6a10b91b440000, 0x16950022389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 146], checked_leaf (checkRow_sound (codes := [0x16e82908b91b440000, 0x17144316489b440000, 0x102a4508b91b440000, 0x2d41c10d85b440000, 0xf5a9400d85b440000, 0x16909022391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 148], checked_leaf (checkRow_sound (codes := [0x154063c0a95b440000, 0x15687300a91b440000, 0x1022450ab91b440000, 0x14642910b91b440000, 0xd514520a91b440000, 0x19544382d85b440000, 0x190b2820a91b440000, 0x16e28522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 266], checked_leaf (checkRow_sound (codes := [0x295018394a85b440000, 0x2d54a2314a85b440000, 0x2b56d0b00a91b440000, 0x59705ab10a85b440000, 0x5daaa5810a91b440000, 0x6595a8380d85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 268], checked_leaf (checkRow_sound (codes := [0x1daca0d08b91b440000, 0x53b0a0588b91b440000, 0x4302a4508b91b440000, 0x1d5506c10b89b440000, 0x6b6a80320a91b440000, 0x1b8551114b91b440000, 0x1b42b5110b91b440000, 0x59ac08320d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 274], checked_leaf (checkRow_sound (codes := [0x5d6e82908b91b440000, 0x596e44d02389b440000, 0x4302a4508b91b440000, 0x2c2d41c10d85b440000, 0x46f5a9400d85b440000, 0x6b6909022391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289, 276], checked_leaf (checkRow_sound (codes := [0x2354063c0a95b440000, 0x235687300a91b440000, 0x43022450ab91b440000, 0x2d4642910b91b440000, 0x26d514520a91b440000, 0x639544380d99b440000, 0x2790b2820a91b440000, 0x596e28522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289], checked_children (n := 0) [row285, row286, row287, row288, row289, row290, row291, row292, row293, row294, row295] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 131], checked_leaf (checkRow_sound (codes := [0x140a5072285b440000, 0x8e14310a95b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 137], checked_leaf (checkRow_sound (codes := [0x19586501a85b440000, 0x1b522981a89b440000, 0x15687101a91b440000, 0x168050b1a85b440000, 0x176a5011a85b440000, 0x195a4581a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 138], checked_leaf (checkRow_sound (codes := [0x1a8b4b80a89b440000, 0x154a2314a85b440000, 0x15698b00a91b440000, 0x16a2160a91b440000, 0x8502c70a85b440000, 0x1b0aab10a85b440000, 0x176a9810a85b440000, 0x195a2b80a85b440000, 0x14a288ca85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 140], checked_leaf (checkRow_sound (codes := [0x1ad14b08c91b440000, 0x142a4308c91b440000, 0x1b0a4068c91b440000, 0x15502160c89b440000, 0x15502320a95b440000, 0x18589914a91b440000, 0xf0a8d10d89b440000, 0x1688802cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 145], checked_leaf (checkRow_sound (codes := [0x16e86300a89b440000, 0x15687300a91b440000, 0x34a2160a89b440000, 0x14035472a85b440000, 0x1b516b22289b440000, 0x16940322489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 146], checked_leaf (checkRow_sound (codes := [0x19532b02285b440000, 0x3506b80a89b440000, 0x17130316289b440000, 0x34a0962289b440000, 0x140a8470a85b440000, 0x1b509d22291b440000, 0x176a9810a85b440000, 0xee20222291b440000, 0x16909822291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 148], checked_leaf (checkRow_sound (codes := [0xee14d80a89b440000, 0x15433300a95b440000, 0x2c10d60a89b440000, 0x170a1910a89b440000, 0xee02220a91b440000, 0x19522b82a85b440000, 0x190b5020c91b440000, 0x2e00aae285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 161], checked_leaf (checkRow_sound (codes := [0x19586b02285b440000, 0x15684b02295b440000, 0x168056b1a85b440000, 0x16e11521a91b440000, 0x195a4382a85b440000, 0x19116821491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 265], checked_leaf (checkRow_sound (codes := [0x559586501a85b440000, 0x43b522981a89b440000, 0x555687101a91b440000, 0x6968050b1a85b440000, 0x4b76a5011a85b440000, 0x6595a4581a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290, 273], checked_leaf (checkRow_sound (codes := [0x6b6e86300a89b440000, 0x555687300a91b440000, 0x5834a2160a89b440000, 0x2d4035472a85b440001, 0x4db516b22289b440000, 0x4551a0322295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290], checked_children (n := 0) [row274, row275, row276, row277, row278, row279, row280, row281, row282, row283] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x29a1070a91b440000, 0x18544312a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 137], checked_leaf (checkRow_sound (codes := [0x18536909a91b440000, 0x14530809a91b440000, 0x10526809a91b440000, 0x18544511a85b440000, 0x16828322c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 138], checked_leaf (checkRow_sound (codes := [0x16c12b08a85b440000, 0x16c12b08a85b440000, 0x150b460c85b440000, 0xa8a2260c85b440000, 0x151508cc85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 140], checked_leaf (checkRow_sound (codes := [0x16800b88a91b440000, 0x14584308a91b440000, 0x10534308a91b440000, 0x18584068a91b440000, 0x2a14170a91b440000, 0x145a9910a91b440000, 0x182a1910d89b440000, 0xc6c8d10d89b440000, 0x1a842b20c89b440000, 0x1a85402cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 145], checked_leaf (checkRow_sound (codes := [0xc536808a91b440000, 0x12836b08a91b440000, 0x536068a91b440000, 0x25a5462a85b440000, 0x181b5322a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x14530308a91b440000, 0x10534308a91b440000, 0x10534068a91b440000, 0x18541d10a85b440000, 0xc4b6214a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0xc1b480aa91b440000, 0x1418430aa91b440000, 0x1013430aa91b440000, 0x101a406aa91b440000, 0x2d2ac62285b440000, 0x185a9d20a91b440000, 0x3635a12a85b440000, 0xc5b0a16285b440000, 0x16941d22689b440000, 0x1b022ea91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 161], checked_leaf (checkRow_sound (codes := [0x18534809a91b440000, 0x10524509a91b440000, 0x181b5521a91b440000, 0x16828521c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x1452430a291b440000, 0x53816a291b440000, 0xe902a22291b440000, 0x144b4a0e285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 265], checked_leaf (checkRow_sound (codes := [0x1d8536909a91b440000, 0x534530809a91b440000, 0x430526809a91b440000, 0x458544511a85b440000, 0x596828322c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292, 273], checked_leaf (checkRow_sound (codes := [0x16c536808a91b440000, 0x1d2836b08a91b440000, 0x1a0536068a91b440000, 0x2c25a5462a85b440000, 0x2d81b5322a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292], checked_children (n := 0) [row262, row263, row264, row265, row266, row267, row268, row269, row270, row271, row272] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 137], checked_leaf (checkRow_sound (codes := [0x2a23094b89b440000, 0x181a3094b89b440000, 0x21aa014b89b440000, 0x2a230b0b89b440000, 0x2ac30b0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 138], checked_leaf (checkRow_sound (codes := [0x2d1a888b85b440000, 0x14b2808b85b440000, 0x14b00a8b85b440000, 0xa8b6040b85b440000, 0xa8b5080b85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 140], checked_leaf (checkRow_sound (codes := [0x174b4808b91b440000, 0x15b4808b91b440000, 0x150068a8b91b440000, 0x84b4840b91b440000, 0x142aa820b91b440000, 0x2a8b114b91b440000, 0x3555110b91b440000, 0x18554d10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 145], checked_leaf (checkRow_sound (codes := [0x1aca6808b91b440000, 0x1536808b91b440000, 0x1a8850a0b91b440000, 0xd51614b91b440000, 0x352aa10b91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 146], checked_leaf (checkRow_sound (codes := [0x1ac1a908b91b440000, 0x190b01a8b91b440000, 0x2a181b0b89b440000, 0x1aa95400b85b440000, 0x15d7210b85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 148], checked_leaf (checkRow_sound (codes := [0xa8aa980b91b440000, 0x160529a0b89b440000, 0xa8a1520b91b440000, 0xa80a520b91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 161], checked_leaf (checkRow_sound (codes := [0x84371a1391b440000, 0xa916981391b440000, 0x1aa801a1391b440000, 0x1aab0521391b440000, 0xa914521391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 162], checked_leaf (checkRow_sound (codes := [0x141ba981389b440000, 0x1a91a981389b440000, 0x140286b1385b440000, 0x1708b521391b440000, 0x17102221391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 164], checked_leaf (checkRow_sound (codes := [0x29b4809391b440000, 0x2984509391b440000, 0xdab521391b440000, 0x25b0a15385b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296, 259], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296], checked_children (n := 0) [row250, row251, row252, row253, row254, row255, row256, row257, row258, row259, row260] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304, 161], checked_leaf (checkRow_sound (codes := [0xadc4b01491b440000, 0x11b4109c91b440000, 0x1aaa6b01485b440000, 0x14855021c91b440000, 0xa834321491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304, 162], checked_leaf (checkRow_sound (codes := [0xb534b01491b440000, 0xb0b4961491b440000, 0x14ea9901491b440000, 0x148a9821491b440000, 0xa822d21491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304, 164], checked_leaf (checkRow_sound (codes := [0xdac109491b440000, 0x14814869491b440000, 0x14142b21491b440000, 0x1414282d491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304, 168], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304], checked_children (n := 0) [row244, row245, row246, row247, row248] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 131], checked_leaf (checkRow_sound (codes := [0xd8c514a91b440000, 0x14054872285b440000, 0x1602c516285b440000, 0x15400876285b440000, 0x16046b16285b440000, 0x11b6314a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 137], checked_leaf (checkRow_sound (codes := [0x2d34411a85b440000, 0x1a8188b1a85b440000, 0x168088b1a85b440000, 0x1602c416a85b440000, 0x16046c15a85b440000, 0x11d7111a95b440000, 0x16c06881a85b440000, 0x1ac08ca1a85b440000, 0x102a6d21a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 138], checked_leaf (checkRow_sound (codes := [0x14054470a85b440000, 0x1a8183b0a85b440000, 0x168083b0a85b440000, 0x16062c14a85b440000, 0x15400474a85b440000, 0x16059c14a85b440000, 0x1ac14380a85b440000, 0x1ac0a3a0a85b440000, 0x2a804aca85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 140], checked_leaf (checkRow_sound (codes := [0x144741a0a91b440000, 0x14296960a91b440000, 0x1ae80ba0a91b440000, 0xe856820a91b440000, 0x1a8519a0a91b440000, 0x15a0170a91b440000, 0x142b5910a91b440000, 0x195119a0a91b440000, 0xf2a21a0a91b440000, 0x102b6b20a91b440000, 0x2b602ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x2d39c12a85b440000, 0x14046c72a85b440000, 0x1680739aa85b440000, 0xee08ea2285b440000, 0x1602f41aa85b440000, 0x15400c7aa85b440000, 0xea180ba285b440000, 0x1ac06b82a85b440000, 0x16e08ba2285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 146], checked_leaf (checkRow_sound (codes := [0x2da1c10a85b440000, 0x14054470a85b440000, 0x1a8043b3285b440000, 0x1a8098b0a85b440000, 0x16055c14a85b440000, 0x14b5c14a85b440000, 0xea804a0a85b440000, 0x16c14380a85b440000, 0x16c098a0a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x14162c16285b440000, 0x15004476285b440000, 0xea020d6285b440000, 0x14235c16285b440000, 0x16b9910a95b440000, 0xea021a2285b440000, 0x16834382285b440000, 0x1a8463a2285b440000, 0x168458a2285b440000, 0x10236b22a91b440000, 0x2a021ae285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 161], checked_leaf (checkRow_sound (codes := [0x2d21c12a85b440000, 0x16808eb1a85b440000, 0x1a8088b1a85b440000, 0x16022c15a85b440000, 0x1aac00b1a85b440000, 0x1ac08ea1a85b440000, 0x16c088a1a85b440000, 0x102a6d21a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 162], checked_leaf (checkRow_sound (codes := [0x140a4471285b440000, 0x168043b1285b440000, 0x1a8058b1285b440000, 0x16035c15285b440000, 0xea801a2285b440000, 0x1ac063a1285b440000, 0x16c058a1285b440000, 0x2a801ae285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 164], checked_leaf (checkRow_sound (codes := [0x16004475285b440000, 0x1ae018b1285b440000, 0xeb9911295b440000, 0xec021a1285b440000, 0x10536b21291b440000, 0x2c021ad285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 168], checked_leaf (checkRow_sound (codes := [0x140c46b1a85b440000, 0x140446b1a85b440000, 0x140470b1a85b440000, 0x156030b1a85b440000, 0x154021a1a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x17604ba2291b440000, 0x148599a2291b440000, 0x14855822291b440000, 0x1536b22291b440000, 0x150c31a2285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 266], checked_leaf (checkRow_sound (codes := [0x6b4054470a85b440000, 0x29a8183b0a85b440000, 0x6968083b0a85b440000, 0x2d6062c14a85b440000, 0x2b5400474a85b440000, 0x5d6059c14a85b440000, 0x2bac14380a85b440000, 0x4dac0a3a0a85b440000, 0x282a804aca85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 268], checked_leaf (checkRow_sound (codes := [0x2d44741a0a91b440000, 0x2d4296960a91b440001, 0x1dae80ba0a91b440000, 0x46e856820a91b440000, 0x1da8519a0a91b440000, 0x2a15a0170a91b440000, 0x1b42b5910a91b440000, 0x2b95119a0a91b440000, 0x22f2a21a0a91b440000, 0x2d02b6b20a91b440000, 0x2a02b602ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 274], checked_leaf (checkRow_sound (codes := [0x2c2da1c10a85b440000, 0x6b4054470a85b440000, 0x29a8043b3285b440000, 0x69a8098b0a85b440000, 0x2d6055c14a85b440001, 0x2c14b5c14a85b440000, 0x26ea804a0a85b440000, 0x2b6c14380a85b440000, 0x696c098a0a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321, 276], checked_leaf (checkRow_sound (codes := [0x2d4162c16285b440000, 0x2b5004476285b440000, 0x16ea020d6285b440000, 0x2d4235c16285b440001, 0x2c16b9910a95b440000, 0x26ea021a2285b440000, 0x2b6834382285b440000, 0x4da8463a2285b440000, 0x6968458a2285b440000, 0x2d0236b22a91b440000, 0x282a021ae285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321], checked_children (n := 0) [row227, row228, row229, row230, row231, row232, row233, row234, row235, row236, row237, row238, row239, row240, row241, row242] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 131], checked_leaf (checkRow_sound (codes := [0x14d14b12289b440000, 0x14ca0460a89b440000, 0x14d0ab10a91b440000, 0x15404562285b440000, 0x14d18310a89b440000, 0x1a834310a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 137], checked_leaf (checkRow_sound (codes := [0x14d14c11a89b440000, 0x169a0181a89b440000, 0x169c0421a89b440000, 0x14d0a911a91b440000, 0x14d18111a89b440000, 0x1a834111a89b440000, 0x16c04181a89b440000, 0x1a9a4281a99b440000, 0x16c04322a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 138], checked_leaf (checkRow_sound (codes := [0x14502c70a85b440000, 0x1a800bb0a89b440000, 0x168013b0a85b440000, 0x170c5d10a89b440000, 0x15402c60a85b440000, 0x14e01d10a89b440000, 0x16c00b80a89b440000, 0x1a9a1d80a89b440000, 0x16c2008ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 140], checked_leaf (checkRow_sound (codes := [0x168a5c10a89b440000, 0x16502160a89b440000, 0x16d00b80a89b440000, 0x16e02320a89b440000, 0x146b5910a89b440000, 0x17002970a89b440000, 0x146b5910a89b440000, 0x1a8a1910a89b440000, 0xf0b4d10a89b440000, 0x1ac02b20a89b440000, 0x1689002ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 145], checked_leaf (checkRow_sound (codes := [0x14d15c10a89b440000, 0x14ca0162289b440000, 0x169a0380a89b440000, 0x1a9843a2289b440000, 0x14d09912a91b440000, 0x15404462a85b440000, 0x16c20322289b440000, 0x16c04380a89b440000, 0x16980322289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 146], checked_leaf (checkRow_sound (codes := [0x2d41c10a85b440000, 0x14c02560a89b440000, 0x16902b80a89b440000, 0x1a981ca0a89b440000, 0x164a0e14a89b440000, 0x17021d10a89b440000, 0xeac00b0a85b440000, 0x16ca3380a85b440000, 0x1a9a1d22289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 148], checked_leaf (checkRow_sound (codes := [0x168d5910a89b440000, 0x160a2160a89b440000, 0x16c01c20a89b440000, 0x168c1910a89b440000, 0x35b5910a89b440000, 0xec02034a89b440000, 0x1a8a2980a89b440000, 0x1ad21d80a89b440000, 0x16c01c20a89b440000, 0x16e21d22289b440000, 0x16c0088ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 161], checked_leaf (checkRow_sound (codes := [0x14d06c11a89b440000, 0x169c0322289b440000, 0x1a9844a1a89b440000, 0x14d15911291b440000, 0x16c20421a89b440000, 0x1a9a4581a89b440000, 0x16980421a89b440000, 0x16c04521a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 162], checked_leaf (checkRow_sound (codes := [0x14d02162289b440000, 0x1a902b22289b440000, 0x1a921ca2289b440000, 0xd159a2289b440000, 0xc236d22291b440000, 0x16ea1322291b440000, 0x16901c22289b440000, 0x1688402e289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 164], checked_leaf (checkRow_sound (codes := [0x16022c61285b440000, 0x1ae01ca1285b440000, 0x18521d11285b440000, 0xee008b1285b440000, 0x16821d22289b440000, 0x2c108ad285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 168], checked_leaf (checkRow_sound (codes := [0x14d00d81a89b440000, 0x14d02521a89b440000, 0x14cc11a1a91b440000, 0x16102c21a89b440000, 0x156008b1a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 176], checked_leaf (checkRow_sound (codes := [0x1a820ba2289b440000, 0x1ad35302285b440000, 0x14d01d22289b440000, 0x1a821322291b440000, 0x1503402e291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 193], checked_leaf (checkRow_sound (codes := [0x2941c12a85b440000, 0x2d20472a85b440000, 0x185a4b12a89b440000, 0x5a5312a85b440000, 0xc5a5612a85b440000, 0x21644a2a89b440000, 0x3537112a89b440000, 0x142a5912a91b440000, 0xca19a2a89b440000, 0x25319a2a89b440000, 0xc436c22a89b440000, 0x106a4b16a89b440000, 0x18480336a89b440000, 0x495916a89b440000, 0x18586322a89b440000, 0x14686522a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 265], checked_leaf (checkRow_sound (codes := [0x1d4d14c11a89b440000, 0x1b69a0181a89b440000, 0x4b69c0421a89b440000, 0x2d4d0a911a91b440001, 0x4b4d18111a89b440000, 0x4ba834111a89b440000, 0x6b6c04181a89b440000, 0x63a9a4281a99b440000, 0x596c04322a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322, 273], checked_leaf (checkRow_sound (codes := [0x1d4d15c10a89b440000, 0x6b4ca0162289b440000, 0x1b69a0380a89b440000, 0x63a9843a2289b440000, 0x2d4d09912a91b440001, 0x555404462a85b440000, 0x4b6c20322289b440000, 0x6b6c04380a89b440000, 0x6b6980322289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322], checked_children (n := 0) [row211, row212, row213, row214, row215, row216, row217, row218, row219, row220, row221, row222, row223, row224, row225] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x1690ab12285b440000, 0x16c20461285b440000, 0x16914b11291b440000, 0x128a4461285b440000, 0x17504311285b440000, 0x146a4311285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 137], checked_leaf (checkRow_sound (codes := [0x1aa86501a85b440000, 0x17505181a91b440000, 0x30aa981a85b440000, 0x17685101a91b440000, 0x26054a0a95b440000, 0x1690ac11a85b440000, 0x1ad20441a85b440000, 0x14d80221a91b440000, 0x16914a11a91b440000, 0x16e04211a85b440000, 0x146a4211a85b440000, 0x12d04141a91b440000, 0x17544382a85b440000, 0x12834221a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x1aa92b00a85b440000, 0x17508b80a91b440000, 0x30aab80a85b440000, 0x17688b00a91b440000, 0x350a160a91b440000, 0x2c02274a85b440000, 0x14502b50a85b440000, 0x1ad42b80a85b440000, 0x17545810a91b440000, 0x128a2260a85b440000, 0x16e01a10a85b440000, 0x12d00b40a91b440000, 0x1ad42b80a85b440000, 0x160b408ca85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x34a8ba0a91b440000, 0x28a8b80a91b440000, 0x3046ba0a91b440000, 0x18588ba0a91b440000, 0x1a852960a91b440000, 0x25642a0a91b440000, 0x17400a60a91b440000, 0x16c00b40a91b440000, 0x16c01320a91b440000, 0x17295900a91b440000, 0x14502970a91b440000, 0xe8d5110a91b440000, 0x1a8959a0a91b440000, 0xf508ea0a91b440000, 0x128a1320a91b440000, 0x128a802ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x1ad85300a91b440000, 0x17505380a91b440000, 0x17685300a91b440000, 0x26051a2295b440000, 0x350a160a91b440000, 0x16909c12a85b440000, 0x16c20262285b440000, 0x1ad20342285b440000, 0x1ad50322a91b440000, 0x171a9810a91b440000, 0x128a4262285b440000, 0xe914222a91b440000, 0x12d04340a91b440000, 0x10d40322a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x1aa32b02285b440000, 0x1ae0ab80a85b440000, 0x1722cd02291b440000, 0x260a1a0a95b440000, 0x3508962291b440000, 0x16855c10a85b440000, 0x16c02260a85b440000, 0x1ad02340a85b440000, 0x1ad41d22291b440000, 0x172b5810a85b440000, 0x146a1a10a85b440000, 0xc1b5036291b440000, 0x17520b42291b440000, 0x14855822291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0xe8aa980a91b440000, 0xf046e82a85b440000, 0x1742b300a91b440000, 0x20ca1a0a95b440000, 0x2850d60a91b440000, 0x2d41910a91b440000, 0x10522262a85b440000, 0xe8a1520a91b440000, 0x17021a12a85b440000, 0x12d21a17285b440000, 0xc5a8034a91b440000, 0x12822b40a91b440000, 0x16a23380a95b440000, 0x18595020a91b440000, 0x131a1322a91b440000, 0x101a802ea91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 161], checked_leaf (checkRow_sound (codes := [0x1aa86b02285b440000, 0x17504b81291b440000, 0x17684b01291b440000, 0x26061a1295b440000, 0x16915c11285b440000, 0x14d80321291b440000, 0x1ad50521a91b440000, 0x16906a11a91b440000, 0xe914521291b440000, 0x17544581a85b440000, 0x188b2821291b440000, 0x12834321291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ac32b01285b440000, 0x30b4b81285b440000, 0x17438b01291b440000, 0x3510961291b440000, 0x6c02961291b440000, 0x18d02b21291b440000, 0x1ad81d21291b440000, 0x171b5811285b440000, 0xc1b4035291b440000, 0x17521d81285b440000, 0x188b5022291b440000, 0x1283402d291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x52a3a2285b440000, 0x550ba2285b440000, 0x282a3a2285b440000, 0x18554c62285b440000, 0x14522262285b440000, 0xe8c14a2285b440000, 0x14035aa2285b440000, 0xe808ea2285b440000, 0x145a1382285b440000, 0x145a808e285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 168], checked_leaf (checkRow_sound (codes := [0x21ab1a1a91b440000, 0x148aa981a91b440000, 0x17054d81a85b440000, 0x16902941a91b440000, 0x6c01521a91b440000, 0x16e81521a91b440000, 0x148a1521a91b440000, 0xda8035a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x19534b02291b440000, 0x1812aba2291b440000, 0x18554962291b440000, 0x16820b42291b440000, 0x16ac2b22291b440000, 0x42b5822291b440000, 0x141a1322291b440000, 0x141a802e291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x141cb2a85b440000, 0x184c6216a85b440000, 0xe8a6042a85b440000, 0xe8a5082a85b440000, 0x18051836a91b440000, 0x141c1a12a85b440000, 0x1a804272a85b440000, 0xe901032a91b440000, 0x104a5aa2a85b440000, 0x12805aa2a85b440000, 0xe901422a91b440000, 0x1a884342a85b440000, 0x1a8a5382a85b440000, 0x188b1022a91b440000, 0x2501396a85b440000, 0x160a1182a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x14855c12a85b440000, 0x16102262a85b440000, 0x1a902342a85b440000, 0x14c01322a91b440000, 0x1aa81d22a91b440000, 0x10895aa2a85b440000, 0x12822262a85b440000, 0xe901522a91b440000, 0x621ab2a85b440000, 0x14621a12a85b440000, 0xc1a8036a91b440000, 0x12820b42a91b440000, 0x17221d82a85b440000, 0x10a01d22a91b440000, 0x12821322a91b440000, 0x1282802ea91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 265], checked_leaf (checkRow_sound (codes := [0x55aa86501a85b440000, 0x2b7505181a91b440000, 0x4430aa981a85b440000, 0x2b7685101a91b440000, 0x2626054a0a95b440000, 0x2d690ac11a85b440000, 0x4bad20441a85b440000, 0x2b4d80221a91b440000, 0x1d6914a11a91b440001, 0x4b6e04211a85b440000, 0x4b46a4211a85b440000, 0x4b2d04141a91b440000, 0x657544382a85b440000, 0x2b2834221a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324, 273], checked_leaf (checkRow_sound (codes := [0x2bad85300a91b440000, 0x2b7505380a91b440000, 0x2b7685300a91b440000, 0x2626051a2295b440000, 0x54350a160a91b440000, 0x2d6909c12a85b440000, 0x6b6c20262285b440000, 0x4bad20342285b440000, 0x65ad50322a91b440000, 0x2d71a9810a91b440000, 0x4b28a4262285b440000, 0x26e914222a91b440000, 0x4b2d04340a91b440000, 0x450d40322a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324], checked_children (n := 0) [row194, row195, row196, row197, row198, row199, row200, row201, row202, row203, row204, row205, row206, row207, row208, row209] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 273], checked_leaf (checkRow_sound (codes := [0x188ea3310a95b440000, 0x6b4a94062189b440000, 0x1cad22b10a91b440001, 0x4b610a862189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 274], checked_leaf (checkRow_sound (codes := [0x68ad1ab10a85b440000, 0x694aa0562189b440000, 0x4ca8d6b10a85b440000, 0x4aa8d4310a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 276], checked_leaf (checkRow_sound (codes := [0x2d4554310991b440000, 0x598540570989b440000, 0x4b5518310989b440000, 0x4c3556b10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 289], checked_leaf (checkRow_sound (codes := [0x68ad22e11a85b440000, 0x1cad20d11a91b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 292], checked_leaf (checkRow_sound (codes := [0x2a29a1071191b440000, 0x458544311585b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 304], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 321], checked_leaf (checkRow_sound (codes := [0x2d488e8a1191b440000, 0x2d4852d61191b440001, 0x2d48b4311191b440000, 0x2a1534071191b440000, 0x6a0d503a1191b440000, 0x2b51023a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515, 324], checked_leaf (checkRow_sound (codes := [0x2a6c0b315191b440000, 0x646a80561191b440000, 0x1d6914b11291b440001, 0x6541a0571191b440000, 0x4b7504311285b440000, 0x6581b0315191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515], checked_children (n := 0) [row185, row186, row187, row188, row189, row190, row191, row192] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584], checked_children (n := 1) [row184, row193, row210, row226, row243, row249, row261, row273, row284, row296, row303, row309, row314, row318, row321, row323] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 2) [row183, row324, row438, row514, row570, row588, row609, row620, row624] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 517], checked_children (n := 1) [row181] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521, 261, 131], checked_leaf (checkRow_sound (codes := [0x150a6882169b440000, 0x13444516169b440000, 0x12844512169b440000, 0x195a6882169b440000, 0x110968a2169b440000, 0x195a6882169b440000, 0x10546812169b440000, 0x114a45a2169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521, 261], checked_children (n := 0) [row179] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521], checked_children (n := 1) [row178] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 261, 131], checked_leaf (checkRow_sound (codes := [0x11682b14c29b440000, 0x150b4380c29b440000, 0xead2d00c29b440000, 0xf50ad80c29b440000, 0x12e0b5a0c29b440000, 0x12a82ba0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 261], checked_children (n := 0) [row175] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a0b6080b29b440000, 0x195d2880b29b440000, 0x150b4480b29b440000, 0x1a2164a0b29b440000, 0x142a2580b29b440000, 0x1acaa400b29b440000, 0x1a4a84a0b29b440000, 0x162a2580b29b440000, 0x22b2d80b29b440000, 0x16e8a400b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 265, 133], checked_leaf (checkRow_sound (codes := [0x156b4812329b440000, 0x156a0d12329b440000, 0x132a0032329b440000, 0x1aad6102329b440000, 0x102a2982329b440000, 0x1aaa2982329b440000, 0x32b4882329b440000, 0x12d50022329b440000, 0x12aa2022329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 265], checked_children (n := 0) [row172, row173] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 266, 133], checked_leaf (checkRow_sound (codes := [0xeaba902429b440000, 0xd6b8d02429b440000, 0x11aa2822429b440000, 0x172a6b02429b440000, 0x142c0ba2429b440000, 0x19a16822429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 266, 137], checked_leaf (checkRow_sound (codes := [0x2a14195c29b440000, 0x1acaa101c29b440000, 0x18581035c29b440000, 0x142a7581c29b440000, 0x14280da1c29b440000, 0x1a8529a1c29b440000, 0x2d42031c29b440000, 0x2a961a1c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 266], checked_children (n := 0) [row169, row170] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524], checked_children (n := 1) [row167, row168, row171, row174, row176] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 261, 131], checked_leaf (checkRow_sound (codes := [0x11680316c29b440000, 0x3044396c29b440000, 0x17050316c29b440000, 0x11c03b2c29b440000, 0x156a0312c29b440000, 0x115c0312c29b440000, 0xf55a102c29b440000, 0xd6a7402c29b440000, 0x1b0421a2c29b440000, 0x1b0a5082c29b440000, 0x1a958382c29b440000, 0x196843a2c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 261], checked_children (n := 0) [row165] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 265, 133], checked_leaf (checkRow_sound (codes := [0x12ea31a2329b440000, 0x116868a2329b440000, 0x17546882329b440000, 0x355a882329b440000, 0x151d6812329b440000, 0x16068b2329b440000, 0x115c0512329b440000, 0x1a2b6102329b440000, 0x12ad4182329b440000, 0x1a2b6102329b440000, 0x1aaa0d82329b440000, 0x3156882329b440000, 0x115c6812329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 265], checked_children (n := 0) [row163] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268, 131], checked_leaf (checkRow_sound (codes := [0x128daba2129b440000, 0x156b5882129b440000, 0x116958a2129b440000, 0xf2c2d82129b440000, 0xd69ad02129b440000, 0x1b0885a2129b440000, 0x12ad4382129b440000, 0x1aea8b02429b440000, 0x1a58ab02129b440000, 0x132b5812129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268, 133], checked_leaf (checkRow_sound (codes := [0x156b5812129b440000, 0x16158b2129b440000, 0xf2c25a2129b440000, 0xd6ba502129b440000, 0x1b0a8582129b440000, 0x1aad6302129b440000, 0x102a2b82129b440000, 0x1aaa2b82129b440000, 0x32b5882129b440000, 0x19a9ad02129b440000, 0x118d5512129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268, 137], checked_leaf (checkRow_sound (codes := [0x160da581929b440000, 0x156b4481929b440000, 0x156b0581929b440000, 0x12ad4481929b440000, 0x1a58ac01929b440000, 0x1a58ac01929b440000, 0x1aad6401929b440000, 0x102a2c81929b440000, 0x2ad2d81929b440000, 0x32b6081929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268, 138], checked_leaf (checkRow_sound (codes := [0xf2c25a2129b440000, 0xd6ba502129b440000, 0x1ad6812129b440000, 0x1aca9d02129b440000, 0x19ad6c02129b440000, 0x14281da2129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268, 259], checked_leaf (checkRow_sound (codes := [0x1d28daba2129b440000, 0x1d56b5882129b440000, 0x1d16958a2129b440000, 0x16f2c2d82129b440000, 0x16d69ad02129b440000, 0x17b0885a2129b440000, 0x1b2ad4382129b440000, 0x1ba58ab02129b440000, 0x1ba58ab02129b440000, 0x1d32b5812129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268], checked_children (n := 0) [row157, row158, row159, row160, row161] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529], checked_children (n := 1) [row156, row162, row164] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 261, 131], checked_leaf (checkRow_sound (codes := [0x1aab4380c29b440000, 0x1aab4380c29b440000, 0x110b43a0c29b440000, 0x11502b10c29b440000, 0xd6b6500c29b440000, 0x132c25a0c29b440000, 0x190b4580c29b440000, 0x110b4310c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 261], checked_children (n := 0) [row153] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 265, 131], checked_leaf (checkRow_sound (codes := [0x1aab4480b29b440000, 0x1aab4480b29b440000, 0x1a0b6080b29b440000, 0x15090580b29b440000, 0x1592880b29b440000, 0x184aa4a0b29b440000, 0x2ab0580b29b440000, 0x176a8480b29b440000, 0x14b6080b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 265, 133], checked_leaf (checkRow_sound (codes := [0x1a5108a2329b440000, 0x1aab4182329b440000, 0x1aab4182329b440000, 0x19d52d02129b440000, 0x110b41a2329b440000, 0x11502912329b440000, 0x11a16d12129b440000, 0x11aa2d82129b440000, 0x1a2b0d02329b440000, 0x22c25a2129b440000, 0x110b4112329b440000, 0x1329ad02129b440000, 0x170d5512129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 265], checked_children (n := 0) [row150, row151] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 266, 131], checked_leaf (checkRow_sound (codes := [0x1aad5812129b440000, 0xd697502129b440000, 0x172c3582129b440000, 0x1758ab02129b440000, 0x1aaa2b82129b440000, 0x22d58a2129b440000, 0x15cab502129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 266, 133], checked_leaf (checkRow_sound (codes := [0x1a5103a2129b440000, 0x1aaa1982529b440000, 0x19d52902529b440000, 0xd6b6902429b440000, 0x132c29a2429b440000, 0x19e154a2129b440000, 0x132a2b82129b440000, 0x1a2b2b02129b440000, 0x12ad5812129b440000, 0x13296b02129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 266, 137], checked_leaf (checkRow_sound (codes := [0x1ac14581929b440000, 0x1aaba081929b440000, 0x13542cc1929b440000, 0x1758ac01929b440000, 0x1aaa2c81929b440000, 0x16695081929b440000, 0x132a2c81929b440000, 0x1a2b2c01929b440000, 0x2ad4481929b440000, 0x13296c01929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 266], checked_children (n := 0) [row146, row147, row148] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a8943a0c29b440000, 0x19595880c29b440000, 0xd696500c29b440000, 0x190825a0c29b440000, 0x17546b02429b440000, 0x12d5ab00c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268, 133], checked_leaf (checkRow_sound (codes := [0x15081982c29b440000, 0x19a17182c29b440000, 0xd696102c29b440000, 0x190821a2c29b440000, 0x19e0a982c29b440000, 0x172063a2c29b440000, 0x102181b2c29b440000, 0x15a02032c29b440000, 0x1021a116c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268, 137], checked_leaf (checkRow_sound (codes := [0x118d44a0c29b440000, 0x15082981c29b440000, 0x1ad6880c29b440000, 0x15d43580c29b440000, 0x12d5a901c29b440000, 0x2baa0a0c29b440000, 0x1ab6810c29b440000, 0x12aba810c29b440000, 0x12aba0a0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268, 138], checked_leaf (checkRow_sound (codes := [0xd6bac00c29b440000, 0x19e0ad80c29b440000, 0x14559d80c29b440000, 0x1a8aa3a0c29b440000, 0x32b5810c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268], checked_children (n := 0) [row141, row142, row143, row144] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273, 131], checked_leaf (checkRow_sound (codes := [0x1aab5810c29b440000, 0x1aab5810c29b440000, 0x184b4310c29b440000, 0x194b5810c29b440000, 0x14b58a0c29b440000, 0x19a94510c29b440000, 0xd692d00c29b440000, 0x172c2d80c29b440000, 0x190905a0c29b440000, 0x184aa3a0c29b440000, 0x2ad4380c29b440000, 0x176a8380c29b440000, 0x14b5880c29b440000, 0x11e8ad00c29b440000, 0x1a688514c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273, 133], checked_leaf (checkRow_sound (codes := [0x1a894b12c29b440000, 0x182019b2c29b440000, 0x182019b2c29b440000, 0x15850032c29b440000, 0x15401912c29b440000, 0x19501912c29b440000, 0xd692902c29b440000, 0x172c2982c29b440000, 0x190901a2c29b440000, 0x15a821a2c29b440000, 0x1a294b02c29b440000, 0x2ac2982c29b440000, 0x194a1982c29b440000, 0x15a82022c29b440000, 0x16c50022c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273, 137], checked_leaf (checkRow_sound (codes := [0x1a894d11c29b440000, 0x1aab4111c29b440000, 0x1aab4111c29b440000, 0x144b8510c29b440000, 0x15402911c29b440000, 0x14b41a1c29b440000, 0x19caa500c29b440000, 0x2ad4181c29b440000, 0x176a8181c29b440000, 0x15a825a0c29b440000, 0x1a294d01c29b440000, 0x2ac2d80c29b440000, 0x14b4181c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a895d10c29b440000, 0x162ce902429b440000, 0xd692902c29b440000, 0x172c2982c29b440000, 0x17589d00c29b440000, 0x16ac1d80c29b440000, 0x13281da0c29b440000, 0x1a295d00c29b440000, 0x1a3425a0c29b440000, 0x2acc580c29b440000, 0x11e8a902c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a8959a2429b440000, 0xd6b81a2429b440000, 0xd696902429b440000, 0x190829a2429b440000, 0x15d58d02429b440000, 0x1ad55902429b440000, 0x2baa522429b440000, 0x17205da2429b440000, 0x32d8da2429b440000, 0x1ab2822429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273], checked_children (n := 0) [row135, row136, row137, row138, row139] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274, 133], checked_leaf (checkRow_sound (codes := [0x1a5043a2429b440000, 0x32d48a2429b440000, 0x19d42822429b440000, 0x16d59a2429b440000, 0x1b21a9a2429b440000, 0x1a8ca9a2429b440000, 0x1a2a6b02429b440000, 0x22c29a2429b440000, 0x1a216822429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274, 137], checked_leaf (checkRow_sound (codes := [0x1a0a6c15c29b440000, 0x16283514c29b440000, 0x26b6981c29b440000, 0x1594181c29b440000, 0x14214195c29b440000, 0x164c8614c29b440000, 0x1a2a6c01c29b440000, 0x22c2ca0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274, 140], checked_leaf (checkRow_sound (codes := [0x198a31a2429b440000, 0x16da9a2429b440000, 0x1ad55902429b440000, 0x1aba8522429b440000, 0x32d8da2429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274, 145], checked_leaf (checkRow_sound (codes := [0x1a0a5c16c29b440000, 0x22870a2c29b440000, 0x1c16036c29b440000, 0x26b5982c29b440000, 0x158c182c29b440000, 0x1ad7182c29b440000, 0x2abb182c29b440000, 0x14c01b2c29b440000, 0x2aa1982c29b440000, 0x24c99a2c29b440000, 0x2395522c29b440000, 0x1a2a5c02c29b440000, 0x22c0ca2c29b440000, 0x1ab42982c29b440000, 0x2a16032c29b440000, 0x3282116c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274], checked_children (n := 0) [row130, row131, row132, row133] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 515, 265], checked_leaf (checkRow_sound (codes := [0x16eaba810c29b440000, 0x1732b8510c29b440000, 0x17189a8a0c29b440000, 0x16d0985a0c29b440000, 0x1616b7080c29b440000, 0x179d8ad00c29b440000, 0x63aaa0d81c29b440000, 0x1736885a0c29b440000, 0x162aba880c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 515, 273], checked_leaf (checkRow_sound (codes := [0x16eab8812c29b440000, 0x1732188b2c29b440000, 0x170598116c29b440000, 0x16d598816c29b440000, 0x1615d8882c29b440000, 0x231ab8616c29b440000, 0x22d594e02c29b440000, 0x63aaa0e82c29b440000, 0x6328886a2c29b440000, 0x179d8a902c29b440000, 0x63aaa0b82c29b440000, 0x1736881a2c29b440000, 0x162ab8882c29b440000, 0x535ca8e02c29b440000, 0x63a588616c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 515], checked_children (n := 0) [row127, row128] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532], checked_children (n := 1) [row126, row129, row134, row140, row145, row149, row152, row154] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 261, 131], checked_leaf (checkRow_sound (codes := [0x1b2343a2189b440000, 0x1aa343a2189b440000, 0x196b43a2189b440000, 0xd6b4d02189b440000, 0x1a8c8da2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 261], checked_children (n := 0) [row123] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 265, 131], checked_leaf (checkRow_sound (codes := [0x16a3a102b89b440000, 0xada5a0b89b440000, 0x1aa14d22389b440000, 0x181b4410b89b440000, 0x15536010b89b440000, 0x15aa0e12989b440000, 0x1352a902389b440000, 0x161ab400b89b440000, 0x12d08822389b440000, 0x16e2a400b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 265, 133], checked_leaf (checkRow_sound (codes := [0x2dc64a0b89b440000, 0x16a3a500b89b440000, 0x2a360a0b89b440000, 0x3554d80b89b440000, 0x15502510b89b440000, 0x172c0094b89b440000, 0x12aa0c14b89b440000, 0x16214c14b89b440000, 0x16216880b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 265], checked_children (n := 0) [row120, row121] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266, 131], checked_leaf (checkRow_sound (codes := [0x16ad1902989b440000, 0x1aa16b22189b440000, 0xf1ab012989b440000, 0x15ea8412989b440000, 0x1752a300c89b440000, 0x12d08322189b440000, 0x19a32c00d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266, 133], checked_leaf (checkRow_sound (codes := [0x2dc63a0c89b440000, 0x16ad1d00989b440000, 0x3556b80989b440000, 0xd5d2500989b440000, 0x15a16880989b440000, 0x12aa2314989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a914581989b440000, 0x16ad0d01989b440000, 0x1aa12521989b440000, 0x3556981989b440000, 0x1752a101c89b440000, 0x16635081989b440000, 0x1aac2911989b440000, 0x14358110d89b440000, 0x12d08421989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266, 261], checked_leaf (checkRow_sound (codes := [0x29ad043a0c89b440000, 0x236ad1d00c89b440006, 0x179d56500c89b440000, 0x16d6ba500c89b440000, 0x179e150a0c89b440000, 0x1b82163a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266], checked_children (n := 0) [row115, row116, row117, row118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268, 131], checked_leaf (checkRow_sound (codes := [0x1dba510989b440000, 0x155b1810989b440000, 0x15a1b510989b440000, 0xd5d7010989b440000, 0x150b3510989b440000, 0x15d42510989b440000, 0x13554b02189b440000, 0x255a3a0989b440000, 0x1aab03a0989b440000, 0x16e52300989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268, 133], checked_leaf (checkRow_sound (codes := [0x190999a2989b440000, 0x15a03032989b440000, 0xd0d21a2989b440000, 0x150b3112989b440000, 0x15a14422989b440000, 0x14210ba2989b440000, 0x16a18b12989b440000, 0x15a1a116989b440000, 0x16a10322989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268, 137], checked_leaf (checkRow_sound (codes := [0x1dba112989b440000, 0x155b0111989b440000, 0x15a13116189b440000, 0x1ab6822189b440000, 0x13554c01989b440000, 0x255a1a1989b440000, 0x2baa822189b440000, 0x32b4811989b440000, 0x16a18d11989b440000, 0x14340e16189b440000, 0x2ab21a1989b440000, 0x16e52101989b440000, 0x16a10521989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268, 138], checked_leaf (checkRow_sound (codes := [0xf0529a2189b440000, 0x19e541a2189b440000, 0x15a14522189b440000, 0x17551902189b440000, 0x1a8aab22189b440000, 0x14205da2189b440000, 0x1a854ba2189b440000, 0x158501a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268], checked_children (n := 0) [row110, row111, row112, row113] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273, 131], checked_leaf (checkRow_sound (codes := [0x16a39902c89b440000, 0xad9da0c89b440000, 0x181b4310c89b440000, 0x15535810c89b440000, 0x15ac241a989b440000, 0xd1d6500c89b440000, 0x16e2a012989b440000, 0x1352ab02189b440000, 0x161ab300c89b440000, 0x19a32d00c89b440000, 0x1660b0a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273, 133], checked_leaf (checkRow_sound (codes := [0x1ad063a0c89b440000, 0x1b2358a0c89b440000, 0x2a358a0c89b440000, 0x19d40ea0c89b440000, 0x15501d10c89b440000, 0xd6b0d00c89b440000, 0x195d06a0c89b440000, 0x10214ba0c89b440000, 0x22a0ba0c89b440000, 0x19aa20a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273, 137], checked_leaf (checkRow_sound (codes := [0x2ed4d81989b440000, 0x16a38d01c89b440000, 0x2a348a1c89b440000, 0x181b4111c89b440000, 0x15534111c89b440000, 0x1352ac01989b440000, 0x161ab101c89b440000, 0x32a6811989b440000, 0x162c6015989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273, 138], checked_leaf (checkRow_sound (codes := [0x2ed5d80989b440000, 0x16accd00c89b440000, 0xd1d6902489b440000, 0x1ad29d02189b440000, 0x32a5812989b440000, 0x16358414989b440000, 0x19a32902c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273, 140], checked_leaf (checkRow_sound (codes := [0x1dba910c89b440000, 0x155cc510989b440000, 0xd5d0114c89b440000, 0x17052e10989b440000, 0x13555c00989b440000, 0x2559ca0989b440000, 0x2baae80989b440000, 0x32b5810989b440000, 0x16a19d10989b440000, 0x1aba880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273], checked_children (n := 0) [row104, row105, row106, row107, row108] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 131], checked_leaf (checkRow_sound (codes := [0x32d59a2189b440000, 0x1aa06322c89b440000, 0x1ad22312989b440000, 0x15ac3116189b440000, 0x15a00432989b440000, 0x150b211a989b440000, 0x15e28616189b440000, 0x161ab300c89b440000, 0x1662ab02189b440000, 0x16508422989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 133], checked_leaf (checkRow_sound (codes := [0x2dd23a0989b440000, 0x2ab18a0989b440000, 0x1d5b4a0989b440000, 0x146a8510989b440000, 0x16216314989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 137], checked_leaf (checkRow_sound (codes := [0x19d14680989b440000, 0x2ab08a1989b440000, 0x1aa6822489b440000, 0x1ad22511989b440000, 0x15aa3510989b440000, 0x161ab101c89b440000, 0x16216115989b440000, 0x14358510989b440000, 0x1662ac01989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 138], checked_leaf (checkRow_sound (codes := [0x19d03182989b440000, 0x1ab6020c89b440000, 0x15e28616189b440000, 0x14354116189b440000, 0x14340436189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 140], checked_leaf (checkRow_sound (codes := [0x35b1e10989b440000, 0x15a1a114c89b440000, 0x150ba910c89b440000, 0x15d43510989b440000, 0x2559ca0989b440000, 0x2baae80989b440000, 0x16a19d10989b440000, 0x14343510989b440000, 0x16655c00989b440000, 0x143c8580989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 145], checked_leaf (checkRow_sound (codes := [0x1ed7182989b440000, 0x2aac8a2189b440000, 0x19d431a2189b440000, 0x1ad21d12189b440000, 0x15a00532189b440000, 0x15630616189b440000, 0x161a9903489b440000, 0x16335023489b440000, 0x16215916189b440000, 0x14340436189b440000, 0x16508522189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274, 261], checked_leaf (checkRow_sound (codes := [0x279d044a0c89b440000, 0x1c32958a0c89b440000, 0x179d420a0c89b440000, 0x1746a8510c89b440000, 0x1822c2ba0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274], checked_children (n := 0) [row96, row97, row98, row99, row100, row101, row102] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 131], checked_leaf (checkRow_sound (codes := [0x19481da0989b440000, 0x19481da0989b440000, 0x185a2310989b440000, 0x195b1810989b440000, 0x19aa2c10989b440000, 0xf55a810989b440000, 0x195b2810989b440000, 0x13546b02189b440000, 0x1655a300989b440000, 0x19a96c00989b440000, 0x1a6544a0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 133], checked_leaf (checkRow_sound (codes := [0x1a8a4382989b440000, 0x194819a2989b440000, 0x194819a2989b440000, 0x19ab2102989b440000, 0x15a12022989b440000, 0x15011912989b440000, 0x19a17112989b440000, 0xd0181b2989b440000, 0x190101b2989b440000, 0x19e0a912989b440000, 0x15a121a2989b440000, 0x221a1a2989b440000, 0x15a10422989b440000, 0x2218196989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 137], checked_leaf (checkRow_sound (codes := [0x1a8a4581989b440000, 0x194829a1989b440000, 0x194829a1989b440000, 0x19ab2500989b440000, 0x145c2510989b440000, 0x15012911989b440000, 0x1ab6880989b440000, 0x11d434a0989b440000, 0x1655a101989b440000, 0x23aa880989b440000, 0x32a6811989b440000, 0x162ba014989b440000, 0x162ba880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 138], checked_leaf (checkRow_sound (codes := [0x1a8a1d80989b440000, 0x1940e9a2189b440000, 0x19ab0d02189b440000, 0xf558510989b440000, 0x19ea80b0989b440000, 0x10559ca0989b440000, 0x1a0aab80989b440000, 0x32b5810989b440000, 0x1ab54510989b440000, 0x19a96102989b440000, 0x2342d10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 140], checked_leaf (checkRow_sound (codes := [0x18511912989b440000, 0x1958c1a2989b440000, 0x1ab4882989b440000, 0xf2d4112989b440000, 0x19594112989b440000, 0x19e408b2989b440000, 0x13235c02989b440000, 0x162d1902989b440000, 0x2354182989b440000, 0x1a054422989b440000, 0x3235812989b440000, 0x162d0816989b440000, 0x1a96022989b440000, 0x162d4882989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 145], checked_leaf (checkRow_sound (codes := [0x15e10ea2189b440000, 0xd4c68a2189b440000, 0x16c68a2189b440000, 0x19aa3522189b440000, 0x185a1912189b440000, 0x195ac112189b440000, 0x19aa2912189b440000, 0xd6b2902189b440000, 0x196829a2189b440000, 0x13545d02189b440000, 0x1a555902189b440000, 0x1a0aa822189b440000, 0x15a10da2189b440000, 0x2218da2189b440000, 0x235a9a2189b440000, 0x19a96902189b440000, 0x1ab2822189b440000, 0x1b2941a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a821ea2189b440000, 0x1940e9a2189b440000, 0x15a10522189b440000, 0x2ed99a2189b440000, 0x19ab01a2189b440000, 0x195b4112189b440000, 0x1a555902189b440000, 0x23aad22189b440000, 0x2218da2189b440000, 0x2354ea2189b440000, 0x170501a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276], checked_children (n := 0) [row88, row89, row90, row91, row92, row93, row94] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290, 133], checked_leaf (checkRow_sound (codes := [0x1d3b580d89b440000, 0x1d47580d89b440000, 0x1d46e80d89b440000, 0x1abb580d89b440000, 0x1aa0194d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290, 137], checked_leaf (checkRow_sound (codes := [0x1dc4e82d89b440000, 0x1a86822589b440000, 0x1e5b522589b440000, 0x1e30ea2589b440000, 0x1adb422d89b440000, 0x1aa6822589b440000, 0x2ba5022589b440000, 0x2b42122589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290, 140], checked_leaf (checkRow_sound (codes := [0x1dd2910d89b440000, 0x1a9a1a0d89b440000, 0x1ab6020d89b440000, 0x1e5a1a0d89b440000, 0x1ab8030d89b440000, 0x2ba8420d89b440000, 0x2bab180d89b440000, 0x2b474a0d89b440000, 0x2b08c14d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290, 145], checked_leaf (checkRow_sound (codes := [0x1dc6e80d89b440000, 0x195b522589b440000, 0x1e326a0d89b440000, 0x1ac7422d89b440000, 0x2335422d89b440000, 0x2b54c22589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290, 148], checked_leaf (checkRow_sound (codes := [0x1cd4e14d89b440000, 0x1ad8d80d89b440000, 0x1892834d89b440000, 0x1e9a1a0d89b440000, 0x1ab4880d89b440000, 0x1a931a0d89b440000, 0x1ad8d80d89b440000, 0x23a8180d89b440000, 0x23aa520d89b440000, 0x2350ea0d89b440000, 0x2340d10d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290], checked_children (n := 0) [row82, row83, row84, row85, row86] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515, 265], checked_leaf (checkRow_sound (codes := [0x2d8a905a1989b440001, 0x2d8a905a1989b440001, 0x5daa134a1989b440000, 0x2b81b4411989b440000, 0x2d5536011989b440000, 0x2b7222415989b440000, 0x6bad2a401989b440000, 0x4b61ab401989b440000, 0x2c2a364a1989b440000, 0x6b6e2a401989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515, 266], checked_leaf (checkRow_sound (codes := [0x2d8a81da2189b440001, 0x1c32ba3a2189b440001, 0x66f02a5a2189b440000, 0x679e2a8a2189b440000, 0x6b752a302189b440000, 0x57582a0a2189b440000, 0x575e2a502189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515, 273], checked_leaf (checkRow_sound (codes := [0x2b4a99d02189b440006, 0x298a19da2189b440006, 0x2b81b4312189b440000, 0x2d5535812189b440000, 0x279a34512189b440000, 0x66f02a5a2189b440000, 0x2791d05a2189b440000, 0x6bad2a302189b440000, 0x4ba1aab02189b440000, 0x279a32d02189b440000, 0x27b2128a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515, 274], checked_leaf (checkRow_sound (codes := [0x2d8a81da2189b440001, 0x5daa1a3a2189b440000, 0x2799d44a2189b440000, 0x261a374a2189b440000, 0x279a360a2189b440000, 0x574628512189b440000, 0x675d28512189b440000, 0x59a1aab02189b440000, 0x6b6e2a302189b440000, 0x57702a0a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515], checked_children (n := 0) [row77, row78, row79, row80] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 259], checked_leaf (checkRow_sound (codes := [0x296a3a102b89b440006, 0x280ada5a0b89b440006, 0x2daa10c22b89b440001, 0x2b81b4410b89b440000, 0x2d5536010b89b440000, 0x275aa0e12989b440000, 0x6bad2a400b89b440000, 0x4b61ab400b89b440000, 0x6b2d08822389b440000, 0x6b6e2a400b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 261], checked_leaf (checkRow_sound (codes := [0x29ad060a0b89b440000, 0x296a3a500b89b440006, 0x4c2a360a0b89b440000, 0x5dad40d80b89b440000, 0x1d5502510b89b440000, 0x19aa180b0b89b440000, 0x2d2aa0c14b89b440000, 0x2d6214c14b89b440000, 0x1b6216880b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 266], checked_leaf (checkRow_sound (codes := [0x23a914580b89b440000, 0x296ad0d00b89b440006, 0x2daa12520b89b440001, 0x2c3556980b89b440001, 0x6bad2a102389b440000, 0x536635080b89b440000, 0x2daac2910b89b440000, 0x274354116189b440000, 0x6b2d08420b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 268], checked_leaf (checkRow_sound (codes := [0x2a35ba110b89b440000, 0x2d55b0110b89b440000, 0x29721a910b89b440000, 0x2a32b6020b89b440000, 0x6bad52100b89b440000, 0x4a255a1a0b89b440000, 0x6826aa820b89b440000, 0x182ab0814b89b440000, 0x1d6a18d10b89b440000, 0x234640c14b89b440000, 0x2c2ab21a0b89b440000, 0x6b6e52100b89b440000, 0x296a10520b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 273], checked_leaf (checkRow_sound (codes := [0x2c2ed4d80b89b440000, 0x296a38d02389b440006, 0x46323a8a2189b440000, 0x2b81b4112389b440000, 0x2d5534112389b440000, 0x19ad2a500b89b440000, 0x4b61ab102389b440000, 0x1a32a6810b89b440000, 0x1962c6014b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 274], checked_leaf (checkRow_sound (codes := [0x279d14680989b440000, 0x4632d28a0989b440000, 0x2daa06522389b440001, 0x23ad22510b89b440000, 0x275aa3510989b440000, 0x5961ab102389b440000, 0x2d6216114b89b440000, 0x274354414989b440000, 0x53662ac00b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 276], checked_leaf (checkRow_sound (codes := [0x23a8a4580b89b440000, 0x2d94829a0b89b440001, 0x2d94829a0b89b440001, 0x179ab2500989b440000, 0x1745c2510989b440000, 0x2d5012910b89b440000, 0x161ab6880989b440000, 0x171d434a0989b440000, 0x4b655a100b89b440000, 0x1623aa880989b440000, 0x2232a6810b89b440000, 0x1762ba014989b440000, 0x1762ba880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521, 290], checked_leaf (checkRow_sound (codes := [0x261e325c2989b440000, 0x661a320a2989b440000, 0x161943096989b440000, 0x1619bacc2989b440000, 0x261a070b2989b440000, 0x161a36882989b440000, 0x162335082989b440000, 0x262b40ca2989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521], checked_children (n := 0) [row68, row69, row70, row71, row72, row73, row74, row75] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 259], checked_leaf (checkRow_sound (codes := [0x1b7239d02189b440006, 0x23aa15ea2189b440006, 0x1c2e3aba2189b440000, 0x1d96358a2189b440000, 0x161adaea2189b440000, 0x16d63ad02189b440000, 0x1795386a2189b440000, 0x1b352ab02189b440000, 0x1ba5283a2189b440000, 0x571ea8d02189b440000, 0x17a60a8a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 261], checked_leaf (checkRow_sound (codes := [0x2c2ed4b82989b440000, 0x1b7239c02989b440006, 0x1c32918a2989b440000, 0x175e58682989b440000, 0x639039ca2989b440006, 0x16f02b4a2989b440000, 0x175036612989b440000, 0x1942063a2989b440000, 0x1d6a07312989b440000, 0x175a07416989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 265], checked_leaf (checkRow_sound (codes := [0x2c2ed4d81989b440000, 0x1b723ac01989b440006, 0x1c32928a1989b440000, 0x198534611989b440000, 0x195538511989b440000, 0x1b352ac01989b440000, 0x1a252b4a1989b440000, 0x1a32a6811989b440000, 0x1962c6015989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 266], checked_leaf (checkRow_sound (codes := [0x2c2ed5d80989b440000, 0x1b72cec00989b440006, 0x16f528612989b440000, 0x19ad29d02189b440000, 0x182aa5816189b440000, 0x262357414989b440000, 0x271abac00989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 268], checked_leaf (checkRow_sound (codes := [0x1985a1e10989b440000, 0x1955cc510989b440000, 0x16f558510989b440000, 0x176e50510989b440000, 0x1b3555c00989b440000, 0x1a2559ca0989b440000, 0x1623ab4a0989b440000, 0x1a32b5810989b440000, 0x1962d1814989b440000, 0x161aba880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 274], checked_leaf (checkRow_sound (codes := [0x29ad05ea2189b440000, 0x1c328e8a2189b440000, 0x179d426a2189b440000, 0x183635ea2189b440000, 0x179a166a2189b440000, 0x17b528512189b440000, 0x19a529d02189b440000, 0x17a3a50a2189b440000, 0x19a205da2189b440000, 0x27a0429a2189b440000, 0x1766086a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 276], checked_leaf (checkRow_sound (codes := [0x2a35c5e82989b440000, 0x1b51af402989b440006, 0x1a148f0a2989b440000, 0x179aa2e82989b440000, 0x1981a1e12989b440000, 0x1951cc512989b440000, 0x179aa2e12989b440000, 0x16f158512989b440000, 0x1611106b2989b440000, 0x1b3155c02989b440000, 0x1a2159ca2989b440000, 0x16232b4a2989b440000, 0x1a3235812989b440000, 0x1a02398b2989b440000, 0x26235a116989b440000, 0x271ac6c02989b440000, 0x161a3a882989b440000, 0x17a642c16989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529, 290], checked_leaf (checkRow_sound (codes := [0x261e865c2989b440000, 0x161e525c2989b440000, 0x161e326a2989b440000, 0x161ad26a2989b440000, 0x1623c5416989b440000, 0x26235a1a2989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529], checked_children (n := 0) [row59, row60, row61, row62, row63, row64, row65, row66] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548], checked_children (n := 1) [row58, row67, row76, row81, row87, row95, row103, row109, row114, row119, row122, row124] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 261, 131], checked_leaf (checkRow_sound (codes := [0x31ba812169b440000, 0x1723a812169b440000, 0xb538582169b440000, 0x86985a2169b440000, 0x162c6d02169b440000, 0xb4b4d02169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 261], checked_children (n := 0) [row56] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 265, 133], checked_leaf (checkRow_sound (codes := [0x135060a2169b440000, 0x81985a2169b440000, 0x14ab7082169b440000, 0x1a952d02169b440000, 0xad3a812169b440000, 0xa8da8d2169b440000, 0x11036d12169b440000, 0x195a6502169b440000, 0x11522d82169b440000, 0x135500a2169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 265], checked_children (n := 0) [row54] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268, 131], checked_leaf (checkRow_sound (codes := [0x185b0580969b440000, 0xb5ba080969b440000, 0xb5ba080969b440000, 0x194b2c00969b440000, 0x15696c00969b440000, 0x1a856c80969b440000, 0x1a854480969b440000, 0x19616c80969b440000, 0x1ac56c00969b440000, 0x10556880969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268, 133], checked_leaf (checkRow_sound (codes := [0xb5b8112169b440000, 0x35b8112169b440000, 0x11502832169b440000, 0x15696902169b440000, 0x1a856982169b440000, 0x11514422169b440000, 0x196b0d02169b440000, 0x19610da2169b440000, 0x11096822169b440000, 0x194d6902169b440000, 0x106aa912169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268, 137], checked_leaf (checkRow_sound (codes := [0x184941a2169b440000, 0xb5b8182169b440000, 0xb5b8182169b440000, 0x194b2902169b440000, 0x1592822169b440000, 0x155c2982169b440000, 0x17540d82169b440000, 0x2d8a022169b440000, 0x19694d02169b440000, 0x19614d82169b440000, 0x1b210da2169b440000, 0x1416832169b440000, 0x2556912169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268, 138], checked_leaf (checkRow_sound (codes := [0x155d6102169b440000, 0xaeb6102169b440000, 0x1a854182169b440000, 0x11514422169b440000, 0x145d4112169b440000, 0x16e54112169b440000, 0x12d08032169b440000, 0x196a6c02169b440000, 0x19606ca2169b440000, 0x1b214d82169b440000, 0x150b0522169b440000, 0x18554182169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268, 259], checked_leaf (checkRow_sound (codes := [0x2384a46a2169b440000, 0x16b5c6882169b440000, 0x16b4c68a2169b440000, 0x2394a7502169b440000, 0x179614d82169b440000, 0x16b4d4d02169b440000, 0x63b440da2169b440000, 0x1716a0d82169b440000, 0x173440da2169b440000, 0x6304570a2169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268], checked_children (n := 0) [row48, row49, row50, row51, row52] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 273, 133], checked_leaf (checkRow_sound (codes := [0x13518ea2169b440000, 0xb43a8a2169b440000, 0x1aa3a882169b440000, 0x135436a2169b440000, 0x8eba812169b440000, 0xb03a8b2169b440000, 0x1aad0d02169b440000, 0xb53a502169b440000, 0x110d0da2169b440000, 0x116a0d82169b440000, 0x1919ad02169b440000, 0x106a5512169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 273, 137], checked_leaf (checkRow_sound (codes := [0x1ac80ea2169b440000, 0xb53a882169b440000, 0x1a23a8a2169b440000, 0x14ad05a2169b440000, 0x17528582169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 273, 140], checked_leaf (checkRow_sound (codes := [0x146d3580969b440000, 0xb5d4480969b440000, 0xb5d0580969b440000, 0x19616c80969b440000, 0xb4d6c00969b440000, 0x116a2c80969b440000, 0x13442ca0969b440000, 0x1acaa880969b440000, 0x196b2c00969b440000, 0x19616580969b440000, 0x194d6c00969b440000, 0x26aa880969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 273], checked_children (n := 0) [row44, row45, row46] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 131], checked_leaf (checkRow_sound (codes := [0x194c2ca0969b440000, 0x186b0580969b440000, 0xb5ba080969b440000, 0x190b2880969b440000, 0xb5b2c00969b440000, 0x1b542c80969b440000, 0x13456c00969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 133], checked_leaf (checkRow_sound (codes := [0x128d01a2169b440000, 0x155b8882169b440000, 0x1aa96902169b440000, 0x12a16822169b440000, 0x85a3182169b440000, 0x110b6912169b440000, 0xb5b2902169b440000, 0x1b0aa1a2169b440000, 0x11516982169b440000, 0x11502832169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 137], checked_leaf (checkRow_sound (codes := [0x160d4580969b440000, 0x155ba080969b440000, 0x1aa96c00969b440000, 0x145d0580969b440000, 0x85c2580969b440000, 0x14b6880969b440000, 0x1ac56c00969b440000, 0x24aa880969b440000, 0x11516c80969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 138], checked_leaf (checkRow_sound (codes := [0x1a0a3580969b440000, 0x116868a2169b440000, 0x1aa9ac00969b440000, 0xb4bac00969b440000, 0x1b08ad80969b440000, 0x1ac5ac00969b440000, 0x1b588580969b440000, 0x11517480969b440000, 0x1aa16580969b440000, 0x1655ac00969b440000, 0x10212d80969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 140], checked_leaf (checkRow_sound (codes := [0x106a0ca2169b440000, 0xacd4182169b440000, 0x16b4882169b440000, 0xb4b2902169b440000, 0x1b054d82169b440000, 0x16a18d82169b440000, 0x2d501a2169b440000, 0x2d52c22169b440000, 0x15b4812169b440000, 0x1596022169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 145], checked_leaf (checkRow_sound (codes := [0x144d4d12169b440000, 0x156d4112169b440000, 0x2896832169b440000, 0x165c0d12169b440000, 0xa6d4112169b440000, 0x194a2912169b440000, 0xb496902169b440000, 0x1a550d02169b440000, 0x16e8a022169b440000, 0x15410da2169b440000, 0x1a2129a2169b440000, 0x13456902169b440000, 0x26aa822169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 146], checked_leaf (checkRow_sound (codes := [0x185d4c16169b440000, 0x16210522169b440000, 0x35b7182169b440000, 0x16ba982169b440000, 0x16408036169b440000, 0x1aa14d82169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276, 259], checked_leaf (checkRow_sound (codes := [0x1755d4812169b440000, 0x1704d41a2169b440000, 0x1684c0da2169b440000, 0x2310d70a2169b440000, 0x22b4a7502169b440000, 0x17ac56902169b440000, 0x536547502169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276], checked_children (n := 0) [row35, row36, row37, row38, row39, row40, row41, row42] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 131], checked_leaf (checkRow_sound (codes := [0x54835a0c69b440000, 0x19507522469b440000, 0x1a9a2510c69b440000, 0xa9d2810c69b440000, 0x15507112c69b440000, 0x15004432c69b440000, 0x18d5a810c69b440000, 0x16942510c69b440000, 0x16958c02c69b440000, 0x10546822469b440000, 0x19196c00c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 133], checked_leaf (checkRow_sound (codes := [0x2e326a0c69b440000, 0x151c2cc0c69b440000, 0x2aa7580c69b440000, 0x2ac74a0c69b440000, 0x2ed0510c69b440000, 0x150c3094c69b440000, 0xae86500c69b440000, 0x150b4180c69b440000, 0x105c6014c69b440000, 0x195104a0c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 137], checked_leaf (checkRow_sound (codes := [0x17034580c69b440000, 0x549a8a0c69b440000, 0x1586822469b440000, 0x2aa7182c69b440000, 0x17506510c69b440000, 0x8dd0510c69b440000, 0x15507510c69b440000, 0x15623032c69b440000, 0x16958d02469b440000, 0x161a8680c69b440000, 0x11d6810c69b440000, 0x142c0d10c69b440000, 0x15084522469b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 138], checked_leaf (checkRow_sound (codes := [0x188a2e80c69b440000, 0x54c68a2469b440000, 0x1596020c69b440000, 0x2aba980c69b440000, 0x18d58510c69b440000, 0x17542510c69b440000, 0x15034522469b440000, 0x1a952902469b440000, 0x161a8680c69b440000, 0x186b4110c69b440000, 0x142c0912c69b440000, 0x142c0832c69b440000, 0x10554420c69b440000, 0x19196102c69b440000, 0x142144a6469b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 140], checked_leaf (checkRow_sound (codes := [0x2dd2910c69b440000, 0xae94110c69b440000, 0x150da910c69b440000, 0x15b6020c69b440000, 0xaeb8110c69b440000, 0x16a12910c69b440000, 0x15d4030c69b440000, 0x16ac6500c69b440000, 0x2d54420c69b440000, 0x2d57180c69b440000, 0x15c6810c69b440000, 0x14207510c69b440000, 0x142901a0c69b440000, 0x15d4880c69b440000, 0x14640d80c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 145], checked_leaf (checkRow_sound (codes := [0x17607580c69b440000, 0x54c68a2469b440000, 0x1aa071a2469b440000, 0x1a9a2912469b440000, 0xa9d4112469b440000, 0x15612614c69b440000, 0x8eb2902469b440000, 0x1295ac00c69b440000, 0x161a8622469b440000, 0x15c6810c69b440000, 0x162c2114c69b440000, 0x19196902469b440000, 0x11b2822469b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 146], checked_leaf (checkRow_sound (codes := [0x170a0d80c69b440000, 0x1536022469b440000, 0x2ada1a0c69b440000, 0x17510d10c69b440000, 0x15518d10c69b440000, 0x15002530c69b440000, 0x16943510c69b440000, 0x161a8622469b440000, 0x142c2910c69b440000, 0x14202434c69b440000, 0x14628580c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 148], checked_leaf (checkRow_sound (codes := [0x146a0d80c69b440000, 0xa4c68a0c69b440000, 0x19590d00c69b440000, 0x15090520c69b440000, 0x16e10d10c69b440000, 0xb694110c69b440000, 0x15b4880c69b440000, 0x19516110c69b440000, 0x1aad4110c69b440000, 0x1b5408b0c69b440000, 0x12a18ca0c69b440000, 0x2554180c69b440000, 0x1a554420c69b440000, 0x16b4810c69b440000, 0x1aaa0d10c69b440000, 0x194b6100c69b440000, 0x1596020c69b440000, 0x2214d10c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 162], checked_leaf (checkRow_sound (codes := [0x2e26e82c69b440000, 0x1436022c69b440000, 0x32da522c69b440000, 0xada522c69b440000, 0x31866a2c69b440000, 0x16dac22c69b440000, 0x1536022c69b440000, 0x163ac22c69b440000, 0x2850832c69b440000, 0x1538032c69b440000, 0x2d28422c69b440000, 0x21aa522c69b440000, 0x2a10c22c69b440000, 0x2aa6422c69b440000, 0x20aa506c69b440000, 0x2aa2406c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 259], checked_leaf (checkRow_sound (codes := [0x4656c25a0c69b440000, 0x6790974a0c69b440000, 0x27a9a2510c69b440000, 0x26a9d2810c69b440000, 0x275113414c69b440000, 0x2791a2c10c69b440000, 0x477156810c69b440000, 0x676942510c69b440000, 0x47b156c00c69b440000, 0x5741520a0c69b440000, 0x279196c00c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 265], checked_leaf (checkRow_sound (codes := [0x277034580c69b440000, 0x16549a8a0c69b440000, 0x6615320a0c69b440000, 0x178ab2500c69b440000, 0x277506510c69b440000, 0x168dd0510c69b440000, 0x275507510c69b440000, 0x1611b6880c69b440000, 0x170d434a0c69b440000, 0x1621aa880c69b440000, 0x1611d6810c69b440000, 0x2742a0c14c69b440000, 0x1730544a0c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292, 273], checked_leaf (checkRow_sound (codes := [0x277607580c69b440000, 0x4791d28a0c69b440000, 0x1772c3580c69b440000, 0x17a9a2e10c69b440000, 0x1629a3418c69b440000, 0x1795a2e10c69b440000, 0x17a958510c69b440000, 0x17295ac00c69b440000, 0x16252b4a0c69b440000, 0x16153a810c69b440000, 0x2622ba114c69b440000, 0x2715c6c00c69b440000, 0x16153a880c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292], checked_children (n := 0) [row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 259], checked_leaf (checkRow_sound (codes := [0x2631ba812169b440000, 0x57723a812169b440000, 0x26b538582169b440000, 0x1686985a2169b440000, 0x2762c6d02169b440001, 0x26b4b4d02169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 265], checked_leaf (checkRow_sound (codes := [0x27a5108a2169b440000, 0x46b1b7082169b440000, 0x57aa37082169b440000, 0x57ac50d02169b440000, 0x26b4385a2169b440000, 0x1686b8582169b440000, 0x1790966a2169b440000, 0x2756b0d02169b440000, 0x279614d82169b440000, 0x261594d12169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 266], checked_leaf (checkRow_sound (codes := [0x27ac14580969b440000, 0x46b5ba080969b440000, 0x57aaba080969b440000, 0x57ac52c00969b440000, 0x67aaa2c80969b440000, 0x26b4b6c00969b440000, 0x275416880969b440000, 0x2795b2c00969b440000, 0x279616c80969b440000, 0x271516880969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 268], checked_leaf (checkRow_sound (codes := [0x26b1c2ca2169b440000, 0x1686c2ca2169b440000, 0x1790b7582169b440000, 0x275636c02169b440001, 0x26aea6c02169b440000, 0x279514182169b440000, 0x2755c6812169b440000, 0x2745c6812169b440000, 0x2790a6882169b440000, 0x577286502169b440000, 0x17750a512169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 273], checked_leaf (checkRow_sound (codes := [0x27a894d12169b440000, 0x66a53a812169b440000, 0x47aa38512169b440000, 0x57a850d12169b440000, 0x26b53a812169b440000, 0x1626b8512169b440000, 0x272ac6502169b440001, 0x26b590d02169b440000, 0x271694d02169b440000, 0x279610da2169b440000, 0x573550d02169b440000, 0x1794a20a2169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 274], checked_leaf (checkRow_sound (codes := [0x27ac18580969b440000, 0x46b5ba080969b440000, 0x57ac42880969b440000, 0x26b5c2c80969b440000, 0x677216c80969b440000, 0x2790d6c80969b440000, 0x573552c00969b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 276], checked_leaf (checkRow_sound (codes := [0x262e36e82169b440000, 0x5751c2cc2169b440000, 0x662a874a2169b440000, 0x562ac7582169b440000, 0x162ed4416169b440000, 0x175613416169b440000, 0x26b5a6c02169b440000, 0x2750b6112169b440000, 0x2786a6812169b440000, 0x179514582169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 290], checked_leaf (checkRow_sound (codes := [0x27a8a6512169b440000, 0x66a9d2812169b440000, 0x174157112569b440000, 0x574140432569b440000, 0x26a1835a2169b440000, 0x279507522469b440000, 0x677236812169b440000, 0x275096912169b440000, 0x2756a4c02569b440000, 0x271116822469b440000, 0x57a546c02169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517, 292], checked_leaf (checkRow_sound (codes := [0x262e326a2169b440000, 0x5751c2cc2169b440000, 0x662aa7582169b440000, 0x462ac74a2169b440000, 0x162ed0512169b440000, 0x1750c3096169b440000, 0x26ae86502169b440000, 0x2750b4182169b440000, 0x2705c6016169b440000, 0x1795104a2169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517], checked_children (n := 0) [row12, row13, row14, row15, row16, row17, row18, row19, row20] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 529, 261], checked_leaf (checkRow_sound (codes := [0x273518ea2169b440000, 0x56b43a8a2169b440000, 0x57aa3a882169b440000, 0x1735436a2169b440000, 0x168eba812169b440000, 0x16b03a8b2169b440000, 0x17aad0d02169b440001, 0x16b53a502169b440000, 0x2710d0da2169b440000, 0x2716a0d82169b440000, 0x17919ad02169b440000, 0x1706a5512169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 529, 292], checked_leaf (checkRow_sound (codes := [0x277607582169b440000, 0x1654c68a2469b440000, 0x47aa071a2469b440000, 0x27a9a2912469b440000, 0x26a9d4112469b440000, 0x175612616169b440000, 0x268eb2902469b440000, 0x17295ac02169b440000, 0x4761a8622469b440000, 0x2615c6812169b440000, 0x2762c2116169b440000, 0x279196902469b440000, 0x2611b2822469b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 529], checked_children (n := 0) [row9, row10] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552], checked_children (n := 1) [row8, row11, row21, row34, row43, row47, row53, row55] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 2) [row7, row57, row125, row155, row166, row177, row180] ?_⟩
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
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 3) [row4, row5, row6, row182, row625, row674, row712, row739, row742, row746, row751] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 4) [row3, row753] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 6 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row760, row814, row852] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row855, row891] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
