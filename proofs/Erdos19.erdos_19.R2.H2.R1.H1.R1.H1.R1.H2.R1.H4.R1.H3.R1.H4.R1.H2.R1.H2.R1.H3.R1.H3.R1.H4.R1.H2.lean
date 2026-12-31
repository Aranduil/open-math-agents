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
  decide ((583292035329720609 < prefixKey xs ∧ prefixKey xs ≤ 583292035833012514) ∧ xs[1]?.getD 0 ≠ 2054)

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
private def row1156 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1155 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row1156] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1154 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1153 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1152 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row1153, row1154] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1151 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1150 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row1151] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1149 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1148 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1147 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1146 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row1147, row1148, row1149] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1145 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1144 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row1145] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1143 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row1144, row1146, row1150] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1142 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1141 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1140 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row1141, row1142] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1139 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row1140] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1138 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1137 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row1138] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1136 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1135 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1134 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1133 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1132 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1131 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row1132, row1133, row1134, row1135, row1136] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1130 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1129 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1128 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1127 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1126 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row1127, row1128, row1129, row1130] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1125 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1124 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1123 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1122 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1121 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row1122, row1123, row1124, row1125] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1120 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row1121, row1126, row1131, row1137] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1119 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row1120, row1139, row1143, row1152] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1118 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1117 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row1118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1116 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row1117] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1115 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1114 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1113 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1112 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row1113, row1114] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1111 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1110 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1109 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row1110, row1111] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1108 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1107 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1106 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row1107, row1108] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1105 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1104 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1103 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1102 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1101 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row1102, row1103, row1104, row1105] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1100 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1099 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1098 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1097 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1096 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row1097, row1098, row1099, row1100] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1095 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1094 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1093 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1092 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1091 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1090 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1089 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1088 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row1089, row1090, row1091, row1092, row1093, row1094, row1095] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1087 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1086 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1085 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1084 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row1085, row1086, row1087] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1083 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1082 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1081 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1080 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1079 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row1080, row1081, row1082, row1083] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1078 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row1079, row1084, row1088, row1096, row1101, row1106, row1109, row1112, row1115] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1077 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1076 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row1077] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1075 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1074 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1073 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1072 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1071 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1070 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1069 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1068 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row1069, row1070, row1071, row1072, row1073, row1074, row1075] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1067 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1066 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row1067] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1065 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1064 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1063 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1062 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1061 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1060 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1059 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1058 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1057 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1056 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1055 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1054 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1053 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1052 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row1053, row1054, row1055, row1056, row1057, row1058, row1059, row1060, row1061, row1062, row1063, row1064, row1065] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1051 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1050 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1049 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1048 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1047 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1046 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row1047, row1048, row1049, row1050, row1051] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1045 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1044 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1043 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1042 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1041 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1040 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1039 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1038 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1037 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1036 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 138, 133], checked_leaf (checkRow_sound (codes := [0x1690ab821713440000, 0x28da3a21713440000, 0x2e129a21713440000, 0x148083b21713440000, 0x1a8c22a21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1035 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 138], checked_children (n := 0) [row1036] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1034 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 140, 131], checked_leaf (checkRow_sound (codes := [0x1ad08d819713440000, 0xf5c45819b13440000, 0x1ad88d019713440000, 0x2d844a19713440000, 0x140a8c119713440000, 0x28aae119713440000, 0x140286b19713440000, 0x282b0959713440000, 0x16886a819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1033 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 140], checked_children (n := 0) [row1034] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1032 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 145, 138], checked_leaf (checkRow_sound (codes := [0x169d05099723440000, 0x165a8409970b440000, 0x1ac38089972b440000, 0x145303099523440000, 0x144b0309950b440000, 0x2d92b09950b440000, 0x8516211970b440000, 0x174a9c01950b440000, 0x2aa2509970b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1031 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 145, 140], checked_leaf (checkRow_sound (codes := [0x172303159523440000, 0x1ad8ea01950b440000, 0x14052b09990b440000, 0x128148759523440000, 0x2c52b15950b440000, 0x1462c5099523440000, 0x1acae809950b440000, 0x10562c09950b440000, 0x180b6211950b440000, 0x145a9c11950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1030 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 145], checked_children (n := 0) [row1031, row1032] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1029 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 146, 137], checked_leaf (checkRow_sound (codes := [0x169a86099723440000, 0x1a94a5019723440000, 0x2d344419723440000, 0x1462c5099523440000, 0x146b01099523440000, 0x1ad2c4099523440000, 0x85a0a119723440000, 0x129595019723440000, 0x2a340a99723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1028 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 146], checked_children (n := 0) [row1029] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1027 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 148, 137], checked_leaf (checkRow_sound (codes := [0x1463a5099723440000, 0x14058d099723440000, 0x1ad8a9019713440000, 0x1a8d4c099723440000, 0x1a8a8c099723440000, 0x170335099523440000, 0x16874e099523440000, 0x145884159713440000, 0x2d8a1159713440000, 0x1b5aa8819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1026 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 148], checked_children (n := 0) [row1027] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1025 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161, 138], checked_leaf (checkRow_sound (codes := [0x1aba6b00a913440000, 0x141b5b80a913440000, 0x16915c80a713440000, 0x2d12b20a713440000, 0x1450e160a913440000, 0x1680b338c713440000, 0x16c08b18c713440000, 0x2d23214c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1024 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161, 140], checked_leaf (checkRow_sound (codes := [0x1ad72900a713440000, 0x1a535c00a713440000, 0x2cb0320a713440000, 0x12ea0d60a713440000, 0x28a5c80a713440000, 0x12835ca0a713440000, 0x14586b80a713440000, 0x286a914c713440000, 0x2c08874c713440000, 0x1a889914c713440000, 0x2c09834c713440000, 0x18514a60c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1023 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161, 146], checked_leaf (checkRow_sound (codes := [0x1aeb0b00a713440000, 0x2d36460a713440000, 0x2c159a0a713440000, 0x2d11980a713440000, 0x14511c20a713440000, 0x1ae08b14c713440000, 0x2c0ab14c713440000, 0x18522a60c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1022 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161, 148], checked_leaf (checkRow_sound (codes := [0x19d32b00a913440000, 0x1ad95900a713440000, 0x15ea0d80a913440000, 0x145b0420a713440000, 0x16874c80a713440000, 0x2894ca0a713440000, 0x2d74c60a913440000, 0x1686a918c713440000, 0x1a808430d713440000, 0x2e088d4c713440000, 0x288a914c713440000, 0x2d18a14c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1021 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 161], checked_children (n := 0) [row1022, row1023, row1024, row1025] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1020 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 162], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1019 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 133], checked_leaf (checkRow_sound (codes := [0x1a844460d523440000, 0x16015161c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1018 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 137], checked_leaf (checkRow_sound (codes := [0x18dcd400d713440000, 0x1ab54880b523440000, 0x17345400b92b440000, 0x1684c380d50b440000, 0x16015360c50b440000, 0x1ab54580b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1017 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 138], checked_leaf (checkRow_sound (codes := [0x33a8d80bb13440000, 0xbb8580bb13440000, 0x1aba21a0b913440000, 0x160081b8c713440000, 0x16808330d713440000, 0x16e0b110d713440000, 0x1691aac0c713440000, 0x281aa34c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1016 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 140], checked_leaf (checkRow_sound (codes := [0x1ad6a5009713440000, 0x2dc1d809713440000, 0x1a52ab00c713440000, 0x25985609b13440000, 0x1406ac109713440000, 0x28aab109713440000, 0x17089ca09713440000, 0x1a88a3149713440000, 0x16885a80d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1015 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 145], checked_leaf (checkRow_sound (codes := [0x1a5413a0c70b440000, 0x1a9d1300d713440000, 0x255a860c50b440000, 0x16054660c50b440000, 0x1ac54560c50b440000, 0x16850460d50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1014 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 146], checked_leaf (checkRow_sound (codes := [0xe6b01c0bb13440000, 0x1abaa100b913440000, 0x29b84a0b913440000, 0x160099a0c713440000, 0x1ac15a20c713440000, 0x12e0b114c713440000, 0x12808534c713440000, 0x12919a14c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1013 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 148], checked_leaf (checkRow_sound (codes := [0x19d2a500b913440000, 0x1d635809b13440000, 0x1ad8ab009713440000, 0x2dd05609913440000, 0x140684b09713440000, 0x1686b5109713440000, 0x14089ca09713440000, 0x168d5a109713440000, 0x288a5149713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1012 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 161], checked_leaf (checkRow_sound (codes := [0x1ab56102b50b440000, 0x1ab50d01390b440000, 0xe854182b50b440000, 0x1ac54162c50b440000, 0x1ab54182b50b440000, 0x12854162c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1011 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259, 162], checked_leaf (checkRow_sound (codes := [0x18d543819523440000, 0x2558162550b440000, 0x16c05a225713440000, 0x16b10a21d913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1010 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 259], checked_children (n := 0) [row1011, row1012, row1013, row1014, row1015, row1016, row1017, row1018, row1019] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1009 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 131], checked_leaf (checkRow_sound (codes := [0x18dcd4029713440000, 0x1ab548819523440000, 0x175454019723440000, 0x1684c382950b440000, 0x1a8053621913440000, 0x1ab54581950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1008 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 133], checked_leaf (checkRow_sound (codes := [0x1690d5821713440000, 0x16e08b811723440000, 0x2e054619913440000, 0x1a8054619913440000, 0x150d4282970b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1007 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 138], checked_leaf (checkRow_sound (codes := [0x160d3509970b440000, 0x1600ac09970b440000, 0x12e14d099723440000, 0x129010a99723440000, 0x16c12b09950b440000, 0x16c12b09950b440000, 0x2d12b81950b440000, 0x16841d81950b440000, 0x2a02d89970b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1006 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 140], checked_leaf (checkRow_sound (codes := [0x1750ea81950b440000, 0x16d642819523440000, 0x1722e5019523440000, 0x2d444619523440000, 0x2d58381950b440000, 0x1450c489950b440000, 0x14570409950b440000, 0x1858c409950b440000, 0x128640a99523440000, 0x16e09d11950b440000, 0x176a8311950b440000, 0x1aaa2b81950b440000, 0x17041d81950b440000, 0x2d5408d950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1005 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 145], checked_leaf (checkRow_sound (codes := [0x168cdd0a190b440000, 0x35c55621913440000, 0x2d748621913440000, 0x1710dd0a1523440000, 0x35053621913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1004 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 146], checked_leaf (checkRow_sound (codes := [0x16eb83809713440000, 0x1aeaa3009713440000, 0x2d744609913440000, 0x1ae11ca09713440000, 0x2e0aca09713440000, 0x2d11a809713440000, 0x1700a3a09713440000, 0x1a8083949713440000, 0x3501a949713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1003 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 148], checked_leaf (checkRow_sound (codes := [0x1ad6ac009713440000, 0x2dc1ca09713440000, 0x1ad8ab009713440000, 0x2bb05609913440000, 0x2bac2809913440000, 0x1686ac809713440000, 0x2ed1ca09713440000, 0x288aca09713440000, 0x1408a3a09713440000, 0x2e0b0949713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1002 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 161], checked_leaf (checkRow_sound (codes := [0x18dce5011713440000, 0x175463011723440000, 0x2d69881190b440000, 0x1690ec811713440000, 0x2e063611913440000, 0x2d10b811713440000, 0x1684c581950b440000, 0x1ab54681950b440000, 0x156ba881170b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1001 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265, 162], checked_leaf (checkRow_sound (codes := [0x16b445819523440000, 0x2d68281990b440000, 0x16915a811723440000, 0x2d05a821713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1000 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 265], checked_children (n := 0) [row1001, row1002, row1003, row1004, row1005, row1006, row1007, row1008, row1009] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row999 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 131], checked_leaf (checkRow_sound (codes := [0x33a8d819b13440000, 0xeb85819713440000, 0x1aba21a19913440000, 0x148084b19713440000, 0x168083329713440000, 0x16e0b1119713440000, 0x1691aa119713440000, 0x2812a359713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row998 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 133], checked_leaf (checkRow_sound (codes := [0x1690ab821713440000, 0x16e1ab809713440000, 0x2e12ca09713440000, 0x148083b21713440000, 0x2e032949713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row997 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 137], checked_leaf (checkRow_sound (codes := [0x168d0d099723440000, 0x1480b5099723440000, 0x1a91ac099723440000, 0x1a9154099723440000, 0x16e129099523440000, 0x16e0e9099523440000, 0x2a0ac219723440000, 0x170a14219713440000, 0x12a1ad219723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row996 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 140], checked_leaf (checkRow_sound (codes := [0x172843159523440000, 0x140742959523440000, 0x10054b099b23440000, 0x128148759523440000, 0x128418d59523440000, 0x145701099523440000, 0x145601899523440000, 0x146621099523440000, 0x128158299523440000, 0xd563119b13440000, 0x146ac2219523440000, 0x168715219913440000, 0x1680d1819913440000, 0x128a102d9523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row995 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 145], checked_leaf (checkRow_sound (codes := [0x1abaab009913440000, 0x175b84609913440000, 0x141745621913440000, 0x16909c829713440000, 0x2e12ca09713440000, 0x1450e2609913440000, 0x1700a3b09713440000, 0x16e0b3109713440000, 0x2d82a109713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row994 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 146], checked_leaf (checkRow_sound (codes := [0xcda33a21913440000, 0x1aea0ba21713440000, 0x18574d621913440000, 0x30ad9a21913440000, 0x2e18ca21713440000, 0x35153221713440000, 0x1450d1621913440000, 0x1690d5621913440000, 0x1ae153221713440000, 0x35013361713440000, 0x35c11161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row993 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 148], checked_leaf (checkRow_sound (codes := [0x19d52b009913440000, 0x35c2b809713440000, 0x16dc34609913440000, 0x143a25609913440000, 0x145ad3809913440000, 0x16855c809713440000, 0x168d5e809713440000, 0x28974a09713440000, 0x2d754609913440000, 0x140423b09713440000, 0x1685ab109713440000, 0x168d53109713440000, 0x28196949713440000, 0x2d151121713440000, 0x2d194149713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row992 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 161], checked_leaf (checkRow_sound (codes := [0x1aba6b011913440000, 0x141b5b811913440000, 0x16915c811713440000, 0x2d12b211713440000, 0x1450e1611913440000, 0x1680b33a1713440000, 0x16c08b1a1713440000, 0x2d232161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row991 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266, 162], checked_leaf (checkRow_sound (codes := [0xda1ca19913440000, 0x1aba0ca19913440000, 0x141b53819913440000, 0x16c159c21713440000, 0x2e161a21713440000, 0x2d153221713440000, 0x145111619913440000, 0x1691531a1713440000, 0x28153361713440000, 0x2c011d61713440000, 0x2d216161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row990 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 266], checked_children (n := 0) [row991, row992, row993, row994, row995, row996, row997, row998, row999] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row989 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a5413a2170b440000, 0x1a9d13029713440000, 0x255a862150b440000, 0x17054262190b440000, 0x1ac54562150b440000, 0x16850462950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row988 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 133], checked_leaf (checkRow_sound (codes := [0x16e053821713440000, 0x1511561990b440000, 0x350a561190b440000, 0x17054461190b440000, 0x15514262170b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row987 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 137], checked_leaf (checkRow_sound (codes := [0x35c55819713440000, 0x145d2509970b440000, 0x144b41819713440000, 0x30a54819713440000, 0x1703a5099523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row986 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 138], checked_leaf (checkRow_sound (codes := [0x1abaab009913440000, 0x175b84609913440000, 0x185745609913440000, 0x16e09c809713440000, 0x2e12ca09713440000, 0x1450e2609913440000, 0x1700a3b09713440000, 0x1ac0a3149713440000, 0x2d82a109713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row985 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a56ac009713440000, 0x1ad8ab009713440000, 0x2dd03a09713440000, 0x35b05609913440000, 0x144b02609713440000, 0x28a9c809713440000, 0x1a889ca09713440000, 0x1a895ca09713440000, 0x140aa3109713440000, 0x168084709713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row984 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 146], checked_leaf (checkRow_sound (codes := [0x146b2b0a170b440000, 0x14509d0a170b440000, 0x140c2bca170b440000, 0x140a146a170b440000, 0x1686ec0a150b440000, 0x1686ec0a150b440000, 0x1450ec62150b440000, 0x16842562150b440000, 0x14202d6a190b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row983 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 148], checked_leaf (checkRow_sound (codes := [0x19ab0316150b440000, 0x17512a62150b440000, 0x17682a62150b440000, 0x14343562150b440000, 0x14558462150b440000, 0x1467030a150b440000, 0x1451036a150b440000, 0x14581b0a150b440000, 0x14081baa150b440000, 0x182a2c62150b440000, 0x1aaa2c62150b440000, 0x17042562150b440000, 0x16e0a50e150b440000, 0x17642d0e150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row982 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 161], checked_leaf (checkRow_sound (codes := [0x1a541ca1170b440000, 0x1a9d1d011713440000, 0x1052a8611723440000, 0x16e05c811713440000, 0x1512b61190b440000, 0x1450e1611913440000, 0x1ac54662150b440000, 0x15514461170b440000, 0x16850562150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row981 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273, 162], checked_leaf (checkRow_sound (codes := [0x2558562150b440000, 0x144a8262170b440000, 0x3512a61190b440000, 0x14510a619913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row980 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292, 273], checked_children (n := 0) [row981, row982, row983, row984, row985, row986, row987, row988, row989] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row979 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 292], checked_children (n := 1) [row980, row990, row1000, row1010, row1020, row1021, row1026, row1028, row1030, row1033, row1035, row1037, row1038, row1039] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row978 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row977 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row976 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x21aa0159713440000, 0x180a88959713440000, 0x186068959713440000, 0x180a88b19713440000, 0x180ab0b19713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row975 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 140], checked_children (n := 0) [row976] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row974 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 145, 140], checked_leaf (checkRow_sound (codes := [0x11b4308c723440000, 0xb2b8114c723440000, 0x17006854c723440000, 0x185a8d08c723440000, 0x171b4308c723440000, 0x15b4308c723440000, 0x1b0068a8c723440000, 0x81b4340c723440000, 0x19535300c723440000, 0x2ab4140c723440000, 0x166c13a0c713440000, 0x554d08c723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row973 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 145], checked_children (n := 0) [row974] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row972 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 148, 137], checked_leaf (checkRow_sound (codes := [0xb2b2b00c70b440000, 0x17654308c70b440000, 0x17006894c713440000, 0x17052a14c70b440000, 0x150b2b08c70b440000, 0x1594308c70b440000, 0x14598054c70b440000, 0x142a2b40c70b440000, 0x17052d08c70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row971 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 148], checked_children (n := 0) [row972] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row970 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 161, 140], checked_leaf (checkRow_sound (codes := [0x21b0314a713440000, 0x180a4394a713440000, 0x14412834a713440000, 0x1a8a8d08c723440000, 0x6a43a8c723440000, 0x15a4308c723440000, 0x182068a8c723440000, 0x144a8320d713440000, 0x2c2a318d713440000, 0x180a81b0e713440000, 0x185a8b10d713440000, 0x1b0b0a10d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row969 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 161, 148], checked_leaf (checkRow_sound (codes := [0x12e10ba0a713440000, 0x25d4180a713440000, 0x1a5a2520a713440000, 0x1a8b4b80a713440000, 0x1a886d222713440000, 0x176a2b222713440000, 0x17042320a723440000, 0x1a8d00362713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row968 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 161], checked_children (n := 0) [row969, row970] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row967 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164, 131], checked_leaf (checkRow_sound (codes := [0x12a131a1a70b440000, 0x1aaa4181a723440000, 0x35081b1a70b440000, 0x2eaac21a723440000, 0x2aa4521a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row966 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164, 137], checked_leaf (checkRow_sound (codes := [0x12e132a0a70b440000, 0x12d982a0a70b440000, 0x2558580a70b440000, 0x25584a0a70b440000, 0x25103a8a70b440000, 0x2594308a70b440000, 0x594588a70b440000, 0x2a14394a70b440000, 0x558694a70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row965 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164, 138], checked_leaf (checkRow_sound (codes := [0x6d94308e723440000, 0x2e14388e723440000, 0x10dc30a8e723440000, 0xd0a0a8e723440000, 0xd50314c713440000, 0x185101d4c713440000, 0x14511034c713440000, 0x1a916c08a723440000, 0x2d54320c713440000, 0x17058b14c713440000, 0x148d5310a723440000, 0x3511034c713440000, 0x2e11114c713440000, 0x1a9c1510c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row964 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164, 145], checked_leaf (checkRow_sound (codes := [0x12d10ac2a70b440000, 0x2558182a70b440000, 0x18d42d222723440000, 0x29b0308a723440000, 0x5c452a2723440000, 0x2eaab222723440000, 0x35aab10a70b440000, 0x5c42362723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row963 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 164], checked_children (n := 0) [row964, row965, row966, row967] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row962 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row961 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261, 161], checked_leaf (checkRow_sound (codes := [0x184371a14713440000, 0x1a9169814713440000, 0x1aa801a1470b440000, 0x176b05214713440000, 0x1a9145214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row960 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261, 162], checked_leaf (checkRow_sound (codes := [0x184b31a1270b440000, 0x1a91a9812723440000, 0x170aa8c1470b440000, 0x170bac212723440000, 0x1a902d212723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row959 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261, 164], checked_leaf (checkRow_sound (codes := [0x31b08095723440000, 0x31a46095723440000, 0x35aa911470b440000, 0x35ba215470b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row958 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296, 261], checked_children (n := 0) [row959, row960, row961, row962] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row957 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 296], checked_children (n := 1) [row958, row963, row968, row971, row973, row975, row977, row978] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row956 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row955 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row954 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 164, 131], checked_leaf (checkRow_sound (codes := [0x15a0cea2290b440000, 0x172a09632923440000, 0x1eab521a923440000, 0x35081ae290b440000, 0x1aa0d21a923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row953 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 164, 137], checked_leaf (checkRow_sound (codes := [0x15d0cac2a90b440000, 0xb42d60a923440000, 0x294ed21a923440000, 0xdb4308a923440000, 0x560d29a923440000, 0x2ddaa21a923440000, 0x35aab0ca90b440000, 0x5c0a35a923440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row952 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 164, 138], checked_leaf (checkRow_sound (codes := [0x6ea2a60a923440000, 0x2b40d60a923440000, 0x2955d21a923440000, 0xd62b08a923440000, 0x14660328a923440000, 0x176868a923440000, 0x1dc1320a923440000, 0x2eb9315a90b440000, 0x143a102ca923440000, 0x145b91c1a90b440000, 0x6b93a1a90b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row951 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 164], checked_children (n := 0) [row952, row953, row954] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row950 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 168, 133], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row949 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304, 168], checked_children (n := 0) [row950] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row948 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 304], checked_children (n := 1) [row949, row951, row955, row956] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row947 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row946 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row945 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 140, 131], checked_leaf (checkRow_sound (codes := [0x145a43621513440000, 0x1443b4629513440000, 0x15814c119513440000, 0x1680c8729513440000, 0x2b16e119513440000, 0x17406b621513440000, 0x1ac14d0e1513440000, 0x16c0750e1513440000, 0x16c18d0e1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row944 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 140], checked_children (n := 0) [row945] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row943 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 145, 140], checked_leaf (checkRow_sound (codes := [0x145a1960c513440000, 0x144ad9a0c513440000, 0x1a82c3a0c513440000, 0xe8873a0c513440000, 0x1600d914c513440000, 0x280e974c513440000, 0x2bc3074c513440000, 0x1a804674c513440000, 0x145021acc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row942 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 145], checked_children (n := 0) [row943] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row941 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 148, 137], checked_leaf (checkRow_sound (codes := [0x145a21119513440000, 0x1a8046959513440000, 0x143961159513440000, 0x158121a19513440000, 0x1a8844a19513440000, 0x128674a19513440000, 0x28129959513440000, 0x2bc30959513440000, 0x2d019b19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row940 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 148], checked_children (n := 0) [row941] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row939 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 161, 140], checked_leaf (checkRow_sound (codes := [0x144a1960c513440000, 0x1a8ac320c513440000, 0x1a894c60d513440000, 0x2b15910d513440000, 0x2b00c70d513440000, 0x16e1290cc513440000, 0x1688032cc513440000, 0x18562960c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row938 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 161, 148], checked_leaf (checkRow_sound (codes := [0x14316110b513440000, 0x16e0e910b513440000, 0x16860430b513440000, 0x1a874b80d513440000, 0x16870320c513440000, 0x2c00b8cd513440000, 0x2c1610cd513440000, 0x3582910b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row937 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 161], checked_children (n := 0) [row938, row939] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row936 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164, 131], checked_leaf (checkRow_sound (codes := [0x14314c11a50b440000, 0x2b16911a50b440000, 0x16818172a50b440000, 0x16014b62250b440000, 0xec13515a50b440000, 0x1681818ea50b440000, 0x2c1690e250b440000, 0x1ab0a615c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row935 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164, 137], checked_leaf (checkRow_sound (codes := [0x2b16b10a50b440000, 0x16015c60a50b440000, 0x1681858ca50b440000, 0x2c023aca50b440000, 0x1456250ca50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row934 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164, 138], checked_leaf (checkRow_sound (codes := [0x14306312a50b440000, 0x2b14b12a50b440000, 0x1a800e72a50b440000, 0x1ae0a615c50b440000, 0x2812e95a50b440000, 0x2e03395a50b440000, 0x3503195a50b440000, 0x2d82911a50b440000, 0x2d82315a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row933 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164, 145], checked_leaf (checkRow_sound (codes := [0x14316310a50b440000, 0x16818570a50b440000, 0x2861cb0a50b440000, 0x2c16c0ca50b440000, 0x2d82b10a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row932 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 164], checked_children (n := 0) [row933, row934, row935, row936] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row931 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 168, 133], checked_leaf (checkRow_sound (codes := [0x140c46b0b513440000, 0x140c46b0b513440000, 0x140c46b0b513440000, 0x144c20b8b513440000, 0x174021a0b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row930 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 168], checked_children (n := 0) [row931] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row929 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row928 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 131], checked_leaf (checkRow_sound (codes := [0x144943609513440000, 0x14696c609513440000, 0x15814c119513440000, 0x1680e8709513440000, 0x2b16b109513440000, 0x170143709513440000, 0x1ac14d0e1513440000, 0x16e1250c9513440000, 0x16e1350c9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row927 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 133], checked_leaf (checkRow_sound (codes := [0x144941619513440000, 0x144ae1a19513440000, 0x168ac8819513440000, 0x1a8ae0219513440000, 0x1a8721a19513440000, 0x1700e9119513440000, 0xee001b19513440000, 0x170141719513440000, 0xee821a19513440000, 0x1688202d9513440000, 0x16c01d219513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row926 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 137], checked_leaf (checkRow_sound (codes := [0x144d61a19513440000, 0x1a8d4e819513440000, 0x28768319513440000, 0x1ae169119513440000, 0x2b169119513440000, 0x15e121a19513440000, 0x1ac06c159513440000, 0x1ab121159513440000, 0x2b820359513440000, 0x14501d319513440000, 0x14560d119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row925 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 138], checked_leaf (checkRow_sound (codes := [0x144b19a19513440000, 0x168a43819513440000, 0x1688c4219513440000, 0x158161119513440000, 0x168141719513440000, 0x2e0e9119513440000, 0x16b10d819513440000, 0x1ac02b219513440000, 0x2d8202d9513440000, 0x14560d119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row924 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 145], checked_leaf (checkRow_sound (codes := [0x14481d609513440000, 0x146961629513440000, 0x168ac3809513440000, 0x1a896c609513440000, 0x158163109513440000, 0x1680c5709513440000, 0x16b004709513440000, 0x1ac16c0c9513440000, 0x1ad825609513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row923 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 146], checked_leaf (checkRow_sound (codes := [0x144a19621513440000, 0x146b61621513440000, 0x168743809513440000, 0x1a894c629513440000, 0x17001d709513440000, 0x2b820749513440000, 0x1ac06c0e9513440000, 0x16e1290e1513440000, 0x16e12e0c9513440000, 0x1ad825609513440000, 0x14562b109513440000, 0x18562c609513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row922 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 148], checked_leaf (checkRow_sound (codes := [0x17065c161513440000, 0x28629761513440000, 0x2b108761513440000, 0x170b59621513440000, 0xee10ba21513440000, 0x1a8a6c0e1513440000, 0x1681032e1513440000, 0x2b118361513440000, 0x15d135221513440000, 0x175131621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row921 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 161], checked_leaf (checkRow_sound (codes := [0x144a19621513440000, 0x1a8ac3221513440000, 0x1a894c629513440000, 0x2b159129513440000, 0x2b00c729513440000, 0x16e1290e1513440000, 0x1688032e1513440000, 0x185629621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row920 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 162], checked_leaf (checkRow_sound (codes := [0x146b61621513440000, 0x1a8b03219513440000, 0x1a8b4c621513440000, 0x16bc0c621513440000, 0x16e1a90e1513440000, 0x16b01c221513440000, 0x17581d221513440000, 0x1ad829621513440000, 0x18560d621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row919 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 164], checked_leaf (checkRow_sound (codes := [0x140a63119513440000, 0x28b59119513440000, 0x16800c719513440000, 0x1708e1a19513440000, 0x2c108759513440000, 0x1a8919159513440000, 0x2c118359513440000, 0x16886b819513440000, 0x16811c219513440000, 0x14506b119513440000, 0x18514c619513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row918 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 168], checked_leaf (checkRow_sound (codes := [0x141b43819513440000, 0x144b43219513440000, 0x2cd8b159513440000, 0x180a43b19513440000, 0x180b81b19513440000, 0x185b4b119513440000, 0x34b0b159513440000, 0x1681a8319513440000, 0x6b0c159513440000, 0x1b0068b19513440000, 0x6b0d119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row917 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268, 176], checked_leaf (checkRow_sound (codes := [0x140344761513440000, 0x158d99161513440000, 0x15801c361513440000, 0x158d59161513440000, 0x15815c221513440000, 0x2815d2e1513440000, 0x280b1ae1523440000, 0x2b073161513440000, 0x2b18d621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row916 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 268], checked_children (n := 0) [row917, row918, row919, row920, row921, row922, row923, row924, row925, row926, row927, row928] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row915 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 131], checked_leaf (checkRow_sound (codes := [0x170184b1b50b440000, 0x2e16911b50b440000, 0x1ae16911b50b440000, 0x160059a23513440000, 0x1690ab10b523440000, 0x12818635b513440000, 0x2912514b513440000, 0x16910d81b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row914 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 133], checked_leaf (checkRow_sound (codes := [0x170043b0b513440000, 0x1ac02074b513440000, 0x16005ca0b513440000, 0x16c02160b513440000, 0x1a8c0394b513440000, 0x2e03194b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row913 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 137], checked_leaf (checkRow_sound (codes := [0x2e16b10b50b440000, 0x148123a0b513440000, 0x1a804394b513440000, 0x29c3094b513440000, 0x185c2b10b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row912 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 138], checked_leaf (checkRow_sound (codes := [0x170026b1b50b440000, 0x2e18d11b50b440000, 0x1ae14e11b50b440000, 0x1690ab10b523440000, 0x16910d81b513440000, 0x16822421b513440000, 0x185c2911b50b440000, 0x2d82911b50b440000, 0x2d81415b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row911 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 140], checked_leaf (checkRow_sound (codes := [0x140a6310b513440000, 0x28b5910b513440000, 0x16800c70b513440000, 0x1708e1a0b513440000, 0x2c10874b513440000, 0x1a891914b513440000, 0x2c11834b513440000, 0x16886b80b513440000, 0x16811c20b513440000, 0x14506b10b513440000, 0x18514c60b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row910 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 145], checked_leaf (checkRow_sound (codes := [0x1701a3b0b50b440000, 0x1ae16b10b50b440000, 0x16e00470b50b440000, 0x2e12314b50b440000, 0x2d82b10b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row909 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 146], checked_leaf (checkRow_sound (codes := [0x1600cca0b513440000, 0x16909912b523440000, 0x16902422b513440000, 0x1ae10b14b513440000, 0x2c12b14b513440000, 0x16912b80b513440000, 0x185c1912b50b440000, 0x2d81912b50b440000, 0x1ad02066b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row908 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 148], checked_leaf (checkRow_sound (codes := [0x140621b0b513440000, 0x1687a910b513440000, 0x16802c30b513440000, 0x1408e1a0b513440000, 0x16855910b523440000, 0x16812c20b513440000, 0x2e18894b513440000, 0x2892914b513440000, 0x2818e94b513440000, 0x2d18d10b513440000, 0x2d08c14b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row907 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 161], checked_leaf (checkRow_sound (codes := [0x290e9163513440000, 0x2c183363513440000, 0x2c208763513440000, 0x2e103363513440000, 0x2c218363513440000, 0x29129163513440000, 0x145211623523440000, 0x3582b063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row906 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 162], checked_leaf (checkRow_sound (codes := [0x169159113523440000, 0x16e02461350b440000, 0x16906b823513440000, 0x16821c223513440000, 0x1ad02871350b440000, 0x2d81c15350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row905 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 168], checked_leaf (checkRow_sound (codes := [0x2d34321c513440000, 0x18d36301c513440000, 0xdb6321c513440000, 0x2ea4321c513440000, 0x14816321c513440000, 0x170b0d21c513440000, 0x170b09a1c513440000, 0x1681a0a5c513440000, 0x170a80b1c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row904 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292, 176], checked_leaf (checkRow_sound (codes := [0x18d35c023513440000, 0x29b5c223513440000, 0x2d343223513440000, 0x2d40b223523440000, 0x14115c223513440000, 0x170a59a23513440000, 0x170a5d223513440000, 0x1680a8663523440000, 0x168098363523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row903 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321, 292], checked_children (n := 0) [row904, row905, row906, row907, row908, row909, row910, row911, row912, row913, row914, row915] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row902 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 321], checked_children (n := 1) [row903, row916, row929, row930, row932, row937, row940, row942, row944, row946, row947] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row901 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row900 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row899 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row898 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 138, 133], checked_leaf (checkRow_sound (codes := [0x1ad8a902350b440000, 0x18aa982350b440000, 0x19d08d80b523440000, 0x1ad88d02350b440000, 0x310ac629523440000, 0x1ae80aa2350b440000, 0x1ad82942350b440000, 0x17541982b50b440000, 0x1a874aa2350b440000, 0xe8a0aa2350b440000, 0x1ac00a16350b440000, 0x12d00d42350b440000, 0x17541982b50b440000, 0x1d150d6350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row897 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 138], checked_children (n := 0) [row898] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row896 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 140, 131], checked_leaf (checkRow_sound (codes := [0x16066c15350b440000, 0x15c00ca1350b440000, 0x2d00cb1350b440000, 0x185031b1350b440000, 0x145019b1350b440000, 0x18580c15350b440000, 0x14580d81350b440000, 0x1a5819a1350b440000, 0x3578095350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row895 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 140], checked_children (n := 0) [row896] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row894 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 145, 138], checked_leaf (checkRow_sound (codes := [0x1aca8b01c50b440000, 0x19d0ac81950b440000, 0x1ad8ab01950b440000, 0x310ad60c523440000, 0x180aa961c50b440000, 0x1440a3a1950b440000, 0x2a01cb1950b440000, 0x18500b55c50b440000, 0x2a01cb1950b440000, 0x12885aa1d50b440000, 0x128a1aa1950b440000, 0x168a0a61c50b440000, 0x30a1ab1950b440000, 0x1ad00b41c50b440000, 0x143940a9950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row893 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 145, 140], checked_leaf (checkRow_sound (codes := [0x19ca8c01d50b440000, 0x28cac81950b440000, 0x1a82ab60c523440000, 0x17046d60c523440000, 0x18052981d50b440000, 0x16076215950b440000, 0x15c022a1950b440000, 0x16c00c41d50b440000, 0x1acc1462950b440000, 0x2d022b1950b440000, 0x18500ab1e50b440000, 0x18a1472950b440000, 0x14582a81950b440000, 0x140aa072950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row892 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 145], checked_children (n := 0) [row893, row894] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row891 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 146, 137], checked_leaf (checkRow_sound (codes := [0x1ad6ab00c50b440000, 0x182ad819523440000, 0x1aba8c01c50b440000, 0x210ab60c52b440000, 0x350a981c50b440000, 0x2c09ba0c50b440000, 0x16895a60c50b440000, 0x1ad00c41c50b440000, 0x2a02374c50b440000, 0x105a1a14c50b440000, 0x18500c55c50b440000, 0x2a023acc50b440000, 0x145a0a81c50b440000, 0x30a22acc50b440000, 0x2c740a8c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row890 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 146], checked_children (n := 0) [row891] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row889 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 148, 137], checked_leaf (checkRow_sound (codes := [0x198a8c81d50b440000, 0x15854d819523440000, 0x1a568b02c50b440000, 0x302ab60c52b440000, 0x3055962c50b440000, 0x15895aa0c50b440000, 0x14562a60c50b440000, 0x16061a14c50b440000, 0x2d01a74c50b440000, 0x16860b42c50b440000, 0x1abc1380d50b440000, 0x18500aaf450b440000, 0x20a138cd50b440000, 0x28a988cd50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row888 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 148], checked_children (n := 0) [row889] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row887 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161, 138], checked_leaf (checkRow_sound (codes := [0x1acb0b01a50b440000, 0x18b4c81a50b440000, 0x1ad86b01a50b440000, 0x2b12981a50b440000, 0x183161a1a50b440000, 0x18500b95a50b440000, 0x2e00cb1a50b440000, 0x128a5ca1a50b440000, 0x158a0ca1a50b440000, 0x18a0eb1a50b440000, 0x1ac00a81d50b440000, 0x18500b95a50b440000, 0x173140b1a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row886 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161, 140], checked_leaf (checkRow_sound (codes := [0x19cb4c01a50b440000, 0x28b4c81a50b440000, 0x128a6b60a523440000, 0x184729a1a50b440000, 0x16036315a50b440000, 0x16b00d81a50b440000, 0x1acc0c62a50b440000, 0x14500bb1a50b440000, 0x18a0c72a50b440000, 0x1a580ba1a50b440000, 0x160a0d81a50b440000, 0x143b0072a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row885 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161, 146], checked_leaf (checkRow_sound (codes := [0x1ad74b02250b440000, 0x1aba5c02250b440000, 0x3510b60a523440000, 0x33159a2250b440000, 0x1440e962250b440000, 0x168c5a62550b440000, 0x1ab00a62550b440000, 0x18500c76250b440000, 0x2e00bae250b440000, 0x18500c76250b440000, 0x20a0eae250b440000, 0x158a0ba2250b440000, 0x1ab14076250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row884 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161, 148], checked_leaf (checkRow_sound (codes := [0xf0c6b82a50b440000, 0x1a566b02250b440000, 0x28b0b60a523440000, 0x183959a2250b440000, 0x158a5ca2250b440000, 0x19d60ca2250b440000, 0x158a0d62250b440000, 0x1abc0b82a50b440000, 0x16c00d62250b440000, 0x20a0b8ea50b440000, 0x14500cae250b440000, 0x2cac072a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row883 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 161], checked_children (n := 0) [row884, row885, row886, row887] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row882 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162, 133], checked_leaf (checkRow_sound (codes := [0x1ad76101a50b440000, 0x17505981a523440000, 0x1a568d01c50b440000, 0x1a8d4c60a523440000, 0x16c00e62250b440000, 0xed02981a50b440000, 0x1ad82962250b440000, 0x16860e11a50b440000, 0x18b6076250b440000, 0x1ad62981a50b440000, 0x12d02962250b440000, 0x2515895a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row881 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162, 137], checked_leaf (checkRow_sound (codes := [0x1ad76300a50b440000, 0x17505b80a523440000, 0x18472ba0a50b440000, 0x180b5c60a50b440000, 0x2b15a80c50b440000, 0xed02b80a50b440000, 0x16861e10a50b440000, 0x16861a80c50b440000, 0x1ad62b80a50b440000, 0x170b408ca50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row880 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162, 140], checked_leaf (checkRow_sound (codes := [0x1a574c01a50b440000, 0x282eb80a523440000, 0x17036560a523440000, 0x18096981a50b440000, 0x184959a1a50b440000, 0x160063a1a50b440000, 0x1680cd81a50b440000, 0x1ac14c62a50b440000, 0x18b0476a50b440000, 0x35c0395a50b440000, 0x1a0a0695a50b440000, 0x36a0195a50b440000, 0x140b0172a50b440000, 0x143a0272c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row879 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162, 145], checked_leaf (checkRow_sound (codes := [0x1ad74b02250b440000, 0x1a56ab00c50b440000, 0x3114d622523440000, 0x180b5962250b440000, 0x14412a60b50b440000, 0x16c02660a50b440000, 0x16c02260b50b440000, 0x1ad82c60a50b440000, 0x12d02c60a50b440000, 0x1ad14070a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row878 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 162], checked_children (n := 0) [row879, row880, row881, row882] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row877 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164, 131], checked_leaf (checkRow_sound (codes := [0x14560ca1350b440000, 0x145621a1350b440000, 0x1a5611a2350b440000, 0x18500b71550b440000, 0x35c18b1350b440000, 0x1b5821a1350b440000, 0x145821a1350b440000, 0x35d00ad450b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row876 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164, 137], checked_leaf (checkRow_sound (codes := [0x56ac80b50b440000, 0x14855d80b523440000, 0x185aa360c50b440000, 0x2895a80b50b440000, 0x14563280b50b440000, 0x18501a70d50b440000, 0x1b5813a0b50b440000, 0x146a1580b50b440000, 0x145a1888b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row875 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164, 138], checked_leaf (checkRow_sound (codes := [0x1b054c82b50b440000, 0x555980b523440000, 0x3050d62c50b440000, 0x28519a1c50b440000, 0x140519a1c50b440000, 0x14505aa1c50b440000, 0x1450caa1c50b440000, 0x1b508ca1c50b440000, 0x5d02d5c50b440000, 0x5d02d5c50b440000, 0x28a8395c50b440000, 0x28b01a9c50b440000, 0x140b01a9c50b440000, 0x140a83b1c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row874 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164, 145], checked_leaf (checkRow_sound (codes := [0x1a8a9c80b50b440000, 0x288ab60c50b440000, 0x3052d60c50b440000, 0x14072a60c50b440000, 0x145622a0b50b440000, 0x1a5614a0b50b440000, 0x168a1460b50b440000, 0x145822a0b50b440000, 0x2db0068c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row873 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 164], checked_children (n := 0) [row874, row875, row876, row877] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row872 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 168, 131], checked_leaf (checkRow_sound (codes := [0x174021a1350b440000, 0x35031b1350b440000, 0x35031b1350b440000, 0x35031b1350b440000, 0x25830b9350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row871 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 168, 133], checked_leaf (checkRow_sound (codes := [0x34ab1a2350b440000, 0x170aa982350b440000, 0x17054d80b523440000, 0x16c02942350b440000, 0x1ae01182b50b440000, 0x1aac3422b523440000, 0x188a1422b523440000, 0x188a8032b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row870 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 168], checked_children (n := 0) [row871, row872] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row869 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 176], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row868 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 193, 138], checked_leaf (checkRow_sound (codes := [0x146b0a60d523440000, 0x158b0140d523440000, 0x15868180d52b440000, 0x143b0a60d523440000, 0x1840ca14d523440000, 0xc510a14d523440000, 0x18d11a14d523440000, 0x1d11a14d523440000, 0x1990a314d523440000, 0x183acaa0d523440000, 0x1a90ea60d523440000, 0x180b014cd523440000, 0x183b1a14d523440000, 0x17069980d52b440000, 0x12b0ea20d523440000, 0x16061180d52b440000, 0x1a9c1380d52b440000, 0x103a2b08d523440000, 0x2b22c08d523440000, 0x2c21a10d52b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row867 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 193, 140], checked_leaf (checkRow_sound (codes := [0x2a81960d523440000, 0x16b3160d523440000, 0x14564340d523440000, 0x18568320d523440000, 0x62a074d523440000, 0x18071914d523440000, 0x18070174d523440000, 0x18c9914d523440000, 0x1e08874d523440000, 0x170b9960d523440000, 0x1d08870d523440000, 0x130a720cd523440000, 0x19831a14d523440000, 0x1280832cd523440000, 0x128c6a0cd523440000, 0x12809b20d523440000, 0x1350ab20d523440000, 0x1ad08c60d523440000, 0x10306b08d523440000, 0x10314a60d523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row866 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 193, 162], checked_leaf (checkRow_sound (codes := [0x14565c11550b440000, 0x148703215523440000, 0x1456cc11550b440000, 0x1a8aa321d523440000, 0x144a6361550b440000, 0x19d06b215523440000, 0xe902b215523440000, 0x144b0b0d550b440000, 0x30d18355523440000, 0x8ae0355523440000, 0x12b14b215523440000, 0x12821b215523440000, 0x13522b215523440000, 0x199a2c215523440000, 0x10562b215523440000, 0x2ba1c055523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row865 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 193], checked_children (n := 0) [row866, row867, row868] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row864 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 194], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row863 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 131], checked_leaf (checkRow_sound (codes := [0xec0cc15550b440000, 0x12b12ba1150b440000, 0x168ac461150b440000, 0x170ac381150b440000, 0x16e0c311150b440000, 0x1a8a0371150b440000, 0x16c0c381150b440000, 0x145b0181350b440000, 0x1a3b02a1950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row862 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 133], checked_leaf (checkRow_sound (codes := [0x1acad401950b440000, 0x19d15182350b440000, 0x17508b819523440000, 0x184ad4a1950b440000, 0x35054619523440000, 0xec0ca16550b440000, 0x1ad80142350b440000, 0xed40581950b440000, 0x12b12aa1950b440000, 0x16e0c211950b440000, 0x1a8a0271950b440000, 0x1858054e150b440000, 0x1ad4c581950b440000, 0x160b4281950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row861 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 138], checked_leaf (checkRow_sound (codes := [0x1acaa301950b440000, 0x18aac81950b440000, 0x17508b819523440000, 0x184aa3a1950b440000, 0x180aac61950b440000, 0x2b12a81950b440000, 0x18502355950b440000, 0x1ad42b81950b440000, 0x12895aa1950b440000, 0x168a2261950b440000, 0x170a1a81950b440000, 0x16e01a11950b440000, 0x1ad02341950b440000, 0x16c01a81950b440000, 0x1ad42b81950b440000, 0x1ad1408d950b440000, 0x143b4089950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row860 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 140], checked_leaf (checkRow_sound (codes := [0x19caac01950b440000, 0x28aac81950b440000, 0x3045b829523440000, 0x1a0aa362950b440000, 0x18052d81950b440000, 0x18472aa1950b440000, 0x16066215d50b440000, 0x16c02c41950b440000, 0x16b01581950b440000, 0x185032b1950b440000, 0x14501ab1950b440000, 0x18582215950b440000, 0x14580a81d50b440000, 0x1a5813a1950b440000, 0x160a1581950b440000, 0x36a8095950b440000, 0x2cb00a9950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row859 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 145], checked_leaf (checkRow_sound (codes := [0x1acad302150b440000, 0x19d15480b50b440000, 0x184ad3a2150b440000, 0x35053621523440000, 0x180aab62150b440000, 0xec0e214d50b440000, 0x1ad80440b50b440000, 0x12b11aa2950b440000, 0x168ac262150b440000, 0x18580454b50b440000, 0x145b0280b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row858 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 146], checked_leaf (checkRow_sound (codes := [0x1ad6ab02150b440000, 0x17509b809523440000, 0x1aba8c02350b440000, 0x350a3609523440000, 0x350a982350b440000, 0x2c09ba2150b440000, 0x16895a62150b440000, 0x1ad00c42350b440000, 0x2a02376150b440000, 0x105a1a16150b440000, 0x18500c56350b440000, 0x2a023ae150b440000, 0x145a0a82350b440000, 0x30a22ae150b440000, 0x2c740aa150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row857 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 148], checked_leaf (checkRow_sound (codes := [0x198a8c82b50b440000, 0x1a855b809523440000, 0x1a568b02550b440000, 0x28aa3609523440000, 0x3055962550b440000, 0x15895aa2150b440000, 0x14562a62150b440000, 0x16061a16150b440000, 0x2d01a76150b440000, 0x16860b42550b440000, 0x1abc1382950b440000, 0x18500aae650b440000, 0x20a138e950b440000, 0x28a988e950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row856 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 161], checked_leaf (checkRow_sound (codes := [0x1acae301150b440000, 0x19d14c81350b440000, 0x184ae3a1150b440000, 0x35063611523440000, 0x2b12b81150b440000, 0xec06315550b440000, 0xed40382950b440000, 0x12b15ca1150b440000, 0x170ac281950b440000, 0x16c0c281950b440000, 0x175cc381150b440000, 0x1a3b03a1150b440000, 0x160b4381150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row855 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 162], checked_leaf (checkRow_sound (codes := [0x1ad76301150b440000, 0x17505b811523440000, 0x18472ba1150b440000, 0x180b5c61150b440000, 0x2b15a82150b440000, 0xed02b81150b440000, 0x16861e11150b440000, 0x16861a82150b440000, 0x1ad62b81150b440000, 0x170b408d150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row854 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 164], checked_leaf (checkRow_sound (codes := [0x1a8a8c81b50b440000, 0x554981b523440000, 0x185aa362150b440000, 0x2895a81950b440000, 0x14563281950b440000, 0x18501a72950b440000, 0x1b5813a1950b440000, 0x146a1581950b440000, 0x145a1889950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row853 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 168], checked_leaf (checkRow_sound (codes := [0x34ab3a1950b440000, 0x170aab81950b440000, 0x13052ba1950b440000, 0x3052d81950b440000, 0x3052ca1950b440000, 0x16c02b41950b440000, 0x16a02b81950b440000, 0x35032b1950b440000, 0x35013b1950b440000, 0x186a8095950b440000, 0x145b8089950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row852 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 176], checked_leaf (checkRow_sound (codes := [0x156ccc2550b440000, 0x1852ab621523440000, 0x545d621523440000, 0x1a874a223523440000, 0x16860b42550b440000, 0x15061ca2150b440000, 0x1abc15223523440000, 0x18500aae650b440000, 0x185014ae150b440000, 0xc1a15223523440000, 0x181a80363523440000, 0x158a18aa150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row851 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 193], checked_leaf (checkRow_sound (codes := [0x481a76950b440000, 0x140ac352950b440000, 0x1a8ad382950b440000, 0x14362212950b440000, 0x1680c272950b440000, 0x2b15a12950b440000, 0x14296362950b440000, 0x12811a62950b440000, 0x1282c3429523440000, 0x1429630e950b440000, 0x28d508e950b440000, 0x18d1620e9523440000, 0x1a51540e950b440000, 0x26a108e950b440000, 0x1ad61682950b440000, 0x143a230a950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row850 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265, 194], checked_leaf (checkRow_sound (codes := [0xe066216d50b440000, 0x1ac00c42b50b440000, 0xea02b82950b440000, 0x11895aa2950b440000, 0x16862262950b440000, 0x17061a82950b440000, 0x17061a12950b440000, 0x1a801a72950b440000, 0x18402c4e950b440000, 0x16061a82950b440000, 0x1aa62b82950b440000, 0x14580a82b50b440000, 0x1a3813a2950b440000, 0x160a1382950b440000, 0x170a808e950b440000, 0x143a188a950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row849 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 265], checked_children (n := 0) [row850, row851, row852, row853, row854, row855, row856, row857, row858, row859, row860, row861, row862, row863] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row848 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 131], checked_leaf (checkRow_sound (codes := [0xec06c15350b440000, 0x16b80161450b440000, 0x12b14ba1450b440000, 0x160ac1a1350b440000, 0x1a6ac1a1350b440000, 0x16c0c181350b440000, 0x1a3b01a1350b440000, 0x160b01a1350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row847 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 133], checked_leaf (checkRow_sound (codes := [0x1aaae103350b440000, 0x2876982350b440000, 0x1aa8cd02350b440000, 0x2e12961c50b440000, 0xec06a16350b440000, 0x15d40182b50b440000, 0x17550162c50b440000, 0x12b14aa1c50b440000, 0x15c14162c50b440000, 0x1754c182b50b440000, 0x16540162c50b440000, 0x16074182b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row846 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 137], checked_leaf (checkRow_sound (codes := [0x1aaae600b50b440000, 0x2876c80b50b440000, 0x1828eca0b50b440000, 0x2e12b60c50b440000, 0x2e0ab80b50b440000, 0xec06216b50b440000, 0x15d40580b50b440000, 0x12b15aa0c50b440000, 0x160ac2a0b50b440000, 0x16c0c280b50b440000, 0x1754c580b50b440000, 0x1a3b02a0b50b440000, 0x16074580b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row845 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 138], checked_leaf (checkRow_sound (codes := [0x1aab0e01b50b440000, 0x30b4c81b50b440000, 0x1aa86c01b50b440000, 0x2e0a981b50b440000, 0x1440a1a1b50b440000, 0x17540d81b50b440000, 0x2a00cb1b50b440000, 0x128a5aa1c50b440000, 0x160a0aa1b50b440000, 0x30a0ab1b50b440000, 0x16c00a81b50b440000, 0x17540d81b50b440000, 0x144150b1b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row844 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 140], checked_leaf (checkRow_sound (codes := [0x194b4c01b50b440000, 0x28b4c81b50b440000, 0x1a8a6b60c523440000, 0x184529a1b50b440000, 0x16036215b50b440000, 0x16a00d81b50b440000, 0x1aa80c62d50b440000, 0x14500ab1b50b440000, 0x18a0c72d50b440000, 0x1a580aa1b50b440000, 0x160a0d81b50b440000, 0x183a8072d50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row843 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 145], checked_leaf (checkRow_sound (codes := [0x1aaace02350b440000, 0x1ae0ec80b50b440000, 0x1aa8ec00b50b440000, 0x3512b60c50b440000, 0x1460a560c50b440000, 0xec16214b50b440000, 0x16b80260c50b440000, 0x17550560c50b440000, 0x12b05aa2c50b440000, 0x1a6ac2a0b50b440000, 0x15c14560c50b440000, 0x16540560c50b440000, 0x160b02a0b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row842 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 146], checked_leaf (checkRow_sound (codes := [0x17274c02350b440000, 0x1aaa5e02450b440000, 0x2e14b62450b440000, 0x2c099a2350b440000, 0x1460a962450b440000, 0x168a5a62450b440000, 0x16b00a62450b440000, 0x17540d62450b440000, 0x2a00bae450b440000, 0x17540d62450b440000, 0x30a0aae450b440000, 0x160a0aa2350b440000, 0x2b15076450b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row841 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 148], checked_leaf (checkRow_sound (codes := [0x33c6c82b50b440000, 0x19566e02350b440000, 0x28d4b62450b440000, 0x183559a2450b440000, 0x158a5aa2450b440000, 0x19d60aa2450b440000, 0x158a0d62450b440000, 0x1aa60b82d50b440000, 0x16a00d62450b440000, 0x20a0b8ed50b440000, 0x14500aae450b440000, 0x34a8072d50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row840 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 162], checked_leaf (checkRow_sound (codes := [0x1ad70e01350b440000, 0x1ac66c01350b440000, 0x2e15981350b440000, 0x14612961450b440000, 0x15d00d81350b440000, 0x16c00a61c50b440000, 0x17580d61450b440000, 0x16860a82350b440000, 0x17560d81350b440000, 0x16500d61450b440000, 0x2b16075450b440000, 0x144158b1350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row839 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 164], checked_leaf (checkRow_sound (codes := [0x3b4c82b50b440000, 0x20a6b62c50b440000, 0x2855983350b440000, 0x14052963450b440000, 0x14560aa2350b440000, 0x1b560aa2350b440000, 0x160a0d61c50b440000, 0x19d80aa2350b440000, 0x143a0d82350b440000, 0x14580aa2350b440000, 0x28aa075c50b440000, 0x140a98b2350b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row838 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 168], checked_leaf (checkRow_sound (codes := [0x194b4b01c50b440000, 0x1a0c6ba1c50b440000, 0x2854d21c523440000, 0x1a846d21c523440000, 0x42b4321c523440000, 0x15102b21c523440000, 0x17294b01c50b440000, 0x14522a21c523440000, 0x18d232a1c523440000, 0x148a2b21c523440000, 0x186a8035c523440000, 0x170a80a5c523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row837 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 176], checked_leaf (checkRow_sound (codes := [0x19174c02352b440000, 0x183d4ca2350b440000, 0x2b54d223523440000, 0x2845d223523440000, 0x17022a223523440000, 0x17274c02350b440000, 0x42b85223523440000, 0x19d20aa23523440000, 0x1a9ba8223523440000, 0x14522a223523440000, 0x143a80363523440000, 0x30a98a63523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row836 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289, 194], checked_leaf (checkRow_sound (codes := [0xe036216b50b440000, 0x15a00d82b50b440000, 0x15c00a62c50b440000, 0x17280d62c50b440000, 0x118a5aa2c50b440000, 0x16060aa2b50b440000, 0x1a660aa2b50b440000, 0x15c00d62c50b440000, 0x16060a82b50b440000, 0x17260d82b50b440000, 0x16200d62c50b440000, 0x1a380aa2b50b440000, 0x16060d82b50b440000, 0x16080aa2b50b440000, 0x2b0a076c50b440000, 0x144098b2b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row835 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324, 289], checked_children (n := 0) [row836, row837, row838, row839, row840, row841, row842, row843, row844, row845, row846, row847, row848] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row834 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 324], checked_children (n := 1) [row835, row849, row864, row865, row869, row870, row873, row878, row883, row888, row890, row892, row895, row897, row899, row900, row901] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row833 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row832 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 273, 131], checked_leaf (checkRow_sound (codes := [0x15a826a1950b440000, 0x15a940a1950b440000, 0x16261d16150b440000, 0x1740a862150b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row831 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a855d81950b440000, 0x1acc1da1950b440000, 0x1ac55d01950b440000, 0x2b815a1950b440000, 0x142144b1950b440000, 0x2e405d1950b440000, 0x1620ec15950b440000, 0x15c084a1950b440000, 0x16c40581950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row830 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 273, 266], checked_leaf (checkRow_sound (codes := [0x1971d58099b23440000, 0x1b42a60099723440000, 0x69ac55d01950b440000, 0x594296009970b440000, 0x6a2d41411970b440000, 0x1951168419723440000, 0x3d620ec15950b440001, 0x58a8c2a11970b440000, 0x576c40581950b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row829 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 273], checked_children (n := 0) [row830, row831, row832] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row828 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274, 131], checked_leaf (checkRow_sound (codes := [0x158528a19313440000, 0x158994a19313440000, 0x160753161313440000, 0x174015621313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row827 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274, 137], checked_leaf (checkRow_sound (codes := [0x1a8755819313440000, 0x1acc1da19313440000, 0x1ac755019313440000, 0x2b815a19313440000, 0x14042cb19313440000, 0x2e150d19313440000, 0x160754159313440000, 0x15c014a19313440000, 0x16c150819313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row826 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274, 138], checked_leaf (checkRow_sound (codes := [0x35aa9819713440000, 0x16151819723440000, 0x174881159713440000, 0x12a06d099723440000, 0x148aac119713440000, 0x35081b19713440000, 0xaea2a119323440000, 0x16c081819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row825 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274, 145], checked_leaf (checkRow_sound (codes := [0x156cd1021723440000, 0x1708056a132b440000, 0x16a0dd0a1323440000, 0x16a0dd0a1323440000, 0x1aaa88621723440000, 0xadc02621323440000, 0xd5a01421723440000, 0x195a85621323440000, 0x1705690e1523440000, 0x17052a0e132b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row824 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274, 265], checked_leaf (checkRow_sound (codes := [0x3371434159523440000, 0x3343a50159523440000, 0x69ac755019313440000, 0x3db216c099323440000, 0x3c2d544119313440000, 0x337140581952b440000, 0x3d60754159313440001, 0x3a98b42119323440000, 0x3b6c150819313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row823 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 274], checked_children (n := 0) [row824, row825, row826, row827, row828] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row822 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 131], checked_leaf (checkRow_sound (codes := [0x143546109713440000, 0x1a50d4149713440000, 0x146ad5109713440000, 0x160151621713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row821 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 137], checked_leaf (checkRow_sound (codes := [0x1ac0d4a09713440000, 0x1ac0e5a09713440000, 0x1acad4009713440000, 0x2c154609713440000, 0x143585109713440000, 0x143d54149713440000, 0x160154609713440000, 0x1a8ad0809713440000, 0x1a8755809713440000, 0x16c0108c9713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row820 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 138], checked_leaf (checkRow_sound (codes := [0xec0a5a09713440000, 0x1ac0e1a29713440000, 0x1acaa1019713440000, 0x2c0eca09713440000, 0x142a31119713440000, 0x1a50a1159713440000, 0x146aa9119713440000, 0x1a8a85809713440000, 0x1a86a9829713440000, 0x144b5a809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row819 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 140], checked_leaf (checkRow_sound (codes := [0x1a82e5a19523440000, 0x1a854d819523440000, 0x2ece1a19523440000, 0x1a854ca19523440000, 0x172223a19523440000, 0x18555c219523440000, 0x2ab4b119523440000, 0x1684c0319523440000, 0x135419a19523440000, 0x12e08ea19523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row818 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 145], checked_leaf (checkRow_sound (codes := [0xc2a680a1723440000, 0x16b1710a1723440000, 0x16a0016a1723440000, 0x142ac10a1723440000, 0x15514b621523440000, 0x1a8541621523440000, 0x1ab085221523440000, 0x1550c1421723440000, 0x16a602221723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row817 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276, 146], checked_leaf (checkRow_sound (codes := [0x1ac0e9a21713440000, 0x1abaa9021713440000, 0x2c0a9621713440000, 0x2c0cea21713440000, 0x3308da21713440000, 0x1600a9621713440000, 0x16c01a221713440000, 0x1a8681a21713440000, 0x1686a0221713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row816 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 276], checked_children (n := 0) [row817, row818, row819, row820, row821, row822] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row815 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 131], checked_leaf (checkRow_sound (codes := [0x14ac0460d523440000, 0x22a2961c50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row814 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 137], checked_leaf (checkRow_sound (codes := [0x1ab95d00a50b440000, 0x16bc2b80a50b440000, 0x1a896560a50b440000, 0x16b404a0b50b440000, 0x142c0370d50b440000, 0x1ac584a0b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row813 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 138], checked_leaf (checkRow_sound (codes := [0x1abaa500b313440000, 0x2e0ed80b313440000, 0x1a8aa560c313440000, 0x2e83560c313440000, 0x158aa3a0c313440000, 0x16b0a0a0b313440000, 0x160c9c14b313440000, 0x1ac0a3a0b313440000, 0x16c0c280b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row812 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 140], checked_leaf (checkRow_sound (codes := [0x2e68d80d713440000, 0x1b0a5d80d713440000, 0x1a8959a0c713440000, 0x141aac10b713440000, 0x1a8aa020b713440000, 0x145cb110b713440000, 0x146b4a10b713440000, 0x1b501a20c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row811 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 145], checked_leaf (checkRow_sound (codes := [0x1a8add80a50b440000, 0x1acadd00a50b440000, 0x2cc2560a50b440000, 0x15aa04a0b50b440000, 0x1ab504a0b50b440000, 0x16c404a0b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row810 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 146], checked_leaf (checkRow_sound (codes := [0x1a8aab80b313440000, 0x2e0f580b313440000, 0x1acaab00b313440000, 0x2e82d60c313440000, 0x158cb4a0b313440000, 0x1ab0a6a0b313440000, 0x160a9c14b313440000, 0x16b80260c313440000, 0x16c0a0a0b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row809 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 148], checked_leaf (checkRow_sound (codes := [0x1ac129a0b713440000, 0x1adca100b713440000, 0x2c14ca0b713440000, 0x145ca910b713440000, 0x16c02220b713440000, 0x1a8aa980b713440000, 0x1688a020b713440000, 0x144b4a80b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row808 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 161], checked_leaf (checkRow_sound (codes := [0x195ae102a70b440000, 0x194acd01470b440000, 0xd5a0182a70b440000, 0x156b01622b0b440000, 0x195ac182a70b440000, 0x154a01622b0b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row807 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 265], checked_leaf (checkRow_sound (codes := [0x39ab95d00a50b440000, 0x476bc2b80a50b440000, 0x67a896560a50b440000, 0x476b404a0b50b440000, 0x4b42c0370d50b440000, 0x47ac584a0b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row806 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 268], checked_leaf (checkRow_sound (codes := [0x182e68d80d713440000, 0x43b0a5d80d713440000, 0x15a8959a0c713440000, 0x6341aac10b713440000, 0x4ba8aa020b713440000, 0x1945cb110b713440000, 0x4346b4a10b713440000, 0x59b501a20c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row805 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290, 273], checked_leaf (checkRow_sound (codes := [0x69a8add80a50b440000, 0x69acadd00a50b440000, 0x382cc2560a50b440000, 0x675aa04a0b50b440000, 0x67ab504a0b50b440000, 0x476c404a0b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row804 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 290], checked_children (n := 0) [row805, row806, row807, row808, row809, row810, row811, row812, row813, row814, row815] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row803 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 131], checked_leaf (checkRow_sound (codes := [0x17044462a323440000, 0x1a8051624713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row802 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 145], checked_leaf (checkRow_sound (codes := [0x1ac0e5a0b50b440000, 0x2e123a0b50b440000, 0x2c0aba0b50b440000, 0x1604c4a0b50b440000, 0x16c08460b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row801 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 146], checked_leaf (checkRow_sound (codes := [0x1ac12ba0b313440000, 0x2c0aba0b313440000, 0x2e11ca0b313440000, 0x16009ca0b313440000, 0x16c02260b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row800 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 148], checked_leaf (checkRow_sound (codes := [0xe82a5a0c713440000, 0x1a8729a0c713440000, 0x28aa160c713440000, 0x2874ca0c713440000, 0x185621a0c713440000, 0xc5aac20c713440000, 0x140a8c60c713440000, 0x1680e220c713440000, 0x1680818cc713440000, 0x145aca80c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row799 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 162], checked_leaf (checkRow_sound (codes := [0x16e059813523440000, 0x2e10d62c313440000, 0x16c00a623313440000, 0x16860a81c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row798 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 259], checked_leaf (checkRow_sound (codes := [0x35a844462a323440000, 0x2b6015162270b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row797 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292, 273], checked_leaf (checkRow_sound (codes := [0x27ac0e5a0b50b440000, 0x2a2e123a0b50b440000, 0x462c0aba0b50b440000, 0x57604c4a0b50b440000, 0x4b6c08460b50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row796 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 292], checked_children (n := 0) [row797, row798, row799, row800, row801, row802, row803] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row795 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 137], checked_leaf (checkRow_sound (codes := [0x1ab36808c723440000, 0x11b6808c723440000, 0x1a82d0a0c713440000, 0xd4d614c723440000, 0x31aaa0cc723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 138], checked_leaf (checkRow_sound (codes := [0x1ab18d08c723440000, 0x1950c1a8c723440000, 0x1ad00dc0c713440000, 0x1aa75300c323440000, 0x16b720cc323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 140], checked_leaf (checkRow_sound (codes := [0x1a8a8d60c713440000, 0x158d59a0cd13440000, 0xa8a1520c723440000, 0xa809d20c723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 145], checked_leaf (checkRow_sound (codes := [0x2a07074c523440000, 0x18523074c523440000, 0x1d28314c523440000, 0x2a070acc523440000, 0x2ac30acc50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 146], checked_leaf (checkRow_sound (codes := [0x2e08674c313440000, 0x1dc8314c313440000, 0x1856c0d4c313440000, 0x2e086acc313440000, 0x2e0b0acc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 148], checked_leaf (checkRow_sound (codes := [0x17574108c723440000, 0x15b4108c723440000, 0x150148a8c723440000, 0x185c8160cb13440000, 0x2bcb114c713440000, 0x143aa820c713440000, 0x355510cc723440000, 0x18554d0cc523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 161], checked_leaf (checkRow_sound (codes := [0x83a4ea14723440000, 0xb0a69614723440000, 0x1aaac5214723440000, 0x1aa601a1470b440000, 0xa8345214723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 162], checked_leaf (checkRow_sound (codes := [0x1856cea1450b440000, 0x1a8371614523440000, 0x1706b5214723440000, 0x170aa8c1470b440000, 0x17021a214723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 164], checked_leaf (checkRow_sound (codes := [0xdb41094723440000, 0xd60d094723440000, 0x35aa90d470b440000, 0x2eb9a15470b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 168], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304, 259], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 304], checked_children (n := 0) [row784, row785, row786, row787, row788, row789, row790, row791, row792, row793, row794, row795] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 131], checked_leaf (checkRow_sound (codes := [0x15c129a1a50b440000, 0x15ca01a1a50b440000, 0x1630cd16250b440000, 0x17414162250b440000, 0x146a0171a50b440000, 0x17074111a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 137], checked_leaf (checkRow_sound (codes := [0x15c12ba0a50b440000, 0x16ba0460a50b440000, 0x16bc0380a50b440000, 0x1630cc16a50b440000, 0x146a0370a50b440000, 0x17074310a50b440000, 0x16c14181a50b440000, 0x1ac8c3a0a50b440000, 0x16c0c380a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 138], checked_leaf (checkRow_sound (codes := [0x140a0cb1a50b440000, 0x1a8031b1a50b440000, 0x168019b1a50b440000, 0x16066c15a50b440000, 0x15c00ca1a50b440000, 0x16600c15a50b440000, 0x16c00d81a50b440000, 0x1ac819a1a50b440000, 0x1ab18095a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 140], checked_leaf (checkRow_sound (codes := [0x16094ba1a50b440000, 0x16500ba1a50b440000, 0x16d02161a50b440000, 0x16e01981a50b440000, 0x2e019b1a50b440000, 0x17000bb1a50b440000, 0x2e019b1a50b440000, 0x170a0b11a50b440000, 0x1a8cc0b1a50b440000, 0x16c01981a50b440000, 0x1ac0c095a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 145], checked_leaf (checkRow_sound (codes := [0x15c10ba2a50b440000, 0x15ca03a0a50b440000, 0x16ba0162250b440000, 0x1ab983a0a50b440000, 0x1630ec14a50b440000, 0x17414460a50b440000, 0x16b80460a50b440000, 0x16c18560a50b440000, 0x16cc0460a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 146], checked_leaf (checkRow_sound (codes := [0x15894ba2250b440000, 0x15e00ba2250b440000, 0x16b02962250b440000, 0x1ab621a2250b440000, 0x140a0b76250b440000, 0x16060b16250b440000, 0x1abc0076250b440000, 0x1a800eae250b440000, 0x168021ae250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 148], checked_leaf (checkRow_sound (codes := [0x16894b62250b440000, 0x15860ca2250b440000, 0x16b02162250b440000, 0x160a0b16250b440000, 0x15000c76270b440000, 0x1ab10076250b440000, 0x168c0d62250b440000, 0x2e021ae250b440000, 0x16e02162250b440000, 0x2a021ae270b440000, 0x1a8d00ae250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 161], checked_leaf (checkRow_sound (codes := [0x15c14ba2250b440000, 0x16b801a1a50b440000, 0x1ab981a1a50b440000, 0x16306c15a50b440000, 0x16b80162250b440000, 0x1ac8c1a1a50b440000, 0x16c801a1a50b440000, 0x16c0c181a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 162], checked_leaf (checkRow_sound (codes := [0x15d00ca1a50b440000, 0x16b021a1a50b440000, 0x1ab821a1a50b440000, 0x14600b72a50b440000, 0x2e0e8d1a50b440000, 0x1acc21a1a50b440000, 0x16c021a1a50b440000, 0x2e828ce250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 164], checked_leaf (checkRow_sound (codes := [0x16060ca1a50b440000, 0x16c02161a50b440000, 0x17000bb1a50b440000, 0x1ac10075a50b440000, 0x2e03195a50b440000, 0x1a8c1895a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 168], checked_leaf (checkRow_sound (codes := [0x140c31b1a50b440000, 0x140c11b1a70b440000, 0x146011b1a70b440000, 0x154021a1a70b440000, 0x156180b1a70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 176], checked_leaf (checkRow_sound (codes := [0x14600eae250b440000, 0x140c31ae250b440000, 0x140c31ae250b440000, 0x170619a2250b440000, 0x1466c0ba250b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 193], checked_leaf (checkRow_sound (codes := [0x1d60c12a50b440000, 0x1e14b12a50b440000, 0x185af112a50b440000, 0x5ad912a50b440000, 0x143d5912a50b440000, 0x2950362a323440000, 0x3574b12a50b440000, 0x146ad912a50b440000, 0x24a0b62a50b440000, 0x14b4c62a70b440000, 0x1462dd22a523440000, 0x1440708ea32b440000, 0x1460508ea32b440000, 0x5a540ea323440000, 0x1469610ea50b440000, 0x103a6b22a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322, 289], checked_leaf (checkRow_sound (codes := [0x4d5c14ba2250b440001, 0x396b801a1a50b440000, 0x39ab981a1a50b440000, 0x3d6306c15a50b440001, 0x4b6b80162250b440000, 0x69ac8c1a1a50b440000, 0x396c801a1a50b440000, 0x3b6c0c181a50b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 322], checked_children (n := 0) [row769, row770, row771, row772, row773, row774, row775, row776, row777, row778, row779, row780, row781, row782] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 131], checked_leaf (checkRow_sound (codes := [0x1ac13115270b440000, 0x2a0c1b2270b440000, 0x12b129a1270b440000, 0x128ac1a1270b440000, 0x16e0c111270b440000, 0x1a8a0171270b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 145], checked_leaf (checkRow_sound (codes := [0x1acad102270b440000, 0x1ae0d580a70b440000, 0x1ad8d500a70b440000, 0x35051622723440000, 0x1a8ca9622323440000, 0x1ac12a14a70b440000, 0x2a0c4b0a70b440000, 0x1850c156270b440000, 0x145c0270ab0b440000, 0x12b10aa2a70b440000, 0x128ac2a0a70b440000, 0x15c14260ab0b440000, 0x1ad0c142270b440000, 0x16580260ab0b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 146], checked_leaf (checkRow_sound (codes := [0x1ad6a902270b440000, 0x17509980a723440000, 0x1ad68d02270b440000, 0x350a160a723440000, 0x350ac60a323440000, 0x16894a62270b440000, 0x1ab00aa2270b440000, 0xed02942270b440000, 0x175421622b0b440000, 0x1ae60a16270b440000, 0x105a0a16270b440000, 0xe6140d6270b440000, 0x1ad60d42270b440000, 0x175421622b0b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 148], checked_leaf (checkRow_sound (codes := [0xf0c8d82a70b440000, 0x1a855980a723440000, 0x1a568d02270b440000, 0x28aa160a723440000, 0x3046c62a323440000, 0x15894aa2270b440000, 0x10560aa2a70b440000, 0x158a11622b0b440000, 0x16060a16270b440000, 0x2d00a76270b440000, 0x158a807a2b0b440000, 0x16860d42270b440000, 0x1abc1182a70b440000, 0x16c011622b0b440000, 0x20a118ea70b440000, 0x20a9896a70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ad76101270b440000, 0x175059812723440000, 0x1a568d02270b440000, 0x1a8d4c612323440000, 0x2860cb1270b440000, 0xed02981270b440000, 0x145031712b0b440000, 0x2e00ab1a70b440000, 0x15e140712b0b440000, 0x1ad62981270b440000, 0x165021612b0b440000, 0x2515895270b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 164], checked_leaf (checkRow_sound (codes := [0x1b068d82a70b440000, 0x554b81a323440000, 0x185aa162270b440000, 0x3046c62a323440000, 0x14560aa2270b440000, 0x160a1161ab0b440000, 0x2d80a16270b440000, 0x170a8071ab0b440000, 0x145a1182270b440000, 0x28a9896270b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 176], checked_leaf (checkRow_sound (codes := [0x3568ea2270b440000, 0x1852a9622723440000, 0x17046d622323440000, 0x16860d42270b440000, 0x16e615222723440000, 0x1ae011622b0b440000, 0x141a15222723440000, 0x29a80362723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324, 194], checked_leaf (checkRow_sound (codes := [0x1a098a16a70b440000, 0x1060cb2a70b440000, 0x18062156a70b440000, 0xea02982a70b440000, 0x14601172ab0b440000, 0x11894aa2a70b440000, 0x12860aa2a70b440000, 0x15c01162ab0b440000, 0x17060a12a70b440000, 0x1a800a72a70b440000, 0x15e08072ab0b440000, 0x1a862142a70b440000, 0x1aa62982a70b440000, 0x16401162ab0b440000, 0x160a1182a70b440000, 0x2509896a70b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517, 324], checked_children (n := 0) [row760, row761, row762, row763, row764, row765, row766, row767] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584, 517], checked_children (n := 1) [row759, row768, row783, row796, row804, row816, row823, row829, row833] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [row758, row834, row902, row948, row957, row979] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row757, row1040, row1041, row1042, row1043, row1044, row1045] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 261], checked_children (n := 1) [row753] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 262], checked_children (n := 1) [row751] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 265], checked_children (n := 1) [row748, row749] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 265, 131], checked_leaf (checkRow_sound (codes := [0xe4ba9014653440000, 0x162c5c02b313440000, 0x1641582118d3440000, 0x101b588118d3440000, 0x131ae202b853440000, 0x1a0b2d2118d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 265, 134], checked_leaf (checkRow_sound (codes := [0x119168424653440000, 0xe4d4a02c653440000, 0x162c6501b313440000, 0x12e95101b853440000, 0x129990a1b853440000, 0x15e8290ac653440000, 0x19d82909d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517, 265], checked_children (n := 0) [row744, row745] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522, 517], checked_children (n := 1) [row743, row746] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [row742, row747, row750, row752, row754] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a015c80d653440000, 0xe656c00b853440000, 0xe65a880b853440000, 0x1ac4e500b853440000, 0x101cc58142d3440000, 0x135b1500c653440000, 0x125b90c0c653440000, 0x184ae1615853440000, 0x1a8ae12158d3440000, 0x160b9181d2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0x101cc282c2d3440000, 0x13695102c653440000, 0x120a50c2c653440000, 0x120b5322c653440000, 0x1989610ab853440000, 0x17094b09d853440000, 0x1a0118aac653440000, 0x1a8ae220d8d3440000, 0x1a51518352d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266, 261], checked_children (n := 0) [row734, row735] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 266], checked_children (n := 1) [row733, row736, row737, row738, row739] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0x1a816181b453440000, 0x12656901b853440000, 0xe654882c653440000, 0x1a4429a1b853440000, 0x101cc58214d3440000, 0x134a5501b853440000, 0x1a4a5501b853440000, 0x34ae162c453440000, 0x2eae122c4d3440000, 0x160b96809753440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0x1264cd01d853440000, 0xe040e82c653440000, 0x1a44c52298d3440000, 0x1344cd02b853440000, 0x101ac58214d3440000, 0x1a440d61d853440000, 0x34b0861c453440000, 0x1a0b182214d3440000, 0x120ac22318d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x101cc48294d3440000, 0x134a5302b853440000, 0x126a50c2b853440000, 0x13455902b853440000, 0x101ac48294d3440000, 0x126419a2b853440000, 0x2e96b2214d3440000, 0x2eae520c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515, 266], checked_children (n := 0) [row729, row730, row731] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524, 515], checked_children (n := 1) [row728] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [row727, row732, row740] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 261, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 261], checked_children (n := 1) [row724] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 262], checked_children (n := 1) [row721, row722] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 262, 131], checked_leaf (checkRow_sound (codes := [0x12cd6c0116d3440000, 0x1641688116d3440000, 0x160b018116d3440000, 0x1ae920a116d3440000, 0x1359650116d3440000, 0x1859058116d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 262, 133], checked_leaf (checkRow_sound (codes := [0x1a59684216d3440000, 0x12e96a0216d3440000, 0x1a59550216d3440000, 0x1351161616d3440000, 0x136a151216d3440000, 0x136a250a16d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265, 262], checked_children (n := 0) [row715, row716] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 265], checked_children (n := 1) [row714, row717, row718, row719] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 137, 134], checked_leaf (checkRow_sound (codes := [0x1a50214232d3440000, 0x16e14a8232d3440000, 0x1651022232d3440000, 0x135aa90232d3440000, 0x101b428232d3440000, 0x1a0354a232d3440000, 0x12dc018a32d3440000, 0x125a002a32d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 137], checked_children (n := 0) [row709] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0x14cd6c0132d3440000, 0x1641698132d3440000, 0x16580d8132d3440000, 0x21b6c8132d3440000, 0x1699288132d3440000, 0x1ad9210132d3440000, 0x171920a132d3440000, 0x1ad9210132d3440000, 0x1a50258132d3440000, 0x12e821a132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 261, 134], checked_leaf (checkRow_sound (codes := [0x12d00c4232d3440000, 0x14eb620232d3440000, 0x2dc888232d3440000, 0x131aac0232d3440000, 0x1b1a858232d3440000, 0x1003551232d3440000, 0x1303408a32d3440000, 0x1a5204aa32d3440000, 0x17036a1232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0x12d1014232d3440000, 0x14cd6a0232d3440000, 0x12ca0aa232d3440000, 0x129d10a232d3440000, 0x1a91951232d3440000, 0x1303551232d3440000, 0x1ac2250a32d3440000, 0x135801aa32d3440000, 0x1ad0158232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266, 261], checked_children (n := 0) [row705, row706, row707] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 266], checked_children (n := 1) [row704, row708, row710, row711, row712] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 137, 134], checked_leaf (checkRow_sound (codes := [0x128a0aa0c6d3440000, 0x1669aa00c6d3440000, 0x1ac982a0c6d3440000, 0x2d8b0a0c6d3440000, 0x18482aa0c6d3440000, 0x35886a0c6d3440000, 0x1a894508c6d3440000, 0x1b092d08c6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 137], checked_children (n := 0) [row699] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 138, 133], checked_leaf (checkRow_sound (codes := [0x1a094aa216d3440000, 0x129d02a216d3440000, 0x1a594a0216d3440000, 0x25286a216d3440000, 0x1319aa0216d3440000, 0x1a594a0216d3440000, 0x2c2b0a216d3440000, 0x253050a16d3440000, 0x1a6b010a16d3440000, 0x1b4b480a16d3440000, 0x128d72a216d3440000, 0x13588d0216d3440000, 0x135302a216d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 138], checked_children (n := 0) [row697] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259, 133], checked_leaf (checkRow_sound (codes := [0x126a5102c6d3440000, 0x1b1b108296d3440000, 0x16458122c6d3440000, 0x2ea6182a6d3440000, 0x175a0c80a6d3440000, 0x2cd21a1a2d3440000, 0x134a5500c6d3440000, 0x1a4a5102c6d3440000, 0x26a6580a6d3440000, 0x126a5500c6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259, 134], checked_leaf (checkRow_sound (codes := [0x1a594180a6d3440000, 0x12e908a0a6d3440000, 0x2594880a6d3440000, 0x1a592900a6d3440000, 0x160d6580a6d3440000, 0x1a582d80a6d3440000, 0x185a2180a6d3440000, 0x2c94180a6d3440000, 0x17082d80a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259, 137], checked_leaf (checkRow_sound (codes := [0x16094181a2d3440000, 0x126a5500c6d3440000, 0x24d6020a6d3440000, 0x1a4a5500c6d3440000, 0x134a5102c6d3440000, 0x126a5022c6d3440000, 0x129b8480a6d3440000, 0x25a2181a2d3440000, 0x26a6182a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0x26b6180a6d3440000, 0x175a2180a6d3440000, 0x2eb2980a6d3440000, 0x2cb0420a6d3440000, 0x166901a0a6d3440000, 0x1acb0d00a6d3440000, 0x2c92820a6d3440000, 0x101a2580a6d3440000, 0x16c82980a6d3440000, 0x160b0d80a6d3440000, 0x26b2980a6d3440000, 0x1ae12980a6d3440000, 0x12e16420a6d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268, 259], checked_children (n := 0) [row692, row693, row694, row695] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 268], checked_children (n := 1) [row691, row696, row698, row700, row701, row702] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 137, 134], checked_leaf (checkRow_sound (codes := [0x12d10440b2d3440000, 0x160b0280b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 137], checked_children (n := 0) [row688] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 138, 133], checked_leaf (checkRow_sound (codes := [0x12d1044192d3440000, 0x36b108192d3440000, 0x1aea228192d3440000, 0x1a0b6a8192d3440000, 0x1ad9220192d3440000, 0x1ad9220192d3440000, 0x128d050992d3440000, 0x106b050992d3440000, 0x1289a2a192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 138], checked_children (n := 0) [row686] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 140, 131], checked_leaf (checkRow_sound (codes := [0x1609438112d3440000, 0x258688132d3440000, 0x259588112d3440000, 0x1a516b8112d3440000, 0x2ea658132d3440000, 0x1acb230112d3440000, 0x2c9858112d3440000, 0x25a238112d3440000, 0x16e1a38112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273, 140], checked_children (n := 0) [row684] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 273], checked_children (n := 1) [row683, row685, row687, row689] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 138, 133], checked_leaf (checkRow_sound (codes := [0x2cb2b40c2d3440000, 0x1a2b08a1c2d3440000, 0x32ba0a0c2d3440000, 0x2c72aa0c2d3440000, 0x16574280c2d3440000, 0x145c9d80c2d3440000, 0x1ac72a00c2d3440000, 0x2d98308c2d3440000, 0x16c0ec08c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 138], checked_children (n := 0) [row679] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 140, 131], checked_leaf (checkRow_sound (codes := [0x128a2b8112d3440000, 0x128933a112d3440000, 0x166b438112d3440000, 0x1a592b0112d3440000, 0x25b638112d3440000, 0x165b038112d3440000, 0x259458112d3440000, 0x144933a112d3440000, 0x1ac92b0112d3440000, 0x166b438112d3440000, 0x12da238112d3440000, 0x2c82d8112d3440000, 0x1709758112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274, 140], checked_children (n := 0) [row677] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 274], checked_children (n := 1) [row676, row678, row680, row681] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 138, 133], checked_leaf (checkRow_sound (codes := [0x14094d1198d3440000, 0x14506a1198d3440000, 0x141d551198d3440000, 0x2992aa198d3440000, 0x2e90aa198d3440000, 0x2d310a198d3440000, 0x1683931298d3440000, 0x1680c12ac8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 138], checked_children (n := 0) [row672] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 140, 131], checked_leaf (checkRow_sound (codes := [0x14414b1118d3440000, 0x14506b1118d3440000, 0x14636b1118d3440000, 0x2ea4d8138d3440000, 0x2ea4d8138d3440000, 0x2cb082138d3440000, 0x17036b1118d3440000, 0x25a0b8118d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 140], checked_children (n := 0) [row670] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 289], checked_children (n := 1) [row668, row669, row671, row673, row674] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 262, 131], checked_leaf (checkRow_sound (codes := [0x135063a142d3440000, 0x12dc60a142d3440000, 0x12e6650142d3440000, 0x12e660a142d3440000, 0x2860db142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 262], checked_children (n := 0) [row665] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 265, 131], checked_leaf (checkRow_sound (codes := [0x135064a132d3440000, 0x1a53288132d3440000, 0x128c64a132d3440000, 0x1a6b288132d3440000, 0x17590c0132d3440000, 0x1a500c8132d3440000, 0x1adc0c8132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 265, 134], checked_leaf (checkRow_sound (codes := [0x1a53684232d3440000, 0x12e3620232d3440000, 0x135a550232d3440000, 0x1a8672a242d3440000, 0x12d0d0a242d3440000, 0x1850cda242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 265], checked_children (n := 0) [row662, row663] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 266, 131], checked_leaf (checkRow_sound (codes := [0x135123a112d3440000, 0x164d688112d3440000, 0x1a59438112d3440000, 0x2676c8112d3440000, 0x1757448112d3440000, 0x2672ca112d3440000, 0x1759230112d3440000, 0x12e760c112d3440000, 0x1a50238112d3440000, 0x1a662ca112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 266, 134], checked_leaf (checkRow_sound (codes := [0x1a50234212d3440000, 0x16e15a8212d3440000, 0x1ad1a2a212d3440000, 0x135aab0212d3440000, 0x57829612d3440000, 0x100ad51212d3440000, 0x128ac08a12d3440000, 0x1a0ac40a12d3440000, 0x120aea1612d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a51044192d3440000, 0x16e12a8192d3440000, 0x176b028192d3440000, 0x135b150192d3440000, 0x1ad9220192d3440000, 0x1a8b158192d3440000, 0x2eb200992d3440000, 0x1449440992d3440000, 0x1a50228192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 266], checked_children (n := 0) [row658, row659, row660] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268, 131], checked_leaf (checkRow_sound (codes := [0x16636c0132d3440000, 0x1663688132d3440000, 0x1659858132d3440000, 0x2536c8132d3440000, 0x175a0c8132d3440000, 0x2686ca132d3440000, 0x174320a132d3440000, 0x1ac3250132d3440000, 0x26a658132d3440000, 0x1a606ca132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a83aa8232d3440000, 0x1a83aa8232d3440000, 0x12d084a232d3440000, 0x16858d8232d3440000, 0x100a8d1232d3440000, 0x10514d8232d3440000, 0x1a514ca232d3440000, 0x128b4a1232d3440000, 0x120b4a1632d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268, 137], checked_leaf (checkRow_sound (codes := [0x16636a0232d3440000, 0x1adc2a8232d3440000, 0x12d110a232d3440000, 0x2ea6a1232d3440000, 0x128a551232d3440000, 0x2cb080a32d3440000, 0x128068aa32d3440000, 0x2dc558232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268, 138], checked_leaf (checkRow_sound (codes := [0x26b6280b2d3440000, 0x175a2280b2d3440000, 0x26962a0b2d3440000, 0x24a8580b2d3440000, 0x1ad96200b2d3440000, 0x1ad88580b2d3440000, 0x2caa880b2d3440000, 0x2cb0408b2d3440000, 0x160c2408b2d3440000, 0x14482508b2d3440000, 0x26b2a80b2d3440000, 0x1758a500b2d3440000, 0x16c02a80b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 268], checked_children (n := 0) [row653, row654, row655, row656] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 131], checked_leaf (checkRow_sound (codes := [0x140c6d1142d3440000, 0x1763431142d3440000, 0x14662d1142d3440000, 0x176b431142d3440000, 0x2566d8142d3440000, 0x2670da142d3440000, 0x1a610da142d3440000, 0x1a566d0142d3440000, 0x1a660da142d3440000, 0x16600da142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 134], checked_leaf (checkRow_sound (codes := [0x2536b4242d3440000, 0x36a50a242d3440000, 0x1a5c10a242d3440000, 0x1a8672a242d3440000, 0x1650cd0a42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 137], checked_leaf (checkRow_sound (codes := [0x16022055c2d3440000, 0x16428515c2d3440000, 0x164d8215c2d3440000, 0x14494809c2d3440000, 0x144808a9c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 138], checked_leaf (checkRow_sound (codes := [0x1603035ac2d3440000, 0x1403b21642d3440000, 0x16441d14c2d3440000, 0x2566a82c2d3440000, 0x2672aa0c2d3440000, 0x1706561642d3440000, 0x16c0cd0a42d3440000, 0x14494308c2d3440000, 0x17571500c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 140], checked_leaf (checkRow_sound (codes := [0x17036a11c2d3440000, 0x164c1a1742d3440000, 0x2536a81c2d3440000, 0x2686aa1c2d3440000, 0x17036a11c2d3440000, 0x2ca5511c2d3440000, 0x16506c09c2d3440000, 0x14484509c2d3440000, 0x17585501c2d3440000, 0x144b10a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273, 266], checked_leaf (checkRow_sound (codes := [0x6b6610340c2d3440000, 0x477616a10c2d3440000, 0x2d6441d14c2d3440000, 0x662676a80c2d3440000, 0x662672aa0c2d3440000, 0x276e61510c2d3440000, 0x5760cc408c2d3440000, 0x4b4494308c2d3440000, 0x277571500c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 273], checked_children (n := 0) [row646, row647, row648, row649, row650, row651] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 131], checked_leaf (checkRow_sound (codes := [0x12dd230112d3440000, 0x1aeb288112d3440000, 0x12e7250112d3440000, 0x1667688112d3440000, 0x2576c8112d3440000, 0x1657608112d3440000, 0x1ae1658112d3440000, 0x174720a112d3440000, 0x1ac7250112d3440000, 0x1adc238112d3440000, 0x12e0258112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 134], checked_leaf (checkRow_sound (codes := [0x25b634212d3440000, 0x1aab588212d3440000, 0x32ba88212d3440000, 0x166530a212d3440000, 0x1a87aa8212d3440000, 0x1a87aa8212d3440000, 0x1457421212d3440000, 0x1a8ac40a12d3440000, 0x1a8ac08a12d3440000, 0x128aea1212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 137], checked_leaf (checkRow_sound (codes := [0x25b2c4192d3440000, 0x1aab288192d3440000, 0x130b22a192d3440000, 0x184b22a192d3440000, 0x369600992d3440000, 0x25b250992d3440000, 0x12d9940192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 138], checked_leaf (checkRow_sound (codes := [0x2cb2b4212d3440000, 0x1a2b18a212d3440000, 0x32ba0a212d3440000, 0x2c72aa212d3440000, 0x1657428212d3440000, 0x1756858212d3440000, 0x1ac72a0212d3440000, 0x1acac08a12d3440000, 0x16c0ec0a12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 140], checked_leaf (checkRow_sound (codes := [0x166b620192d3440000, 0x166b428192d3440000, 0x25b628192d3440000, 0x165b028192d3440000, 0x1758858192d3440000, 0x1ac92a0192d3440000, 0x128aa88192d3440000, 0x1a8a240992d3440000, 0x1651640992d3440000, 0x2cb428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 145], checked_leaf (checkRow_sound (codes := [0x1601035612d3440000, 0x140d6a1212d3440000, 0x1a0d151612d3440000, 0x17076a1212d3440000, 0x2576a8212d3440000, 0x1a612aa212d3440000, 0x17076a1212d3440000, 0x2cad51212d3440000, 0x1650ec0a12d3440000, 0x144803aa12d3440000, 0x1750158212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274, 265], checked_leaf (checkRow_sound (codes := [0x3c25b2c4192d3440001, 0x65aab288192d3440000, 0x5d30b22a192d3440000, 0x5d84b22a192d3440000, 0x58369600992d3440000, 0x4c25b250992d3440000, 0x2b2d9940192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 274], checked_children (n := 0) [row638, row639, row640, row641, row642, row643, row644] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 131], checked_leaf (checkRow_sound (codes := [0x1763438142d3440000, 0x176b438142d3440000, 0x2c665a142d3440000, 0x2e74d8142d3440000, 0x1ae14d8142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 134], checked_leaf (checkRow_sound (codes := [0x1ad3834242d3440000, 0x1ada530242d3440000, 0x176c50a242d3440000, 0x1ad193a242d3440000, 0x1ad0d1a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 137], checked_leaf (checkRow_sound (codes := [0x14430055c2d3440000, 0x14028595c2d3440000, 0x17486a01c2d3440000, 0x140d8295c2d3440000, 0x17682a11c2d3440000, 0x16680a15c2d3440000, 0x16014889c2d3440000, 0x160108a9c2d3440000, 0x160115a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 138], checked_leaf (checkRow_sound (codes := [0x1442035642d3440000, 0x14041d94c2d3440000, 0x17495300c2d3440000, 0x2c66aa242d3440000, 0x2e76a80c2d3440000, 0x2d8d0a0c2d3440000, 0x1608d514c2d3440000, 0x16014388c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 140], checked_leaf (checkRow_sound (codes := [0x140c1a9742d3440000, 0x14095511c2d3440000, 0x2c32aa1c2d3440000, 0x2ea6a81c2d3440000, 0x2d888a1c2d3440000, 0x16085515c2d3440000, 0x2585515c2d3440000, 0x16004589c2d3440000, 0x2515511c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 145], checked_leaf (checkRow_sound (codes := [0x2c32b42c2d3440000, 0x2d29882c2d3440000, 0x1a8c6a12c2d3440000, 0x2dd9a82c2d3440000, 0x2c662a2c2d3440000, 0x2e74a82c2d3440000, 0x1ae14a82c2d3440000, 0x258ca16c2d3440000, 0x25a0b82c2d3440000, 0x25b0b0ac2d3440000, 0x250ea12c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289, 146], checked_leaf (checkRow_sound (codes := [0x14480354c2d3440000, 0x1a8d5510c2d3440000, 0x2c72aa0c2d3440000, 0x1ae16a80c2d3440000, 0x258d514c2d3440000, 0x160103a8c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517, 289], checked_children (n := 0) [row630, row631, row632, row633, row634, row635, row636] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 517], checked_children (n := 1) [row629, row637, row645, row652, row657, row661, row664, row666] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a510ca132d3440000, 0x12d9052132d3440000, 0x1a890ca132d3440000, 0x12d9052132d3440000, 0x144c64a132d3440000, 0x1ad0242132d3440000, 0x1ad22c8132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 261], checked_children (n := 0) [row626] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 262, 131], checked_leaf (checkRow_sound (codes := [0x1a5123a112d3440000, 0x1641688112d3440000, 0x1a57288112d3440000, 0x16e9230112d3440000, 0x1a57250112d3440000, 0x1857448112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 262, 133], checked_leaf (checkRow_sound (codes := [0x12e1054192d3440000, 0x166b220192d3440000, 0x1acb140192d3440000, 0x1759220192d3440000, 0x1641508192d3440000, 0x1a8b200992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 262], checked_children (n := 0) [row623, row624] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 266, 131], checked_leaf (checkRow_sound (codes := [0x1a5063a142d3440000, 0x12d82b2142d3440000, 0x12d060a142d3440000, 0x1746650142d3440000, 0x12e660a142d3440000, 0x14060db142d3440000, 0x1286283142d3440000, 0x1760232142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 266, 133], checked_leaf (checkRow_sound (codes := [0x12914541c2d3440000, 0x165c6201c2d3440000, 0x12d82a21c2d3440000, 0x1aca5401c2d3440000, 0x146672a242d3440000, 0x12e2d0a242d3440000, 0x1402c5aa42d3440000, 0x1280e82a42d3440000, 0x1407903642d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 266, 134], checked_leaf (checkRow_sound (codes := [0x12e02b40c2d3440000, 0x166b1a00c2d3440000, 0x1ae14280c2d3440000, 0x1acaa300c2d3440000, 0x14568580c2d3440000, 0x128ad510c2d3440000, 0x144ac088c2d3440000, 0x146ac088c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 266], checked_children (n := 0) [row619, row620, row621] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a19688132d3440000, 0x12e860a132d3440000, 0x259a82132d3440000, 0x1a58650132d3440000, 0x13536c0132d3440000, 0x1663688132d3440000, 0x1769418132d3440000, 0x2c82c2132d3440000, 0x1a082c2132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268, 133], checked_leaf (checkRow_sound (codes := [0x146a6a1232d3440000, 0x100d423232d3440000, 0x100a551232d3440000, 0x13536a0232d3440000, 0x135310a232d3440000, 0x2d3600a32d3440000, 0x1281282a32d3440000, 0x1a082a2232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a594280b2d3440000, 0x1358a500b2d3440000, 0x17496200b2d3440000, 0x24aa880b2d3440000, 0x185a2280b2d3440000, 0x2ca8580b2d3440000, 0x160b0408b2d3440000, 0x160b2c08b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268, 138], checked_leaf (checkRow_sound (codes := [0x141baa8232d3440000, 0x1a83aa8232d3440000, 0x135284a232d3440000, 0x14540d8232d3440000, 0x1685a52232d3440000, 0x128a8d1232d3440000, 0x14414d8232d3440000, 0x1689a52232d3440000, 0x1a8874a232d3440000, 0x1440853232d3440000, 0x2cb4a1232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268, 259], checked_leaf (checkRow_sound (codes := [0x17a19688132d3440000, 0x572e860a132d3440000, 0x46259a82132d3440000, 0x57a58650132d3440000, 0x473536c0132d3440000, 0x47663688132d3440000, 0x67769418132d3440000, 0x562c82c2132d3440000, 0x57a082c2132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 268], checked_children (n := 0) [row613, row614, row615, row616, row617] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 131], checked_leaf (checkRow_sound (codes := [0x164b432142d3440000, 0x256651542d3440000, 0x164b432142d3440000, 0x2c7052142d3440000, 0x34d0da142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 133], checked_leaf (checkRow_sound (codes := [0x16116041c2d3440000, 0x164b4221c2d3440000, 0x164b4221c2d3440000, 0x1449a809c2d3440000, 0x16c98809c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 134], checked_leaf (checkRow_sound (codes := [0x1611434242d3440000, 0x2566a1642d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a91434242d3440000, 0x1aea1a2242d3440000, 0x1a9c10a242d3440000, 0x1b076a2242d3440000, 0x1858c50a42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 140], checked_leaf (checkRow_sound (codes := [0x2532a15c2d3440000, 0x164c2a21c2d3440000, 0x24a5515c2d3440000, 0x2c82a21c2d3440000, 0x14494509c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273, 262], checked_leaf (checkRow_sound (codes := [0x4b6614340c2d3440000, 0x578562a10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 273], checked_children (n := 0) [row606, row607, row608, row609, row610, row611] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 131], checked_leaf (checkRow_sound (codes := [0x12dd230112d3440000, 0x1ae9688112d3440000, 0x1287458112d3440000, 0x12e720a112d3440000, 0x1a57250112d3440000, 0x1747250112d3440000, 0x1667688112d3440000, 0x12d7448112d3440000, 0x1b0b6c8112d3440000, 0x1adc238112d3440000, 0x130a258112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 133], checked_leaf (checkRow_sound (codes := [0x25b2c4192d3440000, 0x1aab288192d3440000, 0x130b22a192d3440000, 0x184b22a192d3440000, 0x369600992d3440000, 0x25b250992d3440000, 0x12d9940192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 134], checked_leaf (checkRow_sound (codes := [0x25b634212d3440000, 0x1aab588212d3440000, 0x32ba0a212d3440000, 0x160622a212d3440000, 0x16e6858212d3440000, 0x1a572a0212d3440000, 0x12d7428212d3440000, 0x12eac08a12d3440000, 0x160aec0a12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 138], checked_leaf (checkRow_sound (codes := [0x2cb2b4212d3440000, 0x1a2b18a212d3440000, 0x32ba88212d3440000, 0x12e530a212d3440000, 0x1467aa8212d3440000, 0x1a87aa8212d3440000, 0x2d7421212d3440000, 0x2eac40a12d3440000, 0x185ac08a12d3440000, 0x2caea1212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 140], checked_leaf (checkRow_sound (codes := [0x128a2a8192d3440000, 0x16e8858192d3440000, 0x1a592a0192d3440000, 0x12d0858192d3440000, 0x135b620192d3440000, 0x166b428192d3440000, 0x12da228192d3440000, 0x2eb040992d3440000, 0x160b640992d3440000, 0x128b428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 145], checked_leaf (checkRow_sound (codes := [0x1601035612d3440000, 0x185d551212d3440000, 0x2572a1612d3440000, 0x24ad51612d3440000, 0x1b0b6a8212d3440000, 0x144803aa12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274, 261], checked_leaf (checkRow_sound (codes := [0x1c25b2c4192d3440001, 0x65aab288192d3440000, 0x5d30b22a192d3440000, 0x5d84b22a192d3440000, 0x58369600992d3440000, 0x4c25b250992d3440000, 0x2b2d9940192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 274], checked_children (n := 0) [row598, row599, row600, row601, row602, row603, row604] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 131], checked_leaf (checkRow_sound (codes := [0x140b433142d3440000, 0x14094d1142d3440000, 0x2c66d1142d3440000, 0x140b433142d3440000, 0x1ac70d0142d3440000, 0x14666d1142d3440000, 0x257452142d3440000, 0x35d4d8142d3440000, 0x17080da142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 133], checked_leaf (checkRow_sound (codes := [0x14194051c2d3440000, 0x140b4231c2d3440000, 0x14654d11c2d3440000, 0x140b4231c2d3440000, 0x14094a11c2d3440000, 0x16e22219c2d3440000, 0x17016029c2d3440000, 0x16818889c2d3440000, 0x16807281c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 134], checked_leaf (checkRow_sound (codes := [0x14694350c2d3440000, 0x14096a10c2d3440000, 0x14656b10c2d3440000, 0x2c66a12c2d3440000, 0x14666a12c2d3440000, 0x14095310c2d3440000, 0x258d0a0c2d3440000, 0x1688cc0ac2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 138], checked_leaf (checkRow_sound (codes := [0x2c36b4242d3440000, 0x2d5582242d3440000, 0x2dc50a242d3440000, 0x2cc53a242d3440000, 0x1acc50a242d3440000, 0x1a8672a242d3440000, 0x1b0353a242d3440000, 0x1b076a2242d3440000, 0x1a88d1a242d3440000, 0x1680c52a42d3440000, 0x1688cd0a42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 140], checked_leaf (checkRow_sound (codes := [0x2c36a11c2d3440000, 0x140c2a31c2d3440000, 0x14636a11c2d3440000, 0x14085511c2d3440000, 0x2d85511c2d3440000, 0x17036a11c2d3440000, 0x17035511c2d3440000, 0x25a2a21c2d3440000, 0x25881a1c2d3440000, 0x1701432a42d3440000, 0x16886509c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 145], checked_leaf (checkRow_sound (codes := [0x2c32b42c2d3440000, 0x2d89822c2d3440000, 0x2ea7212c2d3440000, 0x2c66a12c2d3440000, 0x2c78222c2d3440000, 0x2d8ca12c2d3440000, 0x2574222c2d3440000, 0x35d4a82c2d3440000, 0x3582322c2d3440000, 0x35b8b82c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289, 146], checked_leaf (checkRow_sound (codes := [0x14480354c2d3440000, 0x140d6a10c2d3440000, 0x2eb9510c2d3440000, 0x2c76a10c2d3440000, 0x14676a10c2d3440000, 0x2d8d510c2d3440000, 0x17076a10c2d3440000, 0x35d6a80c2d3440000, 0x160aec08c2d3440000, 0x160103a8c2d3440000, 0x170a1580c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521, 289], checked_children (n := 0) [row590, row591, row592, row593, row594, row595, row596] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 521], checked_children (n := 1) [row589, row597, row605, row612, row618, row622, row625, row627] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 261, 131], checked_leaf (checkRow_sound (codes := [0x16eb1400b2d3440000, 0x16695080b2d3440000, 0x1ad40c82b2d3440000, 0x2536c8132d3440000, 0x165a608132d3440000, 0x2cd21a132d3440000, 0x17531082b2d3440000, 0x1ad31402b2d3440000, 0x1a8a1480b2d3440000, 0x12e52500b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 261], checked_children (n := 0) [row586] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 262, 131], checked_leaf (checkRow_sound (codes := [0x1a0a23a0c2d3440000, 0x1a8aab80c2d3440000, 0x168c8b82c2d3440000, 0x1ad2a302c2d3440000, 0x145a431142d3440000, 0x10506d1142d3440000, 0x12da438142d3440000, 0x1b54298342d3440000, 0x1751aa10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 262, 133], checked_leaf (checkRow_sound (codes := [0x1a8aa981c2d3440000, 0x168c8d81c2d3440000, 0x12d08421c2d3440000, 0x145a4211c2d3440000, 0x12d08031c2d3440000, 0x1a8a4409c2d3440000, 0x1a8a4089c2d3440000, 0x128b4a11c2d3440000, 0x16e08031c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 262], checked_children (n := 0) [row583, row584] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a094580b2d3440000, 0x16e31082b2d3440000, 0x259488132d3440000, 0x1ad31402b2d3440000, 0x1a595400b2d3440000, 0x1743688132d3440000, 0x12da448132d3440000, 0x25a218132d3440000, 0x128a1580b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 265, 133], checked_leaf (checkRow_sound (codes := [0x1752151232d3440000, 0x10514a1232d3440000, 0x12ea103232d3440000, 0x1a59510232d3440000, 0x135b102232d3440000, 0x2ea600a32d3440000, 0x105b010a32d3440000, 0x160811a232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 265, 134], checked_leaf (checkRow_sound (codes := [0x1a0a21a232d3440000, 0x1a8c99a242d3440000, 0x1ad2a50232d3440000, 0x12d0832242d3440000, 0x12da428232d3440000, 0x25a842232d3440000, 0x1350438a52d3440000, 0x160a6c0a32d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 265], checked_children (n := 0) [row579, row580, row581] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266, 131], checked_leaf (checkRow_sound (codes := [0x2c32ba142d3440000, 0x165a438142d3440000, 0x2cd0ba142d3440000, 0x2ca44a142d3440000, 0x146a9d80c2d3440000, 0x1ad2a302c2d3440000, 0x1a8aab80c2d3440000, 0x2da431142d3440000, 0x1281a91142d3440000, 0x105a0b1142d3440000, 0x1aca8310c2d3440000, 0x12e52b00c2d3440000, 0x16e1aa80c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266, 133], checked_leaf (checkRow_sound (codes := [0x2c32aa1c2d3440000, 0x165a4281c2d3440000, 0x2cd0aa1c2d3440000, 0x2d88421c2d3440000, 0x14639aa242d3440000, 0x1ad2a501c2d3440000, 0x128aab2242d3440000, 0x3584509c2d3440000, 0x1aca4409c2d3440000, 0x1b590809c2d3440000, 0x1aca8111c2d3440000, 0x12e52901c2d3440000, 0x12c02a21c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266, 134], checked_leaf (checkRow_sound (codes := [0x1b4419a2c2d3440000, 0x365a982c2d3440000, 0x1ac0a322c2d3440000, 0x144419a2c2d3440000, 0x1b440ea2c2d3440000, 0x1688a322c2d3440000, 0x18406b82c2d3440000, 0x1b4063a2c2d3440000, 0x1a8c6b82c2d3440000, 0x17042982c2d3440000, 0x12c01322c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266, 137], checked_leaf (checkRow_sound (codes := [0x146aa981c2d3440000, 0x1a8aa981c2d3440000, 0x128aac21c2d3440000, 0x2da4211c2d3440000, 0x105a0a11c2d3440000, 0x105a8031c2d3440000, 0x2ea4409c2d3440000, 0x105a0c09c2d3440000, 0x185a4089c2d3440000, 0x14442911c2d3440000, 0x2cb4a11c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 266], checked_children (n := 0) [row574, row575, row576, row577] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 131], checked_leaf (checkRow_sound (codes := [0x1609438112d3440000, 0x16096b8112d3440000, 0x259588112d3440000, 0x1a516b8112d3440000, 0x1acb230112d3440000, 0x1acb230112d3440000, 0x2c9858112d3440000, 0x25a238112d3440000, 0x12e123a112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 133], checked_leaf (checkRow_sound (codes := [0x16096a8192d3440000, 0x16582a8192d3440000, 0x1a516a8192d3440000, 0x2cd22a192d3440000, 0x1acb220192d3440000, 0x1a89558192d3440000, 0x1ae9600992d3440000, 0x1b59200992d3440000, 0x12e5250192d3440000, 0x1059508192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 134], checked_leaf (checkRow_sound (codes := [0x128a1aa212d3440000, 0x168c9d8212d3440000, 0x1b542e8212d3440000, 0x1a0a84a212d3440000, 0x28b838a12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 137], checked_leaf (checkRow_sound (codes := [0x1609428192d3440000, 0x259428192d3440000, 0x12d1508192d3440000, 0x25a228192d3440000, 0x105b040992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 138], checked_leaf (checkRow_sound (codes := [0x2c31aa252d3440000, 0x2cd1aa212d3440000, 0x1ae884a212d3440000, 0x1ad29d0242d3440000, 0x1281aa1212d3440000, 0x105a1a1212d3440000, 0x1aca430a42d3440000, 0x1b59030a12d3440000, 0x12e51d0212d3440000, 0x168884a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 262], checked_leaf (checkRow_sound (codes := [0x1928a1aa212d3440000, 0x1d28b1aa212d3440000, 0x15b542e8212d3440000, 0x15a0a84a212d3440000, 0x1925143aa12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273, 266], checked_leaf (checkRow_sound (codes := [0x1bac11aa212d3440000, 0x1a2cd1aa212d3440000, 0x15ae884a212d3440000, 0x1bacb1a0212d3440000, 0x17281aa1212d3440000, 0x1b05a1a1212d3440000, 0x19ae9430a12d3440000, 0x1bb59030a12d3440000, 0x152e51d0212d3440000, 0x1568884a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 273], checked_children (n := 0) [row566, row567, row568, row569, row570, row571, row572] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 131], checked_leaf (checkRow_sound (codes := [0x128a2b8112d3440000, 0x128933a112d3440000, 0x166b438112d3440000, 0x1a592b0112d3440000, 0x25b638112d3440000, 0x165b038112d3440000, 0x259458112d3440000, 0x144933a112d3440000, 0x1ac92b0112d3440000, 0x166b438112d3440000, 0x12da238112d3440000, 0x2c82d8112d3440000, 0x1709758112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 133], checked_leaf (checkRow_sound (codes := [0x166b620192d3440000, 0x166b428192d3440000, 0x25b628192d3440000, 0x165b028192d3440000, 0x1758858192d3440000, 0x1ac92a0192d3440000, 0x128aa88192d3440000, 0x1a8a240992d3440000, 0x1651640992d3440000, 0x2cb428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 134], checked_leaf (checkRow_sound (codes := [0x16011aa212d3440000, 0x1a8d5a8212d3440000, 0x1a8d5a8212d3440000, 0x1a595a0212d3440000, 0x145a1a1212d3440000, 0x10516a1212d3440000, 0x12da1a8212d3440000, 0x25a22a212d3440000, 0x34ab4a212d3440000, 0x13502b8a12d3440000, 0x1a8a038a12d3440000, 0x160b630a12d3440000, 0x128b531212d3440000, 0x1751561212d3440000, 0x160a14a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 137], checked_leaf (checkRow_sound (codes := [0x128a2a8192d3440000, 0x16e8858192d3440000, 0x1a592a0192d3440000, 0x12d0858192d3440000, 0x135b620192d3440000, 0x166b428192d3440000, 0x12da228192d3440000, 0x2eb040992d3440000, 0x160b640992d3440000, 0x128b428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 138], checked_leaf (checkRow_sound (codes := [0x2c95aa212d3440000, 0x165a1a8212d3440000, 0x2ca22a212d3440000, 0x2ccb4a212d3440000, 0x146cea8212d3440000, 0x1ac95a0212d3440000, 0x1a8d5a8212d3440000, 0x2da1a1212d3440000, 0x12816a1212d3440000, 0x3582b0a12d3440000, 0x16c1630a12d3440000, 0x185a038a12d3440000, 0x2cb531212d3440000, 0x16e1568212d3440000, 0x16c014a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 145], checked_leaf (checkRow_sound (codes := [0x2595a1612d3440000, 0x170b5a1212d3440000, 0x24aab1612d3440000, 0x25b5a8212d3440000, 0x2cca6a212d3440000, 0x170b5a1212d3440000, 0x2caab1212d3440000, 0x25a22a212d3440000, 0x34aa6a212d3440000, 0x1651630a12d3440000, 0x16c022a212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 261], checked_leaf (checkRow_sound (codes := [0x4366b620192d3440000, 0x4366b428192d3440000, 0x6225b628192d3440000, 0x6365b028192d3440000, 0x23758858192d3440000, 0x53ac92a0192d3440000, 0x2328aa88192d3440000, 0x53a8a240992d3440000, 0x63651640992d3440000, 0x222cb428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274, 265], checked_leaf (checkRow_sound (codes := [0x4328a2a8192d3440000, 0x236e8858192d3440000, 0x53a592a0192d3440000, 0x232d0858192d3440000, 0x4335b620192d3440000, 0x4366b428192d3440000, 0x632da228192d3440000, 0x522eb040992d3440000, 0x6360b640992d3440000, 0x2328b428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 274], checked_children (n := 0) [row557, row558, row559, row560, row561, row562, row563, row564] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 131], checked_leaf (checkRow_sound (codes := [0x18416b10c2d3440000, 0x14506b1142d3440000, 0x146d5310c2d3440000, 0x2c32ba142d3440000, 0x2cd0ba142d3440000, 0x2ca60a142d3440000, 0x17036b1142d3440000, 0x25a0b8142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 133], checked_leaf (checkRow_sound (codes := [0x14506a11c2d3440000, 0x14095511c2d3440000, 0x2c32aa1c2d3440000, 0x2cd0aa1c2d3440000, 0x2d8a021c2d3440000, 0x170253134ad3440000, 0x16831021c8d3440000, 0x17014129c8d3440000, 0x16015031cad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 134], checked_leaf (checkRow_sound (codes := [0x18415912c2d3440000, 0x146c9912c2d3440000, 0x1408ab12c2d3440000, 0x2ea72a242d3440000, 0x2e8a322c2d3440000, 0x25a832242d3440000, 0x352a522c8d3440000, 0x160a6b0a42d3440000, 0x168c2222c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 137], checked_leaf (checkRow_sound (codes := [0x18416911c2d3440000, 0x14505a12c2d3440000, 0x146d5111c2d3440000, 0x14099511c2d3440000, 0x14599111c2d3440000, 0x17036a11c2d3440000, 0x17025611cad3440000, 0x25a0a81c2d3440000, 0x25a8421c2d3440000, 0x17014328c8d3440000, 0x160a6c09c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 138], checked_leaf (checkRow_sound (codes := [0x2c35aa242d3440000, 0x2cc5aa242d3440000, 0x2ca42a242d3440000, 0x2d8832242d3440000, 0x2e8b1a242d3440000, 0x17035a12c2d3440000, 0x17029e10cad3440000, 0x160c5a82c2d3440000, 0x1688ab2242d3440000, 0x17000b2ac8d3440000, 0x16886b0a42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 145], checked_leaf (checkRow_sound (codes := [0x14415a10c2d3440000, 0x14515a10c2d3440000, 0x2d95310c2d3440000, 0x2cd1aa0c2d3440000, 0x2cd1aa0c2d3440000, 0x174c84a0c2d3440000, 0x1a511314c2d3440000, 0x25a1a80c2d3440000, 0x1a0a84a0c2d3440000, 0x160bab08c2d3440000, 0x2515310c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289, 146], checked_leaf (checkRow_sound (codes := [0x2cb5a10c2d3440000, 0x146b5a10c2d3440000, 0x140883b0c2d3440000, 0x2c95aa0c2d3440000, 0x2cb02a0c2d3440000, 0x2ccb1a242d3440000, 0x170b5a10c2d3440000, 0x160883a0c2d3440000, 0x1a82ad2248d3440000, 0x160b6308c2d3440000, 0x160a22a0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524, 289], checked_children (n := 0) [row549, row550, row551, row552, row553, row554, row555] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 524], checked_children (n := 1) [row548, row556, row565, row573, row578, row582, row585, row587] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 265, 131], checked_leaf (checkRow_sound (codes := [0x1653058132d3440000, 0x160b088132d3440000, 0x253288132d3440000, 0x253448132d3440000, 0x1689042132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 265, 134], checked_leaf (checkRow_sound (codes := [0x12d10440b2d3440000, 0x160b0280b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 265, 262], checked_leaf (checkRow_sound (codes := [0x6b2d10440b2d3440000, 0x6b60b0280b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 265], checked_children (n := 0) [row543, row544, row545] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266, 131], checked_leaf (checkRow_sound (codes := [0x16416b8112d3440000, 0x16582b8112d3440000, 0x1a0b6b8112d3440000, 0x2e7658112d3440000, 0x1ad9230112d3440000, 0x16cd206112d3440000, 0x16c7058112d3440000, 0x160b638112d3440000, 0x16e6258112d3440000, 0x170b046112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266, 133], checked_leaf (checkRow_sound (codes := [0x12d1044192d3440000, 0x36b108192d3440000, 0x1aea228192d3440000, 0x1a0b6a8192d3440000, 0x1ad9220192d3440000, 0x1ad9220192d3440000, 0x128d050992d3440000, 0x106b050992d3440000, 0x1289a2a192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266, 134], checked_leaf (checkRow_sound (codes := [0x12d0234212d3440000, 0x12d11aa212d3440000, 0x125742a212d3440000, 0x120b830a12d3440000, 0x1251406a12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266, 137], checked_leaf (checkRow_sound (codes := [0x12e1444192d3440000, 0x2d5288192d3440000, 0x12da108192d3440000, 0x160b628192d3440000, 0x144d440992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266, 261], checked_leaf (checkRow_sound (codes := [0x6b2d1044192d3440000, 0x2a36b108192d3440000, 0x5daea228192d3440000, 0x69a0b6a8192d3440000, 0x6bad9220192d3440000, 0x6bad9220192d3440000, 0x6928d050992d3440000, 0x5906b050992d3440000, 0x4b289a2a192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 266], checked_children (n := 0) [row537, row538, row539, row540, row541] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268, 131], checked_leaf (checkRow_sound (codes := [0x1609438112d3440000, 0x258688132d3440000, 0x259588112d3440000, 0x1a516b8112d3440000, 0x2ea658132d3440000, 0x1acb230112d3440000, 0x2c9858112d3440000, 0x25a238112d3440000, 0x16e1a38112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268, 137], checked_leaf (checkRow_sound (codes := [0x1609428192d3440000, 0x259428192d3440000, 0x12d1508192d3440000, 0x25a228192d3440000, 0x105b040992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268, 138], checked_leaf (checkRow_sound (codes := [0x1a8b2a80b2d3440000, 0x1a596200b2d3440000, 0x1a50ad80b2d3440000, 0x259a2a0b2d3440000, 0x16c82a80b2d3440000, 0x160b2a80b2d3440000, 0x1a6b0408b2d3440000, 0x1b4b4408b2d3440000, 0x1358a500b2d3440000, 0x120b4280b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268, 259], checked_leaf (checkRow_sound (codes := [0x1b609438112d3440000, 0x56258688132d3440000, 0x1c259588112d3440000, 0x19a516b8112d3440000, 0x662ea658132d3440000, 0x1bacb230112d3440000, 0x162c9858112d3440000, 0x1a25a238112d3440000, 0x1b6e1a38112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 268], checked_children (n := 0) [row532, row533, row534, row535] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 131], checked_leaf (checkRow_sound (codes := [0x14522b1142d3440000, 0x144a0b1142d3440000, 0x14522b1142d3440000, 0x2d9407142d3440000, 0x2e74d8142d3440000, 0x2e74d8142d3440000, 0x2cb632142d3440000, 0x168c087142d3440000, 0x253438142d3440000, 0x1689032142d3440000, 0x170b086142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 133], checked_leaf (checkRow_sound (codes := [0x2d84051c2d3440000, 0x28342b1c2d3440000, 0x2db0a11c2d3440000, 0x28342b1c2d3440000, 0x2dd8a81c2d3440000, 0x2dc8d81c2d3440000, 0x2cb6221c2d3440000, 0x1a506215c2d3440000, 0x2518889c2d3440000, 0x2516029c2d3440000, 0x2506a11c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 134], checked_leaf (checkRow_sound (codes := [0x14095d10c2d3440000, 0x2db1310c2d3440000, 0x144a1a10c2d3440000, 0x14580270c2d3440000, 0x1608d0a0c2d3440000, 0x16810468c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 137], checked_leaf (checkRow_sound (codes := [0x2d80851c2d3440000, 0x28342b1c2d3440000, 0x2db0a11c2d3440000, 0x144a0a11c2d3440000, 0x2d28581c2d3440000, 0x2d86a11c2d3440000, 0x2534281c2d3440000, 0x16890221c2d3440000, 0x25a4089c2d3440000, 0x160b0029c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 138], checked_leaf (checkRow_sound (codes := [0x14096b10c2d3440000, 0x14515a10c2d3440000, 0x2db1310c2d3440000, 0x2e76a80c2d3440000, 0x2e76a80c2d3440000, 0x1ac0d4a0c2d3440000, 0x16080274c2d3440000, 0x160b5a80c2d3440000, 0x160bab08c2d3440000, 0x1681016a42d3440000, 0x170b0260c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 140], checked_leaf (checkRow_sound (codes := [0x14415a10c2d3440000, 0x14515a10c2d3440000, 0x2d95310c2d3440000, 0x2ea6a81c2d3440000, 0x2ea6a81c2d3440000, 0x1ac0a1a1c2d3440000, 0x1a511314c2d3440000, 0x25a1a80c2d3440000, 0x160881a1c2d3440000, 0x160bab08c2d3440000, 0x2515310c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 146], checked_leaf (checkRow_sound (codes := [0x14036b1242d3440000, 0x2da531242d3440000, 0x2da531242d3440000, 0x1a885aa242d3440000, 0x2ca6a6242d3440000, 0x1ac053a242d3440000, 0x1a885aa242d3440000, 0x2cb5a2242d3440000, 0x1ac0d1a242d3440000, 0x25a6a6242d3440000, 0x1a0a53a242d3440000, 0x25b5a2242d3440000, 0x1a0ad1a242d3440000, 0x160a2b2242d3440000, 0x160a296242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289, 268], checked_leaf (checkRow_sound (codes := [0x1b4415a10c2d3440000, 0x1d4515a10c2d3440000, 0x1a2d95310c2d3440000, 0x1a2cd1aa0c2d3440000, 0x1a2cd1aa0c2d3440000, 0x65ac0a1a1c2d3440000, 0x1ba511314c2d3440000, 0x1a25a1a80c2d3440000, 0x4560881a1c2d3440000, 0x1d7092b08c2d3440000, 0x1a2515310c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529, 289], checked_children (n := 0) [row523, row524, row525, row526, row527, row528, row529, row530] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546, 529], checked_children (n := 1) [row522, row531, row536, row542, row546] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [row521, row547, row588, row628, row667, row675, row682, row690, row703, row713, row720, row723, row725] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 262], checked_children (n := 1) [row517, row518] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0x126a0ca132d3440000, 0x651acc132d3440000, 0x16e80d8132d3440000, 0x1851618132d3440000, 0x18db250132d3440000, 0x14ed448132d3440000, 0x175a218132d3440000, 0x1b5a0c8132d3440000, 0x14cd20a132d3440000, 0x1a81658132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 261, 134], checked_leaf (checkRow_sound (codes := [0x12d00c4232d3440000, 0x16cc6a0232d3440000, 0x6e1a2a232d3440000, 0x18aba50232d3440000, 0x18eaa50232d3440000, 0x35b4a1232d3440000, 0x14ed428232d3440000, 0x130aa91232d3440000, 0x1b10ac1632d3440000, 0x101b280a32d3440000, 0x101b408a32d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0x12d1014232d3440000, 0x1b5a0a8232d3440000, 0x56970a232d3440000, 0x136b110232d3440000, 0x1b5a0a8232d3440000, 0x18e9550232d3440000, 0x1b540d8232d3440000, 0xdd6a1232d3440000, 0x100b511232d3440000, 0x1b11151632d3440000, 0x26a018a32d3440000, 0x21b600a32d3440000, 0x144b010a32d3440000, 0x1a81568232d3440000, 0x170b518232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266, 261], checked_children (n := 0) [row509, row510, row511] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 266], checked_children (n := 1) [row508, row512, row513, row514, row515] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 138, 133], checked_leaf (checkRow_sound (codes := [0x180362a1c2d3440000, 0x1a2b2901c2d3440000, 0x12ea4281c2d3440000, 0x25444a1c2d3440000, 0x1a6b0a01c2d3440000, 0x2c54421c2d3440000, 0x166842a1c2d3440000, 0x16d38281c2d3440000, 0x2d2a0a1c2d3440000, 0x2caa021c2d3440000, 0x144b0809c2d3440000, 0x165a4089c2d3440000, 0x104a0d09c2d3440000, 0x1a2b4111c2d3440000, 0x13050da1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 138], checked_children (n := 0) [row504] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 259, 134], checked_leaf (checkRow_sound (codes := [0x18580d81a2d3440000, 0x12dc6081a2d3440000, 0x12c36601a2d3440000, 0x16437401a2d3440000, 0x174b4c01a2d3440000, 0x10506581a2d3440000, 0x1ac06d81a2d3440000, 0x16e14c81a2d3440000, 0x12ea4581a2d3440000, 0x144da881a2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0x180363a222d3440000, 0x136b0b0222d3440000, 0x12dc438222d3440000, 0x1a2b0d0232d3440000, 0x1ae05d8222d3440000, 0x162845a232d3440000, 0x1752858232d3440000, 0x2d2a0a232d3440000, 0x172b481232d3440000, 0x142068b232d3440000, 0x102a0d1232d3440000, 0x146aa88232d3440000, 0x162b851232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268, 259], checked_children (n := 0) [row501, row502] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 268], checked_children (n := 1) [row500, row503, row505, row506] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 137, 134], checked_leaf (checkRow_sound (codes := [0x1289444192d3440000, 0x166b620192d3440000, 0x12e884a192d3440000, 0x174b428192d3440000, 0x105a2a8192d3440000, 0x1a5902a192d3440000, 0x34aa88192d3440000, 0x1759428192d3440000, 0x16c9428192d3440000, 0x24a858192d3440000, 0x13512c0992d3440000, 0x144a240992d3440000, 0x170b628192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 137], checked_children (n := 0) [row495] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 138, 133], checked_leaf (checkRow_sound (codes := [0x160b0141c2d3440000, 0x130b0aa1c2d3440000, 0x1a2b2901c2d3440000, 0x181162a1c2d3440000, 0x105a1a80c2d3440000, 0x25284a1c2d3440000, 0x171a8382c2d3440000, 0x2d2a0a1c2d3440000, 0x1a0a1888c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 138], checked_children (n := 0) [row493] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 140, 131], checked_leaf (checkRow_sound (codes := [0x1747858112d3440000, 0x134b630112d3440000, 0x1a4aac0192d3440000, 0x180b638112d3440000, 0x12dd038112d3440000, 0x2a9458192d3440000, 0x1758858192d3440000, 0x24aa88192d3440000, 0x12aa258192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 140], checked_children (n := 0) [row491] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a8d21a132d3440000, 0x171b250132d3440000, 0x18116c8132d3440000, 0x129ba08132d3440000, 0x1b0a2c8132d3440000, 0x166b210132d3440000, 0x1751618132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 134], checked_leaf (checkRow_sound (codes := [0x128b414232d3440000, 0x1b0b0aa232d3440000, 0x1aab610232d3440000, 0x1ae0a0a232d3440000, 0x171b2a0232d3440000, 0x12e284a232d3440000, 0x29d421232d3440000, 0x1282ad1232d3440000, 0x1453440a32d3440000, 0x1052ad1232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 137], checked_leaf (checkRow_sound (codes := [0x128b2840b2d3440000, 0x1b0b22a0b2d3440000, 0x1aab2c00b2d3440000, 0x185b2a80b2d3440000, 0x1b095580b2d3440000, 0x1a5b2200b2d3440000, 0x1b595080b2d3440000, 0x3592808b2d3440000, 0x16cd0408b2d3440000, 0x1ac52500b2d3440000, 0x14519480b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 138], checked_leaf (checkRow_sound (codes := [0x1287414242d3440000, 0x17574a0242d3440000, 0x1aad610232d3440000, 0x181162a232d3440000, 0x129b828232d3440000, 0x25284a232d3440000, 0x171a838252d3440000, 0x2d2a0a232d3440000, 0x1602288a32d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 140], checked_leaf (checkRow_sound (codes := [0x134b6200b2d3440000, 0x174a8580b2d3440000, 0x180b6280b2d3440000, 0x12dd0280b2d3440000, 0x2c54580b2d3440000, 0x16d98280b2d3440000, 0x24aa880b2d3440000, 0x1aca8580b2d3440000, 0x145a2408b2d3440000, 0x2554580b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261, 145], checked_leaf (checkRow_sound (codes := [0x1441415232d3440000, 0x142d691232d3440000, 0x1869551232d3440000, 0x1703551232d3440000, 0x319aaa232d3440000, 0x252a0a232d3440000, 0x26d2aa232d3440000, 0x140d511232d3440000, 0x1a03151632d3440000, 0x144101aa32d3440000, 0x1451918232d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 261], checked_children (n := 0) [row483, row484, row485, row486, row487, row488] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 131], checked_leaf (checkRow_sound (codes := [0x134ae90142d3440000, 0x126af0a142d3440000, 0x1618f0a142d3440000, 0x1a58d102c2d3440000, 0x1a195501c2d3440000, 0x1b5a1111c2d3440000, 0x10115511c2d3440000, 0x161505a1c2d3440000, 0x136835a142d3440000, 0x17495101c2d3440000, 0x1b4115a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 133], checked_leaf (checkRow_sound (codes := [0x128ae840c2d3440000, 0x134aea00c2d3440000, 0x1a4ad500c2d3440000, 0x1a58d500c2d3440000, 0x135310a1c2d3440000, 0x1b5a1310c2d3440000, 0x10035511c2d3440000, 0x14534409c2d3440000, 0x1acb2808c2d3440000, 0x17495300c2d3440000, 0x1b0915a0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 134], checked_leaf (checkRow_sound (codes := [0x128b4141c2d3440000, 0x134b4a01c2d3440000, 0x1a4aa901c2d3440000, 0x126b82a1c2d3440000, 0x161982a1c2d3440000, 0x1a588d01c2d3440000, 0x135283a242d3440000, 0x1a18ab02c2d3440000, 0x161503a2c2d3440000, 0x2c286a1c2d3440000, 0x1453430a42d3440000, 0x10422d09c2d3440000, 0x13032aa1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 138], checked_leaf (checkRow_sound (codes := [0x12874142c2d3440000, 0x13474a02c2d3440000, 0x1a46a902c2d3440000, 0x126782a2c2d3440000, 0x12c0a862c2d3440000, 0x31083b2c2d3440000, 0x1002ab12c2d3440000, 0x1010ab12c2d3440000, 0x2150316c2d3440000, 0x10029e16c2d3440000, 0x2c3030ac2d3440000, 0x10421d0ac2d3440000, 0x252a562c2d3440000, 0x13031aa2c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 140], checked_leaf (checkRow_sound (codes := [0x164782a0c2d3440000, 0x134b5a00c2d3440000, 0x135883a0c2d3440000, 0x1a4aab00c2d3440000, 0x1ac8a860c2d3440000, 0x2eb5a10c2d3440000, 0x100aab10c2d3440000, 0x100aab10c2d3440000, 0x16282ba0c2d3440000, 0x2c41ea0c2d3440000, 0x145a2308c2d3440000, 0x10415d08c2d3440000, 0x14494260c2d3440000, 0x13095aa0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265, 145], checked_leaf (checkRow_sound (codes := [0x1050c156c2d3440000, 0x1a4ad102c2d3440000, 0x104a1076c2d3440000, 0x1310f216c2d3440000, 0x13031316c2d3440000, 0x12035062c2d3440000, 0x10035312c2d3440000, 0x2c283c2c2d3440000, 0x136832a2c2d3440000, 0x12cd410ac2d3440000, 0x1b0911a2c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 265], checked_children (n := 0) [row476, row477, row478, row479, row480, row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 131], checked_leaf (checkRow_sound (codes := [0x144621a142d3440000, 0x1457a98142d3440000, 0x16e6a102c2d3440000, 0x180d61a142d3440000, 0x1441598142d3440000, 0x34d44a142d3440000, 0x1b4a81a1c2d3440000, 0x36aa0a1c2d3440000, 0x16ca198142d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 133], checked_leaf (checkRow_sound (codes := [0x1457aa80c2d3440000, 0x16e68580c2d3440000, 0x180d62a0c2d3440000, 0x14415a80c2d3440000, 0x1a855d80c2d3440000, 0x1b4a83a0c2d3440000, 0x36aa880c2d3440000, 0x1b5884a0c2d3440000, 0x14583109c2d3440000, 0x14595a10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 134], checked_leaf (checkRow_sound (codes := [0x14410aa1c2d3440000, 0x145d4a81c2d3440000, 0x1685a981c2d3440000, 0x16e50d01c2d3440000, 0x14414a81c2d3440000, 0x1a856981c2d3440000, 0x1b4162a1c2d3440000, 0x16ca0a81c2d3440000, 0x2d421a1c2d3440000, 0x176434a1c2d3440000, 0x14680d09c2d3440000, 0x14516109c2d3440000, 0x14595111c2d3440000, 0x145d5111c2d3440000, 0x145814a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 137], checked_leaf (checkRow_sound (codes := [0x144622a0c2d3440000, 0x17668580c2d3440000, 0x2e6a0a0c2d3440000, 0x16e6a500c2d3440000, 0x16888460c2d3440000, 0x1acb1a00c2d3440000, 0x1b5a8380c2d3440000, 0x1b4a83a0c2d3440000, 0x16ca1a80c2d3440000, 0x2d41ca0c2d3440000, 0x14583308c2d3440000, 0x14515c08c2d3440000, 0x14594260c2d3440000, 0x145d5a10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 138], checked_leaf (checkRow_sound (codes := [0x180b0ac2c2d3440000, 0x1440ca82c2d3440000, 0x1a84e982c2d3440000, 0x34c22a2c2d3440000, 0x1a842c62c2d3440000, 0x1b440ba2c2d3440000, 0x3654182c2d3440000, 0x36503a2c2d3440000, 0x40ca96c2d3440000, 0x1404e116c2d3440000, 0x2818b8ac2d3440000, 0x1450e10ac2d3440000, 0x2881172c2d3440000, 0x145cd112c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268, 145], checked_leaf (checkRow_sound (codes := [0x14460aa242d3440000, 0x35688a242d3440000, 0x1688816242d3440000, 0x180d4aa242d3440000, 0x35581a242d3440000, 0x1a842d6242d3440000, 0x2dc81a242d3440000, 0x1b5881a242d3440000, 0x2d419a242d3440000, 0x17641ea242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274, 268], checked_children (n := 0) [row469, row470, row471, row472, row473, row474] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 274], checked_children (n := 1) [row468, row475, row482, row489, row490, row492, row494, row496, row497, row498] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 138, 133], checked_leaf (checkRow_sound (codes := [0x1059444192d3440000, 0x176a228192d3440000, 0xb4ba0a192d3440000, 0x1b4aac0192d3440000, 0x1b4aac0192d3440000, 0x1a8b628192d3440000, 0x1ad9620192d3440000, 0x176a228192d3440000, 0x1b442d8192d3440000, 0x1b442d8192d3440000, 0x176a228192d3440000, 0x1ad9620192d3440000, 0x1b4a858192d3440000, 0x1b4a858192d3440000, 0x1059600992d3440000, 0x25b040992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 138], checked_children (n := 0) [row465] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 140, 131], checked_leaf (checkRow_sound (codes := [0x1ac701a142d3440000, 0x15cd488142d3440000, 0x1756a880c2d3440000, 0x14cd438142d3440000, 0x17528581c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276, 140], checked_children (n := 0) [row463] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 276], checked_children (n := 1) [row462, row464, row466] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 137, 134], checked_leaf (checkRow_sound (codes := [0x160a0b40c8d3440000, 0x131b2a0198d3440000, 0x17034221c8d3440000, 0x166a8521c8d3440000, 0x18db428198d3440000, 0x17430a01d8d3440000, 0x16e2858198d3440000, 0x2c2a821c8d3440000, 0x1b5a421198d3440000, 0x1402a835c8d3440000, 0x184a4109c8d3440000, 0x16c00829c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 137], checked_children (n := 0) [row457] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x160a0c4198d3440000, 0x45daa1198d3440000, 0x16e06a1198d3440000, 0x18eaac0198d3440000, 0x25b4a1198d3440000, 0x14ed421198d3440000, 0x17540d1198d3440000, 0x1b10ad1198d3440000, 0x18db620198d3440000, 0x1b1a84a198d3440000, 0x21b440998d3440000, 0x144a0c0998d3440000, 0x1a0162a198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 138], checked_children (n := 0) [row455] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 140, 131], checked_leaf (checkRow_sound (codes := [0x18560d8118d3440000, 0x1717290148d3440000, 0x2ab0821c8d3440000, 0x169c858198d3440000, 0x1a1b431118d3440000, 0x1663431118d3440000, 0x16ea0b1118d3440000, 0x1450583158d3440000, 0x1b52a901c8d3440000, 0x161b468118d3440000, 0x1b222d1198d3440000, 0x145c0d1118d3440000, 0x18510b2148d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 140], checked_children (n := 0) [row453] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 145, 134], checked_leaf (checkRow_sound (codes := [0x1602254198d3440000, 0x176084a198d3440000, 0x181a2a8198d3440000, 0x16034221c8d3440000, 0x176080b198d3440000, 0x160808a998d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 145, 138], checked_leaf (checkRow_sound (codes := [0xd14350c8d3440000, 0x16a14b10c8d3440000, 0x8aa870c8d3440000, 0x18c15aa0c8d3440000, 0x3454ba0c8d3440000, 0x298ad60c8d3440000, 0x1a1a83a0c8d3440000, 0x26daaa0c8d3440000, 0x14582908c8d3440000, 0x2c35d08c8d3440000, 0x144a83a0c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 145, 140], checked_leaf (checkRow_sound (codes := [0x1852328298d3440000, 0x22a4322c8d3440000, 0x16028560c8d3440000, 0x2535a1298d3440000, 0x17221e1618d3440000, 0x1444087298d3440000, 0x21aab22c8d3440000, 0x1462321618d3440000, 0x140588ba18d3440000, 0x14522b0a18d3440000, 0x145503a218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 145], checked_children (n := 0) [row449, row450, row451] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 146, 133], checked_leaf (checkRow_sound (codes := [0x140a215198d3440000, 0x168d8a1198d3440000, 0x186aac1198d3440000, 0x1a96ae0218d3440000, 0x1a1b421198d3440000, 0x161d421198d3440000, 0x16c5851198d3440000, 0x131a83a218d3440000, 0x1a5284a198d3440000, 0x10521d0a18d3440000, 0x16cc210998d3440000, 0x13554b0218d3440000, 0x2c284a198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 146, 137], checked_leaf (checkRow_sound (codes := [0x1a57414218d3440000, 0x115788a218d3440000, 0x1ae782a218d3440000, 0x162b706218d3440000, 0x161782a218d3440000, 0x1a568d0218d3440000, 0x1a1aab0218d3440000, 0x1ac2a86218d3440000, 0x1a1aab0218d3440000, 0x1b1a83a218d3440000, 0x16142ba218d3440000, 0x345aba218d3440000, 0x14422b0a18d3440000, 0x1ac21d0a18d3440000, 0x1acb410a18d3440000, 0x165c8b0218d3440000, 0x1843426218d3440000, 0x1b40aba218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 146, 140], checked_leaf (checkRow_sound (codes := [0x14310aa218d3440000, 0x14398aa218d3440000, 0x1ab94a0218d3440000, 0x1684216218d3440000, 0x186b0aa218d3440000, 0x172a0ba218d3440000, 0x35c32a218d3440000, 0x1a856c6218d3440000, 0x1b540ba218d3440000, 0x1b540ba218d3440000, 0x1b5421a218d3440000, 0x1b50caa218d3440000, 0x354f4a218d3440000, 0x1850e90a18d3440000, 0x185ae90a18d3440000, 0x1854e1a218d3440000, 0x1454216218d3440000, 0x1750d6a218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 146], checked_children (n := 0) [row445, row446, row447] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0x1690f51118d3440000, 0x155c2111d8d3440000, 0x1a52ec0118d3440000, 0x165a212138d3440000, 0x165c411138d3440000, 0x25a431118d3440000, 0x16e44112b8d3440000, 0x144a013138d3440000, 0x1a5a6c0118d3440000, 0x184a212138d3440000, 0x1a546c0198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 134], checked_leaf (checkRow_sound (codes := [0x160a0c40b8d3440000, 0x131b620198d3440000, 0x14608532b8d3440000, 0x14a14422b8d3440000, 0x1a53620198d3440000, 0x16028422b8d3440000, 0x25a421198d3440000, 0x14428032b8d3440000, 0x184a440998d3440000, 0x16102a21d8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x160a414238d3440000, 0x1690f21298d3440000, 0x155c2310d8d3440000, 0x162d682238d3440000, 0x1a52d50218d3440000, 0x165a2220b8d3440000, 0x1603502238d3440000, 0x1a5a530218d3440000, 0x1743502238d3440000, 0x184a430a18d3440000, 0x144a410a38d3440000, 0x1688012a38d3440000, 0x184a2220b8d3440000, 0x1a546b0218d3440000, 0x16cd900638d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x160a0c40b8d3440000, 0x1057a21498d3440000, 0x16a12b1098d3440000, 0x1a56ac0098d3440000, 0x25b4a10b8d3440000, 0x16015a1098d3440000, 0x17540d10b8d3440000, 0x1ac09d1098d3440000, 0x1a5b620098d3440000, 0x1b1a84a0b8d3440000, 0x21b4408b8d3440000, 0x144a0c08b8d3440000, 0x1a0162a098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 140], checked_leaf (checkRow_sound (codes := [0x1a972a0218d3440000, 0x1aca0a2238d3440000, 0x160a8420b8d3440000, 0x1a1b4210b8d3440000, 0x16634210b8d3440000, 0x16ea0a10b8d3440000, 0x16c54030b8d3440000, 0x1b52ab0218d3440000, 0x24aa820b8d3440000, 0x29aac2238d3440000, 0x18521d0a18d3440000, 0x144a0c08b8d3440000, 0x18510a2238d3440000, 0x295442238d3440000, 0x145c842238d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0x160a4440b8d3440000, 0x169c2a10b8d3440000, 0x162060a0b8d3440000, 0x165a0a2238d3440000, 0x25a6a10b8d3440000, 0x16e44510b8d3440000, 0x144a0230b8d3440000, 0x299552238d3440000, 0x144a4408b8d3440000, 0x16880428b8d3440000, 0x1452a0a0b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x140a2150b8d3440000, 0x1687aa1098d3440000, 0x2d6ac1098d3440000, 0x1a57620098d3440000, 0x1a1b4210b8d3440000, 0x25a1a1098d3440000, 0x1ac5431098d3440000, 0x121b82a0b8d3440000, 0x1a5284a0b8d3440000, 0x184a1c0898d3440000, 0x16cc2108b8d3440000, 0x1a55630098d3440000, 0x12c01aa098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 148], checked_leaf (checkRow_sound (codes := [0x141a2540b8d3440000, 0x18d70a0258d3440000, 0x156b442238d3440000, 0x150b4420b8d3440000, 0x1716a50218d3440000, 0x171a842238d3440000, 0x16e20a1238d3440000, 0x2d21a1218d3440000, 0x1695403238d3440000, 0x162c2114b8d3440000, 0x1ad36200b8d3440000, 0x21aa82238d3440000, 0x2caac20b8d3440000, 0x18521c0a18d3440000, 0x160021a8b8d3440000, 0x1aa30d0238d3440000, 0x2c54420b8d3440000, 0x1755050638d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261, 161], checked_leaf (checkRow_sound (codes := [0x29a205298d3440000, 0x1503b298d3440000, 0x2ea1032b8d3440000, 0x2d2d41298d3440000, 0x265a3a298d3440000, 0x3435422b8d3440000, 0x343a2a298d3440000, 0x34463a298d3440000, 0x2c2a822b8d3440000, 0x26463a298d3440000, 0x2435022b8d3440000, 0x368541698d3440000, 0x28860aa98d3440000, 0x20c60aa98d3440000, 0x289941698d3440000, 0x2ca8406b8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 261], checked_children (n := 0) [row433, row434, row435, row436, row437, row438, row439, row440, row441] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x1b506b1118d3440000, 0x155c251198d3440000, 0x150a688198d3440000, 0x18dae88118d3440000, 0x174a630118d3440000, 0x165a232118d3440000, 0x1752d08298d3440000, 0x1ac3630118d3440000, 0x1b4350a198d3440000, 0x18d5831298d3440000, 0x1601443518d3440000, 0x1ad4681198d3440000, 0x10542c2198d3440000, 0x13546c0198d3440000, 0x254451198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x1411445198d3440000, 0x1b506a1198d3440000, 0x175a221198d3440000, 0x1a2a650198d3440000, 0x174a620198d3440000, 0x165a222198d3440000, 0x1a8850a198d3440000, 0x1ac3620198d3440000, 0x1a9990a198d3440000, 0x106a430a18d3440000, 0x1459440998d3440000, 0x16cc440998d3440000, 0x10542b2218d3440000, 0x13546b0218d3440000, 0x1b02a5a198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 134], checked_leaf (checkRow_sound (codes := [0x170a234098d3440000, 0x1b515a1098d3440000, 0x150b438098d3440000, 0x1a2b2b0098d3440000, 0x18db428198d3440000, 0x1a5b1a0098d3440000, 0x1752858198d3440000, 0x1a8883a098d3440000, 0x18d5851198d3440000, 0x1b10ad1198d3440000, 0x106a440998d3440000, 0x160a408998d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 138], checked_leaf (checkRow_sound (codes := [0x1486254298d3440000, 0x11632b0298d3440000, 0x16b182298d3440000, 0x1503438298d3440000, 0x1a232b0298d3440000, 0x14a1446298d3440000, 0x1ac31a0298d3440000, 0x1b4283a298d3440000, 0x171883c298d3440000, 0x1a805a1298d3440000, 0x1444231698d3440000, 0x1b109d1298d3440000, 0x12e05ca298d3440000, 0x251632298d3440000, 0x2505d8298d3440000, 0x13015a2298d3440000, 0x12c00a6298d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x141622a218d3440000, 0x17531a0218d3440000, 0x2ab032218d3440000, 0x1a972a0218d3440000, 0x1a8283a218d3440000, 0x1682846218d3440000, 0x1a9b1a0218d3440000, 0x1b1a83a218d3440000, 0x1a9c83a218d3440000, 0x18a173a218d3440000, 0x2a1632218d3440000, 0x2941ea218d3440000, 0x146a0b0a18d3440000, 0x145a230a18d3440000, 0x18535d0a18d3440000, 0x18511a2218d3440000, 0x1454446218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x1411435218d3440000, 0x155c2b1218d3440000, 0x1452107218d3440000, 0x1442c2a218d3440000, 0x165a1a2218d3440000, 0x1688506218d3440000, 0x25a2a2218d3440000, 0x1a142ba218d3440000, 0x1459430a18d3440000, 0x16cc430a18d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 146], checked_leaf (checkRow_sound (codes := [0x140a235098d3440000, 0x168d9a1098d3440000, 0x1757428098d3440000, 0x1450847098d3440000, 0x18562a8098d3440000, 0x174702a098d3440000, 0x1756858098d3440000, 0x1688846098d3440000, 0x1acb1a0098d3440000, 0x1b4a83a098d3440000, 0x1a815a1098d3440000, 0x1ad5431098d3440000, 0x106a1c0898d3440000, 0x160a188898d3440000, 0x16cc230898d3440000, 0x1355630098d3440000, 0x1458846098d3440000, 0x2542b1098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 148], checked_leaf (checkRow_sound (codes := [0x1456254098d3440000, 0x1a87721098d3440000, 0x19532b0218d3440000, 0x150b446098d3440000, 0x1ad7428098d3440000, 0x1ad7620098d3440000, 0x1b5684a098d3440000, 0x16cc846098d3440000, 0x1a1b1a0298d3440000, 0x1acc83a098d3440000, 0x176a1a1098d3440000, 0x1b055d1098d3440000, 0x1aab431098d3440000, 0x1052330a18d3440000, 0x16cc230898d3440000, 0x1aa31d0218d3440000, 0x105a426218d3440000, 0x1b052ba098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x2ea631298d3440000, 0x285033298d3440000, 0x31ad08298d3440000, 0x1a2a630298d3440000, 0x2e3541298d3440000, 0x2c2e21698d3440000, 0x2c5032298d3440000, 0x35a538298d3440000, 0x1b40531698d3440000, 0x358546298d3440000, 0x263538298d3440000, 0x1a11931698d3440000, 0x25a222298d3440000, 0x1b10ab1298d3440000, 0x26463a298d3440000, 0x251632298d3440000, 0x2506b8298d3440000, 0x34c63a298d3440000, 0x254431298d3440000, 0x1b02a3a298d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 265], checked_children (n := 0) [row423, row424, row425, row426, row427, row428, row429, row430, row431] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 131], checked_leaf (checkRow_sound (codes := [0x18560d8118d3440000, 0x1a1b630118d3440000, 0x22a60a198d3440000, 0x1a1aac0198d3440000, 0x1a1b431118d3440000, 0x1663431118d3440000, 0x172a0d1198d3440000, 0x1422289598d3440000, 0x131a84a198d3440000, 0x21aa88198d3440000, 0x1aac1d1098d3440000, 0x142a0c1598d3440000, 0x182163a098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 133], checked_leaf (checkRow_sound (codes := [0x1a1b620198d3440000, 0x26a62a198d3440000, 0x160a842198d3440000, 0x1a1b421198d3440000, 0x1663421198d3440000, 0x172a0b1298d3440000, 0x16c5403198d3440000, 0x131a83a218d3440000, 0x24aa82198d3440000, 0x1a5284a198d3440000, 0x2c3440998d3440000, 0x144a0c0998d3440000, 0x182161a198d3440000, 0x2c444a198d3440000, 0x145501a198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 134], checked_leaf (checkRow_sound (codes := [0x18506a8198d3440000, 0x1755610198d3440000, 0x1a55610198d3440000, 0x2c5602198d3440000, 0x22a291198d3440000, 0x1462029598d3440000, 0x1444053198d3440000, 0x1b2a291198d3440000, 0x1704053198d3440000, 0x1a85691198d3440000, 0x10522c0998d3440000, 0x1602058998d3440000, 0x135054a198d3440000, 0x20a551198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x18560aa218d3440000, 0x1a1b5a0218d3440000, 0x22a43a218d3440000, 0x1a1aab0218d3440000, 0x160a832218d3440000, 0x160c816218d3440000, 0x1a1aab0218d3440000, 0x1b1a83a218d3440000, 0x174a832218d3440000, 0x16222ba218d3440000, 0x2a14ba218d3440000, 0x2c41d2218d3440000, 0x2c3430a18d3440000, 0x144a0b0a18d3440000, 0x1ac21d0a18d3440000, 0x182159a218d3440000, 0x184a426218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 138], checked_leaf (checkRow_sound (codes := [0x1a1a1a1298d3440000, 0x1720e1a298d3440000, 0x17206b1298d3440000, 0x2a22b8298d3440000, 0x2c42b2298d3440000, 0x2546c6298d3440000, 0x131423a298d3440000, 0x215438298d3440000, 0x245432298d3440000, 0x222231698d3440000, 0x1420631698d3440000, 0x1444f41698d3440000, 0x1a03a3a298d3440000, 0x1440630a98d3440000, 0x342f4a298d3440000, 0x1aa8191698d3440000, 0x2546c6298d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x18562a8098d3440000, 0x22b03a098d3440000, 0x2caac6098d3440000, 0x1a1a1a1298d3440000, 0x172a2b1098d3440000, 0x1444287098d3440000, 0x1a5283a218d3440000, 0x142a231498d3440000, 0x1a855d1098d3440000, 0x144a230898d3440000, 0x145503a098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x173c2a8098d3440000, 0x1a5b1a0098d3440000, 0x1a55630098d3440000, 0x1ac5446098d3440000, 0x1a5a1a1098d3440000, 0x166a1a1098d3440000, 0x1421439498d3440000, 0x1604047498d3440000, 0x135423a098d3440000, 0x255438098d3440000, 0x1a5423a098d3440000, 0x1b216b1098d3440000, 0x2d4ee1098d3440000, 0x2ca230898d3440000, 0x1600c58898d3440000, 0x2c423a098d3440000, 0x184a146098d3440000, 0x20ad51098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 148], checked_leaf (checkRow_sound (codes := [0x1ab062a218d3440000, 0x173501a218d3440000, 0x2b5602218d3440000, 0x16e40c6218d3440000, 0x18da1a1218d3440000, 0x171a1a1218d3440000, 0x16aa033218d3440000, 0x1421417218d3440000, 0x10dc1aa218d3440000, 0x255432218d3440000, 0x16640ba218d3440000, 0x151163a218d3440000, 0x2a0ec2218d3440000, 0x1620f1a218d3440000, 0x29a230a18d3440000, 0x2a223a218d3440000, 0x1852146218d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x356728298d3440000, 0x22303a298d3440000, 0x310839698d3440000, 0x2c6a02298d3440000, 0x2ca8c6298d3440000, 0x31d1aa298d3440000, 0x32043b298d3440000, 0x2a3438298d3440000, 0x2c5432298d3440000, 0x2546c6298d3440000, 0x21a838298d3440000, 0x24a832298d3440000, 0x262a31698d3440000, 0x2a063a298d3440000, 0x2c41c2298d3440000, 0x2e5591298d3440000, 0x2c060aa98d3440000, 0x253408a98d3440000, 0x2850b1698d3440000, 0x20a5a1298d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 268], checked_children (n := 0) [row413, row414, row415, row416, row417, row418, row419, row420, row421] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 131], checked_leaf (checkRow_sound (codes := [0x169c2b1118d3440000, 0x35a6e8118d3440000, 0x21560a198d3440000, 0x2ea558198d3440000, 0x25a6b1118d3440000, 0x16e4431298d3440000, 0x144a033118d3440000, 0x1a4a50a198d3440000, 0x146a451118d3440000, 0x1444043598d3440000, 0x145c508198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 133], checked_leaf (checkRow_sound (codes := [0x160a444198d3440000, 0x169c2a1198d3440000, 0x22a651598d3440000, 0x1a1a22a198d3440000, 0x25a6a1198d3440000, 0x16e4451198d3440000, 0x144a023198d3440000, 0x164390a198d3440000, 0x144a440998d3440000, 0x1688042998d3440000, 0x1452a0a198d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 134], checked_leaf (checkRow_sound (codes := [0x160a234098d3440000, 0x22b2b1498d3440000, 0x35b728098d3440000, 0x2eaab8098d3440000, 0x1a82ad1198d3440000, 0x160808a998d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 137], checked_leaf (checkRow_sound (codes := [0x160a434218d3440000, 0x11d58a218d3440000, 0x1650506218d3440000, 0x181ac2a218d3440000, 0x21543a218d3440000, 0x2c3556218d3440000, 0x2942ba218d3440000, 0x2c56b2218d3440000, 0x144a430a18d3440000, 0x1688032a18d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 138], checked_leaf (checkRow_sound (codes := [0x160a234098d3440000, 0x16e15a1098d3440000, 0x1650846098d3440000, 0x25b5a1098d3440000, 0x17541d1098d3440000, 0x16c0807098d3440000, 0x1a4a83a098d3440000, 0x146a2a1098d3440000, 0x144a230898d3440000, 0x160818a898d3440000, 0x145c838098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 140], checked_leaf (checkRow_sound (codes := [0x357728098d3440000, 0x22b03a098d3440000, 0x2caac6098d3440000, 0x2535a1298d3440000, 0x16ea1a1098d3440000, 0x1444287098d3440000, 0x164c83a098d3440000, 0x145c2a1098d3440000, 0x1a855d1098d3440000, 0x144a230898d3440000, 0x145503a098d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 146], checked_leaf (checkRow_sound (codes := [0x263634298d3440000, 0x2232b1698d3440000, 0x262ac6298d3440000, 0x353728298d3440000, 0x2e2ab8298d3440000, 0x2c2ac6298d3440000, 0x2535a1298d3440000, 0x2cd5a2298d3440000, 0x34a8d6298d3440000, 0x1a4283a298d3440000, 0x1a4283c298d3440000, 0x2c5632298d3440000, 0x1a829d1298d3440000, 0x359632298d3440000, 0x2585d0a98d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 148], checked_leaf (checkRow_sound (codes := [0x1452234218d3440000, 0x150303a218d3440000, 0x1682846218d3440000, 0x18d622a218d3440000, 0x1b5283a218d3440000, 0x29aac6218d3440000, 0x2d35a1218d3440000, 0x14501a3218d3440000, 0x1684087218d3440000, 0x1a5283a218d3440000, 0x161c83a218d3440000, 0x2ab632218d3440000, 0x16141ea218d3440000, 0x1680232a18d3440000, 0x25a5d0a18d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x25c634298d3440000, 0x31518a298d3440000, 0x22a631698d3440000, 0x26a546298d3440000, 0x35a728298d3440000, 0x21503a298d3440000, 0x2ea538298d3440000, 0x2c3546298d3440000, 0x25a5a1298d3440000, 0x3445ea298d3440000, 0x2cd5a2298d3440000, 0x34aa96298d3440000, 0x2ea538298d3440000, 0x243931698d3440000, 0x29423a298d3440000, 0x2c5632298d3440000, 0x1a82ab1298d3440000, 0x2c063a298d3440000, 0x359632298d3440000, 0x2594b0a98d3440000, 0x2c0531698d3440000, 0x282a31698d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290, 273], checked_children (n := 0) [row403, row404, row405, row406, row407, row408, row409, row410, row411] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 290], checked_children (n := 1) [row402, row412, row422, row432, row442, row443, row444, row448, row452, row454, row456, row458, row459, row460] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 262, 133], checked_leaf (checkRow_sound (codes := [0x125d290194d3440000, 0x134a6500b4d3440000, 0x105a0c8194d3440000, 0x17486500b4d3440000, 0x1749610194d3440000, 0x105a0c80b4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 262], checked_children (n := 0) [row400] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0x126a0ca194d3440000, 0x126aec0094d3440000, 0x16e80d8194d3440000, 0x18516c8094d3440000, 0x1a58e50094d3440000, 0x1749438094d3440000, 0x175a218194d3440000, 0x1b5a0c8194d3440000, 0x14cd20a194d3440000, 0x1a81658094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0x175c218194d3440000, 0x126b610194d3440000, 0x1251442194d3440000, 0x1a59290194d3440000, 0x1ac9418194d3440000, 0x165a242194d3440000, 0x1a594c0194d3440000, 0x18c9458194d3440000, 0x1849602194d3440000, 0x134a21a194d3440000, 0x1819ad8194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x126a0ba214d3440000, 0x126ae90214d3440000, 0x126a0ba214d3440000, 0x1250e82214d3440000, 0x5a0bb214d3440000, 0xdd6b1214d3440000, 0x105a283214d3440000, 0x1a58e90214d3440000, 0x18d983a214d3440000, 0x1b5a298214d3440000, 0x358283614d3440000, 0x26d29a214d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266, 261], checked_leaf (checkRow_sound (codes := [0x3d26a0ca194d3440000, 0x32651acc194d3440000, 0x3d6e80d8194d3440000, 0x3b851618194d3440000, 0x338db250194d3440000, 0x334ed448194d3440000, 0x3b75a218194d3440000, 0x3db5a0c8194d3440000, 0x334cd20a194d3440000, 0x33a81658194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 266], checked_children (n := 0) [row395, row396, row397, row398] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 268, 134], checked_leaf (checkRow_sound (codes := [0x18580d8194d3440000, 0x12ea608194d3440000, 0x1a4aa50192d3440000, 0x1a4aac0192d3440000, 0x174b4c0194d3440000, 0x1021658192d3440000, 0x2e86d8194d3440000, 0x16e14c8194d3440000, 0x12ea458194d3440000, 0x1858a88192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0x180363a214d3440000, 0x1a2b2b0212d3440000, 0x12ea438214d3440000, 0x1a6b0b0214d3440000, 0x1b505d8214d3440000, 0x166843a214d3440000, 0x16d3838214d3440000, 0x2d3a0a214d3440000, 0x16e7481214d3440000, 0x146058b214d3440000, 0x12aba81212d3440000, 0x1856a88212d3440000, 0x1a2b431212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 268], checked_children (n := 0) [row392, row393] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 133], checked_leaf (checkRow_sound (codes := [0x1288e6a094d3440000, 0x1748e50094d3440000, 0x18116c8194d3440000, 0x105a238094d3440000, 0x1b0a2c8094d3440000, 0x166b210194d3440000, 0x1751618194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 134], checked_leaf (checkRow_sound (codes := [0x128931a194d3440000, 0x166b418194d3440000, 0x105a298194d3440000, 0x1749290194d3440000, 0x1ac9290194d3440000, 0x1ac9282194d3440000, 0x105a218194d3440000, 0x1a982d8194d3440000, 0x16c9418194d3440000, 0x184b042194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 137], checked_leaf (checkRow_sound (codes := [0x12e8e50094d3440000, 0x166ae88094d3440000, 0x105ac58094d3440000, 0x1748e0a094d3440000, 0x1ac8e50094d3440000, 0x166b230094d3440000, 0x1b5b288094d3440000, 0x16c9438094d3440000, 0x1b5a2c8094d3440000, 0x1751638094d3440000, 0x105c258094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 138], checked_leaf (checkRow_sound (codes := [0x128731a214d3440000, 0x12e701a214d3440000, 0x181163a214d3440000, 0x105a198214d3440000, 0x1a1a1ca214d3440000, 0x166b0b0214d3440000, 0x12eb01a214d3440000, 0x1acb052214d3440000, 0x5a19b214d3440000, 0x30a1c3614d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 140], checked_leaf (checkRow_sound (codes := [0x1747858094d3440000, 0x134b630094d3440000, 0x1647740094d3440000, 0x180b638094d3440000, 0x12dd038094d3440000, 0x1ac15d8094d3440000, 0x166903a094d3440000, 0x24b708094d3440000, 0x12ea1d8094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 145], checked_leaf (checkRow_sound (codes := [0x2c8e91614d3440000, 0x1608e82214d3440000, 0x349a9a214d3440000, 0x26d29a214d3440000, 0x1669682214d3440000, 0x1b5a298214d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 261], checked_leaf (checkRow_sound (codes := [0x3da8d21a194d3440000, 0x3371b250194d3440000, 0x338116c8194d3440000, 0x3329ba08194d3440000, 0x33b0a2c8194d3440000, 0x3b66b210194d3440000, 0x3b751618194d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274, 268], checked_leaf (checkRow_sound (codes := [0x5744621a214d3440000, 0x47457a98214d3440000, 0x276e6a1021ad3440000, 0x4780d61a214d3440000, 0x67441598214d3440000, 0x3234d44a214d3440000, 0x67b4b01a214d3440000, 0x3234b30a214d3440000, 0x676ca198214d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 274], checked_children (n := 0) [row383, row384, row385, row386, row387, row388, row389, row390] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276, 134], checked_leaf (checkRow_sound (codes := [0x1adc0c8194d3440000, 0xb59ac0192d3440000, 0x1acb418194d3440000, 0x176a0c8194d3440000, 0x1758ac0192d3440000, 0x1acaa88192d3440000, 0x1aa9ac0192d3440000, 0x1a2c2d8192d3440000, 0x1ad9610194d3440000, 0x176a218194d3440000, 0x1a58ac0192d3440000, 0x144d428192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276, 138], checked_leaf (checkRow_sound (codes := [0x1adc238094d3440000, 0x1357660094d3440000, 0x1a8b638094d3440000, 0x1ad9630094d3440000, 0x176a238094d3440000, 0x176a238094d3440000, 0x166903a094d3440000, 0x174d708094d3440000, 0x1ac7ac0094d3440000, 0x1a4a1d8094d3440000, 0x16662cc094d3440000, 0x184d5d8094d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276, 140], checked_leaf (checkRow_sound (codes := [0x1ac701a214d3440000, 0x15cd488214d3440000, 0x1756a88212d3440000, 0x14cd438214d3440000, 0x1753838214d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a86b51212d3440000, 0x2d7a98214d3440000, 0x1756ac0212d3440000, 0x2d6b58212d3440000, 0x2d3ab1214d3440000, 0x32a1d1212d3440000, 0x2abab1212d3440000, 0x1ad3630214d3440000, 0x1a53a0a214d3440000, 0x2ab841a12d3440000, 0x1a2b061612d3440000, 0x1a2b630212d3440000, 0x182a1d8212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 276], checked_children (n := 0) [row378, row379, row380, row381] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 133], checked_leaf (checkRow_sound (codes := [0x131ae102c4d3440000, 0x175a2111c4d3440000, 0x1742e500c4d3440000, 0x165a2121c4d3440000, 0x165c4111c4d3440000, 0x25a4310c4d3440000, 0x16e44111cad3440000, 0x144a0131c4d3440000, 0x1a5a6c00c4d3440000, 0x184a2121c4d3440000, 0x13406ea0c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 134], checked_leaf (checkRow_sound (codes := [0x131b0d01c4d3440000, 0x16830521c4d3440000, 0x18db4181c4d3440000, 0x17432901c4d3440000, 0x16e28181cad3440000, 0x16034421c4d3440000, 0x25a4111c4d3440000, 0x145a0831c4d3440000, 0x1b5a4111c4d3440000, 0x184a4421c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 137], checked_leaf (checkRow_sound (codes := [0x131ae500c4d3440000, 0x175a2310c4d3440000, 0x1682e022c4d3440000, 0x18dae880c4d3440000, 0x1742e102c4d3440000, 0x165a2320c4d3440000, 0x16e2d080cad3440000, 0x1a5a690244d3440000, 0x16636880c4d3440000, 0x1b5a4310c4d3440000, 0x146a4112c4d3440000, 0x146a0132c4d3440000, 0x184a2320c4d3440000, 0x13406ba0c4d3440000, 0x144c28a644d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 138], checked_leaf (checkRow_sound (codes := [0x1857a910c4d3440000, 0x168d2910c4d3440000, 0x16870520c4d3440000, 0x25b4b10c4d3440000, 0x16015910c4d3440000, 0x1a5b4b00c4d3440000, 0x145a1830c4d3440000, 0x1a5b6100c4d3440000, 0x2cb2820c4d3440000, 0x2eba980c4d3440000, 0x18815d10c4d3440000, 0x1b5b4810c4d3440000, 0x1a0161a0c4d3440000, 0x29d44c0c4d3440000, 0x144b81a0c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 140], checked_leaf (checkRow_sound (codes := [0x18560d80c4d3440000, 0x1717290244d3440000, 0x2cd482244d3440000, 0x16978580c4d3440000, 0x1a1b4310c4d3440000, 0x16634310c4d3440000, 0x16ea0b10c4d3440000, 0x14505832c4d3440000, 0x18d32b0244d3440000, 0x161b4680c4d3440000, 0x1b2a1d10c2d3440000, 0x145c0d10c4d3440000, 0x18510b2244d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 145], checked_leaf (checkRow_sound (codes := [0x169c2b10c4d3440000, 0x181ac580c4d3440000, 0x165a0b2244d3440000, 0x1602e82244d3440000, 0x25a6b10c4d3440000, 0x175a4310c4d3440000, 0x144a0330c4d3440000, 0x1663682244d3440000, 0x146a4510c4d3440000, 0x144c0434c4d3440000, 0x146a60a0c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 146], checked_leaf (checkRow_sound (codes := [0x13570d00c4d3440000, 0x17574180c4d3440000, 0x18562980c4d3440000, 0x17472900c4d3440000, 0x17574180c4d3440000, 0x16074420c4d3440000, 0x1a1b4310c4d3440000, 0x25a1910c4d3440000, 0x141c1894c4d3440000, 0x1b4b4110c4d3440000, 0x126b4b00c4d3440000, 0x166b4180c4d3440000, 0x1a5b4420c4d3440000, 0x1a815910c4d3440000, 0x1b5b4110c4d3440000, 0x134171a0c4d3440000, 0x184a1c20c4d3440000, 0x34a3114c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 148], checked_leaf (checkRow_sound (codes := [0x18d70d0244d3440000, 0x1ad74180c4d3440000, 0x1717290244d3440000, 0x1697062244d3440000, 0x16e20b1244d3440000, 0x2d2191244d3440000, 0x162c2314c2d3440000, 0x1ad36300c4d3440000, 0x171b062244d3440000, 0x180a5d10c4d3440000, 0x162c2614c2d3440000, 0x130371a244d3440000, 0x18521c2244d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 161], checked_leaf (checkRow_sound (codes := [0x6503b2c2d3440000, 0x5cd096c2d3440000, 0x29ce616c2d3440000, 0x215a0a2c2d3440000, 0x31c1096c2d3440000, 0x21cd416c2d3440000, 0x29d631ac2d3440000, 0x215a3a2c2d3440000, 0x295a882c2d3440000, 0x215a3a2c2d3440000, 0x21d5082c2d3440000, 0x21d54c2c2d3440000, 0x21426a2c2d3440000, 0x215a6a2c2d3440000, 0x2c19416c2d3440000, 0x26190b2c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 261], checked_leaf (checkRow_sound (codes := [0x1731ae102c4d3440001, 0x1d75a2111c4d3440000, 0x57742e500c4d3440000, 0x3d65a2121c4d3440000, 0x3b65c4111c4d3440000, 0x6625a4310c4d3440000, 0x356e44111cad3440000, 0x3b44a0131c4d3440000, 0x67a5a6c00c4d3440000, 0x3b84a2121c4d3440000, 0x673406ea0c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290, 273], checked_leaf (checkRow_sound (codes := [0x39691ab10c4d3440000, 0x6635a6e80c4d3440000, 0x1da1a23a0c4d3440000, 0x662ea7580c4d3440000, 0x3c25a6b10c4d3440000, 0x39a5a6b00c4d3440000, 0x3b44a0330c4d3440000, 0x67b4a60a0c4d3440000, 0x67b5a6810c4d3440000, 0x6746a0530c4d3440000, 0x6744a70a0c4d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515, 290], checked_children (n := 0) [row366, row367, row368, row369, row370, row371, row372, row373, row374, row375, row376] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 515], checked_children (n := 1) [row365, row377, row382, row391, row394, row399] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 261, 131], checked_leaf (checkRow_sound (codes := [0x12c9710132d3440000, 0x12e121a132d3440000, 0x105a0c8132d3440000, 0x144d21a132d3440000, 0x1a5b210132d3440000, 0x135b848132d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 261], checked_children (n := 0) [row362] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 265, 131], checked_leaf (checkRow_sound (codes := [0x16cd630112d3440000, 0x1951358192d3440000, 0x1541688192d3440000, 0x185b058112d3440000, 0x1ac9438112d3440000, 0x1acb230112d3440000, 0x34b14a192d3440000, 0x1ac56c0192d3440000, 0x16e5448192d3440000, 0x1a89458112d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 265, 133], checked_leaf (checkRow_sound (codes := [0x1351054192d3440000, 0x12c9aa0192d3440000, 0x17512a8192d3440000, 0x1ae114a192d3440000, 0x1a2b2c0192d3440000, 0x1ac9428192d3440000, 0x1acb220192d3440000, 0x1b4b508192d3440000, 0x1a89508192d3440000, 0x16512c0992d3440000, 0x1459600992d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 265], checked_children (n := 0) [row359, row360] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266, 131], checked_leaf (checkRow_sound (codes := [0x16eb0b0142d3440000, 0x19518d81c2d3440000, 0x19514181c2d3440000, 0x105d0ba142d3440000, 0x105c2b8142d3440000, 0x1b542d81c2d3440000, 0x1a552901c2d3440000, 0x16e54181c2d3440000, 0x185aa881c2d3440000, 0x17452901c2d3440000, 0x1661aa11c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266, 133], checked_leaf (checkRow_sound (codes := [0x13502941c2d3440000, 0x16eb0a01c2d3440000, 0x19518b82c2d3440000, 0x1a2b0d01c2d3440000, 0x1a2b6101c2d3440000, 0x105d0aa1c2d3440000, 0x105c2a81c2d3440000, 0x1b4a81a1c2d3440000, 0x1a0a84a1c2d3440000, 0x184b0809c2d3440000, 0x16514189c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266, 137], checked_leaf (checkRow_sound (codes := [0x13502b40c2d3440000, 0x16eb1a00c2d3440000, 0x1951ab80c2d3440000, 0x1ae0a3a0c2d3440000, 0x19514380c2d3440000, 0x1a2b6300c2d3440000, 0x1b556300c2d3440000, 0x16e54380c2d3440000, 0x180cac14c2d3440000, 0x1b40ac14c2d3440000, 0x16516308c2d3440000, 0x16514388c2d3440000, 0x12c140a8c2d3440000, 0x1a842b80c2d3440000, 0x1b0aad80c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266, 261], checked_leaf (checkRow_sound (codes := [0x393502941c2d3440000, 0x572cb8a01c2d3440006, 0x3d7514a81c2d3440000, 0x35a2b0d01c2d3440000, 0x35a2b6101c2d3440000, 0x3b05d0aa1c2d3440000, 0x3305c2a81c2d3440000, 0x35b4a81a1c2d3440000, 0x33a0a84a1c2d3440000, 0x3b84b0809c2d3440000, 0x3b6514189c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 266], checked_children (n := 0) [row354, row355, row356, row357] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268, 131], checked_leaf (checkRow_sound (codes := [0x184a21a142d3440000, 0x14414b8142d3440000, 0x146b8b8142d3440000, 0x1ad8a101c2d3440000, 0x146b4b8142d3440000, 0x14612ba142d3440000, 0x1b212ca1c2d3440000, 0x16cd610142d3440000, 0x1acc298142d3440000, 0x2ab2911c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268, 133], checked_leaf (checkRow_sound (codes := [0x14414a81c2d3440000, 0x146b8a81c2d3440000, 0x1a8a8d81c2d3440000, 0x1a8a8181c2d3440000, 0x146b4a81c2d3440000, 0x14612aa1c2d3440000, 0x1b542981c2d3440000, 0x1a842d81c2d3440000, 0x14514189c2d3440000, 0x145b0109c2d3440000, 0x14552911c2d3440000, 0x14597211c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268, 137], checked_leaf (checkRow_sound (codes := [0x184a22a0c2d3440000, 0x14415a80c2d3440000, 0x146b9a80c2d3440000, 0x2eaa0c0c2d3440000, 0x1ad8a300c2d3440000, 0x1a8a8380c2d3440000, 0x1aab6300c2d3440000, 0x1acc2a80c2d3440000, 0x2d584a0c2d3440000, 0x1b542d80c2d3440000, 0x14514388c2d3440000, 0x145b0308c2d3440000, 0x14512c08c2d3440000, 0x2ab2b10c2d3440000, 0x1455ae10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268, 138], checked_leaf (checkRow_sound (codes := [0x146a5a82c2d3440000, 0x14611aa2c2d3440000, 0x1b540b82c2d3440000, 0x1b2123a2c2d3440000, 0x1a842b82c2d3440000, 0x618a96c2d3440000, 0x418a96c2d3440000, 0x1405a116c2d3440000, 0x14058196c2d3440000, 0x2814b8ac2d3440000, 0x2810baac2d3440000, 0x1451210ac2d3440000, 0x2a94b12c2d3440000, 0x1455b112c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 268], checked_children (n := 0) [row349, row350, row351, row352] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 131], checked_leaf (checkRow_sound (codes := [0x175a238112d3440000, 0x186b058112d3440000, 0x105a238112d3440000, 0x1a8b108192d3440000, 0x1a5b230112d3440000, 0x1b542c8192d3440000, 0x1a5b140192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 133], checked_leaf (checkRow_sound (codes := [0x1641444192d3440000, 0x125d620192d3440000, 0x1aa96c0192d3440000, 0x12aa288192d3440000, 0x105a228192d3440000, 0x1a89558192d3440000, 0x1a5b220192d3440000, 0x1b58858192d3440000, 0x184b200992d3440000, 0x1650858192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 137], checked_leaf (checkRow_sound (codes := [0x1641434212d3440000, 0x125d5a0212d3440000, 0x1aa96b0212d3440000, 0x186b02a212d3440000, 0x105a1a8212d3440000, 0x1a0b13a212d3440000, 0x1b542b8212d3440000, 0x36aa0a212d3440000, 0x1a0a038a12d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 138], checked_leaf (checkRow_sound (codes := [0x1ad00b4242d3440000, 0x16ea5a0242d3440000, 0x1a2b2b0212d3440000, 0x105d1aa212d3440000, 0x1b4a83a212d3440000, 0x1a550b0252d3440000, 0x1360ad1212d3440000, 0x184b030a12d3440000, 0x1acb440a12d3440000, 0x17452b0212d3440000, 0x1b08aca212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 140], checked_leaf (checkRow_sound (codes := [0x184a0aa242d3440000, 0x14415a8212d3440000, 0x1a8aab8212d3440000, 0x146b5a8212d3440000, 0x1b542b8212d3440000, 0x16cd4a0242d3440000, 0x2d581a242d3440000, 0x1b5424a212d3440000, 0x14500bca42d3440000, 0x14552b1212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 266], checked_leaf (checkRow_sound (codes := [0x392d02b4212d3440000, 0x572e95a0212d3440006, 0x35a2b2b0212d3440000, 0x3b05d1aa212d3440000, 0x35b4a83a212d3440000, 0x55b55431212d3440000, 0x35360ad1212d3440000, 0x3b84b030a12d3440000, 0x67acb440a12d3440000, 0x557452b0212d3440000, 0x35b08aca212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273, 268], checked_leaf (checkRow_sound (codes := [0x6785832a212d3440000, 0x3d4415a8212d3440000, 0x2da8aab8212d3440000, 0x3946b5a8212d3440000, 0x35b542b8212d3440000, 0x45b212ba212d3440000, 0x34365458212d3440000, 0x35b5424a212d3440000, 0x3b85b030a12d3440000, 0x354552b1212d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 273], checked_children (n := 0) [row341, row342, row343, row344, row345, row346, row347] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 131], checked_leaf (checkRow_sound (codes := [0x15514e11c2d3440000, 0x150b6111c2d3440000, 0x34b0ea142d3440000, 0x1acb0b0142d3440000, 0x34aa1a1c2d3440000, 0x26aa1a1c2d3440000, 0x2e54415c2d3440000, 0x17458415c2d3440000, 0x16e54111c2d3440000, 0x18554581c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 133], checked_leaf (checkRow_sound (codes := [0x2d10d51c2d3440000, 0x15514b1a42d3440000, 0x172b4c01c2d3440000, 0x2ab6111c2d3440000, 0x1acb0a01c2d3440000, 0x26a8ca1c2d3440000, 0x2e5431642d3440000, 0x1b50a911c2d3440000, 0x14594109c2d3440000, 0x1a5032a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 137], checked_leaf (checkRow_sound (codes := [0x2d10852c2d3440000, 0x15517310c2d3440000, 0x172b4b0242d3440000, 0x150b6310c2d3440000, 0x34b0aa342d3440000, 0x1acb1a00c2d3440000, 0x26a88a242d3440000, 0x34aa3a0c2d3440000, 0x16e54310c2d3440000, 0x1760a91642d3440000, 0x14594308c2d3440000, 0x14582c08c2d3440000, 0x1b08aca0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 138], checked_leaf (checkRow_sound (codes := [0x14084352c2d3440000, 0x10073b2c2d3440000, 0x172a6302c2d3440000, 0x150b0b12c2d3440000, 0x146423a2c2d3440000, 0x1b508b12c2d3440000, 0x16e43312c2d3440000, 0x640bb2c2d3440000, 0x17608c16c2d3440000, 0x2880baac2d3440000, 0x1458210ac2d3440000, 0x174c210ac2d3440000, 0x1a840396c2d3440000, 0x1b08a1a2c2d3440000, 0x1b0aa982c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 140], checked_leaf (checkRow_sound (codes := [0x17680aa242d3440000, 0x1ad85a0242d3440000, 0x1b540ba242d3440000, 0x1ad50b0242d3440000, 0x14615aa242d3440000, 0x1a858ba242d3440000, 0x1b2163a242d3440000, 0x1b214ba242d3440000, 0x2d431a242d3440000, 0x1b5421a242d3440000, 0x145a0b0a42d3440000, 0x1451610a42d3440000, 0x1ae193a242d3440000, 0x1b0561a242d3440000, 0x145c14a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 145], checked_leaf (checkRow_sound (codes := [0x2d12850c2d3440000, 0x1aab6300c2d3440000, 0x2ab6310c2d3440000, 0x34b32a0c2d3440000, 0x1a0aa3a0c2d3440000, 0x26aa3a0c2d3440000, 0x1b50ab10c2d3440000, 0x1760ac14c2d3440000, 0x1b08ac14c2d3440000, 0x20d44a8c2d3440000, 0x1b0aad80c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 261], checked_leaf (checkRow_sound (codes := [0x3c2d10d51c2d3440000, 0x397514a11c2d3440000, 0x3572b4c01c2d3440000, 0x342ab6111c2d3440000, 0x3bacb0a01c2d3440000, 0x2c26a8ca1c2d3440000, 0x3235d4211c2d3440000, 0x35b50a911c2d3440000, 0x394594109c2d3440000, 0x23a5032a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274, 265], checked_leaf (checkRow_sound (codes := [0x3ba8b0340c2d3440000, 0x655517310c2d3440000, 0x2986aab10c2d3440000, 0x6550b6310c2d3440000, 0x6635baa80c2d3440000, 0x3bacb1a00c2d3440000, 0x29b5883a0c2d3440000, 0x2c34aa3a0c2d3440000, 0x656e54310c2d3440000, 0x3580cad10c2d3440000, 0x394594308c2d3440000, 0x674582c08c2d3440000, 0x35b08aca0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 274], checked_children (n := 0) [row332, row333, row334, row335, row336, row337, row338, row339] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 131], checked_leaf (checkRow_sound (codes := [0x12ea630142d3440000, 0xb590d01c2d3440000, 0x1ad1291142d3440000, 0x2d8431142d3440000, 0x1acb0b0142d3440000, 0x1ad0a111c2d3440000, 0x1aa90b02c2d3440000, 0x3294511c2d3440000, 0x12dd290142d3440000, 0x132829a1c2d3440000, 0x12eaa101c2d3440000, 0x182944a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 133], checked_leaf (checkRow_sound (codes := [0x18590141c2d3440000, 0x12ea6201c2d3440000, 0x1a0b0aa1c2d3440000, 0x19590d01c2d3440000, 0x15696101c2d3440000, 0x19514181c2d3440000, 0x2d84211c2d3440000, 0x1acb0a01c2d3440000, 0x14608895c2d3440000, 0x168ca111c2d3440000, 0x1aa90d01c2d3440000, 0x2e94211c2d3440000, 0x16e42981c2d3440000, 0x1705a415c2d3440000, 0x18590809c2d3440000, 0x10594109c2d3440000, 0x1a842981c2d3440000, 0x1a81aa81c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 137], checked_leaf (checkRow_sound (codes := [0x18590340c2d3440000, 0x12ea5a0242d3440000, 0xb592b00c2d3440000, 0x19590b02c2d3440000, 0x15696300c2d3440000, 0x1ad12a10c2d3440000, 0x14095a10c2d3440000, 0x1acb1a00c2d3440000, 0x17003394c2d3440000, 0x168ca310c2d3440000, 0x12dd2a00c2d3440000, 0x13282ba0c2d3440000, 0x2558580c2d3440000, 0x1b5424a0c2d3440000, 0x1a8b4b0a42d3440000, 0x10594308c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 138], checked_leaf (checkRow_sound (codes := [0x18580b4242d3440000, 0xb586b0242d3440000, 0x19586b0242d3440000, 0x195b0b0242d3440000, 0x1aa85d0242d3440000, 0x1adc1aa242d3440000, 0x1b540ba242d3440000, 0x1b5423a242d3440000, 0x1aa94b0242d3440000, 0x1adc0aa242d3440000, 0x16043196c2d3440000, 0x1b5421a242d3440000, 0x1858430a42d3440000, 0x1a8d4b0a42d3440000, 0x1b5a210a42d3440000, 0x1aa94b0242d3440000, 0x182d63a242d3440000, 0x1b0561a242d3440000, 0x170b94a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 140], checked_leaf (checkRow_sound (codes := [0x1a894a12c2d3440000, 0x35a5a12c2d3440000, 0x18547312c2d3440000, 0x18550b12c2d3440000, 0x3005ab2c2d3440000, 0x34a1a12c2d3440000, 0x2c0bb2c2d3440000, 0x182803b2c2d3440000, 0x12e94a02c2d3440000, 0x1ae10aa2c2d3440000, 0x22c2982c2d3440000, 0x1b2121a2c2d3440000, 0x1b216982c2d3440000, 0x10080baac2d3440000, 0x104a0b0ac2d3440000, 0x102b0b16c2d3440000, 0x10599316c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 145], checked_leaf (checkRow_sound (codes := [0x160a2340c2d3440000, 0x12eb1a00c2d3440000, 0x156b6300c2d3440000, 0x19514380c2d3440000, 0x1ad13210c2d3440000, 0x2d81a10c2d3440000, 0x14608394c2d3440000, 0x1ad0a310c2d3440000, 0x1aa91d00c2d3440000, 0x16e42b80c2d3440000, 0x1ac1a2a0c2d3440000, 0x35584a0c2d3440000, 0x1b542d80c2d3440000, 0x18590308c2d3440000, 0x1a582d08c2d3440000, 0x12eaa300c2d3440000, 0x35aa880c2d3440000, 0x165c2a10c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 146], checked_leaf (checkRow_sound (codes := [0x20a6056c2d3440000, 0x1a085a16c2d3440000, 0x3047096c2d3440000, 0x1494b16c2d3440000, 0x34c62a2c2d3440000, 0x1ac85a02c2d3440000, 0x2e46882c2d3440000, 0x3498aa2c2d3440000, 0x3282b12c2d3440000, 0x640b96c2d3440000, 0x13280b16c2d3440000, 0x2640d82c2d3440000, 0x2653116c2d3440000, 0x10580b0ac2d3440000, 0x259a90ac2d3440000, 0x182823a2c2d3440000, 0x1a819382c2d3440000, 0x26401b2c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 259], checked_leaf (checkRow_sound (codes := [0x572ea630142d3440006, 0x34b590d01c2d3440001, 0x67ad1291142d3440000, 0x3c2d8431142d3440000, 0x3bacb0b0142d3440000, 0x2bad0a111c2d3440000, 0x35aa90b02c2d3440000, 0x623294511c2d3440000, 0x472dd290142d3440000, 0x6532829a1c2d3440000, 0x2b2eaa101c2d3440000, 0x6382944a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 265], checked_leaf (checkRow_sound (codes := [0x3b8590340c2d3440000, 0x572e95a00c2d3440006, 0x34b592b00c2d3440001, 0x3595d4380c2d3440000, 0x355696300c2d3440000, 0x67ad12a10c2d3440000, 0x3d4095a10c2d3440000, 0x3bacb1a00c2d3440000, 0x2bb5a8380c2d3440000, 0x2b68ca310c2d3440000, 0x55aa92b00c2d3440000, 0x653282ba0c2d3440000, 0x35a642d80c2d3440000, 0x35b5424a0c2d3440000, 0x563592808c2d3440000, 0x390594308c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276, 266], checked_leaf (checkRow_sound (codes := [0x3b6006342c2d3440000, 0x3da085aa2c2d3440000, 0x2db054b82c2d3440000, 0x359494b02c2d3440000, 0x3d46a5a12c2d3440000, 0x6372803b2c2d3440000, 0x356e40b82c2d3440000, 0x33a852b12c2d3440000, 0x6784c6216c2d3440000, 0x653280ba2c2d3440000, 0x356043196c2d3440000, 0x35605a116c2d3440000, 0x3d2894b0ac2d3440000, 0x392880baac2d3440000, 0x67a58290ac2d3440000, 0x2b2e50b02c2d3440000, 0x63aa82316c2d3440000, 0x356642912c2d3440000, 0x2345994c2c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 276], checked_children (n := 0) [row321, row322, row323, row324, row325, row326, row327, row328, row329, row330] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 131], checked_leaf (checkRow_sound (codes := [0x175a431142d3440000, 0x15096911c2d3440000, 0x1a5a291142d3440000, 0x25a431142d3440000, 0x17105511cad3440000, 0x144068314ad3440000, 0x17494b0142d3440000, 0x1b554121c8d3440000, 0x1a5b290142d3440000, 0x105a5021c8d3440000, 0x1ac95101c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 133], checked_leaf (checkRow_sound (codes := [0x16030141cad3440000, 0x175a4211c2d3440000, 0x17615621c8d3440000, 0x14a12821cad3440000, 0x25a4211c2d3440000, 0x17021035c8d3440000, 0x17494a01c2d3440000, 0x16828521c8d3440000, 0x184b0809c2d3440000, 0x12908521c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 137], checked_leaf (checkRow_sound (codes := [0x16030340cad3440000, 0x1b515a10c2d3440000, 0x15096b10c2d3440000, 0x1a2b2b00c2d3440000, 0x25baa10c2d3440000, 0x16015a10c2d3440000, 0x17519310c2d3440000, 0x1ac15310c2d3440000, 0x1a5b2a00c2d3440000, 0x1b4a84a0c2d3440000, 0x34b2808c2d3440000, 0x144c0c08cad3440000, 0x1a0b02a0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 138], checked_leaf (checkRow_sound (codes := [0x16020b424ad3440000, 0x17521a12c2d3440000, 0x15094b12c2d3440000, 0x1760b322c8d3440000, 0x17485a02c2d3440000, 0x1b554320c8d3440000, 0x16828322c8d3440000, 0x1a554b0242d3440000, 0x174285224ad3440000, 0x184a430a42d3440000, 0x144c090a4ad3440000, 0x1688082a4ad3440000, 0x105a8320c8d3440000, 0x1ac88b02c2d3440000, 0x165d8206c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 140], checked_leaf (checkRow_sound (codes := [0x1a514a12c2d3440000, 0x2521a12c2d3440000, 0x1702ab10cad3440000, 0x17008334c8d3440000, 0x174a5a0242d3440000, 0x1b2a0b22c8d3440000, 0x16842b20c8d3440000, 0x1b2b4b0242d3440000, 0x2554520c8d3440000, 0x295a5224ad3440000, 0x1848430ac2d3440000, 0x1451290a42d3440000, 0x10528322c8d3440000, 0x101aab22c8d3440000, 0x146425224ad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 145], checked_leaf (checkRow_sound (codes := [0x14094350c2d3440000, 0x175a1a10c2d3440000, 0x2ab2b10c2d3440000, 0x161c2a10cad3440000, 0x25a1a10c2d3440000, 0x1aca1310c2d3440000, 0x17495a00c2d3440000, 0x13142ba0c8d3440000, 0x1b5884a0c2d3440000, 0x184b0308c2d3440000, 0x174c2508c2d3440000, 0x1ac95300c2d3440000, 0x35910a0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 146], checked_leaf (checkRow_sound (codes := [0x16082940cad3440000, 0x150d8b14c8d3440000, 0x176081a0c8d3440000, 0x1a606a12c2d3440000, 0x1710b314c8d3440000, 0x14414230cad3440000, 0x1b540b22c8d3440000, 0x1a9885224ad3440000, 0x145c2908c8d3440000, 0x16882028cad3440000, 0x145382a0c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 148], checked_leaf (checkRow_sound (codes := [0x14422b40cad3440000, 0x16635a0242d3440000, 0x1708ab224ad3440000, 0x15094320cad3440000, 0x1ad14a1242d3440000, 0x2d21a1242d3440000, 0x141083324ad3440000, 0x140c81d4c8d3440000, 0x17285d0242d3440000, 0x1b142b22c8d3440000, 0x132b4b00c8d3440000, 0x2154522c8d3440000, 0x2c5a520cad3440000, 0x1858430a42d3440000, 0x160188a8c8d3440000, 0x1aca8b0242d3440000, 0x35aa820c8d3440000, 0x16e832064ad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289, 274], checked_leaf (checkRow_sound (codes := [0x3ba8a0b40c8d3440000, 0x2db0a8ba0c8d3440000, 0x27ae081a0c8d3440000, 0x5746d8aa0c8d3440000, 0x23a9aab00c8d3440000, 0x2da8aab20c8d3440000, 0x63b142ba0c8d3440000, 0x32252b6a0c8d3440000, 0x33a534508c8d3440000, 0x67a0a2828c8d3440000, 0x2345382a0c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 289], checked_children (n := 0) [row311, row312, row313, row314, row315, row316, row317, row318, row319] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 131], checked_leaf (checkRow_sound (codes := [0x11510e15c2d3440000, 0x150b4181c2d3440000, 0x35b4e8142d3440000, 0x1a5b0b0142d3440000, 0x35aa981c2d3440000, 0x2eaa981c2d3440000, 0x2654511c2d3440000, 0x14658095c2d3440000, 0x12654115c2d3440000, 0x184544a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 133], checked_leaf (checkRow_sound (codes := [0x160a0c41c2d3440000, 0x11510b1ac2d3440000, 0x1a2b2901c2d3440000, 0x22b2915c2d3440000, 0x1a5b0a01c2d3440000, 0x1a8881a1c2d3440000, 0x2654312c2d3440000, 0x1ac0ad11c2d3440000, 0x104b4109c2d3440000, 0x12c032a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 137], checked_leaf (checkRow_sound (codes := [0x160a0b4242d3440000, 0x11513314c2d3440000, 0x150b4380c2d3440000, 0x1a2b2b00c2d3440000, 0x35b4a8342d3440000, 0x1a5b1a00c2d3440000, 0x35aab80c2d3440000, 0x1a8883a0c2d3440000, 0x12654314c2d3440000, 0x1b50ad10c2d3440000, 0x104b4308c2d3440000, 0x16502888c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 138], checked_leaf (checkRow_sound (codes := [0x16006342c2d3440000, 0x110873a2c2d3440000, 0x150a0b82c2d3440000, 0x1a294b02c2d3440000, 0x166403b2c2d3440000, 0x16e43382c2d3440000, 0x1ac0ab12c2d3440000, 0x12640ba2c2d3440000, 0x1b50a912c2d3440000, 0x12c00baac2d3440000, 0x1650018ac2d3440000, 0x170c018ac2d3440000, 0x1ac42316c2d3440000, 0x145d9682c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 140], checked_leaf (checkRow_sound (codes := [0x18510aa242d3440000, 0x17585a0242d3440000, 0x1ad94a0242d3440000, 0x1a840ba242d3440000, 0x17615aa242d3440000, 0x32d73a242d3440000, 0x2e5b3a242d3440000, 0x1b214ba242d3440000, 0x2e431a242d3440000, 0x176431a242d3440000, 0x146a0b0a42d3440000, 0x1b5a290a42d3440000, 0x1855a3a242d3440000, 0x175196a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 145], checked_leaf (checkRow_sound (codes := [0x160a2340c2d3440000, 0x22b2b14c2d3440000, 0x35b7280c2d3440000, 0x2eaab80c2d3440000, 0x1b0aad10c2d3440000, 0x170c2888c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 146], checked_leaf (checkRow_sound (codes := [0x20a6056c2d3440000, 0x11087316c2d3440000, 0x1014b96c2d3440000, 0x2294b16c2d3440000, 0x35a7282c2d3440000, 0x1a585a02c2d3440000, 0x3554b82c2d3440000, 0x2e54b82c2d3440000, 0x2642b12c2d3440000, 0x643396c2d3440000, 0x12640b16c2d3440000, 0x1b0aa912c2d3440000, 0x104a0b0ac2d3440000, 0x20a298ac2d3440000, 0x28c298ac2d3440000, 0x184423a2c2d3440000, 0x12c013c2c2d3440000, 0x20b9512c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 148], checked_leaf (checkRow_sound (codes := [0x1450634242d3440000, 0x18585aa242d3440000, 0x19594b0242d3440000, 0x15080ba242d3440000, 0x176c0aa242d3440000, 0x1ad85a0242d3440000, 0x1b540ba242d3440000, 0x1b540ba242d3440000, 0x32a2b1242d3440000, 0x1a856b1242d3440000, 0x13214ba242d3440000, 0x25431a242d3440000, 0x166431a242d3440000, 0x105a0b0a42d3440000, 0x1a51690a42d3440000, 0x182a23a242d3440000, 0x128193a242d3440000, 0x160b96a242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 161], checked_leaf (checkRow_sound (codes := [0x2506056c2d3440000, 0x1500b96c2d3440000, 0x360b032cad3440000, 0x22b0b16c2d3440000, 0x35a7282c2d3440000, 0x35a8b82c2d3440000, 0x342a022cad3440000, 0x2ea8b82c2d3440000, 0x2e5ab82c2d3440000, 0x428332cad3440000, 0x2c28422cad3440000, 0x36aa912c2d3440000, 0x20b418ac2d3440000, 0x28d418ac2d3440000, 0x20baa12c2d3440000, 0x28d8286cad3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290, 273], checked_leaf (checkRow_sound (codes := [0x3b60a2340c2d3440000, 0x3422b2b14c2d3440000, 0x6635b7280c2d3440000, 0x2c2eaab80c2d3440000, 0x35b0aad10c2d3440000, 0x6770c2888c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518, 290], checked_children (n := 0) [row300, row301, row302, row303, row304, row305, row306, row307, row308, row309] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 518], checked_children (n := 1) [row299, row310, row320, row331, row340, row348, row353, row358, row361, row363] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 261, 131], checked_leaf (checkRow_sound (codes := [0x1758e90142d3440000, 0x1748e50112d3440000, 0x18116c8132d3440000, 0x105a238112d3440000, 0x1a842c8192d3440000, 0x171b1081d2d3440000, 0x1ac5250192d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 261], checked_children (n := 0) [row297] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 262, 133], checked_leaf (checkRow_sound (codes := [0x128b4440b2d3440000, 0x134b6200b2d3440000, 0x1a4aac00b2d3440000, 0x12d0a880b2d3440000, 0x1059a2a0b2d3440000, 0x1b588580b2d3440000, 0x105a2280b2d3440000, 0x1a88ad80b2d3440000, 0x184b0408b2d3440000, 0x16502a80b2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 262], checked_children (n := 0) [row295] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289, 131], checked_leaf (checkRow_sound (codes := [0x170ae91142d3440000, 0x25ae91142d3440000, 0x16e0d112c2d3440000, 0x14415031c2d3440000, 0x18116b8142d3440000, 0x165a0b2148d3440000, 0x160a0b2148d3440000, 0x1461691142d3440000, 0x14411035c2d3440000, 0x2e56981c2d3440000, 0x145c1181c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289, 133], checked_leaf (checkRow_sound (codes := [0x16094141c2d3440000, 0x1640d0a0c2d3440000, 0x18116a81c2d3440000, 0x160a0a21c8d3440000, 0x176010b0c2d3440000, 0x160801a9c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289, 134], checked_leaf (checkRow_sound (codes := [0x16082941c2d3440000, 0x170b4a11c2d3440000, 0x164081a1c2d3440000, 0x25b4a11c2d3440000, 0x16e08d11c2d3440000, 0x14414231c2d3440000, 0x165a0a21c8d3440000, 0x298ad21c8d3440000, 0x144a2109c2d3440000, 0x16882029c2d3440000, 0x145302a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289, 145], checked_leaf (checkRow_sound (codes := [0x2d20350c8d3440000, 0x2aa6b10c8d3440000, 0x14505070c8d3440000, 0x181af2a0c8d3440000, 0x1a0a53a0c8d3440000, 0x2535560c8d3440000, 0x14405aa0c8d3440000, 0x160a1a20c8d3440000, 0x16888160c8d3440000, 0x26a53a0c8d3440000, 0x25393a0c8d3440000, 0x2556b20c8d3440000, 0x1a5283a0c8d3440000, 0x16c00328c8d3440000, 0x2cb4b08c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289, 262], checked_leaf (checkRow_sound (codes := [0x576082941c2d3440000, 0x4770b4a11c2d3440000, 0x2764081a1c2d3440000, 0x6625b4a11c2d3440000, 0x276e08d11c2d3440000, 0x574414231c2d3440000, 0x6765a0a21c8d3440000, 0x64298ad21c8d3440000, 0x5744a2109c2d3440000, 0x576882029c2d3440000, 0x2345302a1c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 289], checked_children (n := 0) [row289, row290, row291, row292, row293] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 131], checked_leaf (checkRow_sound (codes := [0x1687a91142d3440000, 0x1757418142d3440000, 0x1856298142d3440000, 0x1747290142d3440000, 0x16e68182c2d3440000, 0x160a8421c2d3440000, 0x1a1b431142d3440000, 0x25a191142d3440000, 0x14142895c2d3440000, 0x1ac54111c2d3440000, 0x131a84a1c2d3440000, 0x21aa881c2d3440000, 0x1a5b442142d3440000, 0x1a81591142d3440000, 0x1ad54111c2d3440000, 0x1ac52901c2d3440000, 0x184a1c2142d3440000, 0x2542911c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 133], checked_leaf (checkRow_sound (codes := [0x140a2151c2d3440000, 0x1687aa10c2d3440000, 0x2d6ac10c2d3440000, 0x17472a00c2d3440000, 0x1a1b4211c2d3440000, 0x25a1a10c2d3440000, 0x1ac54310c2d3440000, 0x131a83a242d3440000, 0x1a5284a1c2d3440000, 0x184a1c08c2d3440000, 0x16cc2109c2d3440000, 0x1ac52b00c2d3440000, 0x12c01aa0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 134], checked_leaf (checkRow_sound (codes := [0x14012951c2d3440000, 0x13586a01c2d3440000, 0x175a0a81c2d3440000, 0x2d56111c2d3440000, 0x18514a81c2d3440000, 0x17494a01c2d3440000, 0x175a0a81c2d3440000, 0x160a2221c2d3440000, 0x25a0a11c2d3440000, 0x141c0295c2d3440000, 0x1a814a11c2d3440000, 0x2d2ae11c2d3440000, 0x184a2109c2d3440000, 0x160a0189c2d3440000, 0x16c00429c2d3440000, 0x184a2221c2d3440000, 0x12c011a1c2d3440000, 0x2035511c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 145], checked_leaf (checkRow_sound (codes := [0x140a0b5242d3440000, 0x2d6a91242d3440000, 0x1450817242d3440000, 0x14460aa242d3440000, 0x160a832242d3440000, 0x1688816242d3440000, 0x181d5aa242d3440000, 0x1a054ba242d3440000, 0x252ad6242d3440000, 0x25aab2242d3440000, 0x1a5283a242d3440000, 0x2654ba242d3440000, 0x2529ea242d3440000, 0x2cb4b0a42d3440000, 0x16c0182a42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 148], checked_leaf (checkRow_sound (codes := [0x1aba214242d3440000, 0xabd08a242d3440000, 0x173581a242d3440000, 0x1959416242d3440000, 0x173c0aa242d3440000, 0x14bd02a242d3440000, 0x1ab9422242d3440000, 0x1a95446242d3440000, 0x18da1a1242d3440000, 0x2d0ca1242d3440000, 0x1aaa0b1242d3440000, 0x1814287242d3440000, 0x10dc1aa242d3440000, 0x165b822242d3440000, 0x166581a242d3440000, 0x12d0caa242d3440000, 0x26d4aa242d3440000, 0x214f4a2c2d3440000, 0x1850e10a42d3440000, 0x165c290a42d3440000, 0x1a00e82a42d3440000, 0x1aa85d0242d3440000, 0x1850e22242d3440000, 0x1280d1a242d3440000, 0x1464216242d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 161], checked_leaf (checkRow_sound (codes := [0x2dd0b42c2d3440000, 0x3568882c2d3440000, 0x2d6a112c2d3440000, 0x2eaa162c2d3440000, 0x2c70a16c2d3440000, 0x3568e82c2d3440000, 0x25ca322c2d3440000, 0x358a162c2d3440000, 0x34d0aa2c2d3440000, 0x2954382c2d3440000, 0x2650ba2c2d3440000, 0x252ac62c2d3440000, 0x21a8382c2d3440000, 0x25aa322c2d3440000, 0x368a116c2d3440000, 0x2650ba2c2d3440000, 0x2d29e12c2d3440000, 0x2515982c2d3440000, 0x2cb0b0ac2d3440000, 0x34b5c22c2d3440000, 0x2540b12c2d3440000, 0x2035a12c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 261], checked_leaf (checkRow_sound (codes := [0x3b40a2151c2d3440000, 0x67687aa10c2d3440000, 0x262d6ac10c2d3440000, 0x57a576200c2d3440000, 0x33a1b4211c2d3440000, 0x6625a1a10c2d3440000, 0x55ac54310c2d3440000, 0x3321b82a1c2d3440000, 0x23a5284a1c2d3440000, 0x5784a1c08c2d3440000, 0x3b6cc2109c2d3440000, 0x55a556300c2d3440000, 0x272c01aa0c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 273], checked_leaf (checkRow_sound (codes := [0x3980a0b52c2d3440000, 0x26356b112c2d3440000, 0x298508172c2d3440000, 0x578560a82c2d3440000, 0x57a870222c2d3440000, 0x29a888162c2d3440000, 0x338101ab2c2d3440000, 0x67b000ab2c2d3440000, 0x53a828072c2d3440000, 0x29a008336c2d3440000, 0x2624cb116c2d3440000, 0x658040bb2c2d3440000, 0x522e29e12c2d3440000, 0x6784021aac2d3440000, 0x57ac0182ac2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290, 276], checked_leaf (checkRow_sound (codes := [0x3c2eb0b42c2d3440000, 0x47ab98a02c2d3440001, 0x262b56112c2d3440000, 0x2c3556162c2d3440000, 0x6623b0a16c2d3440000, 0x5733b0a02c2d3440000, 0x2c2656322c2d3440000, 0x2c3456162c2d3440000, 0x338da1a12c2d3440000, 0x66350ca12c2d3440000, 0x55a210b16c2d3440000, 0x622156c62c2d3440000, 0x3935a5a02c2d3440000, 0x2c2556322c2d3440000, 0x23a1423a2c2d3440000, 0x6780aca12c2d3440000, 0x55aaa0b12c2d3440000, 0x62214f4a2c2d3440000, 0x3221a230ac2d3440000, 0x3c2cb0b0ac2d3440000, 0x6434aec22c2d3440000, 0x2b6650b02c2d3440000, 0x6422a2b22c2d3440000, 0x27a00d1a2c2d3440000, 0x554442162c2d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530, 290], checked_children (n := 0) [row279, row280, row281, row282, row283, row284, row285, row286, row287] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 530], checked_children (n := 1) [row278, row288, row294, row296] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290, 131], checked_leaf (checkRow_sound (codes := [0x18d70d0148d3440000, 0x1ad7418142d3440000, 0x1716a102c8d3440000, 0x169c8621c8d3440000, 0x16e20b1148d3440000, 0x2d2191148d3440000, 0x162c2314c2d3440000, 0x1ad3630142d3440000, 0x171b062148d3440000, 0x176a191142d3440000, 0x162c2614c2d3440000, 0x1aa30b02c8d3440000, 0x18521c2148d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290, 145], checked_leaf (checkRow_sound (codes := [0x141a2b4242d3440000, 0x150b432242d3440000, 0x150b416242d3440000, 0x2e78a82c2d3440000, 0x169c832348d3440000, 0x1692846348d3440000, 0x2d35a10c8d3440000, 0x162c191642d3440000, 0x1604087642d3440000, 0x171b022348d3440000, 0x2caab2242d3440000, 0x162c311642d3440000, 0x1604183642d3440000, 0x16000baa42d3440000, 0x160058aa42d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290, 146], checked_leaf (checkRow_sound (codes := [0x1aba2140c8d3440000, 0xabd08a0c8d3440000, 0x173581a0c8d3440000, 0x19594160c8d3440000, 0x173c0aa0c8d3440000, 0x14bd02a0c8d3440000, 0x1ab94220c8d3440000, 0x1a954460c8d3440000, 0x18da1a10c8d3440000, 0x2d0ca10c8d3440000, 0x1aaa0b10c8d3440000, 0x18142870c8d3440000, 0x10dc1aa0c8d3440000, 0x165b8220c8d3440000, 0x166581a0c8d3440000, 0x12d0caa0c8d3440000, 0x26d4aa0c8d3440000, 0x214f4a0cad3440000, 0x1850e108c8d3440000, 0x165c2908c8d3440000, 0x1a00e828c8d3440000, 0x1aa85d00c8d3440000, 0x1850e220c8d3440000, 0x1280d1a0c8d3440000, 0x14642160c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290, 161], checked_leaf (checkRow_sound (codes := [0x3530b12cad3440000, 0x16ba322c8d3440000, 0x296a112cad3440000, 0x3528c62c8d3440000, 0x2d78a82c2d3440000, 0x296a022c8d3440000, 0x21ca322cad3440000, 0x35ab422c8d3440000, 0x2631aa2c2d3440000, 0x2954322c8d3440000, 0x2ea5a22c8d3440000, 0x345ac22cad3440000, 0x21a8322c8d3440000, 0x21aa322cad3440000, 0x2caa322c2d3440000, 0x2941c22c8d3440000, 0x2aa6322c8d3440000, 0x2c55c22c2d3440000, 0x35a6322c8d3440000, 0x3435c22cad3440000, 0x3542306c8d3440000, 0x2515a06c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290, 273], checked_leaf (checkRow_sound (codes := [0x3b4522340c8d3440000, 0x3550303a0c8d3440000, 0x2b6828460c8d3440000, 0x178d622a0c8d3440000, 0x29b5283a0c8d3440000, 0x1c29aac60c8d3440000, 0x3c2d35a10c8d3440000, 0x3b4501a30c8d3440000, 0x556840870c8d3440000, 0x29a5283a0c8d3440000, 0x1961c83a0c8d3440000, 0x642ab6320c8d3440000, 0x156141ea0c8d3440000, 0x3b6802328c8d3440000, 0x6625a5d08c8d3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532, 290], checked_children (n := 0) [row271, row272, row273, row274, row275] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552, 532], checked_children (n := 1) [row270, row276] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [row269, row277, row298, row364, row401, row461, row467, row499, row507, row516, row519] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0x1682e0611913440000, 0x160ac1214713440000, 0xc5169813313440000, 0x1ab959014313440000, 0x16ea60611913440000, 0x163cd1025313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0x148b9840c713440000, 0x14eb10625313440000, 0x160ac220c713440000, 0x18cad3025313440000, 0x185650629913440000, 0x19d35022b913440000, 0x2e8c109d313440000, 0x1cb5520b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266, 261], checked_children (n := 0) [row261, row262] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 266], checked_children (n := 1) [row260, row263, row264, row265, row266] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 138, 133], checked_leaf (checkRow_sound (codes := [0xc0b4a819b13440000, 0x16e541621713440000, 0x1acaca021713440000, 0x17042b223313440000, 0x16d302634313440000, 0x18528560c713440000, 0x1756a821c313440000, 0x10562109d313440000, 0x2c60c0a9713440000, 0x16668c029713440000, 0x1600ea21c313440000, 0x1d8a921d913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 138], checked_children (n := 0) [row257] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0xc0b4b80ab13440000, 0x1acacc00a713440000, 0x16e16320a713440000, 0x1ad344622313440000, 0x12bb4620a713440000, 0x16ea19622313440000, 0x12d0e9232713440000, 0x16668d00c713440000, 0x18562420a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268, 259], checked_children (n := 0) [row255] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 268], checked_children (n := 1) [row254, row256, row258] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 137, 134], checked_leaf (checkRow_sound (codes := [0x16880c40b713440000, 0x168302223713440000, 0x17294422b713440000, 0x14322a829713440000, 0x16eb02223713440000, 0x170285223713440000, 0x286a0d29713440000, 0x12d0082a3713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 137], checked_children (n := 0) [row249] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x148a2b421713440000, 0x1b508c119713440000, 0x165062a19713440000, 0x14e884a19713440000, 0x14802ab19713440000, 0x17000ab19713440000, 0x169020b19713440000, 0x1a914a11d713440000, 0x1a9084b19713440000, 0x18580909d713440000, 0x2e80b0a9713440000, 0x163c8c029713440000, 0x16022a21c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 138], checked_children (n := 0) [row247] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 140, 131], checked_leaf (checkRow_sound (codes := [0x141a2b811713440000, 0x2834c113713440000, 0x16e14c213713440000, 0x175944213713440000, 0x14102bb11713440000, 0x14600bb11713440000, 0x145220b11713440000, 0x1a8b4b111713440000, 0x28344313713440000, 0x14032d111713440000, 0x2d80b111713440000, 0x16628d023713440000, 0x185064213713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 140], checked_children (n := 0) [row245] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0x6355121713440000, 0x16cc29214713440000, 0x2b069114713440000, 0x16bc29214713440000, 0x143205b11713440000, 0x173a45111713440000, 0x16ec45111713440000, 0x133a69014713440000, 0x183869a14713440000, 0x185829214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 134], checked_leaf (checkRow_sound (codes := [0x16880b40c713440000, 0x1b02ac129713440000, 0x17294322c713440000, 0x14c08522c713440000, 0x2b14a10c713440000, 0x17028322c713440000, 0x168680b21713440000, 0x14562108c713440000, 0x17022222c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x16884141c713440000, 0x16cc2a20c713440000, 0x17296821c713440000, 0x16bc2a20c713440000, 0x17035021c713440000, 0x1ad31021c713440000, 0x2d30109c713440000, 0x12dd4109c713440000, 0x12eb5005c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x168c0b40c713440000, 0x6aac109713440000, 0x16505aa0c713440000, 0x140c83b09713440000, 0x17002ab09713440000, 0x173a2a109713440000, 0x168620b09713440000, 0x133b4a00c713440000, 0x28684b09713440000, 0x1456090a4713440000, 0x2d82b089713440000, 0x1ab88d00c713440000, 0x17022a224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 140], checked_leaf (checkRow_sound (codes := [0x2834a11c713440000, 0x16e14a21c713440000, 0x170a8320c713440000, 0x14102ab19713440000, 0x17522a119713440000, 0x168420b19713440000, 0x13534a01c713440000, 0x1ad88320c713440000, 0x2908535c713440000, 0x14510909c713440000, 0x2d80b08c713440000, 0x1ac28d01c713440000, 0x17598220c713440000, 0x2d88521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0x16884340c713440000, 0x1b5850a0c713440000, 0x161a1aa0c713440000, 0x1ac050a0c713440000, 0x2b06a10c713440000, 0x2915a10c713440000, 0x1b306aa0c713440000, 0x1ab86a00c713440000, 0x1a896a20c713440000, 0x133a6a00c713440000, 0x135390a0c713440000, 0x14562108c713440000, 0x2d30308c713440000, 0x12dd4308c713440000, 0x1ab85500c713440000, 0x18582a20c713440000, 0x35310a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x2d143509713440000, 0x6aac109713440000, 0x1adca8809713440000, 0x143daa109713440000, 0x2bb42109713440000, 0x1b5b42109713440000, 0x143daa109713440000, 0x1456a8809713440000, 0x128765089713440000, 0x140b43889713440000, 0x1a812a809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261, 161], checked_leaf (checkRow_sound (codes := [0x29a03529713440000, 0x141cb29713440000, 0x2d393129713440000, 0x36210969713440000, 0x6c1ab29713440000, 0x5714169713440000, 0x2b342129713440000, 0x33042b29713440000, 0x568c129713440000, 0x6c42b29713440000, 0x145654129713440000, 0x145650829713440000, 0x140843aa9713440000, 0x140a438a9713440000, 0x144610969713440000, 0x140aa3829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 261], checked_children (n := 0) [row233, row234, row235, row236, row237, row238, row239, row240] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x16c82b211713440000, 0x168860a11713440000, 0x143345811713440000, 0x16c82b211713440000, 0x173c60a11713440000, 0x1ab320a11713440000, 0x2bb05111713440000, 0x1aea45111713440000, 0x1a8a20951713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x148945419713440000, 0x16c82a219713440000, 0x172860a19713440000, 0x16c82a219713440000, 0x168850a19713440000, 0x1a9710a21713440000, 0x2cd05099713440000, 0x1acc45099713440000, 0x12d390159713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 134], checked_leaf (checkRow_sound (codes := [0x14882b429713440000, 0x168902a09713440000, 0x146083b09713440000, 0x14322a829713440000, 0x143182b09713440000, 0x168883a09713440000, 0x286a0b09713440000, 0x2c620a89713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 138], checked_leaf (checkRow_sound (codes := [0x148a2b421713440000, 0x16c15a221713440000, 0x168302a21713440000, 0x172303a21713440000, 0x14e086a21713440000, 0x1ab302a21713440000, 0x1a9684a21713440000, 0x2ba2a121713440000, 0x29680b21713440000, 0x2d62c0a1713440000, 0x2c640aa1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x141a2a819713440000, 0x16e162219713440000, 0x171902a19713440000, 0x168284a19713440000, 0x168285819713440000, 0x1a9902a19713440000, 0x1a9884a19713440000, 0x2d82a119713440000, 0x29500b19713440000, 0x2d82c099713440000, 0x128220a99713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x16830340c713440000, 0x161a1aa0c713440000, 0x174050a0c713440000, 0x143a42a0c713440000, 0x161a1aa0c713440000, 0x160390a0c713440000, 0x14386aa0c713440000, 0x14582a20c713440000, 0x2cc4308c713440000, 0x2ca0328c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 146], checked_leaf (checkRow_sound (codes := [0x2d143509713440000, 0x6aac109713440000, 0x1aeaa8809713440000, 0x2b142949713440000, 0x2bdaa109713440000, 0x56a8949713440000, 0x143daa109713440000, 0x175d42109713440000, 0x105765089713440000, 0x140b43889713440000, 0x18512a809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x29a03529713440000, 0x541c329713440000, 0x6a54129713440000, 0x2ea53129713440000, 0x30390969713440000, 0x2b202969713440000, 0x5c1a329713440000, 0x2ba72129713440000, 0x6a53129713440000, 0x5650969713440000, 0x1433b2129713440000, 0x181756129713440000, 0x143102329713440000, 0x1456a1129713440000, 0x186042b29713440000, 0x180b032a9713440000, 0x1447610a9713440000, 0x140a438a9713440000, 0x185062829713440000, 0x1402a3829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 265], checked_children (n := 0) [row224, row225, row226, row227, row228, row229, row230, row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 131], checked_leaf (checkRow_sound (codes := [0x141a2b811713440000, 0x30b4b111713440000, 0x165063a11713440000, 0x176883a09713440000, 0x14102bb11713440000, 0x14600bb11713440000, 0x145220b11713440000, 0x1a8b4b111713440000, 0x1ae883a09713440000, 0x140d29111713440000, 0x2d80b111713440000, 0x16688b029713440000, 0x14606c214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 133], checked_leaf (checkRow_sound (codes := [0x30b4a119713440000, 0x165062a19713440000, 0x170a83221713440000, 0x14102ab19713440000, 0x14600ab19713440000, 0x168420319713440000, 0x1a8b4a119713440000, 0x1ad883221713440000, 0x28285959713440000, 0x105161099713440000, 0x2d80b0a1713440000, 0x16688d019713440000, 0x16012a219713440000, 0x2ca81819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 134], checked_leaf (checkRow_sound (codes := [0x14505aa21713440000, 0x186559129713440000, 0x176419a21713440000, 0x168423221713440000, 0x145202b21713440000, 0x168403321713440000, 0x14032a129713440000, 0x128403361713440000, 0x285819a9713440000, 0x10514b0a1713440000, 0x128203aa1713440000, 0x14606222c713440000, 0x128153221713440000, 0x128a10d61713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x141a2a819713440000, 0x175062a19713440000, 0x176881a19713440000, 0x170a84219713440000, 0x168a81819713440000, 0x1ae881a19713440000, 0x1ad884219713440000, 0x2d80a119713440000, 0x2d500319713440000, 0x2d80c099713440000, 0x2c300a99713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 138], checked_leaf (checkRow_sound (codes := [0x17115a131713440000, 0x16a159131713440000, 0x142101b31713440000, 0x175403331713440000, 0x146401b31713440000, 0x1a8a5a129713440000, 0x1ae419a21713440000, 0x2841c361713440000, 0x140d4a121713440000, 0x2d05a121713440000, 0x2d403321713440000, 0x10510b0a9713440000, 0x2d05c0a1713440000, 0x2c203aa1713440000, 0x16645d021713440000, 0x14616220c713440000, 0x160153221713440000, 0x105429829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x14581aa09713440000, 0x30b5a109713440000, 0x28ae2109713440000, 0x168a83809713440000, 0x14601ab09713440000, 0x175c1a109713440000, 0x170580b09713440000, 0x1a8b5a109713440000, 0x2e083949713440000, 0x140d2a109713440000, 0x2d81a109713440000, 0x2e540949713440000, 0x105163089713440000, 0x2d81c089713440000, 0x16689d009713440000, 0x10542d809713440000, 0x2ca83809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x28a1a949713440000, 0x146d5a109713440000, 0x2ed5a109713440000, 0x5543949713440000, 0x2da1a109713440000, 0x28b2a109713440000, 0x185428d09713440000, 0x146d5a109713440000, 0x146d5a109713440000, 0x145543809713440000, 0x14096a109713440000, 0x145428d09713440000, 0x128b2b089713440000, 0x105b2b089713440000, 0x1859a2a09713440000, 0x128155809713440000, 0x144155809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x28c5a129713440000, 0x282e2129713440000, 0x36a99129713440000, 0x6a9c129713440000, 0x2ea8b129713440000, 0x29a1a129713440000, 0x2ea5a129713440000, 0x28362129713440000, 0x5563129713440000, 0x355a9129713440000, 0x186a99129713440000, 0x145ca3129713440000, 0x141a8322c713440000, 0x14685aa29713440000, 0x105563229713440000, 0x145431829713440000, 0x180a0b2ac713440000, 0x1053630a9713440000, 0x14088336c713440000, 0x10616222d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 268], checked_children (n := 0) [row215, row216, row217, row218, row219, row220, row221, row222] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273, 131], checked_leaf (checkRow_sound (codes := [0x1b5213121713440000, 0x1a9543121713440000, 0x146a43811713440000, 0x2b06c111713440000, 0x2915c111713440000, 0x168a60611713440000, 0x173a45111713440000, 0x173a45111713440000, 0x16ed43111713440000, 0x1a916b111713440000, 0x2d068711713440000, 0x143161111713440000, 0x29b03111713440000, 0x2da03311713440000, 0x163c55021713440000, 0x105a13221713440000, 0x2ca50621713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273, 137], checked_leaf (checkRow_sound (codes := [0x168844419713440000, 0x16942c119713440000, 0x16d050819713440000, 0x146a42819713440000, 0x29162119713440000, 0x168350819713440000, 0x29b02119713440000, 0x2da02319713440000, 0x2d304099713440000, 0x12dd44099713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273, 138], checked_leaf (checkRow_sound (codes := [0x168823409713440000, 0x1b509c109713440000, 0x1aaa1c109713440000, 0x16d083809713440000, 0x173a2a109713440000, 0x173a2a109713440000, 0x146680b09713440000, 0x1a915a129713440000, 0x2d142709713440000, 0x1431aa109713440000, 0x29a1a121713440000, 0x18580b0a9713440000, 0x2e81d089713440000, 0x128a20689713440000, 0x163cac009713440000, 0x105742809713440000, 0x2ca84609713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273, 140], checked_leaf (checkRow_sound (codes := [0x145c1a809713440000, 0x28362119713440000, 0x28ae2109713440000, 0x168a83809713440000, 0x14601ab09713440000, 0x17522a119713440000, 0x146430b09713440000, 0x1a8b5a109713440000, 0x2e083949713440000, 0x140d2a109713440000, 0x2d81a109713440000, 0x28548959713440000, 0x105163089713440000, 0x2d81c089713440000, 0x1662ac019713440000, 0x105a0a819713440000, 0x2ca83809713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x28a58529713440000, 0x14c4b29713440000, 0x2a43969713440000, 0x36a53129713440000, 0x2e05a129713440000, 0x290e2129713440000, 0x28a50729713440000, 0x2e353129713440000, 0x35a5a129713440000, 0x35a5a129713440000, 0x28558329713440000, 0x2e6a9129713440000, 0x145042729713440000, 0x146353829713440000, 0x14485aa29713440000, 0x14581a229713440000, 0x145681829713440000, 0x144c630a9713440000, 0x144a182a9713440000, 0x140a216a9713440000, 0x185842629713440000, 0x144283829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290, 273], checked_children (n := 0) [row209, row210, row211, row212, row213] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 290], checked_children (n := 1) [row208, row214, row223, row232, row241, row242, row243, row244, row246, row248, row250, row251, row252] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 138, 133], checked_leaf (checkRow_sound (codes := [0x16880c419713440000, 0x15d8d119713440000, 0x1aa06c119713440000, 0x155d0521c713440000, 0x14500a959713440000, 0x185561119713440000, 0x1aaa0e119713440000, 0x12954035c713440000, 0x5a8c119713440000, 0x1a9a8521c713440000, 0x25a0c099713440000, 0x25aa921c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 138], checked_children (n := 0) [row204] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x29629815713440000, 0x16c14b214713440000, 0x129c84a19713440000, 0x169906a11713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 140], checked_children (n := 0) [row202] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 146, 133], checked_leaf (checkRow_sound (codes := [0x145941419713440000, 0x16ba9119713440000, 0x1b0aa8819713440000, 0x181aae119713440000, 0x180d42b19713440000, 0x141565119713440000, 0x36142b19713440000, 0x1aac119713440000, 0x1b00a8959713440000, 0x145141899713440000, 0x28529819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 146, 137], checked_leaf (checkRow_sound (codes := [0x145741421713440000, 0x1a56a9021713440000, 0x135782a21713440000, 0x160aa8621713440000, 0x18d782a21713440000, 0x1a9883a21713440000, 0x18d883a21713440000, 0x101a85621713440000, 0x1aab121713440000, 0x8aab121713440000, 0x16941ea21713440000, 0x1b41aaa21713440000, 0x2115d0a1713440000, 0x166a290a1713440000, 0x18195aa21713440000, 0x308a9a21713440000, 0x340aba21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 146, 140], checked_leaf (checkRow_sound (codes := [0x1abc0aa21713440000, 0x1ab588a21713440000, 0x1ab40ca21713440000, 0x145429621713440000, 0x6d4aa21713440000, 0x1aac31a21713440000, 0x195c33a21713440000, 0x142175621713440000, 0x16e581a21713440000, 0x1b540ba21713440000, 0x1ae431a21713440000, 0x16a0f1a21713440000, 0x182af5129713440000, 0x28ae90a1713440000, 0x184ad1a21713440000, 0x2c0d6a21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 146], checked_children (n := 0) [row198, row199, row200] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x14180c41d713440000, 0x18a06c11d713440000, 0x3088435d713440000, 0x5090521d713440000, 0x16414a21d713440000, 0x14188421d713440000, 0x17620a11d713440000, 0x1aa22b10d713440000, 0x14142031d713440000, 0x17222b10d713440000, 0x1a988521d713440000, 0x1b528580d713440000, 0x2520c09d713440000, 0x14500c29d713440000, 0x2c88521d713440000, 0x1a554405d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162, 137], checked_leaf (checkRow_sound (codes := [0x882b54d713440000, 0xa616314d713440000, 0x84303a0d713440000, 0x30883365713440000, 0x2108574d713440000, 0x2962a80d713440000, 0x16415a20d713440000, 0x1a1684a0d713440000, 0x141883225713440000, 0x14428560d713440000, 0x171902a0d713440000, 0x141083325713440000, 0x2a82b10d713440000, 0x181418365713440000, 0x17222b10d713440000, 0x2582b08d713440000, 0x144218a8d713440000, 0x16622b08d713440000, 0x16628314d713440000, 0x1a5543065713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162, 140], checked_leaf (checkRow_sound (codes := [0xb17280d713440000, 0x18c423a0d713440000, 0x14442320d713440000, 0x10142c60d713440000, 0x18e15a10d713440000, 0x19406314d713440000, 0x11103b0d713440000, 0x14210330d713440000, 0x14220570d713440000, 0x148423b0d713440000, 0x1ac42b20d713440000, 0x17142b80d713440000, 0x1406b10d713440000, 0x2a80530d713440000, 0x320c194d713440000, 0x2406b08d713440000, 0x1410c4a8d713440000, 0x22a0b80d713440000, 0x1602d094d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162, 145], checked_leaf (checkRow_sound (codes := [0x14182340d713440000, 0x18a15c10d713440000, 0x15034380d713440000, 0x16028460d713440000, 0x180232b0d713440000, 0x14a16310d713440000, 0x30283b0d713440000, 0x2908570d713440000, 0x14021a94d713440000, 0x1aa21e10d713440000, 0x2e01a30d713440000, 0x1a840870d713440000, 0x30283b0d713440000, 0x169c8380d713440000, 0xa82b10d713440000, 0x2a02b30d713440000, 0x1b040894d713440000, 0x2522308d713440000, 0x14502328d713440000, 0x14505888d713440000, 0x2c28380d713440000, 0x2154380d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 162], checked_children (n := 0) [row192, row193, row194, row195] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 134], checked_leaf (checkRow_sound (codes := [0x12834421a713440000, 0x2d22981a713440000, 0x135281a1c713440000, 0x14530521a713440000, 0xab80b19713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 138], checked_leaf (checkRow_sound (codes := [0x12e16114a713440000, 0x12874420a713440000, 0x14500b94a713440000, 0x1a4a3114a713440000, 0x24a1834a713440000, 0x2d14430a713440000, 0x35181b0a713440000, 0x34a0c14a713440000, 0x34b4180a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 140], checked_leaf (checkRow_sound (codes := [0x2962982a713440000, 0x16c14b222713440000, 0x129784a0a713440000, 0x169906a0a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 146], checked_leaf (checkRow_sound (codes := [0x18472914a713440000, 0x14074194a713440000, 0x1a072914a713440000, 0x2872834a713440000, 0x180d41b0a713440000, 0x14e15d10a713440000, 0x36141b0a713440000, 0x3092914a713440000, 0x28ba830a713440000, 0x36141b0a713440000, 0x3512980a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 148], checked_leaf (checkRow_sound (codes := [0x17574180a713440000, 0x1756a8809713440000, 0x1753a880a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259, 162], checked_leaf (checkRow_sound (codes := [0x18a06b12c713440000, 0x10174422a713440000, 0x2962982a713440000, 0x16414b22a713440000, 0x131681a2c713440000, 0x14170522a713440000, 0x17620b12a713440000, 0x14ac2b129713440000, 0xac18b29713440000, 0x14ac2b129713440000, 0x171901a2a713440000, 0x17190522a713440000, 0xa835129713440000, 0x14ac2e129713440000, 0x3434182a713440000, 0x2e10586a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 259], checked_children (n := 0) [row185, row186, row187, row188, row189, row190] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 131], checked_leaf (checkRow_sound (codes := [0xa8901a19713440000, 0x18500eb11713440000, 0x185081b19713440000, 0x35081b19713440000, 0x32b80b19713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 133], checked_leaf (checkRow_sound (codes := [0x16880d419713440000, 0x3588e159713440000, 0x3508435c713440000, 0x155141819713440000, 0x170a8d119713440000, 0x141a8421c713440000, 0x18554911c713440000, 0x14154031c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 137], checked_leaf (checkRow_sound (codes := [0x16880b429713440000, 0x1590b1a9713440000, 0xa8903a09713440000, 0x35083364713440000, 0x18500ab31713440000, 0x170a8b129713440000, 0x185083b09713440000, 0x141a83224713440000, 0x1b0561129713440000, 0x181540364713440000, 0x160a20a89713440000, 0x18554d224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 138], checked_leaf (checkRow_sound (codes := [0x16806b421713440000, 0x35473161713440000, 0xa880ba21713440000, 0x155a23234713440000, 0x18554b10c713440000, 0x106a02d61713440000, 0x170143334713440000, 0x1b054d121713440000, 0x1544374713440000, 0x160a01aa1713440000, 0x186a01aa1713440000, 0x18556c20c713440000, 0x30561a21713440000, 0x130150a74713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 140], checked_leaf (checkRow_sound (codes := [0x1a814a9a9713440000, 0x18654b129713440000, 0x1ae40ba21713440000, 0x14542320c713440000, 0x14236b10c713440000, 0x15c03ba1713440000, 0x142a0330c713440000, 0x2d29129713440000, 0x182a0434c713440000, 0x2b819a9713440000, 0x145c01aa1713440000, 0x182a6c22c713440000, 0x144a10d61713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 145], checked_leaf (checkRow_sound (codes := [0x16882b409713440000, 0x358b3149713440000, 0x155143809713440000, 0x185032b09713440000, 0x170aab109713440000, 0x35083b09713440000, 0x106563149713440000, 0x6565109713440000, 0x1b0540949713440000, 0x145a30889713440000, 0x30564a09713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 146], checked_leaf (checkRow_sound (codes := [0x145a2140c713440000, 0x1b556100c713440000, 0xb580ba0c713440000, 0x170581a0c713440000, 0x18dc22a0c713440000, 0x1a9423a0c713440000, 0x18d423a0c713440000, 0x14582a20c713440000, 0x14156b10c713440000, 0x14a16b10c713440000, 0x12e431a0c713440000, 0x17143580d713440000, 0x2916c08c713440000, 0x10516828c713440000, 0x31566a0c713440000, 0x2856520c713440000, 0x29c16a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 148], checked_leaf (checkRow_sound (codes := [0x29a2340c713440000, 0x17156300c713440000, 0x17156300c713440000, 0x8594320c713440000, 0x1aec0aa0c713440000, 0x1ae40ba0c713440000, 0x1ae40ba0c713440000, 0x1ae581a0c713440000, 0x142c6b10c713440000, 0x142c6b10c713440000, 0x12a1b1a0c713440000, 0x12a1b1a0c713440000, 0x12aa3520c713440000, 0x12d07508c713440000, 0x106a56a0c713440000, 0x106a56a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 161], checked_leaf (checkRow_sound (codes := [0x18580b429713440000, 0x86b8b129713440000, 0x170aa322c713440000, 0x50b0322c713440000, 0x68b8a12e713440000, 0x1a8a8b129713440000, 0x2908336c713440000, 0x170a8b129713440000, 0x1aa14b22c713440000, 0x14142b22c713440000, 0x1a942c22c713440000, 0x1b5429829713440000, 0x251610a9713440000, 0x1050682ac713440000, 0x3542c22c713440000, 0x1ae42c06c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262, 162], checked_leaf (checkRow_sound (codes := [0x14406b429713440000, 0x8480ba29713440000, 0x3042336c713440000, 0x150a0b829713440000, 0x180072b29713440000, 0x18040bb29713440000, 0x14142322c713440000, 0x3040bb29713440000, 0x32c03b29713440000, 0x14140332c713440000, 0x18140436c713440000, 0x1b0401969713440000, 0x160101aa9713440000, 0x186101aa9713440000, 0x160c10969713440000, 0x186420a6c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 262], checked_children (n := 0) [row174, row175, row176, row177, row178, row179, row180, row181, row182, row183] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274, 133], checked_leaf (checkRow_sound (codes := [0x145941419713440000, 0x16ba9119713440000, 0x1686a8809713440000, 0x1856a9121713440000, 0x180d42b09713440000, 0x141565119713440000, 0x32143b09713440000, 0x1aac119713440000, 0x1b00a8949713440000, 0x145141899713440000, 0x28529819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274, 134], checked_leaf (checkRow_sound (codes := [0x145a21419713440000, 0x16d4b129713440000, 0x18554c119713440000, 0x168541819713440000, 0x140a0a959713440000, 0x18554c119713440000, 0x1a854e119713440000, 0x28d42319713440000, 0x14156b121713440000, 0x14a16b121713440000, 0x5529119713440000, 0x168428d19713440000, 0x25129099713440000, 0x145128299713440000, 0x1a0b11a19713440000, 0x20b15219713440000, 0x21a15819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274, 161], checked_leaf (checkRow_sound (codes := [0x14580b429713440000, 0x18568c129713440000, 0x168681829713440000, 0x168881629713440000, 0x14060a969713440000, 0x1a868e129713440000, 0x28c83329713440000, 0x1a8081729713440000, 0x180c0ab29713440000, 0x14a163129713440000, 0x3200bb29713440000, 0x29428729713440000, 0x8aa3129713440000, 0x28a83329713440000, 0x1b0081969713440000, 0x3200bb29713440000, 0x16941e829713440000, 0x251190a9713440000, 0x14500b8a9713440000, 0x1451182a9713440000, 0x2a10b829713440000, 0x21a1a829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274, 162], checked_leaf (checkRow_sound (codes := [0x614b529713440000, 0x1a380aa29713440000, 0x3429969713440000, 0x30429729713440000, 0x2b14a829713440000, 0x13340ca29713440000, 0x14442b229713440000, 0x144429629713440000, 0x1ae14a129713440000, 0xa103b29713440000, 0x17214b129713440000, 0x141405729713440000, 0x17480aa29713440000, 0x14042b329713440000, 0x1b5429829713440000, 0x17214b129713440000, 0x14c6969713440000, 0x1440c1aa9713440000, 0x2814b8a9713440000, 0x1600c52a9713440000, 0x16640b169713440000, 0x1600d0969713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 274], checked_children (n := 0) [row169, row170, row171, row172] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 276, 131], checked_leaf (checkRow_sound (codes := [0x175741811713440000, 0x1756a8809713440000, 0x1752a8819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 276, 162], checked_leaf (checkRow_sound (codes := [0xc163429713440000, 0x1a342c22d713440000, 0x8482b229713440000, 0x84829629713440000, 0x173171829713440000, 0x10e42322d713440000, 0x173429829713440000, 0x140429729713440000, 0x17115a129713440000, 0xa10332d713440000, 0x156159129713440000, 0x142045729713440000, 0x18c42b22d713440000, 0x171c2a829713440000, 0x14042b329713440000, 0xa80532d713440000, 0x156171129713440000, 0x1420c5329713440000, 0x14014b8a9713440000, 0x1402c58a9713440000, 0x1a2a2306d713440000, 0x1440d086d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296, 276], checked_children (n := 0) [row166, row167] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 296], checked_children (n := 1) [row165, row168, row173, row184, row191, row196, row197, row201, row203, row205, row206] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266, 133], checked_leaf (checkRow_sound (codes := [0x1682e060c513440000, 0x160ac1223513440000, 0xc5169819513440000, 0x1ab959021513440000, 0x1a9a68624513440000, 0x1ac8d1019b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266, 134], checked_leaf (checkRow_sound (codes := [0x16830161c513440000, 0x16b103221513440000, 0x16c82b219513440000, 0x16c941619513440000, 0x183ac4221513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266, 137], checked_leaf (checkRow_sound (codes := [0x160ac420b513440000, 0x16b120219513440000, 0x12e768219513440000, 0x12ea1d20b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266, 261], checked_leaf (checkRow_sound (codes := [0x6b682e060c513440000, 0x5d60ac1223513440000, 0x38c5169819513440000, 0x3bab959021513440000, 0x3b6ea6060c513440000, 0x29ac8d1019b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 266], checked_children (n := 0) [row160, row161, row162, row163] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 268, 138], checked_leaf (checkRow_sound (codes := [0xc0b4b80d513440000, 0x1acacc00b513440000, 0x16c15b20c513440000, 0x1ad344621513440000, 0x12bb4620b513440000, 0x16ca1960c513440000, 0x12d0e9233513440000, 0x1ac68b00cb13440000, 0x18562420b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 268], checked_children (n := 0) [row158] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 133], checked_leaf (checkRow_sound (codes := [0x5c6911b513440000, 0x16c82921b513440000, 0x2b069123513440000, 0x16c82921b513440000, 0x173a4112b513440000, 0x16ec4111b513440000, 0x16958511b313440000, 0x171b2101b513440000, 0x171121a1b513440000, 0x17016121b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 134], checked_leaf (checkRow_sound (codes := [0x170b4b10b513440000, 0x168303223513440000, 0x146a0b80b513440000, 0x2b14c10b513440000, 0x173b44223513440000, 0x168b0160b513440000, 0x143d40323513440000, 0x14316110b513440000, 0x17314c223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 137], checked_leaf (checkRow_sound (codes := [0x16c82b20b513440000, 0x16832021b513440000, 0x14334580b513440000, 0x16c82b20b513440000, 0x173b28223513440000, 0x2c06035b513440000, 0x2bb0510b513440000, 0x2da0131b513440000, 0x2ea2085b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 138], checked_leaf (checkRow_sound (codes := [0x6b4b10b513440000, 0x165063a0b513440000, 0x16890320b513440000, 0x173a0d10b513440000, 0x173a2910b513440000, 0x143a2030b513440000, 0x171b0b023513440000, 0x2c10334b513440000, 0x2e10174b513440000, 0x1431a910b513440000, 0x1a800bb0b513440000, 0x18494ba0b513440000, 0x17316420b513440000, 0x2eb0160b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 140], checked_leaf (checkRow_sound (codes := [0x141a2b80b513440000, 0x2834c11b513440000, 0x16c14b223513440000, 0x17594421b513440000, 0x14102bb0b513440000, 0x14600bb0b513440000, 0x145220b0b513440000, 0x17590b00b513440000, 0x2834431b513440000, 0x140d2910b513440000, 0x2d80b10b513440000, 0x1a094ba0b513440000, 0x170a6421b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 145], checked_leaf (checkRow_sound (codes := [0x5c6b10b513440000, 0x2917310b513440000, 0x146a4380b513440000, 0x2b06c10b513440000, 0x2915c10b513440000, 0x168a6060b513440000, 0x173a4510b513440000, 0x173a4510b513440000, 0x16ed4310b513440000, 0x171b2300b513440000, 0x2e06074b513440000, 0x14316110b513440000, 0x29b0310b513440000, 0x2da0330b513440000, 0x171123a0b513440000, 0x17016320b513440000, 0x2ea6060b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 146], checked_leaf (checkRow_sound (codes := [0x1b412914b513440000, 0x1b092914b513440000, 0x2b14194b513440000, 0x18392914b513440000, 0x1ab92900b513440000, 0x592834b513440000, 0x2bb4110b513440000, 0x2916510b513440000, 0x1b5b4110b513440000, 0x18192b14b513440000, 0x18392914b513440000, 0x14592820b513440000, 0x14112d10b513440000, 0x175d4110b513440000, 0x181b34a0b513440000, 0x1a812980b513440000, 0x18512980b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 161], checked_leaf (checkRow_sound (codes := [0x641eb2b313440000, 0x5d1316b313440000, 0x29c0396b313440000, 0x141cb2b313440000, 0x29b9312b313440000, 0x29a1072b313440000, 0x29d4312b313440000, 0x31183b2b313440000, 0x291ac12b313440000, 0x31183b2b313440000, 0x141b9312b313440000, 0x141b1062b313440000, 0x141103b2b313440000, 0x181183b2b313440000, 0x14411076b313440000, 0x18515382b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 261], checked_leaf (checkRow_sound (codes := [0x460637510b513440000, 0x676cc29223513440000, 0x562b069123513440000, 0x476bc29223513440000, 0x4743205b0b513440000, 0x4773a4510b513440000, 0x476ec4510b513440000, 0x4733a69023513440000, 0x6783869a23513440000, 0x5785829223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 265], checked_leaf (checkRow_sound (codes := [0x4d6c82b20b513440001, 0x6768860a0b513440000, 0x474334580b513440000, 0x4d6c82b20b513440000, 0x4773c60a0b513440000, 0x57ab320a0b513440000, 0x162bb0510b513440000, 0x47aea4510b513440000, 0x17a8a2094b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290, 268], checked_leaf (checkRow_sound (codes := [0x4341a2b80b513440000, 0x1830b4b10b513440000, 0x1d65063a0b513440000, 0x2940c83b0b313440000, 0x434102bb0b513440000, 0x1b4600bb0b513440000, 0x6345220b0b513440000, 0x1b7590b00b513440000, 0x2828c83b0b313440000, 0x1740d2910b513440000, 0x1a2d80b10b513440000, 0x19a094ba0b513440000, 0x4770c6c223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 290], checked_children (n := 0) [row146, row147, row148, row149, row150, row151, row152, row153, row154, row155, row156] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 134], checked_leaf (checkRow_sound (codes := [0x12834421b513440000, 0x2d22981b513440000, 0x135381a1b513440000, 0x14530521b513440000, 0x142a08323713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 138], checked_leaf (checkRow_sound (codes := [0x12e16114b513440000, 0x12874420b513440000, 0x14500b94b513440000, 0x1a4a3114b513440000, 0x24a1834b513440000, 0x2d14430b513440000, 0x35081b0b713440000, 0x34a0c14b513440000, 0x34b4180b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 140], checked_leaf (checkRow_sound (codes := [0x2962982b513440000, 0x16c14b223513440000, 0x129c84a0b713440000, 0x169906a0b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 146], checked_leaf (checkRow_sound (codes := [0x18472914b513440000, 0x14074194b513440000, 0x1a072914b513440000, 0x2872834b513440000, 0x180d41b0b513440000, 0x14a16510b713440000, 0x32141b0b713440000, 0x3092914b513440000, 0x28aa830b713440000, 0x32141b0b713440000, 0x3512980b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 148], checked_leaf (checkRow_sound (codes := [0x17574180b513440000, 0x1756a880b313440000, 0x1752a880b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 162], checked_leaf (checkRow_sound (codes := [0x18a06e12b713440000, 0x10174422b513440000, 0x2962982b513440000, 0x16414b22b513440000, 0x109c84a2b713440000, 0x14170522b513440000, 0x17620b12b513440000, 0x1aa22912b713440000, 0x14206032b713440000, 0x17222912b713440000, 0x171901a2b513440000, 0x17190522b513440000, 0xa83512b313440000, 0x17222912b713440000, 0x3434182b513440000, 0x2a10586b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 262], checked_leaf (checkRow_sound (codes := [0x64a8901a0b713440000, 0x678500eb0b513440000, 0x2985081b0b713440000, 0x2835081b0b713440000, 0x4232b80b0b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296, 276], checked_leaf (checkRow_sound (codes := [0x177574180b513440000, 0x27756a880b313440000, 0x23752a880b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515, 296], checked_children (n := 0) [row137, row138, row139, row140, row141, row142, row143, row144] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560, 515], checked_children (n := 1) [row136, row145, row157, row159] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [row135, row164, row207, row253, row259, row267] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265], checked_children (n := 1) [row131, row132] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0xe6985a19893440000, 0xe6365019893440000, 0x1602e0629893440000, 0x118985a19893440000, 0x1a676c019893440000, 0xe0c0d819893440000, 0x174b1c029693440000, 0x1350c162c293440000, 0x170921235693440000, 0x12cd410e5293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 261, 134], checked_leaf (checkRow_sound (codes := [0x1acb98819a93440000, 0xe632b029893440000, 0x25328619893440000, 0x1ac32b019893440000, 0x1a572b021a93440000, 0x1a6ae5019893440000, 0xe0a0d819893440000, 0x19c14ca19893440000, 0x19c144a19893440000, 0x13500d61c293440000, 0x16c2008dd293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0x1ab970819a93440000, 0x1662e5019893440000, 0x1ac2e5019893440000, 0x33970a19893440000, 0x12ece0a19893440000, 0x17092620d693440000, 0x128981163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 261], checked_children (n := 0) [row123, row124, row125] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266], checked_children (n := 1) [row122, row126, row127, row128, row129] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 138, 133], checked_leaf (checkRow_sound (codes := [0xe6b6101c293440000, 0xe6d4181c293440000, 0x1ca44a1c293440000, 0x1ac72901c293440000, 0x2cac421c293440000, 0x16662162c293440000, 0x170b0b22c693440000, 0x16cc3112b293440000, 0x2cd4032b293440000, 0x16880e12b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 138], checked_children (n := 0) [row118] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 259, 137], checked_leaf (checkRow_sound (codes := [0x134ae901c293440000, 0x141635819893440000, 0x1a4ae901c293440000, 0x26629a1c293440000, 0x1a434322c693440000, 0x144c6680d693440000, 0x16062620d693440000, 0x12c18dc1c293440000, 0x12c386a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0x126b4b01c293440000, 0xe6a45823293440000, 0x1a474b02c293440000, 0x24d4320c693440000, 0x134acd01c293440000, 0x18162d821693440000, 0x1a405d62c293440000, 0x1260cda1c293440000, 0x2574862c293440000, 0x128b5820c693440000, 0x17070e225693440000, 0x16cc0b11d293440000, 0x2ca40ba3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 259], checked_children (n := 0) [row115, row116] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268], checked_children (n := 1) [row114, row117, row119, row120] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 137, 134], checked_leaf (checkRow_sound (codes := [0x18dba0819693440000, 0x31d60819693440000, 0x35328819693440000, 0x131b2c019693440000, 0x1a1a2cc19693440000, 0x1a4a6c019693440000, 0x34368819693440000, 0x1ad105819693440000, 0x134a6c019693440000, 0x174368819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 137], checked_children (n := 0) [row109] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 138, 133], checked_leaf (checkRow_sound (codes := [0x16eba080b693440000, 0x35d6080b693440000, 0x1ac96c00b693440000, 0x134a2cc0b693440000, 0x1a4b6c00b693440000, 0x36b2880b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 138], checked_children (n := 0) [row107] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 140, 131], checked_leaf (checkRow_sound (codes := [0x1a9a2c80b693440000, 0x1b116c80b693440000, 0x135b2c00b693440000, 0x2dd6080b693440000, 0x17116c80b693440000, 0x1a996c00b693440000, 0x2ea2c80b693440000, 0x1a896880b693440000, 0x168c2580b693440000, 0x12ed04a0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 140], checked_children (n := 0) [row105] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 131], checked_leaf (checkRow_sound (codes := [0x16bb88121693440000, 0x10518d121693440000, 0x128ae9121693440000, 0x12674d021693440000, 0x1b460da21693440000, 0x136943a21693440000, 0x1a4ae9021693440000, 0x1a474d021693440000, 0x1640c1a21693440000, 0x1a4ae9021693440000, 0x134769021693440000, 0x134141a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 133], checked_leaf (checkRow_sound (codes := [0x16bb88821693440000, 0x2cb88a21693440000, 0x135ae9021693440000, 0x1a5130a21693440000, 0x16e70d021693440000, 0x1b560d821693440000, 0x12d0c4a21693440000, 0x128ae9121693440000, 0x120ae9161693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 137], checked_leaf (checkRow_sound (codes := [0x16bba0809693440000, 0x35d28809693440000, 0x2cae8809693440000, 0x135aec009693440000, 0x1a4aec009693440000, 0x1a462ca09693440000, 0x2cae8809693440000, 0x12d0c5809693440000, 0x13476c009693440000, 0x16c0c5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 138], checked_leaf (checkRow_sound (codes := [0x16dc60819693440000, 0x2cb48819693440000, 0x135b4c019693440000, 0x1b086ca19693440000, 0x176b05819693440000, 0x1ae105819693440000, 0x1a4b4c019693440000, 0x1a8b29819693440000, 0x12d00d819693440000, 0x1a4b4c019693440000, 0x13016d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 140], checked_leaf (checkRow_sound (codes := [0x134a6c019693440000, 0x1b5065819693440000, 0x1751a5819693440000, 0x16402d819693440000, 0x1a4b4c019693440000, 0x1a4a6c019693440000, 0x2cb41819693440000, 0x128b41819693440000, 0x1ad80d819693440000, 0x2cb48819693440000, 0x134b4c019693440000, 0x16c00d819693440000, 0x10582d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262, 145], checked_leaf (checkRow_sound (codes := [0x1abd60809693440000, 0x35d60809693440000, 0x1ac175809693440000, 0x12676c009693440000, 0x1b5625809693440000, 0x13462ca09693440000, 0x1a476c009693440000, 0x128ae8809693440000, 0x1a4aec009693440000, 0x2cae8809693440000, 0x175105809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262], checked_children (n := 0) [row97, row98, row99, row100, row101, row102] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 131], checked_leaf (checkRow_sound (codes := [0x16bb81121693440000, 0x1051a9121693440000, 0x128ae8321693440000, 0x12cce9021693440000, 0x1a474d021693440000, 0x1a4b43221693440000, 0x13474d021693440000, 0x1b460da21693440000, 0x128768221693440000, 0x1a4ae9021693440000, 0x130941a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 133], checked_leaf (checkRow_sound (codes := [0x16bba0809693440000, 0x35d60809693440000, 0x1ac8ec009693440000, 0x12ccec009693440000, 0x1a476c009693440000, 0x164143809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 134], checked_leaf (checkRow_sound (codes := [0x16dd08819693440000, 0x2cb60219693440000, 0x1ac961019693440000, 0x134b4c019693440000, 0x1a4b44219693440000, 0x164141819693440000, 0x18686ca19693440000, 0x1b032d819693440000, 0x130b44219693440000, 0x1a4b4c019693440000, 0x170065819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 137], checked_leaf (checkRow_sound (codes := [0x16bb88821693440000, 0x35b88821693440000, 0x2cae8221693440000, 0x1ac8e9021693440000, 0x1a9130a21693440000, 0x17570d021693440000, 0x1b560d821693440000, 0x12e2c4a21693440000, 0x2c768321693440000, 0x2cae9121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 140], checked_leaf (checkRow_sound (codes := [0x134b4c019693440000, 0x1a4a6c019693440000, 0x24d44219693440000, 0x24b41819693440000, 0x12d029819693440000, 0x1a4a6c019693440000, 0x1b5065819693440000, 0x17422d819693440000, 0x128b44219693440000, 0x128b48819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266, 145], checked_leaf (checkRow_sound (codes := [0x1abd60809693440000, 0x35d28809693440000, 0x1a5a35809693440000, 0x12662ca09693440000, 0x1a476c009693440000, 0x12d0c5809693440000, 0x13476c009693440000, 0x1b5625809693440000, 0x1a4aec009693440000, 0x128ae8809693440000, 0x170b05809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266], checked_children (n := 0) [row90, row91, row92, row93, row94, row95] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a8aec809693440000, 0x1a0ae5809693440000, 0x135aec009693440000, 0x2d958809693440000, 0x1ac76c009693440000, 0x1b40eca09693440000, 0x1a8aec809693440000, 0x128768809693440000, 0x168c25809693440000, 0x1ac8c4a09693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 133], checked_leaf (checkRow_sound (codes := [0x1a8ae9821693440000, 0x168ccd821693440000, 0x135ae9021693440000, 0x12d023221693440000, 0x128ae9121693440000, 0x1751a9121693440000, 0x20ae8361693440000, 0x160b01a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a8b61819693440000, 0x1a0b29819693440000, 0x1ad161819693440000, 0x12d024219693440000, 0x175065819693440000, 0x1ad865019693440000, 0x2e904219693440000, 0x128b41819693440000, 0x130b41819693440000, 0x2cb48819693440000, 0x1ac821a19693440000, 0x12c025219693440000, 0x10580d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 137], checked_leaf (checkRow_sound (codes := [0x146769821693440000, 0x1ad8cd021693440000, 0x1a8ae9821693440000, 0x128b5c221693440000, 0x2c769121693440000, 0x2cae9121693440000, 0x16e1a9821693440000, 0x1ac8c1a21693440000, 0x12c0c5221693440000, 0x16c101a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 138], checked_leaf (checkRow_sound (codes := [0x16e065819693440000, 0x135b61019693440000, 0x2d941819693440000, 0x2dd04219693440000, 0x12d029819693440000, 0x146b61819693440000, 0x1a8b61819693440000, 0x128b64219693440000, 0x128b41819693440000, 0x128b48819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268, 145], checked_leaf (checkRow_sound (codes := [0x120ceca09693440000, 0x1b50e5809693440000, 0x1a4aec009693440000, 0x12d02b809693440000, 0x104ceca09693440000, 0x1a4aec009693440000, 0x1b50e5809693440000, 0x128b43809693440000, 0x2cae8809693440000, 0x128ae8809693440000, 0x16e985809693440000, 0x125145809693440000, 0x128945809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268], checked_children (n := 0) [row83, row84, row85, row86, row87, row88] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289], checked_children (n := 1) [row82, row89, row96, row103, row104, row106, row108, row110, row111, row112] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 137, 134], checked_leaf (checkRow_sound (codes := [0x17596600b693440000, 0x2d97080b693440000, 0x12d97400b693440000, 0x186a2580b693440000, 0x1b0b2d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 137], checked_children (n := 0) [row77] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x14d966019693440000, 0x35948819693440000, 0x36a60819693440000, 0x129974019693440000, 0x1b1a25819693440000, 0x1a4b4c019693440000, 0x24345819693440000, 0x2dda5819693440000, 0x126b4c019693440000, 0x166345819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 138], checked_children (n := 0) [row75] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 140, 131], checked_leaf (checkRow_sound (codes := [0x161b0580b693440000, 0x12d9ac00b693440000, 0x35b0580b693440000, 0x18112d80b693440000, 0x2982d80b693440000, 0x351ac80b693440000, 0x1701a580b693440000, 0x125bac00b693440000, 0x17012d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 140], checked_children (n := 0) [row73] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 145, 134], checked_leaf (checkRow_sound (codes := [0x1a839d821693440000, 0x1a5103a21693440000, 0x1ad60d821693440000, 0x1a0a44a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 145, 138], checked_leaf (checkRow_sound (codes := [0x25318a21693440000, 0x2dce0a21693440000, 0x1ac103a21693440000, 0x1ac31d021693440000, 0x1ae844a21693440000, 0x12d60d121693440000, 0x10521d121693440000, 0x13531d021693440000, 0x168844a21693440000, 0x105b05621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 145, 140], checked_leaf (checkRow_sound (codes := [0x1643ac019693440000, 0x1a514d819693440000, 0x2d80d819693440000, 0x1683a5819693440000, 0x128a0d819693440000, 0x12c3ac019693440000, 0x120a0d819693440000, 0x105985819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 145], checked_children (n := 0) [row69, row70, row71] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 146], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 161, 134], checked_leaf (checkRow_sound (codes := [0x1ac18d10c693440000, 0x17494b00c693440000, 0x2d94b10c693440000, 0x1ac626a0c693440000, 0x36963a0c693440000, 0x258c1a0c693440000, 0x1608c1a0c693440000, 0x1468e6a0c693440000, 0x16012d60c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 161, 138], checked_leaf (checkRow_sound (codes := [0x2dcc880c693440000, 0x2d95820c693440000, 0x174b5900c693440000, 0x2d94b10c693440000, 0x1ad85d00c693440000, 0x2c70520c693440000, 0x2d8c1a0c693440000, 0x1ac0e1a0c693440000, 0x160a5d80c693440000, 0x1a0363a0c693440000, 0x16014870c693440000, 0x16006560c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 161, 140], checked_leaf (checkRow_sound (codes := [0x2c999a0c693440000, 0x2cd01a0c693440000, 0x2d90320c693440000, 0x2e9a1a0c693440000, 0x2515980c693440000, 0x25a2320c693440000, 0x2532d21c693440000, 0x1b082b22c693440000, 0x160b00a5c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 161], checked_children (n := 0) [row64, row65, row66] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0x12636b021693440000, 0x106375121693440000, 0x129c2b121693440000, 0x12c668a21693440000, 0x12c675021693440000, 0x26875a21693440000, 0x1a882ba21693440000, 0x1a4a6b021693440000, 0x12c675021693440000, 0x1a0835a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 134], checked_leaf (checkRow_sound (codes := [0x12e31d021693440000, 0x1a9d85821693440000, 0x13532b021693440000, 0x166330a21693440000, 0x28668b21693440000, 0x100acd121693440000, 0x128acd121693440000, 0x130acc161693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x12e325019693440000, 0x29d28819693440000, 0x1a4365019693440000, 0x1a0a25819693440000, 0x1a4a6c019693440000, 0x128165819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x12e91d009693440000, 0x2cd70809693440000, 0x2e958809693440000, 0x1a4b2b009693440000, 0x175625809693440000, 0x12c7ac009693440000, 0x24ac5809693440000, 0x1a511d809693440000, 0x12c7ac009693440000, 0x160ced809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 140], checked_leaf (checkRow_sound (codes := [0x165305819693440000, 0x12c3ac019693440000, 0x24a45819693440000, 0x1701a5819693440000, 0x2ca45819693440000, 0x12c3ac019693440000, 0x160c6d819693440000, 0x105985819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0x1a9c35121693440000, 0x1a9c1d121693440000, 0x36375121693440000, 0x164675021693440000, 0x2ea75821693440000, 0x16c675021693440000, 0x1a8a35821693440000, 0x1448f0a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x12e91d009693440000, 0x2d970809693440000, 0x12eb70809693440000, 0x165705809693440000, 0x2eba5809693440000, 0x1a4b5c009693440000, 0x2cac5809693440000, 0x1a8ba5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261, 161], checked_leaf (checkRow_sound (codes := [0x29d58821693440000, 0x17436b021693440000, 0x1a8375121693440000, 0x174675021693440000, 0x2d8c8a21693440000, 0x175075821693440000, 0x250f5121693440000, 0x16012ba21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261], checked_children (n := 0) [row55, row56, row57, row58, row59, row60, row61, row62] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x126a6b021693440000, 0x105d43321693440000, 0x106a75121693440000, 0x104629a21693440000, 0x2c635221693440000, 0x120235a21693440000, 0x130a2b221693440000, 0x1a4a6b021693440000, 0x184875a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x166865019693440000, 0x259a8219693440000, 0x1a4a65019693440000, 0x130a2c219693440000, 0x1a4a6c019693440000, 0x17006c819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 134], checked_leaf (checkRow_sound (codes := [0x16691d009693440000, 0x2d970809693440000, 0x1a4b2b009693440000, 0x145625809693440000, 0x2cac5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 138], checked_leaf (checkRow_sound (codes := [0x16631d021693440000, 0x2e958221693440000, 0x1a8385821693440000, 0x1ac363021693440000, 0x12e330a21693440000, 0x140668b21693440000, 0x1287a8321693440000, 0x128acd121693440000, 0x34b58321693440000, 0x2cacd121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x14510d819693440000, 0x2c1ac219693440000, 0x2ca0d819693440000, 0x1281ac219693440000, 0x128a45819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x25d58221693440000, 0x185375121693440000, 0x2c635221693440000, 0x168235821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 146], checked_leaf (checkRow_sound (codes := [0x12e91d009693440000, 0x2cb70809693440000, 0x166b70809693440000, 0x12d625809693440000, 0x35ba5809693440000, 0x1a4b5c009693440000, 0x128ac5809693440000, 0x185ba5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x2cd58221693440000, 0x1ac075121693440000, 0x146a6b121693440000, 0x181975121693440000, 0x25635221693440000, 0x258c1a21693440000, 0x168235821693440000, 0x185a75821693440000, 0x16006ba21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265], checked_children (n := 0) [row46, row47, row48, row49, row50, row51, row52, row53] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 131], checked_leaf (checkRow_sound (codes := [0x166b03809693440000, 0x1a4b63009693440000, 0x35b05809693440000, 0x105163809693440000, 0x2cc2d809693440000, 0x2512b809693440000, 0x1a8163809693440000, 0x166b63009693440000, 0x17012d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 133], checked_leaf (checkRow_sound (codes := [0x166b01819693440000, 0x2c931a19693440000, 0x2d904219693440000, 0x1a8161819693440000, 0x2ca45819693440000, 0x128931a19693440000, 0x16892c219693440000, 0x105941819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 134], checked_leaf (checkRow_sound (codes := [0x14521d121693440000, 0x135a29121693440000, 0x12d003321693440000, 0x105159821693440000, 0x2dc0d821693440000, 0x25a23221693440000, 0x1a0a21a21693440000, 0x128a6b121693440000, 0x135a21161693440000, 0x16e003321693440000, 0x160a74a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x105161819693440000, 0x25129819693440000, 0x25a24219693440000, 0x160129819693440000, 0x128a45819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 138], checked_leaf (checkRow_sound (codes := [0x166a19821693440000, 0x2c999a21693440000, 0x2cc21a21693440000, 0x2d823221693440000, 0x1ae821a21693440000, 0x2d21d121693440000, 0x12e169121693440000, 0x105159121693440000, 0x105a03321693440000, 0x1aca19121693440000, 0x2ca6b121693440000, 0x128999a21693440000, 0x12ec21a21693440000, 0x168963221693440000, 0x168821a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x1a4b5c009693440000, 0x1a6a2d809693440000, 0x2dc25809693440000, 0x2511d809693440000, 0x1a882d809693440000, 0x134b5c009693440000, 0x120a2d809693440000, 0x105943809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x16581d809693440000, 0x2d835809693440000, 0x25d75809693440000, 0x12d11d809693440000, 0x2d135809693440000, 0x35975809693440000, 0x2ca2b809693440000, 0x128a2b809693440000, 0x165c35809693440000, 0x125175809693440000, 0x128975809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x2c999a21693440000, 0x2cd01a21693440000, 0x2d903221693440000, 0x2e9a1a21693440000, 0x25159821693440000, 0x25a23221693440000, 0x3532d224693440000, 0x26c2b325693440000, 0x170b00a64693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268], checked_children (n := 0) [row37, row38, row39, row40, row41, row42, row43, row44] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 131], checked_leaf (checkRow_sound (codes := [0x13522b121693440000, 0x131d43121693440000, 0x24c6ba21693440000, 0x2596b221693440000, 0x24741a21693440000, 0x2c22ba21693440000, 0x120a2b221693440000, 0x120c6ba21693440000, 0x16082b221693440000, 0x144868621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 133], checked_leaf (checkRow_sound (codes := [0x35328819693440000, 0x31d60819693440000, 0x12d068819693440000, 0x24c6ca19693440000, 0x2596c219693440000, 0x120c6ca19693440000, 0x16082c219693440000, 0x105868819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 134], checked_leaf (checkRow_sound (codes := [0x2cb58809693440000, 0x12d143809693440000, 0x2d705809693440000, 0x128ac5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 137], checked_leaf (checkRow_sound (codes := [0x29d28819693440000, 0x12d068819693440000, 0x25225819693440000, 0x120a2c219693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 138], checked_leaf (checkRow_sound (codes := [0x35958809693440000, 0x36b18809693440000, 0x12d143809693440000, 0x1a4b5c009693440000, 0x1a50ed809693440000, 0x1ad625809693440000, 0x160b1d809693440000, 0x126b5c009693440000, 0x120ac5809693440000, 0x144944609693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 140], checked_leaf (checkRow_sound (codes := [0x24d5ca09693440000, 0x1a514d819693440000, 0x2dc25809693440000, 0x2511d809693440000, 0x128a0d819693440000, 0x120d5ca09693440000, 0x120a2d809693440000, 0x105943809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 146], checked_leaf (checkRow_sound (codes := [0x2d358821693440000, 0x2d363121693440000, 0x2d363121693440000, 0x185158321693440000, 0x184acc161693440000, 0x180668b21693440000, 0x4b58321693440000, 0x2cacd121693440000, 0x144158321693440000, 0x4acd121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x29b98821693440000, 0x2d86b121693440000, 0x2d86b121693440000, 0x2dc5d821693440000, 0x2cb1d221693440000, 0x1ac0e1a21693440000, 0x2521d821693440000, 0x16081d221693440000, 0x1608c1a21693440000, 0x160068721693440000, 0x2506b121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273], checked_children (n := 0) [row28, row29, row30, row31, row32, row33, row34, row35] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290], checked_children (n := 1) [row27, row36, row45, row54, row63, row67, row68, row72, row74, row76, row78, row79, row80] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [row26, row81, row113, row121, row130, row133] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row24, row25, row134, row268, row520, row726, row741, row755] ?_⟩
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
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row19, row23, row756, row1046, row1052, row1066, row1068, row1076] ?_⟩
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
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row18, row1078, row1116] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row1119, row1155] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
