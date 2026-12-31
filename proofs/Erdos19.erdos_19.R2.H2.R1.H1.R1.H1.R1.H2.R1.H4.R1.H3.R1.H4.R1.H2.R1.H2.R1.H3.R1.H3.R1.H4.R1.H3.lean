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
  decide ((583292035833012514 < prefixKey xs ∧ prefixKey xs ≤ 583292035833037124) ∧ xs[1]?.getD 0 ≠ 2054)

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
private def row1050 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1049 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row1050] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1048 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1047 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1046 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row1047, row1048] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1045 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1044 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row1045] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1043 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1042 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1041 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1040 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row1041, row1042, row1043] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1039 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1038 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row1039] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1037 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row1038, row1040, row1044] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1036 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1035 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1034 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row1035, row1036] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1033 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row1034] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1032 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1031 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row1032] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1030 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1029 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1028 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1027 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1026 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1025 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row1026, row1027, row1028, row1029, row1030] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1024 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1023 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1022 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1021 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1020 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row1021, row1022, row1023, row1024] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1019 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1018 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1017 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1016 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1015 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row1016, row1017, row1018, row1019] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1014 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row1015, row1020, row1025, row1031] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1013 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row1014, row1033, row1037, row1046] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1012 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1011 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row1012] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1010 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row1011] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1009 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1008 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1007 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1006 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row1007, row1008] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1005 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1004 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1003 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row1004, row1005] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1002 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1001 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1000 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row1001, row1002] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row999 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row998 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row997 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row996 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row995 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row996, row997, row998, row999] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row994 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row993 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row992 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row991 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row990 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row991, row992, row993, row994] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row989 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row988 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row987 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row986 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row985 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row984 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row983 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row982 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row983, row984, row985, row986, row987, row988, row989] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row981 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row980 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row979 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row978 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row979, row980, row981] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row977 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row976 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row975 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row974 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row973 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row974, row975, row976, row977] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row972 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row973, row978, row982, row990, row995, row1000, row1003, row1006, row1009] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row971 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row970 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row971] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row969 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row968 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row967 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row966 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row965 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row964 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row963 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row962 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row963, row964, row965, row966, row967, row968, row969] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row961 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row960 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row961] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row959 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row958 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row957 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row956 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row955 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row954 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row953 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row952 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row951 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row950 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row949 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row948 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row947 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row946 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row947, row948, row949, row950, row951, row952, row953, row954, row955, row956, row957, row958, row959] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row945 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row944 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row943 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row942 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row941 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row940 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row941, row942, row943, row944, row945] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row939 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row938 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row937 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row936 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row935 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row934 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row933 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row932 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row933, row934, row935, row936, row937, row938, row939] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row931 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row930 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row929 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row928 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row927 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row926 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row925 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row924 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row923 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row922 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 137, 134], checked_leaf (checkRow_sound (codes := [0x6eb18c21693440000, 0x169966019693440000, 0x14cb74019693440000, 0x21b70819693440000, 0x14cb74019693440000, 0x18cbac019693440000, 0x1b5065819693440000, 0x24a45819693440000, 0x1b182d819693440000, 0x1a8835819693440000, 0x170a65819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row921 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 137], checked_children (n := 0) [row922] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row920 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 138, 133], checked_leaf (checkRow_sound (codes := [0x1adc60819693440000, 0x6cd60c19693440000, 0x13594c019693440000, 0x2e868819693440000, 0x14cb74019693440000, 0x18cb74019693440000, 0x18dc25819693440000, 0x34b41819693440000, 0x13414ca19693440000, 0x1b082d819693440000, 0x146da5819693440000, 0x170b4c819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row919 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 138], checked_children (n := 0) [row920] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row918 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x17514c819693440000, 0x180365819693440000, 0x1acb4c019693440000, 0x2c345819693440000, 0x170b4c819693440000, 0x12d225819693440000, 0x1b0b4c819693440000, 0x144ba8819693440000, 0x1451a5819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row917 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 140], checked_children (n := 0) [row918] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row916 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 145, 134], checked_leaf (checkRow_sound (codes := [0x14e958c21693440000, 0x1ac3ac019693440000, 0x1a5185819693440000, 0x1a1bac019693440000, 0x16622d819693440000, 0x1ac3ac019693440000, 0x24345819693440000, 0x1ac22d819693440000, 0x1653ac019693440000, 0x253a8819693440000, 0x1b0b0d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row915 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 145, 138], checked_leaf (checkRow_sound (codes := [0x10cd58a21693440000, 0x1a532b021693440000, 0x134173a21693440000, 0x12d105621693440000, 0x1a531d021693440000, 0x13521ca21693440000, 0x1a1b2b021693440000, 0x1ac344621693440000, 0x171b43121693440000, 0x10035d121693440000, 0x101a2b121693440000, 0x17432b021693440000, 0x144328621693440000, 0x13032ba21693440000, 0x1b094ca21693440000, 0x1b4a23a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row914 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 145, 140], checked_leaf (checkRow_sound (codes := [0x14535e821693440000, 0x168d4b821693440000, 0x12e35c021693440000, 0x16810c621693440000, 0x1b032ba21693440000, 0x36a0d821693440000, 0x3612ba21693440000, 0x1b510ca21693440000, 0x14532b121693440000, 0x145328621693440000, 0x1453ab121693440000, 0x145903a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row913 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 145], checked_children (n := 0) [row914, row915, row916] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row912 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 146, 133], checked_leaf (checkRow_sound (codes := [0x126b08a19693440000, 0x1a4b29019693440000, 0x160b70819693440000, 0x129d05819693440000, 0x2c345819693440000, 0x1681a5819693440000, 0x1a5b4c019693440000, 0x25345819693440000, 0x1b0b61819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row911 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 146, 137], checked_leaf (checkRow_sound (codes := [0x17594b021693440000, 0x165771021693440000, 0x135983a21693440000, 0x128b70621693440000, 0x16182ba21693440000, 0x2c21ea21693440000, 0x1361aba21693440000, 0x3494ba21693440000, 0x2532d621693440000, 0x10435ea21693440000, 0x1041a9a21693440000, 0x1041aba21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row910 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 146, 140], checked_leaf (checkRow_sound (codes := [0x140acca21693440000, 0x1a8ae9821693440000, 0x36a23a21693440000, 0x1a816c621693440000, 0x16e0cd821693440000, 0x2d0e1a21693440000, 0x1760f4a21693440000, 0x1708e1161693440000, 0x145821621693440000, 0x1350e1161693440000, 0x1450f4a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row909 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 146], checked_children (n := 0) [row910, row911, row912] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row908 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 148], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row907 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161, 134], checked_leaf (checkRow_sound (codes := [0x17634310c693440000, 0x14422b32c693440000, 0x14602b32c693440000, 0x18082b32c693440000, 0x1a585d00c693440000, 0x16c10d21c693440000, 0x16022521c693440000, 0x1a594b00c693440000, 0x2434521c693440000, 0x2996521c693440000, 0x10538521c693440000, 0x1a594b00c693440000, 0x16102b22c693440000, 0x165020a5c693440000, 0x1b4140a5c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row906 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161, 138], checked_leaf (checkRow_sound (codes := [0x175c0b10c693440000, 0x175c0b10c693440000, 0x2c14330c693440000, 0x1a57a900c693440000, 0x14094870c693440000, 0x1a578d00c693440000, 0x35b4b80c693440000, 0x17412b20c693440000, 0x1a8819a0c693440000, 0x16882160c693440000, 0x1b4a6b00c693440000, 0x1b406ba0c693440000, 0x1a981ea0c693440000, 0x10594320c693440000, 0x1a6b4b00c693440000, 0x104b4860c693440000, 0x1b414b14c693440000, 0x1a035ea0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row905 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161, 140], checked_leaf (checkRow_sound (codes := [0x1a4b5900c693440000, 0x2eb5980c693440000, 0x25303a0c693440000, 0x2cb0320c693440000, 0x1aca2160c693440000, 0x13086ba0c693440000, 0x2506b80c693440000, 0x24a1d20c693440000, 0x1a5119a0c693440000, 0x105781a0c693440000, 0x13580ba0c693440000, 0x104b4860c693440000, 0x20b4b10c693440000, 0x14405ea0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row904 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161, 146], checked_leaf (checkRow_sound (codes := [0x170b4b10c693440000, 0x1857a910c693440000, 0x16094160c693440000, 0x21b03a0c693440000, 0x2eb4b80c693440000, 0x2c36560c693440000, 0x1a414ba0c693440000, 0x16421ea0c693440000, 0x14414ba0c693440000, 0x14421ea0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row903 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161], checked_children (n := 0) [row904, row905, row906, row907] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row902 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x13530b02c693440000, 0x16d10e11c693440000, 0x166b4421c693440000, 0x148b4421c693440000, 0x16634310c693440000, 0x16e20d11c693440000, 0x16c34031c693440000, 0x14400d31c693440000, 0x14410d21c693440000, 0x1ac30d01c693440000, 0x2994421c693440000, 0x144b4421c693440000, 0x17590505c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row901 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162, 137], checked_leaf (checkRow_sound (codes := [0x17536300c693440000, 0x16d13320c693440000, 0x14534380c693440000, 0x1a532b00c693440000, 0x148b4460c693440000, 0x1b5a0b10c693440000, 0x144a2314c693440000, 0x1b115d10c693440000, 0x1ad34310c693440000, 0x10516320c693440000, 0x131b6300c693440000, 0x14584460c693440000, 0x2522b10c693440000, 0x1b032ba0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row900 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162, 140], checked_leaf (checkRow_sound (codes := [0x165c1910c693440000, 0x17506b10c693440000, 0x14114394c693440000, 0x16ca0330c693440000, 0x14414170c693440000, 0x1ae0e910c693440000, 0x14506314c693440000, 0x1700c530c693440000, 0x1a8ae910c693440000, 0x180b19a0c693440000, 0x2c223a0c693440000, 0x2536c60c693440000, 0x14580ba0c693440000, 0x202f510c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row899 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162, 145], checked_leaf (checkRow_sound (codes := [0x14e11d14c693440000, 0x2532b14c693440000, 0x16034460c693440000, 0x16e21d10c693440000, 0x14402b30c693440000, 0x16c00870c693440000, 0x14622b10c693440000, 0x14402334c693440000, 0x1a835d10c693440000, 0x14634380c693440000, 0x145303a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row898 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162], checked_children (n := 0) [row899, row900, row901, row902] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row897 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 133], checked_leaf (checkRow_sound (codes := [0x75b84819693440000, 0x60bacc19693440000, 0x145b84819693440000, 0x1a9b2c019693440000, 0x10dd60819693440000, 0x21d2ca19693440000, 0x1a816c819693440000, 0x1419a8819693440000, 0x181a2c819693440000, 0x21d2ca19693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row896 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 134], checked_leaf (checkRow_sound (codes := [0x6ea23c21693440000, 0x759ac019693440000, 0x1a8985819693440000, 0x18d9ac019693440000, 0x101165819693440000, 0x29d65819693440000, 0x1a1bac019693440000, 0x131d45819693440000, 0x101ba8819693440000, 0x1619ac019693440000, 0x181b05819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row895 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 137], checked_leaf (checkRow_sound (codes := [0x75b83821693440000, 0x74aee021693440000, 0x145b83821693440000, 0x1a0af0a21693440000, 0x1a1af5021693440000, 0x171d03a21693440000, 0x29a35821693440000, 0x1311b5a21693440000, 0x21af5121693440000, 0x1611ab121693440000, 0x31d6b821693440000, 0x21d2ba21693440000, 0x184135a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row894 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 138], checked_leaf (checkRow_sound (codes := [0x74c2ba21693440000, 0x7572e021693440000, 0x104c2ba21693440000, 0x1a8785821693440000, 0x131b63021693440000, 0x10dd43821693440000, 0x1a1b2b021693440000, 0x1a915d821693440000, 0x1717a8121693440000, 0x171c18b21693440000, 0x129ba8121693440000, 0x1417a8821693440000, 0x171735021693440000, 0x1a1b43121693440000, 0x171c1c161693440000, 0x184b84a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row893 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 140], checked_leaf (checkRow_sound (codes := [0x1ad963009693440000, 0x136b03809693440000, 0x26963a09693440000, 0x2eb05809693440000, 0x1a57ac009693440000, 0x1ad11d809693440000, 0x2d1ac809693440000, 0x1057a8809693440000, 0x185163809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row892 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 145], checked_leaf (checkRow_sound (codes := [0x75d43121693440000, 0x166c2b121693440000, 0x1a9b2b021693440000, 0x21d2ba21693440000, 0x29d6b821693440000, 0x1a98f5021693440000, 0x21835a21693440000, 0x1711b5821693440000, 0x101d43a21693440000, 0x1618f5021693440000, 0x184b30a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row891 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 146], checked_leaf (checkRow_sound (codes := [0x68dab121693440000, 0x1707a5121693440000, 0x31a1d121693440000, 0x161c1c161693440000, 0x29bab121693440000, 0x1a9a1d121693440000, 0x1a1b06161693440000, 0x1a1b63021693440000, 0x181a1d821693440000, 0x1841aca21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row890 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 148], checked_leaf (checkRow_sound (codes := [0x1adc23809693440000, 0x1a5766009693440000, 0x175963009693440000, 0x12eb03809693440000, 0x1a8b63809693440000, 0x1a87ac809693440000, 0x1a6a1d809693440000, 0x170da5809693440000, 0x144d43809693440000, 0x1647ac009693440000, 0x26963a09693440000, 0x18581d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row889 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 161], checked_leaf (checkRow_sound (codes := [0x75d43121693440000, 0x1aed43121693440000, 0x1ac0f5121693440000, 0x171b2b021693440000, 0x29d6b821693440000, 0x21d28a21693440000, 0x21d2ba21693440000, 0x1a18f5021693440000, 0x21a35821693440000, 0x171c35821693440000, 0x101af0a21693440000, 0x101d43a21693440000, 0x1618f5021693440000, 0x1a5175121693440000, 0x185175821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row888 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259, 162], checked_leaf (checkRow_sound (codes := [0x68dab121693440000, 0x1aeb03121693440000, 0x146785821693440000, 0x21a1d121693440000, 0x161ba3021693440000, 0x141c18961693440000, 0x21ba3161693440000, 0x1b1a1d121693440000, 0x161ba0161693440000, 0x1a9b46121693440000, 0x181163a21693440000, 0x1a1b63021693440000, 0x181a1d821693440000, 0x185b85821693440000, 0x1a5b85121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row887 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259], checked_children (n := 0) [row888, row889, row890, row891, row892, row893, row894, row895, row896, row897] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row886 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 131], checked_leaf (checkRow_sound (codes := [0x18db84819693440000, 0x16e32c019693440000, 0x141b84819693440000, 0x18532cc19693440000, 0x18514c819693440000, 0x3486ca19693440000, 0x1a806c819693440000, 0x145d60819693440000, 0x185a2c819693440000, 0x3486ca19693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row885 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 134], checked_leaf (checkRow_sound (codes := [0x14e82bc21693440000, 0x16c366019693440000, 0x161b74019693440000, 0x164374019693440000, 0x128370819693440000, 0x1a53ac019693440000, 0x105065819693440000, 0x2e86d819693440000, 0x1a880d819693440000, 0x1ac035819693440000, 0x34b4d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row884 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 137], checked_leaf (checkRow_sound (codes := [0x18db83821693440000, 0x16e32b021693440000, 0x161aee021693440000, 0x101b83a21693440000, 0x1642ee021693440000, 0x1661ab121693440000, 0x35a6b821693440000, 0x3486ba21693440000, 0x1a8c75821693440000, 0x104075a21693440000, 0x104db5a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row883 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 138], checked_leaf (checkRow_sound (codes := [0x1adc23809693440000, 0x1b5963009693440000, 0x174744c09693440000, 0x145c23809693440000, 0x164774009693440000, 0x1ac766009693440000, 0x185163809693440000, 0x1b4a1d809693440000, 0x34963a09693440000, 0x1a881d809693440000, 0x185b63809693440000, 0x1a8dac809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row882 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 140], checked_leaf (checkRow_sound (codes := [0x141dab821693440000, 0x140c5d821693440000, 0x1a835d821693440000, 0x1ac363021693440000, 0x1a805d821693440000, 0x170735121693440000, 0x2d3ab121693440000, 0x17085c161693440000, 0x135330161693440000, 0x145984a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row881 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 145], checked_leaf (checkRow_sound (codes := [0x18dd43121693440000, 0x1a98f5021693440000, 0x161c2b121693440000, 0x2c2f5121693440000, 0x1ac2ee021693440000, 0x26a60a21693440000, 0x3486ba21693440000, 0x2686ba21693440000, 0x145d43821693440000, 0x1a50c6a21693440000, 0x1a0c75a21693440000, 0x145075821693440000, 0x145930a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row880 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 146], checked_leaf (checkRow_sound (codes := [0x175963009693440000, 0x165774009693440000, 0x128770809693440000, 0x135b03809693440000, 0x1a895d809693440000, 0x1a8163809693440000, 0x34963a09693440000, 0x34b45809693440000, 0x1451a5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row879 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 148], checked_leaf (checkRow_sound (codes := [0x7682ba21693440000, 0x131b63021693440000, 0x14d774021693440000, 0x1717a5021693440000, 0x141770821693440000, 0x1a972e021693440000, 0x1aca43121693440000, 0x146218961693440000, 0x170c5c161693440000, 0x1ac343121693440000, 0x106943a21693440000, 0x1a8635821693440000, 0x1ac32b021693440000, 0x185a5d821693440000, 0x165385121693440000, 0x170974a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row878 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 161], checked_leaf (checkRow_sound (codes := [0x18dd43121693440000, 0x1a9d43121693440000, 0x1a52f5021693440000, 0x1852f5121693440000, 0x1a52ee021693440000, 0x35a6b821693440000, 0x1a880ba21693440000, 0x2ea6b821693440000, 0x104d43a21693440000, 0x12c0c6a21693440000, 0x20b75121693440000, 0x145db5821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row877 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261, 162], checked_leaf (checkRow_sound (codes := [0x131b2b021693440000, 0x14d133121693440000, 0x176785224693440000, 0x148784225693440000, 0x1a5a43121693440000, 0x171a0b125693440000, 0x170218364693440000, 0x14400b325693440000, 0x10514b224693440000, 0x1ac32b021693440000, 0x101b5d224693440000, 0x144d84225693440000, 0x165d85064693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row876 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261], checked_children (n := 0) [row877, row878, row879, row880, row881, row882, row883, row884, row885, row886] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row875 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 131], checked_leaf (checkRow_sound (codes := [0x16dc0c819693440000, 0x174b4c019693440000, 0x160b41819693440000, 0x185d4c819693440000, 0x1841ad819693440000, 0x1b5165819693440000, 0x1a5929019693440000, 0x16ea21819693440000, 0x128a29819693440000, 0x1a5961019693440000, 0x185b05819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row874 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 133], checked_leaf (checkRow_sound (codes := [0x16cb88819693440000, 0x1b4b08a19693440000, 0x1a590d019693440000, 0x1a4b29019693440000, 0x12d141819693440000, 0x1acb4c019693440000, 0x135c25819693440000, 0x1b5829819693440000, 0x1a882d819693440000, 0x165029819693440000, 0x184bad819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row873 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 137], checked_leaf (checkRow_sound (codes := [0x1acd58809693440000, 0x13592b009693440000, 0x12e903a09693440000, 0x160b43809693440000, 0x1a4b2b009693440000, 0x1acb63009693440000, 0x16ea23809693440000, 0x1a4c2d809693440000, 0x1b582d809693440000, 0x128a2b809693440000, 0x1b0b65809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row872 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 138], checked_leaf (checkRow_sound (codes := [0x13586b021693440000, 0x1a586b021693440000, 0x1a8a0b821693440000, 0x1a5b0b021693440000, 0x13585d021693440000, 0x135c1d821693440000, 0x1b4a0ba21693440000, 0x1b516b821693440000, 0x1a0a23a21693440000, 0x1a594b021693440000, 0x16ea0b821693440000, 0x13614d121693440000, 0x1b4161161693440000, 0x1a814b821693440000, 0x17494b021693440000, 0x174c23161693440000, 0x1b0b69821693440000, 0x1b0961a21693440000, 0x144db4a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row871 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 140], checked_leaf (checkRow_sound (codes := [0x175a5c021693440000, 0x17615ca21693440000, 0x1b514b821693440000, 0x1b0963a21693440000, 0x1a816b821693440000, 0x16eb0b021693440000, 0x1ae14b821693440000, 0x2dc21a21693440000, 0x1b5169821693440000, 0x1b5121a21693440000, 0x2d94b121693440000, 0x14594b121693440000, 0x170d23161693440000, 0x1b5821161693440000, 0x145134a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row870 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 145], checked_leaf (checkRow_sound (codes := [0x16dd18809693440000, 0x1acb63009693440000, 0x12d143809693440000, 0x1a591d009693440000, 0x1b582b809693440000, 0x1b5163809693440000, 0x36945809693440000, 0x1b4a2d809693440000, 0x1a5963009693440000, 0x16502b809693440000, 0x1b0b2d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row869 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 146], checked_leaf (checkRow_sound (codes := [0x168a73121693440000, 0x175a63021693440000, 0x145b0b121693440000, 0x2db0b121693440000, 0x2ea23161693440000, 0x1b514b121693440000, 0x174c23161693440000, 0x16ea0b121693440000, 0x17614c161693440000, 0x1b0961161693440000, 0x185a2b821693440000, 0x1859a3a21693440000, 0x1b0961a21693440000, 0x1b0b69821693440000, 0x145834a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row868 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 148], checked_leaf (checkRow_sound (codes := [0x1ac86b021693440000, 0x1ac86b021693440000, 0x174b0b021693440000, 0x1a8a0b821693440000, 0x1ac85d021693440000, 0x34a2b121693440000, 0x16e14b821693440000, 0x170d23161693440000, 0x12e94b021693440000, 0x13414ba21693440000, 0x25c29821693440000, 0x1b5121a21693440000, 0x1b5169821693440000, 0x1ac94b021693440000, 0x1a814b821693440000, 0x184a23a21693440000, 0x185d6b821693440000, 0x1b5121161693440000, 0x1a0bb4a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row867 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 161], checked_leaf (checkRow_sound (codes := [0x18e343125693440000, 0x2c00bb21693440000, 0x3600bb21693440000, 0x14080bb21693440000, 0x1a585d021693440000, 0x1b5a0b224693440000, 0x16822b224693440000, 0x1a594b021693440000, 0x25345224693440000, 0x299a5225693440000, 0x105343224693440000, 0x1a594b021693440000, 0x12902b224693440000, 0x165180a64693440000, 0x1a6140a64693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row866 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262, 162], checked_leaf (checkRow_sound (codes := [0x128873161693440000, 0x145a0b821693440000, 0x1a594b021693440000, 0x2594b161693440000, 0x26a2b121693440000, 0x146c03961693440000, 0x1ac16b121693440000, 0x126a0b161693440000, 0x1b5169121693440000, 0x1b0b69121693440000, 0x184a23a21693440000, 0x1ac1a3a21693440000, 0x20b75121693440000, 0x1a8bb5821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row865 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262], checked_children (n := 0) [row866, row867, row868, row869, row870, row871, row872, row873, row874, row875] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row864 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 131], checked_leaf (checkRow_sound (codes := [0x171c2c819693440000, 0x1a9c25819693440000, 0x171a2c819693440000, 0x1a996c019693440000, 0x12816c219693440000, 0x17116c819693440000, 0x1ae06c819693440000, 0x12e16c219693440000, 0x25d28219693440000, 0x1a586c019693440000, 0x1b5845819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row863 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 133], checked_leaf (checkRow_sound (codes := [0x169ba0819693440000, 0x13532c019693440000, 0x29d28819693440000, 0x12d068819693440000, 0x1aca6c019693440000, 0x34b48819693440000, 0x13406ca19693440000, 0x12016c219693440000, 0x104d44219693440000, 0x165045819693440000, 0x170a6c819693440000, 0x14412c219693440000, 0x104368819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row862 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 134], checked_leaf (checkRow_sound (codes := [0x16dd18809693440000, 0x135363021693440000, 0x12d143809693440000, 0x1a591d009693440000, 0x1b582b809693440000, 0x171163829693440000, 0x24345819693440000, 0x1ac22d819693440000, 0x1a5963009693440000, 0x16502b809693440000, 0x1b0b0d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row861 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 138], checked_leaf (checkRow_sound (codes := [0x1add18809693440000, 0x135963009693440000, 0x2e958809693440000, 0x164144609693440000, 0x1a511ea09693440000, 0x34b43809693440000, 0x1b4b2b009693440000, 0x168824609693440000, 0x1b5963009693440000, 0x1b581d809693440000, 0x1b5163809693440000, 0x1a6b63009693440000, 0x104b60609693440000, 0x170b63809693440000, 0x1b0b1d809693440000, 0x1b582b809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row860 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 146], checked_leaf (checkRow_sound (codes := [0x141bab121693440000, 0x2d363121693440000, 0x140360721693440000, 0x168d4b121693440000, 0x16012b221693440000, 0x16880c621693440000, 0x140c5d121693440000, 0x160103361693440000, 0x1a035c161693440000, 0x144163221693440000, 0x14614d821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row859 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 148], checked_leaf (checkRow_sound (codes := [0x10e958a21693440000, 0x1ae363021693440000, 0x1a8343821693440000, 0x160344621693440000, 0x17431d021693440000, 0x16e14b821693440000, 0x14402b321693440000, 0x168808721693440000, 0x171b63021693440000, 0x21a1d821693440000, 0x2cb63221693440000, 0x1a915d821693440000, 0x2e943221693440000, 0x1ac32b021693440000, 0x1a822b821693440000, 0x105360621693440000, 0x160143321693440000, 0x1b505c161693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row858 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 161], checked_leaf (checkRow_sound (codes := [0x18dd43121693440000, 0x1a9a33121693440000, 0x2d86b121693440000, 0x140868721693440000, 0x1a585d021693440000, 0x1a1b2b021693440000, 0x16012b221693440000, 0x168821621693440000, 0x13112ba21693440000, 0x21a2b821693440000, 0x16612b221693440000, 0x1a5223a21693440000, 0x25d43221693440000, 0x1a586b021693440000, 0x12c043a21693440000, 0x104a68621693440000, 0x1b406b161693440000, 0x2036b121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row857 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273, 162], checked_leaf (checkRow_sound (codes := [0x14e11d161693440000, 0x160303a21693440000, 0x160344621693440000, 0x16e21d121693440000, 0x14402b321693440000, 0x16c008721693440000, 0x14622b121693440000, 0x144023361693440000, 0x176008b21693440000, 0x146343821693440000, 0x145303a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row856 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273], checked_children (n := 0) [row857, row858, row859, row860, row861, row862, row863, row864] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row855 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 131], checked_leaf (checkRow_sound (codes := [0x134b29019693440000, 0x174b41819693440000, 0x135b01819693440000, 0x29945819693440000, 0x1a8161819693440000, 0x129a25819693440000, 0x1ad161819693440000, 0x35b29819693440000, 0x2c944219693440000, 0x105129819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row854 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 133], checked_leaf (checkRow_sound (codes := [0x134b2b009693440000, 0x1a4b29019693440000, 0x128770809693440000, 0x135b03809693440000, 0x2c345819693440000, 0x1a8163809693440000, 0x35b2b809693440000, 0x25345819693440000, 0x1b0b61819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row853 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 134], checked_leaf (checkRow_sound (codes := [0x13498d019693440000, 0x1a4971019693440000, 0x25b88819693440000, 0x128b81819693440000, 0x10510d819693440000, 0x1a8969819693440000, 0x169135819693440000, 0x1b510d819693440000, 0x24a29819693440000, 0x12e235819693440000, 0x104a2c219693440000, 0x34b69819693440000, 0x170b29819693440000, 0x14412c219693440000, 0x104235819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row852 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 137], checked_leaf (checkRow_sound (codes := [0x1b592b009693440000, 0x1a4b2b009693440000, 0x174b43809693440000, 0x128928609693440000, 0x16cc1d809693440000, 0x24a1d809693440000, 0x1ad163809693440000, 0x17492b009693440000, 0x145904609693440000, 0x170b1d809693440000, 0x1b0b63809693440000, 0x10512b809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row851 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 140], checked_leaf (checkRow_sound (codes := [0x180b2b809693440000, 0x2ca2b809693440000, 0x2ca2b809693440000, 0x2596c609693440000, 0x12d12b809693440000, 0x240f5809693440000, 0x12e0f5809693440000, 0x25a2b809693440000, 0x2596c609693440000, 0x1458f5809693440000, 0x1040f5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row850 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 145], checked_leaf (checkRow_sound (codes := [0x146b4b121693440000, 0x2c7a9121693440000, 0x144141721693440000, 0x25303a21693440000, 0x2694ba21693440000, 0x2532d621693440000, 0x2d819a21693440000, 0x1ad14b821693440000, 0x16621ea21693440000, 0x14414ba21693440000, 0x14411d221693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row849 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 148], checked_leaf (checkRow_sound (codes := [0x1a594b021693440000, 0x175a0b821693440000, 0x143b81821693440000, 0x144b01621693440000, 0x174a0b121693440000, 0x141143961693440000, 0x1aca0b121693440000, 0x141120761693440000, 0x14c163a21693440000, 0x250e9821693440000, 0x1a094ba21693440000, 0x29af5821693440000, 0x1ac85d021693440000, 0x2d823221693440000, 0x185ae9821693440000, 0x185821621693440000, 0x2514b121693440000, 0x1600e8321693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row848 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 161], checked_leaf (checkRow_sound (codes := [0x2902b324693440000, 0xd02b324693440000, 0xd029724693440000, 0x2ca43224693440000, 0x16006b224693440000, 0x168809624693440000, 0x2eb4b821693440000, 0x2995d224693440000, 0x25a2b064693440000, 0x165018a64693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row847 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274, 162], checked_leaf (checkRow_sound (codes := [0x13594b021693440000, 0x175a0b821693440000, 0x2bd61121693440000, 0x140a21721693440000, 0x166a0b121693440000, 0x141143961693440000, 0x1aca0b121693440000, 0x160204761693440000, 0x2ea0b121693440000, 0x1ada0b121693440000, 0x2d2ee121693440000, 0x1ac94b021693440000, 0x2ca23221693440000, 0x2c223a21693440000, 0x145821621693440000, 0x2514b121693440000, 0x202f5121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row846 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274], checked_children (n := 0) [row847, row848, row849, row850, row851, row852, row853, row854, row855] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row845 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276, 131], checked_leaf (checkRow_sound (codes := [0x1acc2b809693440000, 0x1ac735009693440000, 0x175963009693440000, 0x12eb03809693440000, 0x1a8b63809693440000, 0x135961019693440000, 0x12ea21819693440000, 0x1a8b61819693440000, 0x170b33809693440000, 0x1647ac009693440000, 0x2eb2b809693440000, 0x18581d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row844 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276, 137], checked_leaf (checkRow_sound (codes := [0x1acd58809693440000, 0x1a5730a09693440000, 0x1a6b2b009693440000, 0x1a6b2b009693440000, 0x105928609693440000, 0x135963009693440000, 0x12ea23809693440000, 0x1b415d809693440000, 0x1b415d809693440000, 0x1a8b63809693440000, 0x2cd43809693440000, 0x16082c609693440000, 0x146b2b809693440000, 0x144b04609693440000, 0x1b0b63809693440000, 0x1b0b63809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row843 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276, 138], checked_leaf (checkRow_sound (codes := [0x1acb33009693440000, 0x165ba3009693440000, 0x165ba3009693440000, 0x105b84609693440000, 0x1acb1e009693440000, 0x1a6a2b809693440000, 0x1b416b809693440000, 0x1b416b809693440000, 0x2c96c609693440000, 0x1acd63009693440000, 0x1a616b809693440000, 0x1740f5809693440000, 0x1740f5809693440000, 0x165d63009693440000, 0x105d60609693440000, 0x18696b809693440000, 0x25b2c609693440000, 0x1a88f5809693440000, 0x1a88f5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row842 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276, 161], checked_leaf (checkRow_sound (codes := [0x10e21d164693440000, 0x31033b21693440000, 0x2c02b321693440000, 0x2c029721693440000, 0x17425d024693440000, 0x29b03224693440000, 0x16e05d224693440000, 0x1a9a21624693440000, 0x13594b021693440000, 0x21a1d224693440000, 0x2dd4b821693440000, 0x2cb1d221693440000, 0x2e343224693440000, 0x13534b024693440000, 0x12882b221693440000, 0x105348624693440000, 0x25a2b064693440000, 0x26b80a64693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row841 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276, 162], checked_leaf (checkRow_sound (codes := [0x1a986b024693440000, 0x16ea23224693440000, 0x145a23221693440000, 0x145a21621693440000, 0x171a0b124693440000, 0x169a03324693440000, 0x166119161693440000, 0x160044761693440000, 0x3522b121693440000, 0x141a04364693440000, 0x166131161693440000, 0x1600c4361693440000, 0x1a985d024693440000, 0x29a23224693440000, 0x2ca23221693440000, 0x144a21621693440000, 0x17582b064693440000, 0x1700e0a64693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row840 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276], checked_children (n := 0) [row841, row842, row843, row844, row845] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row839 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296], checked_children (n := 1) [row840, row846, row856, row865, row876, row887, row898, row903, row908, row909, row913, row917, row919, row921, row923, row924, row925] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row838 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row837 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row836 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 138, 133], checked_leaf (checkRow_sound (codes := [0x14170560c893440000, 0xceb2901c893440000, 0x14660d223893440000, 0x18bb2901c893440000, 0x16e741621893440000, 0x1a3acc029893440000, 0x17022b223893440000, 0x1ac70d019893440000, 0x1452f421c893440000, 0x19d12921c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row835 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 138], checked_children (n := 0) [row836] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row834 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 140, 131], checked_leaf (checkRow_sound (codes := [0x13514b621893440000, 0x1a56cd021893440000, 0x160a73223893440000, 0x128d4e621893440000, 0x12d199621893440000, 0x1350e9223893440000, 0x10660d223893440000, 0x1a1b59023893440000, 0x1ae70b029893440000, 0x14306422b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row833 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 140], checked_children (n := 0) [row834] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row832 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 161, 134], checked_leaf (checkRow_sound (codes := [0x28c6c10b893440000, 0x145366223893440000, 0x1706a5223953440000, 0x148b05223893440000, 0xba29123893440000, 0x16b14e223893440000, 0x17021d223893440000, 0x12b38d023893440000, 0x1ad21c223893440000, 0x129028363893440000, 0x1ab30d023893440000, 0x175330223893440000, 0x145305223893440000, 0x2d62c223893440000, 0x12ea1d063893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row831 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 161, 138], checked_leaf (checkRow_sound (codes := [0x145c0cb0b893440000, 0x14574430b893440000, 0x1707a1a0b893440000, 0x148b4680b893440000, 0x16318ca0b893440000, 0x16c15c20b893440000, 0x168819a0b893440000, 0x16862980b893440000, 0x12b074a0b893440000, 0x1a9624a0b893440000, 0x1ac14c14b893440000, 0x1ad21c14b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row830 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 161, 140], checked_leaf (checkRow_sound (codes := [0x3562910b893440000, 0x1707a1a0b893440000, 0x16031aa0b953440000, 0x16811c20b893440000, 0x16815980b893440000, 0x1a962e10b893440000, 0x1a87a1a0b893440000, 0x1280e034b893440000, 0x2815994b893440000, 0x14606c223893440000, 0x1617a500b893440000, 0x16062520b893440000, 0x10538580b893440000, 0x2c14894b893440000, 0x2c05d80b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row829 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 161], checked_children (n := 0) [row830, row831, row832] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row828 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162, 133], checked_leaf (checkRow_sound (codes := [0xeb7410b893440000, 0x17614a223913440000, 0x174b43223893440000, 0x148a85223913440000, 0x16b23510b893440000, 0x168620b0b893440000, 0x17523510b893440000, 0x1ab28d023913440000, 0x1ae342223913440000, 0x18514a223913440000, 0x2d685223913440000, 0x12eb43063893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row827 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162, 137], checked_leaf (checkRow_sound (codes := [0x16415a20b953440000, 0x144302a0b953440000, 0x174303a0b893440000, 0x148d8580b893440000, 0x2b82a10b953440000, 0x29700b0b893440000, 0x1ae22e10b893440000, 0x1ac28414b953440000, 0x2d10394b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row826 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162, 140], checked_leaf (checkRow_sound (codes := [0x140199b0b893440000, 0x141102b0b953440000, 0x16810330b893440000, 0x170c01b0b893440000, 0x17096910b893440000, 0x2c15910b893440000, 0x2d80330b893440000, 0x2ea0194b893440000, 0x166c5c00b893440000, 0x140374223893440000, 0x14696320b893440000, 0x10516980b893440000, 0x2ca0b80b893440000, 0x2c21094b953440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row825 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162, 145], checked_leaf (checkRow_sound (codes := [0x1a915c10b893440000, 0x18ea1c10b893440000, 0x16834380b893440000, 0x16834380b893440000, 0x17322e10b893440000, 0x14501d30b893440000, 0x146608b0b893440000, 0x16b10d10b893440000, 0x2981d10b893440000, 0x2d01d30b893440000, 0x2874894b893440000, 0x16639c00b893440000, 0x10515c20b893440000, 0x10560d80b893440000, 0x2c34460b893440000, 0x2c34380b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row824 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162], checked_children (n := 0) [row825, row826, row827, row828] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row823 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 131], checked_leaf (checkRow_sound (codes := [0x17616314b893440000, 0x146784a0b893440000, 0x14dc2b10b893440000, 0xdc18b0b893440000, 0x14dc2b10b893440000, 0xd82e10b893440000, 0x14dc2e10b893440000, 0x2dd8580b893440000, 0x165d8414b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row822 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 133], checked_leaf (checkRow_sound (codes := [0x2968e163913440000, 0x14c17314b893440000, 0x16c785223893440000, 0x68785223893440000, 0x17035d10b893440000, 0x1ad22b10b893440000, 0x29a18363893440000, 0x17522b10b893440000, 0x1a8aa9223913440000, 0x28b8d223893440000, 0x2eb85223893440000, 0x12eb85063893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row821 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 134], checked_leaf (checkRow_sound (codes := [0x2c87314b893440000, 0x14480ba0b893440000, 0x28c23363893440000, 0x168a0b80b893440000, 0x185a4b123893440000, 0x35c03b0b893440000, 0x141a03323893440000, 0x1b0b0d10b893440000, 0x181a04363893440000, 0x1b0a0194b893440000, 0x185a6c223893440000, 0x30b21a0b893440000, 0x160a3094b893440000, 0x186a20a63893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row820 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 145], checked_leaf (checkRow_sound (codes := [0x2e3ab10b893440000, 0x14e15c10b893440000, 0x16834380b893440000, 0x16834460b893440000, 0x185a6310b893440000, 0x18dc2b10b893440000, 0x2d03330b893440000, 0x1a8a0870b893440000, 0x1b1d10b893440000, 0xd82b10b893440000, 0x2d02b30b893440000, 0x1b0a0894b893440000, 0x1a0363a0b893440000, 0x20b6320b893440000, 0x30b8d80b893440000, 0x3534380b893440000, 0x21b4380b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row819 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 146], checked_leaf (checkRow_sound (codes := [0x35d4b10b893440000, 0x3354c10b953440000, 0x14354180b953440000, 0x14554160b913440000, 0x141b2b10b893440000, 0x148b2b10b893440000, 0x30a0bb0b893440000, 0x2916870b893440000, 0x58e910b893440000, 0x30a0bb0b893440000, 0x1680e8d0b893440000, 0x184ad1a0b913440000, 0x2894b80b893440000, 0x28ad520b913440000, 0x2894b80b893440000, 0x210d580b953440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row818 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168, 148], checked_leaf (checkRow_sound (codes := [0x1ac94b00b893440000, 0x1ac94b00b893440000, 0x2c94320b893440000, 0x2c94160b893440000, 0x14632b10b893440000, 0x14632b10b893440000, 0x175a1910b893440000, 0x140a6870b893440000, 0x1468e910b893440000, 0x1468e910b893440000, 0x175a0b10b893440000, 0x140ae830b893440000, 0x14694b80b893440000, 0x1462d580b913440000, 0x14694b80b893440000, 0x1462d580b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row817 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168], checked_children (n := 0) [row818, row819, row820, row821, row822, row823] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row816 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 137], checked_leaf (checkRow_sound (codes := [0x6b946159893440000, 0x19cc2c159893440000, 0x145cee119893440000, 0x18dae8119893440000, 0x29705119893440000, 0x171768119893440000, 0x29c2c159893440000, 0x1a1aeb021893440000, 0x2c16b621893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row815 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 138], checked_leaf (checkRow_sound (codes := [0x45903a19893440000, 0x28d63159893440000, 0x18599c159893440000, 0x1a9aec019893440000, 0x169163119893440000, 0xed40b19893440000, 0x171ae8119893440000, 0x1a9b2b019893440000, 0x29164159893440000, 0x2d705621893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row814 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 140], checked_leaf (checkRow_sound (codes := [0xd8c5119893440000, 0x1ad6ec009893440000, 0x168ae3109893440000, 0x18dcc5119893440000, 0xbb00b19893440000, 0x1756e8109893440000, 0x261630c9893440000, 0x1a575c009893440000, 0x1ad72b009893440000, 0x28b1c0c9893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row813 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 161], checked_leaf (checkRow_sound (codes := [0xb17111a953440000, 0x143a0c21a913440000, 0x1452ec21a913440000, 0xbb05119893440000, 0x17312c21a953440000, 0x16c14b21a913440000, 0x16814c21a913440000, 0x1712ec01a913440000, 0x2c0c135a913440000, 0x2e04175a913440000, 0x17314c21a913440000, 0x1712c4a1a913440000, 0x1702c521a913440000, 0x2e0e885a913440000, 0x2e06961a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row812 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 162], checked_leaf (checkRow_sound (codes := [0x45d73119893440000, 0x16414b21a953440000, 0x141b4321a913440000, 0x169c2b119893440000, 0x141c20b19893440000, 0x169c2b119893440000, 0x14b12d119893440000, 0x2982b119893440000, 0x2d00b31d893440000, 0x18334ca1a913440000, 0x18306d21a913440000, 0x18514b21a913440000, 0x1a814175a913440000, 0x2d183c5a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row811 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259, 168], checked_leaf (checkRow_sound (codes := [0x176163159893440000, 0x146784a19893440000, 0x14dc2b119893440000, 0xdc18b19893440000, 0x14dc2b119893440000, 0xd82e119893440000, 0x14dc2e119893440000, 0x2dd85819893440000, 0x165d84159893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row810 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259], checked_children (n := 0) [row811, row812, row813, row814, row815, row816] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row809 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304], checked_children (n := 1) [row810, row817, row824, row829, row833, row835, row837, row838] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row808 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row807 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 138, 133], checked_leaf (checkRow_sound (codes := [0x1abb9880d893440000, 0xe636b00c893440000, 0x252e860c893440000, 0x1ac2eb00c893440000, 0x257a880b893440000, 0x1a572b00d893440000, 0x14598d119893440000, 0x17090e22b893440000, 0x168ccd819893440000, 0x128c6c22b893440000, 0x2b188959893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row806 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 138], checked_children (n := 0) [row807] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row805 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 140, 131], checked_leaf (checkRow_sound (codes := [0x14564b12c893440000, 0x16031822b893440000, 0x14584b62c893440000, 0x16060e22b893440000, 0x28c45d19893440000, 0x16819832b893440000, 0x1a8b8d819893440000, 0x12860c22b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row804 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 140], checked_children (n := 0) [row805] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row803 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162, 133], checked_leaf (checkRow_sound (codes := [0x12e31d00b893440000, 0x21ae860c893440000, 0x21d5880b893440000, 0x1a436b00b893440000, 0x166330a0b893440000, 0x15880d21c893440000, 0x158a4e81d893440000, 0x15833521c893440000, 0x16884dc1c893440000, 0x16885d21c893440000, 0x16880d21c893440000, 0x2c0f510b893440000, 0x12816b80b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row802 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162, 137], checked_leaf (checkRow_sound (codes := [0x16685d00b893440000, 0x25d5820b893440000, 0x1a82c521c893440000, 0x1a4a6b00b893440000, 0x12e330a0b893440000, 0x15882b20c893440000, 0x17087560c893440000, 0x158b0860c893440000, 0x1a805874c893440000, 0x16805d60c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row801 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162, 140], checked_leaf (checkRow_sound (codes := [0x16006b21d893440000, 0x1603a521d893440000, 0x170841a1c893440000, 0x168c5d80b893440000, 0x16806b21c893440000, 0x128ae320d893440000, 0x16883160c893440000, 0x2c14b10b893440000, 0x2c1a305d893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row800 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162, 145], checked_leaf (checkRow_sound (codes := [0x252e860c893440000, 0x21b9880b893440000, 0x17404560c893440000, 0x15c04560c893440000, 0x168c5d80b893440000, 0x16882b20c893440000, 0x1a8b0160c893440000, 0x2c06870b893440000, 0x2c06b10b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row799 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162], checked_children (n := 0) [row800, row801, row802, row803] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row798 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168, 131], checked_leaf (checkRow_sound (codes := [0x75c2b80b893440000, 0x758ee00b893440000, 0x104c2ba0b893440000, 0x1a830521c893440000, 0x1418f0a0b893440000, 0x141d4380b893440000, 0x1450f032b893440000, 0x14480b22b893440000, 0x145c4b82b893440000, 0x14484322b893440000, 0x1681b032b893440000, 0x128a3094b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row797 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168, 134], checked_leaf (checkRow_sound (codes := [0x1aea5880b893440000, 0x13586b00b893440000, 0x131b4b023893440000, 0x3435821c893440000, 0x1a4b4b00b893440000, 0x108b43223893440000, 0x14434322b893440000, 0x146183363893440000, 0x14594b10b893440000, 0x145a43223893440000, 0x1419a322b893440000, 0x128da1a0b893440000, 0x128a40363893440000, 0x2893506b893440000, 0x128d80363893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row796 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168, 146], checked_leaf (checkRow_sound (codes := [0x13426b02b893440000, 0x13594b00b893440000, 0x171a2b223893440000, 0x188b43223893440000, 0x12894160b893440000, 0x146a6b80b893440000, 0x145a2320b893440000, 0x14195d223893440000, 0x14590160b893440000, 0x128d19a0b893440000, 0x128d4b80b893440000, 0x1a891d20b893440000, 0x12814386b893440000, 0x2891d06b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row795 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168, 148], checked_leaf (checkRow_sound (codes := [0x1aea5880b893440000, 0x1ac26b023893440000, 0x13594b00b893440000, 0x1a534b023893440000, 0x10594320b893440000, 0x10594160b893440000, 0x145233223893440000, 0x144bab223893440000, 0x14434b12b893440000, 0x141948623893440000, 0x145c6b80b893440000, 0x14422b223893440000, 0x144d2b20b893440000, 0x144b0160b893440000, 0x128d4b80b893440000, 0x1a831d223893440000, 0x28983363893440000, 0x1a899d223893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168], checked_children (n := 0) [row795, row796, row797, row798] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 176, 131], checked_leaf (checkRow_sound (codes := [0x6cc2b60c893440000, 0x458c560c893440000, 0xc4c0d21c893440000, 0xe830521c893440000, 0x143c0d21c893440000, 0x144cf322c893440000, 0x14532821c893440000, 0x143b2e21c893440000, 0x143a0c21c893440000, 0x14560b22c893440000, 0x14073066c893440000, 0x15816885c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 176], checked_children (n := 0) [row793] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321], checked_children (n := 1) [row792, row794, row799, row804, row806, row808] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 261, 131], checked_leaf (checkRow_sound (codes := [0x16b33082b293440000, 0x12e8cc02b293440000, 0x12993062b293440000, 0x11893022b293440000, 0x19d83122b893440000, 0x14590c62b293440000, 0x15890422b293440000, 0x170acc82b293440000, 0x2c0352e3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 261], checked_children (n := 0) [row789] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 262, 131], checked_leaf (checkRow_sound (codes := [0xf5985819293440000, 0xe6b25019293440000, 0x166985819293440000, 0x1ac06022b693440000, 0x13576c019293440000, 0x101cc580c693440000, 0x1a566c01c293440000, 0x164045223693440000, 0x144765819293440000, 0x16c00632b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 262, 133], checked_leaf (checkRow_sound (codes := [0x14b9a881d293440000, 0x12e8e5019293440000, 0x219a861d293440000, 0x12e2e501c293440000, 0x135725019293440000, 0x145925619293440000, 0x2ca058d9293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 262], checked_children (n := 0) [row786, row787] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266, 131], checked_leaf (checkRow_sound (codes := [0xf198581d293440000, 0xe6a6501c293440000, 0x11898521c293440000, 0x1ac0e0229693440000, 0x104a5ea23293440000, 0x141cc580c693440000, 0x120b5d223293440000, 0x1640c5221693440000, 0x17092322b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266, 133], checked_leaf (checkRow_sound (codes := [0x14d9a881b293440000, 0x164c6501b293440000, 0x12e32501b293440000, 0x239a821d293440000, 0x13566501c293440000, 0x17092521b293440000, 0x2c80435b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266, 134], checked_leaf (checkRow_sound (codes := [0x14cd5882b293440000, 0xe6b2b00c293440000, 0x12e32b023293440000, 0x23b28221693440000, 0x13572b00c293440000, 0x104af4a0b293440000, 0x101ac5821693440000, 0x1a094580b293440000, 0x1a0963a0b293440000, 0x16402c219693440000, 0x2c820359693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266, 261], checked_leaf (checkRow_sound (codes := [0x34f19a881d293440000, 0x5563c6501c293440001, 0x359c36501c293440000, 0x542b9a821c293440000, 0x553566501c293440000, 0x557092622b293440000, 0x156898612b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266], checked_children (n := 0) [row781, row782, row783, row784] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268, 131], checked_leaf (checkRow_sound (codes := [0x135a6c01b293440000, 0x14163580c693440000, 0x16631c02b293440000, 0x1a096c21b293440000, 0x1ad2c422c693440000, 0x144a6581b293440000, 0x160a2521b293440000, 0x16c1a5109693440000, 0x1ac8c4a09693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268, 133], checked_leaf (checkRow_sound (codes := [0x144a6382b293440000, 0x160a2322b293440000, 0x16c1a1129693440000, 0x16c0c4229693440000, 0x168981129693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268, 134], checked_leaf (checkRow_sound (codes := [0x135b6300b293440000, 0x101635823293440000, 0x1662e5023293440000, 0x25a44623293440000, 0x25b8380b293440000, 0x1ad22521c693440000, 0x144b2b80b293440000, 0x1ac821a19693440000, 0x16c025219693440000, 0x2e840b19693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268, 138], checked_leaf (checkRow_sound (codes := [0x1063ab82b293440000, 0x18163182c693440000, 0x16022462b293440000, 0x1a096322b293440000, 0x1a0acd82b293440000, 0x1ad62520c693440000, 0x19d829629893440000, 0x170b2b223293440000, 0x1708cca23293440000, 0x12880e161693440000, 0x128840ba1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268, 259], checked_leaf (checkRow_sound (codes := [0x3534a5d023293440000, 0x454163580c693440000, 0x35a435d023293440000, 0x3426a1d223293440000, 0x45ad2c422c693440000, 0x3544c6682b293440000, 0x456062622b293440000, 0x152c18dc21693440000, 0x532c2c6a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268], checked_children (n := 0) [row775, row776, row777, row778, row779] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a97a8121693440000, 0x1353a8121693440000, 0x12b385121693440000, 0x164c5d021693440000, 0x1a4b4d021693440000, 0x2c2c5a21693440000, 0x120ac5221693440000, 0x24ba8221693440000, 0x12c3a8a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 133], checked_leaf (checkRow_sound (codes := [0x169770821693440000, 0x35370821693440000, 0x1a594d021693440000, 0x233a8a21693440000, 0x100ba8321693440000, 0x145385121693440000, 0x135065a21693440000, 0x1b4165221693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 134], checked_leaf (checkRow_sound (codes := [0x169ba0819693440000, 0x35d60809693440000, 0x1a596c009693440000, 0x164c6c019693440000, 0x1a4b6c009693440000, 0x160941819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 138], checked_leaf (checkRow_sound (codes := [0x16bba0809693440000, 0x1a58ec009693440000, 0x2bd28809693440000, 0x12d628809693440000, 0x1a4aec009693440000, 0x160943809693440000, 0x160ae5809693440000, 0x166a05809693440000, 0x16cc25809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a4aec009693440000, 0x1a4aec009693440000, 0x25943809693440000, 0x25625809693440000, 0x136b45809693440000, 0x165d05809693440000, 0x125145809693440000, 0x174165809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 262], checked_leaf (checkRow_sound (codes := [0x5569ba0819693440000, 0x1435d60819693440000, 0x55a586c019693440000, 0x5564c6c019693440000, 0x15a436c019693440000, 0x5560941819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273, 268], checked_leaf (checkRow_sound (codes := [0x65452f5821693440000, 0x35ad865021693440000, 0x4528a0ba21693440000, 0x652866ca21693440000, 0x3546a65121693440000, 0x152e946a21693440000, 0x156e104a21693440000, 0x3568c45121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273], checked_children (n := 0) [row767, row768, row769, row770, row771, row772, row773] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 131], checked_leaf (checkRow_sound (codes := [0xf696c019293440000, 0x175b84819293440000, 0x15e968819293440000, 0x135744819293440000, 0x1a572c019293440000, 0x1aba2c819293440000, 0x3562c819293440000, 0x11eb2c019293440000, 0x17476c019293440000, 0x103a25819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 133], checked_leaf (checkRow_sound (codes := [0xf6b23029293440000, 0x1a5943831293440000, 0x166b20629293440000, 0x34623829293440000, 0x15e923029293440000, 0x16cd200e9293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 134], checked_leaf (checkRow_sound (codes := [0x16690d019693440000, 0x2dd08819693440000, 0x1a4b29019693440000, 0x35958819293440000, 0x1ad225819693440000, 0x1a4aec019293440000, 0x23945819293440000, 0x1ac10d819693440000, 0x134b5c019293440000, 0x16606d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 138], checked_leaf (checkRow_sound (codes := [0x12e91d019293440000, 0x1a4b2b019293440000, 0x2cb58819293440000, 0x12d158819293440000, 0x136a25819293440000, 0x35d2d819293440000, 0x136a2d819293440000, 0x1a5c2d819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 140], checked_leaf (checkRow_sound (codes := [0x135a23819293440000, 0x2dd63819293440000, 0x2ca24619293440000, 0x3412b819293440000, 0x158b04621293440000, 0x185d2b119293440000, 0x128b28621293440000, 0x144b640d9293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 145], checked_leaf (checkRow_sound (codes := [0x185173121293440000, 0x146a05721293440000, 0x1d805721293440000, 0x2d7ab821293440000, 0x2cac4621293440000, 0x25b1d621293440000, 0x2ca05721293440000, 0x168c058e1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 261], checked_leaf (checkRow_sound (codes := [0x152e725019293440001, 0x44259a8619293440000, 0x45a4765019293440000, 0x5426a2c619293440000, 0x55a4aec019293440000, 0x35b316c819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274, 268], checked_leaf (checkRow_sound (codes := [0x6535a23819293440000, 0x64259a3a19293440000, 0x542ca24619293440000, 0x5435163819293440000, 0x5528ac5819293440000, 0x553592b019293440000, 0x3520b58819293440000, 0x6544b640d9293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274], checked_children (n := 0) [row758, row759, row760, row761, row762, row763, row764, row765] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 131], checked_leaf (checkRow_sound (codes := [0x15e983829293440000, 0x135723009a93440000, 0x134983629293440000, 0x1a571c029293440000, 0x10662c809693440000, 0x1750dc829293440000, 0x16081c629293440000, 0x24ce0629293440000, 0x2c823629293440000, 0x1a5723029293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 133], checked_leaf (checkRow_sound (codes := [0x15d9a8819293440000, 0x134760a19293440000, 0x259a8619293440000, 0x1a4765019293440000, 0x133965019293440000, 0x19d1a5819293440000, 0x25a2c619293440000, 0x1a476c019293440000, 0x160b2c0d9293440000, 0x1b316c819293440000, 0x1700ec819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 134], checked_leaf (checkRow_sound (codes := [0x175c21819693440000, 0x175961019693440000, 0x175c21819693440000, 0x15cb74019293440000, 0x13595c019293440000, 0x19d9a5019293440000, 0x185a21819693440000, 0x35b61819693440000, 0x1b082d819293440000, 0x34b43819293440000, 0x185b61819693440000, 0x174b58819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 138], checked_leaf (checkRow_sound (codes := [0x16cd58819293440000, 0x12e919019a93440000, 0x1a4b2b019293440000, 0x133b2b021293440000, 0x118b28621293440000, 0x1a58e5019293440000, 0x146629821693440000, 0x16862c621293440000, 0x1b582b819293440000, 0x15c02c621293440000, 0x19d1ac621293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 140], checked_leaf (checkRow_sound (codes := [0x1a5963019293440000, 0x12ea23819293440000, 0x2eb63819293440000, 0x2ca24619293440000, 0x2c62d819293440000, 0x1a5a1d819293440000, 0x35163819293440000, 0x128745819293440000, 0x174b58819293440000, 0x120b58819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 145], checked_leaf (checkRow_sound (codes := [0x173cc5121293440000, 0x2815e721293440000, 0x146a05721293440000, 0x1ca05721293440000, 0x1a571d021293440000, 0x1750dd821293440000, 0x2c744621293440000, 0x16081d621293440000, 0x24cc5621293440000, 0x15c105621293440000, 0x2c145721293440000, 0x2c9450e1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 146], checked_leaf (checkRow_sound (codes := [0x133b19021a93440000, 0x16d81e121293440000, 0x166b44621293440000, 0x158b60621293440000, 0x26741121693440000, 0x16e6c5121293440000, 0x144740721293440000, 0x1440c5721293440000, 0x25159621893440000, 0x1a571d021293440000, 0x158944621293440000, 0x160b60621293440000, 0x16cd050e1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 259], checked_leaf (checkRow_sound (codes := [0x14f5b84819293440000, 0x14e0d6cc19293440000, 0x1575b84819293440000, 0x15a3b2c019293440000, 0x151dd44819293440000, 0x142bd6c819293440000, 0x15ab16c819293440000, 0x141d9a8819293440000, 0x1433a2c819293440000, 0x1518d2ca19293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276, 266], checked_leaf (checkRow_sound (codes := [0x156cd58819293440000, 0x1534b18a19293440000, 0x15a4b2b019293440000, 0x15a591d019293440000, 0x1528b58819293440000, 0x15acaec019293440000, 0x1505c25819293440000, 0x15a882d819293440000, 0x15b582b819293440000, 0x152d01d819293440000, 0x15a0bad819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276], checked_children (n := 0) [row748, row749, row750, row751, row752, row753, row754, row755, row756] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 131], checked_leaf (checkRow_sound (codes := [0x14bba8123293440000, 0x1317a8123293440000, 0x1287a8323293440000, 0x13521d123293440000, 0x1a4acd023293440000, 0x1a4a5d023293440000, 0x13581d223293440000, 0x120345623293440000, 0x1640c8a23293440000, 0x243a8623293440000, 0x12c7a8223293440000, 0x13474d023293440000, 0x14480d623293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 133], checked_leaf (checkRow_sound (codes := [0x14bb70823293440000, 0xc770a23293440000, 0x2c770223293440000, 0x1a98ed023293440000, 0x1003a8723293440000, 0x207a8363293440000, 0x120acd163293440000, 0x160065623293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 134], checked_leaf (checkRow_sound (codes := [0x14bba082b293440000, 0x31d6081b293440000, 0x3532881b293440000, 0x1a98ec02b293440000, 0x1a4aec00b293440000, 0x1a4a6c01b293440000, 0x16c38382b293440000, 0x12d0c580b293440000, 0x13476c00b293440000, 0x1742e882b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 138], checked_leaf (checkRow_sound (codes := [0x14dba081b293440000, 0x2cba021b293440000, 0x2ca6881b293440000, 0x135a6c01b293440000, 0x12d06881b293440000, 0x1a4a6c01b293440000, 0x13582c21b293440000, 0x1a8b2981b293440000, 0x12d04581b293440000, 0x12d20581b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 140], checked_leaf (checkRow_sound (codes := [0x1a4a6c01b293440000, 0x1a436c01b293440000, 0x2ca2c21b293440000, 0x2cb4181b293440000, 0x1ad84581b293440000, 0x1a534581b293440000, 0x12cd4421b293440000, 0x134a6c01b293440000, 0x17436881b293440000, 0x120a6881b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 145], checked_leaf (checkRow_sound (codes := [0x16b385123293440000, 0xd7a8823293440000, 0x2c7a8223293440000, 0x2d85d123293440000, 0x1ad8cd023293440000, 0x1ad85d023293440000, 0x174a1d223293440000, 0x160305623293440000, 0x24385623293440000, 0x164218a23293440000, 0x207a8363293440000, 0x4acd123293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 146], checked_leaf (checkRow_sound (codes := [0x33d6080b293440000, 0x358e880b293440000, 0x12d0e880b293440000, 0x24ceca0b293440000, 0x2c96c60b293440000, 0x13476c00b293440000, 0x120ae880b293440000, 0x14482c60b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 148], checked_leaf (checkRow_sound (codes := [0x15dba080b293440000, 0x2bd2880b293440000, 0x1358ec00b293440000, 0x128ae880b293440000, 0x1ac76c00b293440000, 0x1340eca0b293440000, 0x34b4380b293440000, 0x120a2c60b293440000, 0x24d4460b293440000, 0x12d0c580b293440000, 0x17476880b293440000, 0x12076880b293440000, 0x16012c60b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 262], checked_leaf (checkRow_sound (codes := [0x556bba080b293440000, 0x3435d2880b293440000, 0x642cae880b293440000, 0x4535aec00b293440000, 0x55a4aec00b293440000, 0x35a462ca0b293440000, 0x342cae880b293440000, 0x452d0c580b293440000, 0x353476c00b293440000, 0x356c0c580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 268], checked_leaf (checkRow_sound (codes := [0x6545675823293440000, 0x552e2ec023293440000, 0x6528aec223293440000, 0x65a8b59823293440000, 0x642d665123293440000, 0x142d2e5123293440000, 0x3528c2c223293440000, 0x55282f4a23293440000, 0x15682f5823293440000, 0x1568320a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 274], checked_leaf (checkRow_sound (codes := [0x5433d6080b293440000, 0x64358e880b293440000, 0x552d0e880b293440000, 0x6424ceca0b293440000, 0x642c96c60b293440000, 0x353476c00b293440000, 0x3520ae880b293440000, 0x554482c60b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289, 276], checked_leaf (checkRow_sound (codes := [0x155dba080b293440000, 0x142bd2880b293440000, 0x15358ec00b293440000, 0x1528ae880b293440000, 0x15ac76c00b293440000, 0x15340eca0b293440000, 0x1434b4380b293440000, 0x1520a2c60b293440000, 0x1424d4460b293440000, 0x152d0c580b293440000, 0x157476880b293440000, 0x152076880b293440000, 0x156012c60b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289], checked_children (n := 0) [row735, row736, row737, row738, row739, row740, row741, row742, row743, row744, row745, row746] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 131], checked_leaf (checkRow_sound (codes := [0x14e96c00b693440000, 0x175d0580b693440000, 0x1a896880b693440000, 0x131b4480b693440000, 0x2522580b693440000, 0x1a822c80b693440000, 0x16022580b693440000, 0x1a032ca0b693440000, 0x130b6580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 133], checked_leaf (checkRow_sound (codes := [0x10eb2102b693440000, 0x1a5829833693440000, 0x166b2022b693440000, 0x16022182b693440000, 0x1a836182b693440000, 0x1351a086b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 134], checked_leaf (checkRow_sound (codes := [0x16691d00b293440000, 0x2d97080b293440000, 0x1a4b2b00b293440000, 0x14562580b293440000, 0x2cac580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 138], checked_leaf (checkRow_sound (codes := [0x12e90d00b693440000, 0x2e94880b693440000, 0x2592820b693440000, 0x1a4b2900b693440000, 0x12d14180b693440000, 0x101a2580b693440000, 0x160b0d80b693440000, 0x1a832d80b693440000, 0x1a510d80b693440000, 0x1a036d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 140], checked_leaf (checkRow_sound (codes := [0x10516180b693440000, 0x2512980b693440000, 0x25a2420b693440000, 0x16012980b693440000, 0x1a8b04223693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 145], checked_leaf (checkRow_sound (codes := [0x29d2880b693440000, 0x12d06880b693440000, 0x2522580b693440000, 0x120a2c20b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 146], checked_leaf (checkRow_sound (codes := [0x12e91d00b293440000, 0x2cb7080b293440000, 0x166b7080b293440000, 0x12d62580b293440000, 0x35ba580b293440000, 0x1a4b5c00b293440000, 0x128ac580b293440000, 0x185ba580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 148], checked_leaf (checkRow_sound (codes := [0x13592900b693440000, 0x1a592b00b293440000, 0x166b7080b293440000, 0x135a2180b693440000, 0x2c62d80b293440000, 0x1681a580b293440000, 0x1a8b2980b693440000, 0x12874580b293440000, 0x17016380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 161], checked_leaf (checkRow_sound (codes := [0x185171123693440000, 0x144205323693440000, 0x146a05323693440000, 0x180945323693440000, 0x25229823693440000, 0x25a44223693440000, 0x26329a23693440000, 0x25b05063693440000, 0x35985063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 261], checked_leaf (checkRow_sound (codes := [0x352e32500b693440001, 0x5429d2880b693440000, 0x45a436500b693440000, 0x15a0a2580b693440000, 0x55a4a6c00b693440000, 0x152816580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 268], checked_leaf (checkRow_sound (codes := [0x650516180b693440000, 0x542512980b693440000, 0x5425a2420b693440000, 0x556012980b693440000, 0x5328a4580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 273], checked_leaf (checkRow_sound (codes := [0x5429d2880b693440000, 0x552d06880b693440000, 0x142522580b693440000, 0x5520a2c20b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290, 276], checked_leaf (checkRow_sound (codes := [0x353592900b693440001, 0x15a592b00b293440000, 0x1566b7080b293440000, 0x6535a2180b693440000, 0x142c62d80b293440000, 0x15681a580b293440000, 0x65a8b2980b693440000, 0x152874580b293440000, 0x157016380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290], checked_children (n := 0) [row721, row722, row723, row724, row725, row726, row727, row728, row729, row730, row731, row732, row733] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 131], checked_leaf (checkRow_sound (codes := [0x169b8481b293440000, 0x174a6c01b293440000, 0x104b8421b293440000, 0x160a6881b293440000, 0x1b586c01b293440000, 0x1b516181b293440000, 0x2c82c21b293440000, 0x1ad06c81b293440000, 0x128a4581b293440000, 0x299a881b293440000, 0x10582c21b293440000, 0x10686ca1b293440000, 0x10506581b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 133], checked_leaf (checkRow_sound (codes := [0x1a99a881b293440000, 0x126a60a1b293440000, 0x131b2501b293440000, 0x259a821b293440000, 0x1a4a6501b293440000, 0x1a91a581b293440000, 0x105a2c21b293440000, 0x1a5a6c01b293440000, 0x144b2c21b293440000, 0x170c6c81b293440000, 0x1b036c81b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 134], checked_leaf (checkRow_sound (codes := [0x1acd5880b293440000, 0x13592b00b293440000, 0x131b2b023293440000, 0x160b4380b293440000, 0x1a4b2b00b293440000, 0x1b596300b293440000, 0x1b516380b293440000, 0x24a4581b293440000, 0x1b182d81b293440000, 0x128a2b80b293440000, 0x170a6581b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 138], checked_leaf (checkRow_sound (codes := [0x18dd18a23293440000, 0x12e32b023293440000, 0x171b63023293440000, 0x2cd58223293440000, 0x1a8343823293440000, 0x1a5363023293440000, 0x128328623293440000, 0x1b5363023293440000, 0x18d19d823293440000, 0x100a5d123293440000, 0x170103363293440000, 0x1b115c163293440000, 0x1a822b823293440000, 0x16102c623293440000, 0x25143323293440000, 0x165008723293440000, 0x144b63223293440000, 0x170a5d823293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 140], checked_leaf (checkRow_sound (codes := [0x148bab823293440000, 0x16dc0b823293440000, 0x2e21d823293440000, 0x2c163223293440000, 0x2dc0d823293440000, 0x2d32b123293440000, 0x141128723293440000, 0x14412b223293440000, 0x145844623293440000, 0x128103363293440000, 0x13521c163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 145], checked_leaf (checkRow_sound (codes := [0x169d43123293440000, 0x141d6b123293440000, 0x165a33223293440000, 0x14c168623293440000, 0x1b586b023293440000, 0x2d843a23293440000, 0x2c82b223293440000, 0x2686ba23293440000, 0x21d43a23293440000, 0x161105623293440000, 0x144b2b223293440000, 0x14406ba23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 146], checked_leaf (checkRow_sound (codes := [0x1b592b00b293440000, 0x1a4b2b00b293440000, 0x174b4380b293440000, 0x12892860b293440000, 0x16cc1d80b293440000, 0x24a1d80b293440000, 0x1ad16380b293440000, 0x17492b00b293440000, 0x14590460b293440000, 0x170b1d80b293440000, 0x1b0b6380b293440000, 0x10512b80b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 148], checked_leaf (checkRow_sound (codes := [0x1acd5880b293440000, 0x1a5730a0b293440000, 0x1a6b2b00b293440000, 0x1a6b2b00b293440000, 0x10592860b293440000, 0x13596300b293440000, 0x12ea2380b293440000, 0x1b415d80b293440000, 0x1b415d80b293440000, 0x1a8b6380b293440000, 0x2cd4380b293440000, 0x16082c60b293440000, 0x146b2b80b293440000, 0x144b0460b293440000, 0x1b0b6380b293440000, 0x1b0b6380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 161], checked_leaf (checkRow_sound (codes := [0x1a9d43123293440000, 0x144a33223293440000, 0x144a6b123293440000, 0x1a586b023293440000, 0x160328623293440000, 0x1a586b023293440000, 0x2ca2b223293440000, 0x1b1a23a23293440000, 0x2ea6b823293440000, 0x160843a23293440000, 0x21d43a23293440000, 0x161105623293440000, 0x14406ba23293440000, 0x1b036b823293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 162], checked_leaf (checkRow_sound (codes := [0x13532b023293440000, 0x16d133123293440000, 0x141b43223893440000, 0x166b43223893440000, 0x160341623893440000, 0x1b5a0b123293440000, 0x14620b123a93440000, 0x144340363893440000, 0x14600b323a93440000, 0x105163223293440000, 0x1ac31d023293440000, 0x145844623293440000, 0x144143a63893440000, 0x144143a63893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 259], checked_leaf (checkRow_sound (codes := [0x35a91ab123293440000, 0x356e06b123293440000, 0x3505d43223293440000, 0x6501af5123293440000, 0x158caf5023293440000, 0x65b406ba23293440000, 0x3534175223293440000, 0x3526075a23293440000, 0x35a0a46a23293440000, 0x15a11aba23293440000, 0x3505a2b223293440000, 0x35a5a6b023293440000, 0x3504075a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 261], checked_leaf (checkRow_sound (codes := [0x6569b83823293440000, 0x3574a6b023293440001, 0x154caee023293440000, 0x5504b83223293440000, 0x154caee023293440000, 0x15291ab123293440000, 0x550582b223293440000, 0x650686ba23293440000, 0x3520bb5223293440000, 0x15a0335a23293440000, 0x15a0335a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 262], checked_leaf (checkRow_sound (codes := [0x35acd5880b293440000, 0x353592b00b293440001, 0x352e903a0b293440000, 0x6560b4380b293440000, 0x35a4b2b00b293440000, 0x45acb6300b293440000, 0x656ea2380b293440000, 0x35a4c2d80b293440000, 0x35b582d80b293440000, 0x4528a2b80b293440000, 0x35b0b6580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296, 276], checked_leaf (checkRow_sound (codes := [0x15acd5880b293440000, 0x15a5730a0b293440000, 0x15a6b2b00b293440000, 0x15a6b2b00b293440000, 0x150592860b293440000, 0x153596300b293440000, 0x152ea2380b293440000, 0x15b415d80b293440000, 0x15b415d80b293440000, 0x15a8b6380b293440000, 0x142cd4380b293440000, 0x156082c60b293440000, 0x1546b2b80b293440000, 0x1544b0460b293440000, 0x15b0b6380b293440000, 0x15b0b6380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296], checked_children (n := 0) [row706, row707, row708, row709, row710, row711, row712, row713, row714, row715, row716, row717, row718, row719] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 131], checked_leaf (checkRow_sound (codes := [0x141c0b62c893440000, 0x143cc5224293440000, 0x15832022c693440000, 0x16e069634893440000, 0x1ac0dd224293440000, 0x105a19224a93440000, 0x103cc5224293440000, 0x1a336b024293440000, 0x2d06362c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 133], checked_leaf (checkRow_sound (codes := [0x141c0d61c893440000, 0x14e72501c293440000, 0x143cc5224293440000, 0x18b96501c293440000, 0x103cc5224293440000, 0x1602c322c893440000, 0x1708e521c293440000, 0x1d16121ca93440000, 0x14036362c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 134], checked_leaf (checkRow_sound (codes := [0x14605d60c893440000, 0x14e72b024293440000, 0x158305224693440000, 0x18b92b02c293440000, 0x16e14e60c893440000, 0x145609624893440000, 0x17534321c893440000, 0x1a335c02c293440000, 0x16021d21c893440000, 0x2d94c21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 138], checked_leaf (checkRow_sound (codes := [0x14e92b01c293440000, 0x14662c21c293440000, 0x15890520c693440000, 0x18bb2b024293440000, 0xc8b28624293440000, 0x14562160c893440000, 0x1ac0ec21c293440000, 0x14536321c893440000, 0x17092b21c293440000, 0x2d95c20c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 140], checked_leaf (checkRow_sound (codes := [0x16894e60c893440000, 0x14506161c893440000, 0x1a86ec224293440000, 0x145ae320c893440000, 0x10662c21c293440000, 0x1a1b5c01c293440000, 0x16061d20c893440000, 0x10535881c293440000, 0x2d72b224293440000, 0x2da5c224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 145], checked_leaf (checkRow_sound (codes := [0x141c1d60c893440000, 0x1a839460cb13440000, 0x159c2c10c693440000, 0xed06860c893440000, 0x1a912a60c953440000, 0x14560c60c893440000, 0x2970510c693440000, 0x105a1c20ca93440000, 0x21c1d0cc893440000, 0x1052308cca93440000, 0x1446450cc893440000, 0x2ca282cc893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 146], checked_leaf (checkRow_sound (codes := [0x164a1a60c353440000, 0x1ad94160c893440000, 0x1a875c10c293440000, 0xe8aa860c313440000, 0x16bd4310c293440000, 0x14570070c293440000, 0x15dd4310c293440000, 0x163b9c00c293440000, 0x14592860c293440000, 0x357640cc293440000, 0x1acb410cc893440000, 0x2c15c60c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 148], checked_leaf (checkRow_sound (codes := [0x175c1c10c293440000, 0x16cd4460c293440000, 0x2e79d10c293440000, 0xc592860c293440000, 0x1ad74110c693440000, 0x143b0070c293440000, 0x185b1b10c293440000, 0x173b4110c693440000, 0x144aab0cc313440000, 0x144b2860c293440000, 0x12eb440cc293440000, 0x100b5c60c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 161], checked_leaf (checkRow_sound (codes := [0x18bd4411c293440000, 0x143a2221c313440000, 0x1418e2a1c353440000, 0x1488f4a1c293440000, 0x1682e881c293440000, 0x1a92c611ca93440000, 0x2b10531c293440000, 0x129c1ca1c293440000, 0x2d04571c293440000, 0x183a2221c313440000, 0x16337401c293440000, 0x1602c521c893440000, 0x10566881c293440000, 0x2c06c61c293440000, 0x2d22075c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 162], checked_leaf (checkRow_sound (codes := [0x16415a21c353440000, 0x14190521c693440000, 0x174b4421c693440000, 0x16834181c693440000, 0x2b83511c293440000, 0x29700b1c293440000, 0x2d00d31c693440000, 0x12eb4405c693440000, 0x12eb4405c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 168], checked_leaf (checkRow_sound (codes := [0x2998b15c893440000, 0x17519c11c293440000, 0x14194321c893440000, 0x16e94321c893440000, 0x16834161c893440000, 0x531d11c293440000, 0x2d82b11c293440000, 0x181a1835c893440000, 0x17522b11c293440000, 0x2caab21c313440000, 0x25a5d21c893440000, 0x20b4b21c893440000, 0x2d10385ca93440000, 0x1a5b4305c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304, 259], checked_leaf (checkRow_sound (codes := [0x446b94614c693440000, 0x559cc2c14c693440000, 0x4545cee10c693440000, 0x458dae810c693440000, 0x542970510c693440000, 0x457176810c693440000, 0x3429c2c14c693440000, 0x45a1aeb00c893440000, 0x442c16b60c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304], checked_children (n := 0) [row693, row694, row695, row696, row697, row698, row699, row700, row701, row702, row703, row704] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 131], checked_leaf (checkRow_sound (codes := [0xf538581c293440000, 0xe6b0d01c293440000, 0x16638581c293440000, 0x11898521c293440000, 0x1ac05822c693440000, 0x158808b1c293440000, 0x14038595c293440000, 0x14474d81c293440000, 0x15890521c293440000, 0x158d4d81c293440000, 0x12878521c293440000, 0x1a8608b1c293440000, 0x12b14095c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 133], checked_leaf (checkRow_sound (codes := [0x14bba881c293440000, 0x12e8cd01c293440000, 0x21ba861c293440000, 0x12e2e501c293440000, 0x23ba821c293440000, 0x13570d01c293440000, 0x1403a8d1c293440000, 0x14590d61c293440000, 0x15890521c293440000, 0x170acd81c293440000, 0x12898521c293440000, 0x128d0ea1c293440000, 0x12e11d21c293440000, 0x12b18d81c293440000, 0x12805d81c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 134], checked_leaf (checkRow_sound (codes := [0x14bd5882c293440000, 0xe6b2b00c293440000, 0x21d5862c293440000, 0x12e2eb024293440000, 0x23a68224693440000, 0x13572b00c293440000, 0x158d33a0c293440000, 0x14591d60c293440000, 0x28c58b1c293440000, 0x128b2b0cc293440000, 0x12b18ca1c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 138], checked_leaf (checkRow_sound (codes := [0x14dd5881c293440000, 0xe6a6b024293440000, 0x12e32b01c293440000, 0x23d5822c293440000, 0x23b2820c693440000, 0x13566b024293440000, 0x11d068624293440000, 0x140858b1c293440000, 0x140318b1c293440000, 0x17091d21c293440000, 0x170d21a1c293440000, 0x12810335c293440000, 0x12e131a1c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 140], checked_leaf (checkRow_sound (codes := [0x160c73a1c293440000, 0x170218b1c293440000, 0x144a6b81c293440000, 0x160a2b21c293440000, 0x1608c8a1c293440000, 0x128c2b21c293440000, 0x128333a1c293440000, 0x16885d11c293440000, 0x168858a1c293440000, 0x16c0052dc293440000, 0x12e1a1a1c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 145], checked_leaf (checkRow_sound (codes := [0x1763a880c693440000, 0x253a880c693440000, 0x1a4a5d00c693440000, 0x233a880c693440000, 0x164608a0c693440000, 0x1461a830c693440000, 0x36a6d10c693440000, 0x283a8d0c693440000, 0x586d10c693440000, 0x17406d80c693440000, 0x1ac12d20c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 146], checked_leaf (checkRow_sound (codes := [0xe686b02c293440000, 0x25d5860c293440000, 0x12e72b00c293440000, 0x23368224693440000, 0x11d12860c293440000, 0x14585d624293440000, 0x17093560c293440000, 0x158b2060c293440000, 0x28cd8b0c293440000, 0x128b2860c293440000, 0x12b1a3a0c293440000, 0x16c075624293440000, 0x1a811874c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 148], checked_leaf (checkRow_sound (codes := [0x15dd5880c293440000, 0xf586b024293440000, 0x25d5860c293440000, 0x12e72b00c293440000, 0x13396b00c293440000, 0x118b2860c293440000, 0x1407a870c293440000, 0x15882870c293440000, 0x14485d62c293440000, 0x170875624293440000, 0x15896060c293440000, 0x12896b0cc293440000, 0x12896860c293440000, 0x16c13560c293440000, 0x16811d60c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 161], checked_leaf (checkRow_sound (codes := [0x18d7a881c293440000, 0xc7a8a1c293440000, 0x2c7a821c293440000, 0x35318a1c293440000, 0x1ac8cd01c293440000, 0x164058a1c293440000, 0x2d8cd11c293440000, 0x2e1a871c293440000, 0x2d31d11c293440000, 0x287a831c293440000, 0x145c5d11c293440000, 0x1688cd11c293440000, 0x58cd11c293440000, 0x144a0d61c293440000, 0x16806561c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 162], checked_leaf (checkRow_sound (codes := [0xe6a6b024293440000, 0x25d5821c293440000, 0x2532821c693440000, 0x13586b01c293440000, 0x19c368624293440000, 0x15882b224293440000, 0x170875624293440000, 0x158b08624293440000, 0x1a8058764293440000, 0x16805d624293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 168], checked_leaf (checkRow_sound (codes := [0x1a9d5881c293440000, 0x13586b01c293440000, 0x131b2b01c293440000, 0x25d5821c293440000, 0x1d328224693440000, 0x12e86b01c293440000, 0x12832861c293440000, 0x144043b1c293440000, 0x141c2b95c293440000, 0x14182871c293440000, 0x14482b21c293440000, 0x146a6b81c293440000, 0x14590861c293440000, 0x12880335c293440000, 0x128da1a1c293440000, 0x128c6b81c293440000, 0x128a0395c293440000, 0x1283ab81c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 176], checked_leaf (checkRow_sound (codes := [0x18cd58624293440000, 0x14e72b024293440000, 0x15cd58224293440000, 0x158305224693440000, 0x18b96b024293440000, 0xc8b28624293440000, 0x143c2b224293440000, 0x143333a24293440000, 0x146873a24293440000, 0x145868624293440000, 0x1708eb224293440000, 0x158c63a24293440000, 0x170375624293440000, 0x140a58764293440000, 0x14035d624293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321, 262], checked_leaf (checkRow_sound (codes := [0x34f5d5880c293440000, 0x34e6b2b00c293440001, 0x5434d5860c293440000, 0x65a58c3a0c293440000, 0x6434a6821c693440000, 0x553572b00c293440000, 0x5558d33a0c293440000, 0x654591d60c293440000, 0x3428798b0c293440000, 0x4528b2b0cc293440000, 0x55ac1a3a0c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321], checked_children (n := 0) [row679, row680, row681, row682, row683, row684, row685, row686, row687, row688, row689, row690, row691] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521], checked_children (n := 1) [row678, row692, row705, row720, row734, row747, row757, row766, row774, row780, row785, row788, row790] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 265, 131], checked_leaf (checkRow_sound (codes := [0x134ae500b293440000, 0x14163580b893440000, 0x1668e102b293440000, 0x2562580b293440000, 0x1ad30322c693440000, 0x144a65819693440000, 0x160a25219693440000, 0x16c1a510b293440000, 0x1ac8c4a0b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 265, 133], checked_leaf (checkRow_sound (codes := [0x144a63829693440000, 0x160a23229693440000, 0x16c1a112b293440000, 0x16c0c422b293440000, 0x16898112b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 265], checked_children (n := 0) [row674, row675] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266, 131], checked_leaf (checkRow_sound (codes := [0x166b2b00b293440000, 0xe6d4380c293440000, 0x17470b02c293440000, 0x34b04219693440000, 0x1068e5a0b293440000, 0x18162d80c693440000, 0x1a581c60d293440000, 0x1a08e5a0b293440000, 0x2576060c293440000, 0x128960219693440000, 0x170b0d21c693440000, 0x1aca2b10b293440000, 0x2cb00b0b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266, 133], checked_leaf (checkRow_sound (codes := [0x166b2901b293440000, 0xe6d4181c293440000, 0x2cb8181b293440000, 0x17470d01c293440000, 0x2cac421c293440000, 0x17560d624293440000, 0x170b0b22c693440000, 0x1aca2911b293440000, 0x2cb4031b293440000, 0x12880c15b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266, 134], checked_leaf (checkRow_sound (codes := [0x1a0729a1c293440000, 0xe016981c293440000, 0x15cc0d81d293440000, 0x1ac123229693440000, 0x12c01d21c293440000, 0x106729a23293440000, 0x101635821693440000, 0x1a582161d293440000, 0x16080d82b293440000, 0x120b5d223293440000, 0x25b0161c293440000, 0x128b03221693440000, 0x12ca01adc293440000, 0x16c00332b293440000, 0x128803b9c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266, 137], checked_leaf (checkRow_sound (codes := [0x105cf182b293440000, 0x18162982c693440000, 0x16082982b293440000, 0x160cf182b293440000, 0x120b6322b293440000, 0x1ad81d221693440000, 0x19d82162c293440000, 0x170b2b20c693440000, 0x1708cca0c693440000, 0x12880b163293440000, 0x128840ba3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266, 261], checked_leaf (checkRow_sound (codes := [0x34e6b6101c293440000, 0x34e6d4181c293440000, 0x321ca44a1c293440000, 0x55ac72901c293440000, 0x542cac421c293440000, 0x556662162c293440000, 0x6570b0b22c693440000, 0x456cc3112b293440000, 0x442cd4032b293440000, 0x156880e12b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266], checked_children (n := 0) [row668, row669, row670, row671, row672] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 131], checked_leaf (checkRow_sound (codes := [0x1a8aec80b293440000, 0x1a91ac80b693440000, 0x135aec00b293440000, 0x2d95880b293440000, 0x14676c80b293440000, 0x1a996c00b693440000, 0x1a8aec80b293440000, 0x12876880b293440000, 0x168c2580b293440000, 0x1ac8c4a0b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 133], checked_leaf (checkRow_sound (codes := [0x13436c00b693440000, 0x2522580b693440000, 0x1a4a6c00b693440000, 0x24b4880b693440000, 0x17694580b693440000, 0x168c2580b693440000, 0x17414580b693440000, 0x12894580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 134], checked_leaf (checkRow_sound (codes := [0x12634c02b693440000, 0x1a0b2981b293440000, 0x164c0c22b693440000, 0x16400982b693440000, 0x134b4c00b693440000, 0x1a434c02b693440000, 0x26b4180b693440000, 0x1a0344223693440000, 0x24b8ca0b693440000, 0x25328223693440000, 0x126b4c00b693440000, 0x16600d80b693440000, 0x12894095b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 137], checked_leaf (checkRow_sound (codes := [0x1a4a6c00b693440000, 0x1a436c00b693440000, 0x2ca2c20b693440000, 0x2cb4180b693440000, 0x1ad84580b693440000, 0x1a534580b693440000, 0x12cd4420b693440000, 0x134a6c00b693440000, 0x17436880b693440000, 0x120a6880b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 138], checked_leaf (checkRow_sound (codes := [0x126b4c00b693440000, 0x1a4b4c00b693440000, 0x24d4420b693440000, 0x24b4180b693440000, 0x1ac02c223693440000, 0x13434c02b693440000, 0x12614c22b693440000, 0x166c0982b693440000, 0x2438ca2b693440000, 0x253a982b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 145], checked_leaf (checkRow_sound (codes := [0x120ceca0b293440000, 0x1b50e580b293440000, 0x1a4aec00b293440000, 0x12d02b80b293440000, 0x104ceca0b293440000, 0x1a4aec00b293440000, 0x1b50e580b293440000, 0x128b4380b293440000, 0x2cae880b293440000, 0x128ae880b293440000, 0x16e98580b293440000, 0x12514580b293440000, 0x12894580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 262], checked_leaf (checkRow_sound (codes := [0x3534a6c00b693440000, 0x35b506580b693440000, 0x33751a580b693440000, 0x336402d80b693440000, 0x35a4b4c00b693440000, 0x35a4a6c00b693440000, 0x342cb4180b693440000, 0x3528b4180b693440000, 0x35ad80d80b693440000, 0x342cb4880b693440000, 0x3534b4c00b693440000, 0x356c00d80b693440000, 0x330582d80b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289, 266], checked_leaf (checkRow_sound (codes := [0x3534b4c00b693440000, 0x35a4a6c00b693440000, 0x3424d4420b693440000, 0x3424b4180b693440000, 0x352d02980b693440000, 0x35a4a6c00b693440000, 0x35b506580b693440000, 0x337422d80b693440000, 0x3528b4420b693440000, 0x3528b4880b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289], checked_children (n := 0) [row659, row660, row661, row662, row663, row664, row665, row666] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 131], checked_leaf (checkRow_sound (codes := [0x166b0380b293440000, 0x1a4b6300b293440000, 0x35b0580b293440000, 0x10516380b293440000, 0x2982d80b693440000, 0x2512b80b293440000, 0x1a816380b293440000, 0x166b6300b293440000, 0x17012d80b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 133], checked_leaf (checkRow_sound (codes := [0x166b0181b293440000, 0x2dd2981b293440000, 0x2d90421b293440000, 0x1a012981b293440000, 0x2d30421b893440000, 0x1a8d2981b293440000, 0x16892c21b293440000, 0x105b0521b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 134], checked_leaf (checkRow_sound (codes := [0x16513580b693440000, 0x2dd3580b693440000, 0x16417580b693440000, 0x14510d80b693440000, 0x2d80d80b693440000, 0x2ca2980b693440000, 0x128a2980b693440000, 0x17097580b693440000, 0x16813580b693440000, 0x160d7580b693440000, 0x12897580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 137], checked_leaf (checkRow_sound (codes := [0x10516181b293440000, 0x2512981b293440000, 0x25a2421b293440000, 0x16012981b293440000, 0x1a8b0421b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 138], checked_leaf (checkRow_sound (codes := [0x17510d80b693440000, 0x134b8c00b693440000, 0x24a2c20b693440000, 0x24a2980b693440000, 0x1a516980b693440000, 0x10113580b693440000, 0x1ad10d80b693440000, 0x168c6580b693440000, 0x16037580b693440000, 0x170d0d80b693440000, 0x13037580b693440000, 0x134b8c00b693440000, 0x12016c20b693440000, 0x160d6980b693440000, 0x120a2980b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 145], checked_leaf (checkRow_sound (codes := [0x24d5ca0b293440000, 0x1a514d80b693440000, 0x2dc2580b293440000, 0x2511d80b293440000, 0x128a0d80b693440000, 0x120d5ca0b293440000, 0x120a2d80b293440000, 0x10594380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 146], checked_leaf (checkRow_sound (codes := [0x16581d80b293440000, 0x2d83580b293440000, 0x25d7580b293440000, 0x12d11d80b293440000, 0x2d13580b293440000, 0x3597580b293440000, 0x2ca2b80b293440000, 0x128a2b80b293440000, 0x165c3580b293440000, 0x12517580b293440000, 0x12897580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 161], checked_leaf (checkRow_sound (codes := [0x2dd59823293440000, 0x2c845223693440000, 0x2d903223293440000, 0x2d9a5223693440000, 0x25159823293440000, 0x25a23223293440000, 0x2532d223693440000, 0x26c2b323a93440000, 0x160b00a63693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 261], checked_leaf (checkRow_sound (codes := [0x656530580b693440000, 0x552c3ac00b693440000, 0x5424a4580b693440000, 0x15701a580b693440000, 0x542ca4580b693440000, 0x552c3ac00b693440000, 0x6560c6d80b693440000, 0x150598580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 265], checked_leaf (checkRow_sound (codes := [0x654510d80b693440000, 0x542c1ac20b693440000, 0x542ca0d80b693440000, 0x55281ac20b693440000, 0x5528a4580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290, 273], checked_leaf (checkRow_sound (codes := [0x1424d5ca0b293440000, 0x65a514d80b693440000, 0x142dc2580b293440000, 0x142511d80b293440000, 0x5528a0d80b693440000, 0x1520d5ca0b293440000, 0x1520a2d80b293440000, 0x150594380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290], checked_children (n := 0) [row647, row648, row649, row650, row651, row652, row653, row654, row655, row656, row657] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 131], checked_leaf (checkRow_sound (codes := [0x1a4b2b00b293440000, 0x136b0380b293440000, 0x2eb2b80b293440000, 0x2c34581b293440000, 0x170b4c81b293440000, 0x12d22581b293440000, 0x1b0b4c81b293440000, 0x1057a880b293440000, 0x18516380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 133], checked_leaf (checkRow_sound (codes := [0x1a4b2901b293440000, 0x136b0181b293440000, 0x2c34581b293440000, 0x2eb2981b293440000, 0x2cb0421b293440000, 0x174a2981b293440000, 0x18516181b293440000, 0x25a4581b293440000, 0x170b4c81b293440000, 0x104b4181b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 134], checked_leaf (checkRow_sound (codes := [0x1acba101b293440000, 0x100b2981b293440000, 0x17414d81b293440000, 0x2eb2981b293440000, 0x12812c21b293440000, 0x1a5ba101b293440000, 0x1ad12981b293440000, 0x24a0d81b293440000, 0x2c82c21b293440000, 0x1ac16981b293440000, 0x105d4181b293440000, 0x25d4881b293440000, 0x144a7581b293440000, 0x14533581b293440000, 0x10407581b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 137], checked_leaf (checkRow_sound (codes := [0x170b4b823293440000, 0x16422ba23293440000, 0x2d819a23293440000, 0x2c14ba23293440000, 0x2c81d223293440000, 0x257a9123293440000, 0x20b41723293440000, 0x36b59823293440000, 0x2586d623293440000, 0x170b4b823293440000, 0x10435ea23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 138], checked_leaf (checkRow_sound (codes := [0x1a5959023293440000, 0x136a19823293440000, 0x25223a23293440000, 0x1a586b023293440000, 0x1b036b823293440000, 0x2ca23223293440000, 0x1aca21623293440000, 0x175a43123293440000, 0x140343b23293440000, 0x100acd123293440000, 0x10506b123293440000, 0x1280e8323293440000, 0x143d41823293440000, 0x144948623293440000, 0x1a5a19123293440000, 0x144060763293440000, 0x13086ba23293440000, 0x1452f5823293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 145], checked_leaf (checkRow_sound (codes := [0x1ae91d00b293440000, 0x17415d80b293440000, 0x1a592b00b293440000, 0x1aca2460b293440000, 0x170b6380b293440000, 0x24a1d80b293440000, 0x1b0b6380b293440000, 0x1ac15d80b293440000, 0x174a2b80b293440000, 0x104b6060b293440000, 0x170b6380b293440000, 0x104b4380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 146], checked_leaf (checkRow_sound (codes := [0x180b2b80b293440000, 0x2ca2b80b293440000, 0x2ca2b80b293440000, 0x2596c60b293440000, 0x12d12b80b293440000, 0x240f580b293440000, 0x12e0f580b293440000, 0x25a2b80b293440000, 0x2596c60b293440000, 0x1458f580b293440000, 0x1040f580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 148], checked_leaf (checkRow_sound (codes := [0x16685d023293440000, 0x165c19123293440000, 0x146acd123293440000, 0x144143323293440000, 0x144141723293440000, 0x175a63023293440000, 0x161163a23293440000, 0x250cd823293440000, 0x2c0ec223293440000, 0x1a8ae9823293440000, 0x17514b823293440000, 0x105b08623293440000, 0x3522b823293440000, 0x18422c623293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 161], checked_leaf (checkRow_sound (codes := [0x1a425d023a93440000, 0x1a586b023293440000, 0x2d843223893440000, 0x2cb03223293440000, 0x168109623893440000, 0x1b534b023893440000, 0x2d14b223893440000, 0x24a1d223293440000, 0x29b1d223893440000, 0x181b43223893440000, 0x171a2b223893440000, 0x104b48623293440000, 0x26a2b323a93440000, 0x175118a63893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 162], checked_leaf (checkRow_sound (codes := [0x165c19123293440000, 0x16e05d123293440000, 0x1402c5323a93440000, 0x16ca03323293440000, 0x144141723293440000, 0x1ae0e9123293440000, 0x14606b123293440000, 0x1700c5323293440000, 0x1460c1b23293440000, 0x14086b223893440000, 0x29a23223893440000, 0x145221623893440000, 0x144a23223a93440000, 0x1450e0a63893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 259], checked_leaf (checkRow_sound (codes := [0x35ad96300b293440000, 0x3536b0380b293440000, 0x3426963a0b293440000, 0x342eb0580b293440000, 0x45a57ac00b293440000, 0x65ad11d80b293440000, 0x342d1ac80b293440000, 0x45057a880b293440000, 0x358516380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 261], checked_leaf (checkRow_sound (codes := [0x157514b823293440000, 0x6540959a23293440000, 0x1535119a23293440000, 0x15acb4b023293440000, 0x552811d223293440000, 0x15057a9123293440000, 0x35041a9a23293440000, 0x630585ea23293440000, 0x1520d8da23293440000, 0x1545981a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 273], checked_leaf (checkRow_sound (codes := [0x15ae91d00b293440000, 0x157415d80b293440000, 0x15a592b00b293440000, 0x15aca2460b293440000, 0x1570b6380b293440000, 0x1424a1d80b293440000, 0x15b0b6380b293440000, 0x15ac15d80b293440000, 0x1574a2b80b293440000, 0x1504b6060b293440000, 0x1570b6380b293440000, 0x1504b4380b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296, 274], checked_leaf (checkRow_sound (codes := [0x6380b2b80b293440000, 0x322ca2b80b293440000, 0x622ca2b80b293440000, 0x622596c60b293440000, 0x632d12b80b293440000, 0x52240f580b293440000, 0x532e0f580b293440000, 0x3225a2b80b293440000, 0x622596c60b293440000, 0x53458f580b293440000, 0x53040f580b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296], checked_children (n := 0) [row632, row633, row634, row635, row636, row637, row638, row639, row640, row641, row642, row643, row644, row645] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 131], checked_leaf (checkRow_sound (codes := [0x1a834b624893440000, 0x1a52cd024693440000, 0x168a5b224893440000, 0x128d4e624293440000, 0x16d059624893440000, 0x1a86e9224893440000, 0x10660d224693440000, 0x1a1b59024693440000, 0x1ae70b02c293440000, 0x14506421c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 137], checked_leaf (checkRow_sound (codes := [0x16894e624293440000, 0x145061624693440000, 0x1a86ec20c893440000, 0x145ae3224293440000, 0x10662c20c693440000, 0x1a1b5c00c693440000, 0x16061d224293440000, 0x10535880c693440000, 0x2d72b20c893440000, 0x2da5c21c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 138], checked_leaf (checkRow_sound (codes := [0x16ea0c60c693440000, 0x1a566c00c693440000, 0x168adc20c893440000, 0x17015c21c293440000, 0x16815981c293440000, 0x16d0cc60c893440000, 0x14510c60c693440000, 0x14574c21c893440000, 0x145b1c21c293440000, 0x1ae85d01c293440000, 0x14512320c693440000, 0x145b2321c293440000, 0x145a21624293440000, 0x2d94b21c893440000, 0x2dae320c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 161], checked_leaf (checkRow_sound (codes := [0xd82911c693440000, 0x17096221c753440000, 0x168a5c21c893440000, 0x16811c21c293440000, 0x16815981c293440000, 0x1a962e11c293440000, 0x2880d31c693440000, 0x1280e035c293440000, 0x2916035c693440000, 0x18506221c713440000, 0x161b8c01c693440000, 0x16062521c293440000, 0x10534181c693440000, 0x2c17085c693440000, 0x2d16421c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 162], checked_leaf (checkRow_sound (codes := [0x140199b1c293440000, 0x146101b1c293440000, 0x16810331c293440000, 0x170c01b1c293440000, 0x17096911c293440000, 0x2c15911c293440000, 0x2d80331c293440000, 0x2914531c693440000, 0x166c5c01c293440000, 0x14032521c693440000, 0x14696321c293440000, 0x10516981c293440000, 0x2d42c21c713440000, 0x2ca2885c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 168], checked_leaf (checkRow_sound (codes := [0x141b2b11c293440000, 0x16e15911c293440000, 0x29103b1c293440000, 0x14510331c293440000, 0x14520571c293440000, 0x58cd11c293440000, 0x2c06b11c293440000, 0x2d80531c293440000, 0xd0c531ca93440000, 0x2d94b21c893440000, 0x2d2e521c893440000, 0x2d82b21c893440000, 0x250e885ca93440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304, 259], checked_leaf (checkRow_sound (codes := [0x340d8c510c693440000, 0x45ad6ec00c293440000, 0x6568ae310c293440000, 0x358dcc510c693440000, 0x640bb00b0c693440000, 0x45756e810c293440000, 0x44261630cc293440000, 0x45a575c00c293440000, 0x45ad72b00c293440000, 0x6428b1c0cc293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304], checked_children (n := 0) [row624, row625, row626, row627, row628, row629, row630] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 131], checked_leaf (checkRow_sound (codes := [0x14564b12c893440000, 0x16032821c693440000, 0x14584b62c893440000, 0x160a0d21c693440000, 0x168c1d80c293440000, 0x1a816831c693440000, 0x1a8a4d81c693440000, 0x128a0c21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 137], checked_leaf (checkRow_sound (codes := [0x160c73a0c693440000, 0x170218b0c693440000, 0x144a6b80c693440000, 0x160a2b20c693440000, 0x1608c8a0c693440000, 0x128c2b20c693440000, 0x128333a0c693440000, 0x16885d10c693440000, 0x168858a0c693440000, 0x16c0052cc693440000, 0x12e1a1a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 138], checked_leaf (checkRow_sound (codes := [0x146b4b10c693440000, 0x16094320c693440000, 0x1608c8a1c293440000, 0x170a6b224693440000, 0x1708c9a24693440000, 0x16867580c693440000, 0x128a2320c693440000, 0x128b6321c293440000, 0x128b41624293440000, 0x2c04395c293440000, 0x16c0202cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 161], checked_leaf (checkRow_sound (codes := [0x16030521c693440000, 0x1608cd15c293440000, 0x17092821c693440000, 0x12807521c693440000, 0x1282cea1c893440000, 0x1a884ea1c693440000, 0x168841a1c693440000, 0x2c14d11c293440000, 0x2c17405c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 162], checked_leaf (checkRow_sound (codes := [0x16006b22c693440000, 0x16036521c693440000, 0x160841a1c693440000, 0x168c5d81c293440000, 0x16806b224693440000, 0x128ae322c293440000, 0x128a2162c293440000, 0x2c14b11c293440000, 0x2c16505c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 168], checked_leaf (checkRow_sound (codes := [0x144781a1c293440000, 0x146b4b11c293440000, 0x14494861c293440000, 0x14406b21c893440000, 0x141d2b21c893440000, 0x14584161c893440000, 0x28c4395c293440000, 0x12831ea1c293440000, 0x2894b15c293440000, 0x2885e15c293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 176], checked_leaf (checkRow_sound (codes := [0x14606b224693440000, 0x14679d224893440000, 0x14679d224293440000, 0x1462c1a24693440000, 0x145973224693440000, 0x145063224693440000, 0x145ae3224293440000, 0x145a21624293440000, 0x14080d2e4693440000, 0x1700602e4693440000, 0x170af5064693440000, 0x170ba3064693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321, 266], checked_leaf (checkRow_sound (codes := [0x6546b4b10c693440000, 0x556094320c693440000, 0x35608c8a0c693440000, 0x45706cea0c893440000, 0x63702e3a0c893440000, 0x5568c6b80c693440000, 0x6528a2320c693440000, 0x6528ce1a0c693440000, 0x45688c1a0c693440000, 0x542c1418cc693440000, 0x556c0202cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321], checked_children (n := 0) [row615, row616, row617, row618, row619, row620, row621, row622] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524], checked_children (n := 1) [row614, row623, row631, row646, row658, row667, row673, row676] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 261, 131], checked_leaf (checkRow_sound (codes := [0x1717a8121693440000, 0x129785121693440000, 0x1353a8121693440000, 0x12cc5d021693440000, 0x2c645a21693440000, 0x1a474d021693440000, 0x1a5945621693440000, 0x1289a8621693440000, 0x120785a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 261], checked_children (n := 0) [row611] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 262, 131], checked_leaf (checkRow_sound (codes := [0x18cc2ca0b693440000, 0x18dc2c80b693440000, 0x170d3580b693440000, 0x1a836c80b693440000, 0x1b1a2c80b693440000, 0x1ad22c80b693440000, 0x17622c80b693440000, 0x1a9d2c00b693440000, 0x13036880b693440000, 0x1ac32c00b693440000, 0x1ac304a0b693440000, 0x1ae10580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 262, 133], checked_leaf (checkRow_sound (codes := [0x169ba080b693440000, 0x29d2880b693440000, 0x1ac86c00b693440000, 0x12d06880b693440000, 0x134a6c00b693440000, 0x160a6580b693440000, 0x16414180b693440000, 0x1ad80580b693440000, 0x17510580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 262], checked_children (n := 0) [row608, row609] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265, 131], checked_leaf (checkRow_sound (codes := [0x14bba8121693440000, 0x1317a8121693440000, 0x1287a8321693440000, 0x13521d121693440000, 0x1a4acd021693440000, 0x1a4a5d021693440000, 0x13581d221693440000, 0x120345621693440000, 0x1640c8a21693440000, 0x243a8621693440000, 0x12c7a8221693440000, 0x13474d021693440000, 0x14480d621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265, 133], checked_leaf (checkRow_sound (codes := [0x14bb70821693440000, 0xc770a21693440000, 0x2c770221693440000, 0x1a98ed021693440000, 0x1003a8721693440000, 0x207a8361693440000, 0x120acd161693440000, 0x160065621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265, 134], checked_leaf (checkRow_sound (codes := [0x14bba0829693440000, 0x31d60819693440000, 0x35328819693440000, 0x1a98ec029693440000, 0x1a4aec009693440000, 0x1a4a6c019693440000, 0x16c383829693440000, 0x12d0c5809693440000, 0x13476c009693440000, 0x1742e8829693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265, 262], checked_leaf (checkRow_sound (codes := [0x158dba0819693440000, 0x5431d60819693440000, 0x6435328819693440000, 0x1531b2c019693440000, 0x15a1a2cc19693440000, 0x55a4a6c019693440000, 0x1434368819693440000, 0x15ad105819693440000, 0x5534a6c019693440000, 0x1574368819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265], checked_children (n := 0) [row603, row604, row605, row606] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266, 131], checked_leaf (checkRow_sound (codes := [0x18dc2c80b693440000, 0x1a8c2580b693440000, 0x17417580b693440000, 0x16e22c80b693440000, 0x13536c00b693440000, 0x2d32880b693440000, 0x17436c00b693440000, 0x1a836c80b693440000, 0x12836880b693440000, 0x1a436c00b693440000, 0x130b4580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266, 133], checked_leaf (checkRow_sound (codes := [0x16bba0809693440000, 0x35d60809693440000, 0x1ac8ec009693440000, 0x12ccec009693440000, 0x1a476c009693440000, 0x164143809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266, 134], checked_leaf (checkRow_sound (codes := [0x1acd48819693440000, 0x25928219693440000, 0x1a4b29019693440000, 0x120b8ca19693440000, 0x1a4b44219693440000, 0x164141819693440000, 0x104b8ca0b693440000, 0x1a0961a0b693440000, 0x26b4e80b693440000, 0x25da5223693440000, 0x16c80032b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266, 137], checked_leaf (checkRow_sound (codes := [0x14dba080b693440000, 0x2cba020b693440000, 0x2ca6880b693440000, 0x135a6c00b693440000, 0x12d06880b693440000, 0x1a4a6c00b693440000, 0x13582c20b693440000, 0x1a8b2980b693440000, 0x12d04580b693440000, 0x12d20580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266, 261], checked_leaf (checkRow_sound (codes := [0x156eba080b693440000, 0x1435d6080b693440000, 0x15ac96c00b693440000, 0x1534a2cc0b693440000, 0x15a4b6c00b693440000, 0x1436b2880b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266], checked_children (n := 0) [row597, row598, row599, row600, row601] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a8aec809693440000, 0x1a91ac80b693440000, 0x135aec009693440000, 0x2d958809693440000, 0x14676c809693440000, 0x1a996c00b693440000, 0x1a8aec809693440000, 0x128768809693440000, 0x168c25809693440000, 0x1ac8c4a09693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 133], checked_leaf (checkRow_sound (codes := [0x13436c00b693440000, 0x2522580b693440000, 0x1a4a6c00b693440000, 0x24b4880b693440000, 0x17694580b693440000, 0x168c2580b693440000, 0x17414580b693440000, 0x12894580b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 134], checked_leaf (checkRow_sound (codes := [0x12634c02b693440000, 0x1a0b29819693440000, 0x164c0c22b693440000, 0x16400982b693440000, 0x134b4c00b693440000, 0x1a434c02b693440000, 0x26b4180b693440000, 0x1a0344223693440000, 0x24b8ca0b693440000, 0x25328223693440000, 0x126b4c00b693440000, 0x16600d80b693440000, 0x128940959693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 137], checked_leaf (checkRow_sound (codes := [0x1a4a6c00b693440000, 0x1a436c00b693440000, 0x2ca2c20b693440000, 0x2cb4180b693440000, 0x1ad84580b693440000, 0x1a534580b693440000, 0x12cd4420b693440000, 0x134a6c00b693440000, 0x17436880b693440000, 0x120a6880b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 138], checked_leaf (checkRow_sound (codes := [0x126b4c00b693440000, 0x1a4b4c00b693440000, 0x24d4420b693440000, 0x24b4180b693440000, 0x1ac02c223693440000, 0x13434c02b693440000, 0x12614c22b693440000, 0x166c0982b693440000, 0x2438ca2b693440000, 0x253a982b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268, 259], checked_leaf (checkRow_sound (codes := [0x35a9a2c80b693440000, 0x35b116c80b693440000, 0x3535b2c00b693440000, 0x342dd6080b693440000, 0x357116c80b693440000, 0x35a996c00b693440000, 0x342ea2c80b693440000, 0x35a896880b693440000, 0x3568c2580b693440000, 0x352ed04a0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268], checked_children (n := 0) [row590, row591, row592, row593, row594, row595] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a97a8121693440000, 0x1353a8121693440000, 0x135385121693440000, 0x120ccda21693440000, 0x1b460da21693440000, 0x1a474d021693440000, 0x12c02d221693440000, 0x104ccda21693440000, 0x1a474d021693440000, 0x1b460da21693440000, 0x120b45221693440000, 0x24ba8221693440000, 0x1a4acd021693440000, 0x126370a21693440000, 0x134148a21693440000, 0x130948a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 133], checked_leaf (checkRow_sound (codes := [0x1a97a8821693440000, 0x353a8821693440000, 0x343a8a21693440000, 0x1a510ea21693440000, 0x168ccd821693440000, 0x1b560d821693440000, 0x1ad70d021693440000, 0x165025221693440000, 0x100ba8321693440000, 0x128acd121693440000, 0x16e235121693440000, 0x160a60a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 134], checked_leaf (checkRow_sound (codes := [0x1a9d60819693440000, 0x35d60809693440000, 0x1ac175809693440000, 0x120ceca09693440000, 0x1b5625809693440000, 0x104ceca09693440000, 0x1a476c009693440000, 0x128ae8809693440000, 0x1a4aec009693440000, 0x2cae8809693440000, 0x175105809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 137], checked_leaf (checkRow_sound (codes := [0x1a17a8a21693440000, 0x343a8a21693440000, 0x353a8821693440000, 0x1ac80ea21693440000, 0x145ccd821693440000, 0x1ad70d021693440000, 0x1b560d821693440000, 0x168905221693440000, 0x1409a8361693440000, 0x2cacd121693440000, 0x175235821693440000, 0x16c060a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 138], checked_leaf (checkRow_sound (codes := [0x1abd60809693440000, 0x35d28809693440000, 0x1a5a35809693440000, 0x120ceca09693440000, 0x1a476c009693440000, 0x12d0c5809693440000, 0x104ceca09693440000, 0x1b5625809693440000, 0x1a4aec009693440000, 0x128ae8809693440000, 0x170b05809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 140], checked_leaf (checkRow_sound (codes := [0x120ceca09693440000, 0x1b50e5809693440000, 0x1a4aec009693440000, 0x12d02b809693440000, 0x104ceca09693440000, 0x1a4aec009693440000, 0x1b50e5809693440000, 0x128b43809693440000, 0x2cae8809693440000, 0x128ae8809693440000, 0x16e985809693440000, 0x125145809693440000, 0x128945809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 262], checked_leaf (checkRow_sound (codes := [0x55a9d60819693440000, 0x1435d60819693440000, 0x15ac175819693440000, 0x152636c019693440000, 0x15b5225819693440000, 0x153422ca19693440000, 0x15a436c019693440000, 0x1528a68819693440000, 0x55a4a6c019693440000, 0x142ca68819693440000, 0x1575105819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 266], checked_leaf (checkRow_sound (codes := [0x55a9d60819693440000, 0x1435d28819693440000, 0x15a5a35819693440000, 0x152622ca19693440000, 0x15a436c019693440000, 0x152d045819693440000, 0x153436c019693440000, 0x15b5225819693440000, 0x55a4a6c019693440000, 0x1528a68819693440000, 0x1570b05819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273, 268], checked_leaf (checkRow_sound (codes := [0x3520c6ca19693440000, 0x35b5065819693440000, 0x35a4a6c019693440000, 0x352d029819693440000, 0x3504c6ca19693440000, 0x35a4a6c019693440000, 0x35b5065819693440000, 0x3528b41819693440000, 0x342ca68819693440000, 0x3528a68819693440000, 0x156e985819693440000, 0x1525145819693440000, 0x1528945819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273], checked_children (n := 0) [row580, row581, row582, row583, row584, row585, row586, row587, row588] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 131], checked_leaf (checkRow_sound (codes := [0x133d48121693440000, 0x1350e9121693440000, 0x2c629a21693440000, 0x24358a21693440000, 0x12c029621693440000, 0x24ce9a21693440000, 0x2c969621693440000, 0x134769021693440000, 0x1608e8221693440000, 0x144829621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 133], checked_leaf (checkRow_sound (codes := [0x2bd28809693440000, 0x12d0e8809693440000, 0x25625809693440000, 0x12c02c609693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 134], checked_leaf (checkRow_sound (codes := [0x36a60819693440000, 0x35948819693440000, 0x12d141819693440000, 0x160b0d819693440000, 0x1ad225819693440000, 0x1a4b4c019693440000, 0x1a886d819693440000, 0x134b4c019693440000, 0x160944219693440000, 0x105845819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 137], checked_leaf (checkRow_sound (codes := [0x33d60809693440000, 0x358e8809693440000, 0x12d0e8809693440000, 0x24ceca09693440000, 0x2c96c609693440000, 0x13476c009693440000, 0x120ae8809693440000, 0x14482c609693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 138], checked_leaf (checkRow_sound (codes := [0x2cb48819693440000, 0x12d141819693440000, 0x2d305819693440000, 0x12d045819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 140], checked_leaf (checkRow_sound (codes := [0x2510d819693440000, 0x2d8c5809693440000, 0x12d01d809693440000, 0x24d4ca19693440000, 0x1a895d809693440000, 0x134b4c019693440000, 0x120b41819693440000, 0x10581d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 145], checked_leaf (checkRow_sound (codes := [0x2bb88821693440000, 0x2d8e9121693440000, 0x2d8e9121693440000, 0x2560d821693440000, 0x16400d621693440000, 0x164043a21693440000, 0x2dccd821693440000, 0x25b0d621693440000, 0x1a0a63a21693440000, 0x1440e8321693440000, 0x4ae9121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 261], checked_leaf (checkRow_sound (codes := [0x542bb88821693440000, 0x43a50f0a21693440000, 0x63682f5821693440000, 0x432d035621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 265], checked_leaf (checkRow_sound (codes := [0x4423d48a21693440000, 0x522e730a21693440000, 0x43ac0f0a21693440000, 0x436c2f5021693440000, 0x6368935621693440000, 0x432c2f5021693440000, 0x3368870a21693440000, 0x4305835621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274, 268], checked_leaf (checkRow_sound (codes := [0x342510d819693440000, 0x322dd05819693440000, 0x33a502d819693440000, 0x35a4b4c019693440000, 0x33b582d819693440000, 0x3534b4c019693440000, 0x3520b41819693440000, 0x330582d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274], checked_children (n := 0) [row569, row570, row571, row572, row573, row574, row575, row576, row577, row578] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 131], checked_leaf (checkRow_sound (codes := [0x133c2ca09693440000, 0x1abc2c809693440000, 0x1aba2c809693440000, 0x1ae0ec809693440000, 0x135a2c609693440000, 0x17316c809693440000, 0x1ab96c009693440000, 0x128a2c609693440000, 0x24d28609693440000, 0x1a476c009693440000, 0x1ae8c5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 133], checked_leaf (checkRow_sound (codes := [0x15db88821693440000, 0x23b88a21693440000, 0x1358e9021693440000, 0x1608e8221693440000, 0x1aba29821693440000, 0x2b829a21693440000, 0x2d708a21693440000, 0x135a29621693440000, 0x100a31721693440000, 0x100ae8321693440000, 0x120ce9161693440000, 0x160129621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 134], checked_leaf (checkRow_sound (codes := [0x1adc60819693440000, 0x2dc60819693440000, 0x13594c019693440000, 0x160944219693440000, 0x1b5961019693440000, 0x1b5161819693440000, 0x1ae80d819693440000, 0x1a510ea19693440000, 0x1b4b29019693440000, 0x34b41819693440000, 0x168904219693440000, 0x1ac961019693440000, 0x24b60219693440000, 0x174b48819693440000, 0x1ae829819693440000, 0x17010d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 137], checked_leaf (checkRow_sound (codes := [0x15dba0809693440000, 0x2bd28809693440000, 0x1358ec009693440000, 0x128ae8809693440000, 0x1ac76c009693440000, 0x1340eca09693440000, 0x34b43809693440000, 0x120a2c609693440000, 0x24d44609693440000, 0x12d0c5809693440000, 0x174768809693440000, 0x120768809693440000, 0x16012c609693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 138], checked_leaf (checkRow_sound (codes := [0x16dc60819693440000, 0x13574c021693440000, 0x128b41819693440000, 0x1ab161829693440000, 0x24745809693440000, 0x1a5745809693440000, 0x1a590d019693440000, 0x1b5829819693440000, 0x1a4b61019693440000, 0x12d029819693440000, 0x17011d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 140], checked_leaf (checkRow_sound (codes := [0x1ad161819693440000, 0x1b0b61819693440000, 0x24a45819693440000, 0x1a5a0d819693440000, 0x16690d019693440000, 0x1a5929019693440000, 0x17406d819693440000, 0x1a0a24219693440000, 0x24b60219693440000, 0x1a5a29819693440000, 0x174b48819693440000, 0x120b41819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 145], checked_leaf (checkRow_sound (codes := [0x19dd41121693440000, 0x1abb81121693440000, 0x1440e8321693440000, 0x2cae9121693440000, 0x1a3829a21693440000, 0x23a29821693440000, 0x174829621693440000, 0x1ac701a21693440000, 0x1a570d021693440000, 0x1a3b29021693440000, 0x160829621693440000, 0x168903221693440000, 0x24d41621693440000, 0x1a4769021693440000, 0x24ae8221693440000, 0x1640c1a21693440000, 0x1740e9121693440000, 0x4769121693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 146], checked_leaf (checkRow_sound (codes := [0x15e065161693440000, 0x160744221693440000, 0x25729161693440000, 0x146629121693440000, 0x160021761693440000, 0x18574d121693440000, 0x16e60d121693440000, 0x144029721693440000, 0x16c018321693440000, 0x170741821693440000, 0x168701a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 259], checked_leaf (checkRow_sound (codes := [0x155dd48121693440000, 0x152bc0d121693440000, 0x53742f5021693440000, 0x63340f5a21693440000, 0x6334a35621693440000, 0x15ac769021693440000, 0x15340e9a21693440000, 0x1520a29621693440000, 0x1424d48621693440000, 0x53642f5021693440000, 0x6320af0a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 265], checked_leaf (checkRow_sound (codes := [0x5573c29821693440000, 0x65a3c29a21693440000, 0x53ac2f5021693440000, 0x33a8870a21693440000, 0x3573169821693440000, 0x35ab969021693440000, 0x332e60ca21693440000, 0x4528a29621693440000, 0x442cd41621693440000, 0x322c675121693440000, 0x432ccf0a21693440000, 0x3368730a21693440000, 0x5368135621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276, 266], checked_leaf (checkRow_sound (codes := [0x156dc60819693440000, 0x15acb4c019693440000, 0x1528b41819693440000, 0x55b5161819693440000, 0x6236945819693440000, 0x63a6b45819693440000, 0x15a590d019693440000, 0x15b5829819693440000, 0x45a4b61019693440000, 0x152d029819693440000, 0x637012d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276], checked_children (n := 0) [row557, row558, row559, row560, row561, row562, row563, row564, row565, row566, row567] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 131], checked_leaf (checkRow_sound (codes := [0x173d0510c693440000, 0x14078694c693440000, 0x1742e500c693440000, 0x14021d94c693440000, 0x14422074c693440000, 0x1662e014c693440000, 0x16022560c693440000, 0x1708c4a0c693440000, 0x160a0570c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 133], checked_leaf (checkRow_sound (codes := [0x14113510c693440000, 0x1462f510c693440000, 0x1402c4b0c693440000, 0x14567510c693440000, 0x14094b10c693440000, 0x14084570c693440000, 0x1688c422c693440000, 0x16806162c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 134], checked_leaf (checkRow_sound (codes := [0x146b7111c693440000, 0x14637111c693440000, 0x14116031c693440000, 0x14527511c693440000, 0x14094911c693440000, 0x16839912c693440000, 0x16830421c693440000, 0x16014531c693440000, 0x16811c22c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 137], checked_leaf (checkRow_sound (codes := [0x14313510c693440000, 0x14667510c693440000, 0x141af510c693440000, 0x1462ec10c693440000, 0x17064e12c693440000, 0x16839d10c693440000, 0x16022162c693440000, 0x168805664693440000, 0x16806560c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 138], checked_leaf (checkRow_sound (codes := [0x1409a911c693440000, 0x146b7111c693440000, 0x14677110c693440000, 0x14636111c693440000, 0x14527511c693440000, 0x14527511c693440000, 0x14095910c693440000, 0x140848b1c693440000, 0x16867510c693440000, 0x1683a911c693440000, 0x170821a1c693440000, 0x16812c21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 140], checked_leaf (checkRow_sound (codes := [0x14567510c693440000, 0x14539d10c693440000, 0x14086911c693440000, 0x140858b0c693440000, 0x16867510c693440000, 0x1683a911c693440000, 0x16821c224693440000, 0x16882521c693440000, 0x16002d31c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 145], checked_leaf (checkRow_sound (codes := [0x1411a514c693440000, 0x146070b0c693440000, 0x146046b0c693440000, 0x1452f510c693440000, 0x14580530c693440000, 0x1408c1b0c693440000, 0x16867510c693440000, 0x16882520c693440000, 0x1608c1a0c693440000, 0x170a4580c693440000, 0x160a44a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 146], checked_leaf (checkRow_sound (codes := [0x2bb4880c693440000, 0x2d76110c693440000, 0x2d76110c693440000, 0x180358b0c693440000, 0x2894870c693440000, 0x2d85d10c693440000, 0x1a814870c693440000, 0x1a505c14c693440000, 0x16014870c693440000, 0x2505d10c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 148], checked_leaf (checkRow_sound (codes := [0x14578d10c693440000, 0x14076030c693440000, 0x140621b0c693440000, 0x140c5d10c693440000, 0x14410174c693440000, 0x14060eb0c693440000, 0x168ce910c693440000, 0x16012960c693440000, 0x16881c20c693440000, 0x16014c60c693440000, 0x17005d80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 268], checked_leaf (checkRow_sound (codes := [0x154567510c693440000, 0x434539d10c693440001, 0x354086911c693440000, 0x6340858b0c693440000, 0x156867510c693440000, 0x15683a911c693440000, 0x356022c21c693440000, 0x356882521c693440000, 0x356002d31c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290, 276], checked_leaf (checkRow_sound (codes := [0x154578d10c693440000, 0x554076030c693440000, 0x142d76110c693440000, 0x5340c5d10c693440000, 0x554410174c693440000, 0x338474c14c693440000, 0x1568ce910c693440000, 0x556012960c693440000, 0x556881c20c693440000, 0x156014c60c693440000, 0x537005d80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290], checked_children (n := 0) [row545, row546, row547, row548, row549, row550, row551, row552, row553, row554, row555] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 131], checked_leaf (checkRow_sound (codes := [0x73c2ca0c693440000, 0x143c0d224693440000, 0x31af1a24693440000, 0x12e2e102c693440000, 0x1650e622c693440000, 0x16510b22c693440000, 0x16810c22c693440000, 0xe77510c693440000, 0x143141364693440000, 0x144041764693440000, 0x23a71a24693440000, 0x21d48624693440000, 0x2caf5224693440000, 0x1440f0a64693440000, 0x144069624693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 133], checked_leaf (checkRow_sound (codes := [0x5eb88a24693440000, 0x2bb88224693440000, 0x1ad669024693440000, 0x1488e8224693440000, 0x12e2e500c693440000, 0x1660e622c693440000, 0x16822b224693440000, 0x16810d224693440000, 0x14484622c693440000, 0x1a90c5224693440000, 0x145630a64693440000, 0x175005664693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 134], checked_leaf (checkRow_sound (codes := [0x11e06ca0c693440000, 0x2e74880c693440000, 0x1ad74c00c693440000, 0x14894421c693440000, 0x12e30d01c693440000, 0x16510d21c693440000, 0x16822c21c693440000, 0xe7a912c693440000, 0x16821832c693440000, 0x16902031c693440000, 0x2e78d80c693440000, 0x2cbac21c693440000, 0x21b6021c693440000, 0x144a2521c693440000, 0x17582c05c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 137], checked_leaf (checkRow_sound (codes := [0x5cd28a0c693440000, 0x2bba020c693440000, 0x2e66880c693440000, 0x1ad66c00c693440000, 0x1702e880c693440000, 0x16666c00c693440000, 0x14314434c693440000, 0x169c1d80c693440000, 0x14404474c693440000, 0x1a864580c693440000, 0x21d4460c693440000, 0x1a90c580c693440000, 0x14406c60c693440000, 0x14422870c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 138], checked_leaf (checkRow_sound (codes := [0x11cd48a0c693440000, 0x2dc6021c693440000, 0x2e34881c693440000, 0x1ad34c01c693440000, 0x17034181c693440000, 0x12e70d00c693440000, 0x16513521c693440000, 0x16511d20c693440000, 0x17022c21c693440000, 0x160621a0c693440000, 0xeba911c693440000, 0x17000c35c693440000, 0x16822831c693440000, 0x3534e81c693440000, 0x26bac21c693440000, 0x31b7181c693440000, 0x16c1a505c693440000, 0x16e82c05c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 140], checked_leaf (checkRow_sound (codes := [0x129d8c01c693440000, 0x160d3521c693440000, 0x16085d22c693440000, 0x16815c20c693440000, 0x160119a0c693440000, 0x2bda910c693440000, 0x140a0c35c693440000, 0x1680e830c693440000, 0x14112831c693440000, 0x2538ca1c693440000, 0x21b6021c693440000, 0x29ba981c693440000, 0x145130a5c693440000, 0x14412d21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 145], checked_leaf (checkRow_sound (codes := [0x199d60a0c693440000, 0x2bc68224693440000, 0x18d0f5224693440000, 0x1702f1a24693440000, 0x12e2cd024693440000, 0x1690f580c693440000, 0x16812520c693440000, 0x160621a0c693440000, 0x352f510c693440000, 0x16b07580c693440000, 0x16810530c693440000, 0x140621b0c693440000, 0x21c45624693440000, 0x2e735224693440000, 0x21ae8224693440000, 0x21cf1a24693440000, 0x17506510c693440000, 0x145220b0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 146], checked_leaf (checkRow_sound (codes := [0x2e74880c693440000, 0x148744224693440000, 0x17074180c693440000, 0x16919d80c693440000, 0x16010d60c693440000, 0x16021ca0c693440000, 0x14400c74c693440000, 0x146218b0c693440000, 0x14414c60c693440000, 0x14521ca0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 148], checked_leaf (checkRow_sound (codes := [0x19e161a0c693440000, 0x1ae74c00c693440000, 0x14474420c693440000, 0x14674180c693440000, 0x13572900c693440000, 0x16605d80c693440000, 0x160d2960c693440000, 0x16318ca0c693440000, 0x2bd7110c693440000, 0x16e0e980c693440000, 0x14082970c693440000, 0x16811830c693440000, 0x26a4460c693440000, 0x2d7ac224693440000, 0x2576020c693440000, 0x2bba980c693440000, 0x14414870c693440000, 0x17405d10c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 162], checked_leaf (checkRow_sound (codes := [0x1ea6022c693440000, 0x3334882c693440000, 0x2e7ac22c693440000, 0xc7ac22c693440000, 0x2e7a522c693440000, 0x267ac22c693440000, 0x218c1a2c693440000, 0x352c422c693440000, 0x34c6c22c693440000, 0x26b1d22c693440000, 0x2874832c693440000, 0x2d2c032c693440000, 0x3438c16c693440000, 0x2d70912c693440000, 0x2c7ac06c693440000, 0x2873506c693440000, 0x3034872c693440000, 0x28d1c06c693440000, 0x35c2c06c693440000, 0x2eae406c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 259], checked_leaf (checkRow_sound (codes := [0x4473c2ca0c693440000, 0x4583c2ca0c693440000, 0x457077580c693440000, 0x454eaec00c693440000, 0x45a9aec00c693440000, 0x4429d5880c693440000, 0x6429b2c60c693440000, 0x457176810c693440000, 0x45a9ae810c693440000, 0x6429b2870c693440000, 0x458176880c693440000, 0x454198560c693440000, 0x557172500c693440000, 0x642eae510c693440000, 0x6428b2074c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 261], checked_leaf (checkRow_sound (codes := [0x450b9a8a0c693440000, 0x34299a880c693440000, 0x45a52e500c693440000, 0x45602e0a0c693440000, 0x55662ec00c693440000, 0x35a3a6c00c693440000, 0x5560a0b80c693440000, 0x642ca6c60c693440000, 0x1544d4460c693440000, 0x15a50c4a0c693440000, 0x142876510c693440000, 0x15ae02074c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 262], checked_leaf (checkRow_sound (codes := [0x651e06ca0c693440000, 0x442e74880c693440000, 0x45ad74c00c693440000, 0x554894421c693440000, 0x452e30d01c693440000, 0x656510d21c693440000, 0x456822c21c693440000, 0x440e7a912c693440000, 0x457022831c693440000, 0x556902031c693440000, 0x442e78d80c693440000, 0x142cbac21c693440000, 0x4421b6021c693440000, 0x5544a2521c693440000, 0x457582c05c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 273], checked_leaf (checkRow_sound (codes := [0x4599d60a0c693440000, 0x3431d60a0c693440000, 0x35a8874a0c693440000, 0x35ad07580c693440000, 0x35a3a6c00c693440000, 0x35a3a6c00c693440000, 0x35a016c20c693440000, 0x35a862980c693440000, 0x35a336c00c693440000, 0x356bc4510c693440000, 0x356810530c693440000, 0x342d76110c693440000, 0x3425d4420c693440000, 0x457466500c693440000, 0x342c660a0c693440000, 0x15852e880c693440000, 0x356e06510c693440000, 0x142836510c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 274], checked_leaf (checkRow_sound (codes := [0x442e74880c693440000, 0x4560701a0c693440000, 0x55a874180c693440000, 0x4229cc580c693440000, 0x642cb4c60c693440000, 0x53a821d80c693440000, 0x554400c74c693440000, 0x43a835d10c693440000, 0x554414c60c693440000, 0x422835c14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296, 276], checked_leaf (checkRow_sound (codes := [0x459e161a0c693440000, 0x15ae74c00c693440000, 0x554474420c693440000, 0x158574180c693440000, 0x457576100c693440000, 0x3223a4580c693440000, 0x642d96160c693440000, 0x33aba0d80c693440000, 0x157390d00c693440000, 0x156e0e980c693440000, 0x554082970c693440000, 0x556811830c693440000, 0x442694160c693440000, 0x557392900c693440000, 0x442576020c693440000, 0x15a862980c693440000, 0x154414870c693440000, 0x43ae05c14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296], checked_children (n := 0) [row528, row529, row530, row531, row532, row533, row534, row535, row536, row537, row538, row539, row540, row541, row542, row543] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 131], checked_leaf (checkRow_sound (codes := [0x18bd48124693440000, 0x143a0c214713440000, 0x1452ec214713440000, 0xbb0510c693440000, 0x17312c214753440000, 0x16c14b224693440000, 0x16014d224693440000, 0x1a92c5134693440000, 0x2b10132c693440000, 0x2d04172c693440000, 0x183a0c214713440000, 0x163371024693440000, 0x1052e8224693440000, 0x12e0d5064753440000, 0x2c069624693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 133], checked_leaf (checkRow_sound (codes := [0x14bc2c10c693440000, 0x143a0a224713440000, 0x170cd422c713440000, 0x148ae8224693440000, 0x2b30510c693440000, 0x17312a224753440000, 0x168223224693440000, 0x16014c22c693440000, 0x17314a224713440000, 0x1282c5224693440000, 0x2c61086c753440000, 0x128a28664693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 134], checked_leaf (checkRow_sound (codes := [0x18ea4411c693440000, 0x14536221c713440000, 0x170ca521c713440000, 0x148b4421c693440000, 0xba29124693440000, 0x16c14c21c693440000, 0x16822421c693440000, 0x1a922e11c693440000, 0x128218364693440000, 0x1a902831c693440000, 0x16338c02c693440000, 0x16022521c693440000, 0x10534421c693440000, 0x2d82c21c693440000, 0x1aca2505c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 137], checked_leaf (checkRow_sound (codes := [0x18bd4410c693440000, 0x143a2220c713440000, 0x1418e2a0c753440000, 0x1488f4a0c693440000, 0x1682e880c693440000, 0x1a92c612c693440000, 0x2b10530c693440000, 0x129c1ca0c693440000, 0x2d04570c693440000, 0x183a2220c713440000, 0x16337400c693440000, 0x1602c5224693440000, 0x10566880c693440000, 0x2c06c60c693440000, 0x2d22074c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 138], checked_leaf (checkRow_sound (codes := [0x14506221c713440000, 0x14576220c713440000, 0x1708a521c753440000, 0x16834181c693440000, 0x173162224753440000, 0x16c15c20c693440000, 0x17022c21c693440000, 0x16862980c693440000, 0x1a800d31c693440000, 0x12822035c693440000, 0x12e0ac05c753440000, 0x12ea2505c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 140], checked_leaf (checkRow_sound (codes := [0xd82911c693440000, 0x17096221c753440000, 0x168a5c224693440000, 0x16811c20c693440000, 0x16815980c693440000, 0x1a962e10c693440000, 0x2880d31c693440000, 0x1280e034c693440000, 0x2916035c693440000, 0x18506221c713440000, 0x161b8c01c693440000, 0x16062520c693440000, 0x10534181c693440000, 0x2c17085c693440000, 0x2d16421c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 145], checked_leaf (checkRow_sound (codes := [0x291ac10c693440000, 0x291ac10c693440000, 0x1ad06e80c693440000, 0x1ad07580c693440000, 0x103a7414c693440000, 0x21af414c693440000, 0x25a0434c693440000, 0x574194c693440000, 0x101af414c693440000, 0x103a7414c693440000, 0x105a2c20c693440000, 0x14574180c693440000, 0x131b84a0c693440000, 0x1a0a44a0c693440000, 0x12834580c693440000, 0x184a44a0c693440000, 0x14434580c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 146], checked_leaf (checkRow_sound (codes := [0x19ea4410c693440000, 0x1a874c10c693440000, 0x16874180c693440000, 0x16874180c693440000, 0x2b80d10c693440000, 0x1690e510c693440000, 0x14500d70c693440000, 0x535894c693440000, 0x1a962e10c693440000, 0x2d00d70c693440000, 0x35218b0c693440000, 0x163b8c00c693440000, 0x10574420c693440000, 0x10574180c693440000, 0x2c14c60c693440000, 0x2c21d80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 148], checked_leaf (checkRow_sound (codes := [0x15e06c10c693440000, 0x2e78d10c693440000, 0x14574420c693440000, 0x14574180c693440000, 0x1d82910c693440000, 0x3a6510c693440000, 0x140a2970c693440000, 0x1b014894c693440000, 0x19dc2910c693440000, 0x185b1910c693440000, 0x28a3170c693440000, 0x1a815830c693440000, 0x1ab908a0c693440000, 0x18574180c693440000, 0x103b4180c693440000, 0x100b4c60c693440000, 0x180a5d80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 162], checked_leaf (checkRow_sound (codes := [0x8d4c12c693440000, 0x3334c12c693440000, 0x2977112c693440000, 0x87a832c693440000, 0x2977112c693440000, 0x317a912c693440000, 0x12e0b2c693440000, 0x566112c693440000, 0x30c6832c693440000, 0x2e25d12c693440000, 0x1817a912c693440000, 0x14570912c693440000, 0x14116162c693440000, 0x14181d22c693440000, 0x18562982c693440000, 0x10562c22c693440000, 0x10502c66c693440000, 0x144c1836c693440000, 0x14030d62c693440000, 0x140b1c22c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 168], checked_leaf (checkRow_sound (codes := [0x1d06222c713440000, 0x2976222c713440000, 0x1866a522c713440000, 0x4574422c693440000, 0x14174182c693440000, 0x19896222c753440000, 0x160a5c22c693440000, 0x14111c22c693440000, 0x100a6c22c693440000, 0x14314982c693440000, 0x1880d32c693440000, 0x1010e036c693440000, 0x2820d72c693440000, 0x18815832c693440000, 0x1306ac06c753440000, 0x2317086c693440000, 0x2034c62c693440000, 0x2c15c22c693440000, 0x10514466c693440000, 0x1a511d06c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304, 259], checked_leaf (checkRow_sound (codes := [0x680b171114753440000, 0x5d43a0c214713440000, 0x4d452ec214713440001, 0x340bb0510c693440000, 0x337312c214753440000, 0x696c14b214713440000, 0x3b6814c214713440000, 0x53712ec014713440000, 0x582c0c1354713440000, 0x582e041754713440000, 0x3d7314c214713440000, 0x53712c4a14713440000, 0x59702c5214713440000, 0x522e0e8854713440000, 0x582e069614713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304], checked_children (n := 0) [row515, row516, row517, row518, row519, row520, row521, row522, row523, row524, row525, row526] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 131], checked_leaf (checkRow_sound (codes := [0x10b835a0c693440000, 0x18d63580c693440000, 0x16063580c693440000, 0x1a50e6a0c693440000, 0x252e514c693440000, 0x253a860c693440000, 0x1a52e500c693440000, 0x1753a880c693440000, 0x18535d10c693440000, 0x1b521d10c693440000, 0x34b5d10c693440000, 0x144a2560c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 133], checked_leaf (checkRow_sound (codes := [0x1a97a880c693440000, 0x217a880c693440000, 0x253a880c693440000, 0x1a4a5d00c693440000, 0x164058a0c693440000, 0x1851a870c693440000, 0x1ad11d10c693440000, 0x307a8b0c693440000, 0x1468ed10c693440000, 0x2c0ed10c693440000, 0x184b2d60c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 134], checked_leaf (checkRow_sound (codes := [0x1a9d4881c693440000, 0x21d4881c693440000, 0x2586821c693440000, 0x1a4a6901c693440000, 0x16110521c693440000, 0x160645224693440000, 0x140da831c693440000, 0x1608cd14c693440000, 0x12884ea1c693440000, 0x1a88cea0c693440000, 0x16884521c693440000, 0x2c1ac05c693440000, 0x12816b224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 137], checked_leaf (checkRow_sound (codes := [0x18d7a880c693440000, 0xc7a8a0c693440000, 0x2c7a820c693440000, 0x35318a0c693440000, 0x1ac8cd00c693440000, 0x164058a0c693440000, 0x2d8cd10c693440000, 0x2e1a870c693440000, 0x2d31d10c693440000, 0x287a830c693440000, 0x145c5d10c693440000, 0x1688cd10c693440000, 0x58cd10c693440000, 0x144a0d60c693440000, 0x16806560c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 138], checked_leaf (checkRow_sound (codes := [0x1abd4880c693440000, 0x25d4880c693440000, 0x258e820c693440000, 0x1a4ae900c693440000, 0x16610521c693440000, 0x16070520c693440000, 0x140d6831c693440000, 0x1708e8224693440000, 0x2c16831c693440000, 0x12816c21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 140], checked_leaf (checkRow_sound (codes := [0x16030521c693440000, 0x1608cd14c693440000, 0x17092821c693440000, 0x12807521c693440000, 0x1282cea24693440000, 0x1a884ea1c693440000, 0x168841a1c693440000, 0x2c14d10c693440000, 0x2c17405c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 145], checked_leaf (checkRow_sound (codes := [0x1217a8a0c693440000, 0x253a880c693440000, 0x253a880c693440000, 0x17480ea0c693440000, 0x1ac80ea0c693440000, 0x1409a834c693440000, 0x1a585d00c693440000, 0x1608cd14c693440000, 0x258cd14c693440000, 0x283a8d0c693440000, 0x17580d10c693440000, 0x586d10c693440000, 0x174a0d10c693440000, 0x2c06d10c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 146], checked_leaf (checkRow_sound (codes := [0x23b8880c693440000, 0x252e8224693440000, 0x1610c5224693440000, 0x1660c5224693440000, 0x1288cea0c693440000, 0x1688c520c693440000, 0x1688c1a0c693440000, 0x16c005664693440000, 0x2c1ab064693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 148], checked_leaf (checkRow_sound (codes := [0x10bd48a24693440000, 0xbd48824693440000, 0x1a52e9024693440000, 0x1608c520c693440000, 0x160cc5224693440000, 0x160c0d624693440000, 0x1708f5224693440000, 0x16064d164693440000, 0x170728224693440000, 0x1288cea0c693440000, 0x1682c5224693440000, 0x168701a0c693440000, 0x1ac001764693440000, 0x16811d224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 162], checked_leaf (checkRow_sound (codes := [0x2bc68224693440000, 0x2e648a24693440000, 0x1ac64d024693440000, 0x1a9ac5224693440000, 0x1ac2c1a24693440000, 0x2e0f0364693440000, 0x1a80c6364693440000, 0x1a8048764693440000, 0x1a8103364693440000, 0x16804d624693440000, 0x16811d224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 168], checked_leaf (checkRow_sound (codes := [0x10b3a8a24693440000, 0x29d48824693440000, 0x2c2e8224693440000, 0x1a52e9024693440000, 0x1488c5224693440000, 0x1708c5224693440000, 0x143305224693440000, 0x29b81624693440000, 0x1a9729024693440000, 0x29728224693440000, 0x144ce8224693440000, 0x1750f5064693440000, 0x145630a64693440000, 0x145135224693440000, 0x145c23224693440000, 0x145828664693440000, 0x17582b064693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 176], checked_leaf (checkRow_sound (codes := [0x14bc44125693440000, 0x143065222713440000, 0x1452e2225713440000, 0x170ce5222713440000, 0x148ac5224693440000, 0x1682c1825693440000, 0x143065222713440000, 0x16334c026693440000, 0x1462e5222713440000, 0x1052c4225693440000, 0x105641825693440000, 0x12e0ec062753440000, 0x2c630865693440000, 0x2c04c625693440000, 0x2d82b224693440000, 0x128a04665693440000, 0x1aca23065693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321, 268], checked_leaf (checkRow_sound (codes := [0x5560701a0c693440000, 0x15608cd14c693440000, 0x15608c8a0c693440000, 0x35681a980c693440000, 0x55a80c1b0c693440000, 0x54288c530c693440000, 0x1568808b0c693440000, 0x142c14d10c693440000, 0x422c14b14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321], checked_children (n := 0) [row501, row502, row503, row504, row505, row506, row507, row508, row509, row510, row511, row512, row513] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545], checked_children (n := 1) [row500, row514, row527, row544, row556, row568, row579, row589, row596, row602, row607, row610, row612] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 261, 131], checked_leaf (checkRow_sound (codes := [0x17198182b693440000, 0x13586101d693440000, 0x10498122b693440000, 0x1a586102b693440000, 0x14606c819693440000, 0x17506182b693440000, 0x16012122b693440000, 0x104d0822b693440000, 0x14482122b693440000, 0x1ac86102b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 261], checked_children (n := 0) [row498] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 262, 133], checked_leaf (checkRow_sound (codes := [0x1acd48819693440000, 0x13590b029693440000, 0x131b2901c693440000, 0x1a4b29019693440000, 0x108b2821c693440000, 0x1a590d019693440000, 0x18106b82c693440000, 0x1b5829819693440000, 0x16822c21c693440000, 0x12902521c693440000, 0x1a91ac21c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 262], checked_children (n := 0) [row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273, 131], checked_leaf (checkRow_sound (codes := [0x171c2c819693440000, 0x1a9c25819693440000, 0x171a2c819693440000, 0x1a996c019693440000, 0x12816c219693440000, 0x17116c819693440000, 0x1ae06c819693440000, 0x12e16c219693440000, 0x25d28219693440000, 0x1a586c019693440000, 0x1b5845819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273, 133], checked_leaf (checkRow_sound (codes := [0x169ba0819693440000, 0x13532c019693440000, 0x29d28819693440000, 0x12d068819693440000, 0x1aca6c019693440000, 0x34b48819693440000, 0x13406ca19693440000, 0x12016c219693440000, 0x104d44219693440000, 0x165045819693440000, 0x170a6c819693440000, 0x14412c219693440000, 0x104368819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273, 134], checked_leaf (checkRow_sound (codes := [0x16dd18809693440000, 0x135363021693440000, 0x12d143809693440000, 0x1a591d009693440000, 0x1b582b809693440000, 0x171163829693440000, 0x24345819693440000, 0x1ac22d819693440000, 0x1a5963009693440000, 0x16502b809693440000, 0x1b0b0d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273, 137], checked_leaf (checkRow_sound (codes := [0x169b98821693440000, 0x13532b021693440000, 0x21b98a21693440000, 0x164068621693440000, 0x17116b821693440000, 0x2d303a21693440000, 0x2982ba21693440000, 0x12e16b221693440000, 0x184a33361693440000, 0x20a68721693440000, 0x104c6ba21693440000, 0x14412b221693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273, 262], checked_leaf (checkRow_sound (codes := [0x354e958c21693440000, 0x55ac3ac019693440000, 0x15a5185819693440000, 0x15a1bac019693440000, 0x156622d819693440000, 0x55ac3ac019693440000, 0x1424345819693440000, 0x15ac22d819693440000, 0x55653ac019693440000, 0x14253a8819693440000, 0x55b0b0d819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273], checked_children (n := 0) [row490, row491, row492, row493, row494] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 131], checked_leaf (checkRow_sound (codes := [0x134b29019693440000, 0x174b41819693440000, 0x135b01819693440000, 0x29945819693440000, 0x1a8161819693440000, 0x129a25819693440000, 0x1ad161819693440000, 0x35b29819693440000, 0x2c944219693440000, 0x105129819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 133], checked_leaf (checkRow_sound (codes := [0x134b2b009693440000, 0x1a4b29019693440000, 0x128770809693440000, 0x135b03809693440000, 0x2c345819693440000, 0x1a8163809693440000, 0x35b2b809693440000, 0x25345819693440000, 0x1b0b61819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 134], checked_leaf (checkRow_sound (codes := [0x13498d019693440000, 0x1a4971019693440000, 0x25b88819693440000, 0x128b81819693440000, 0x10510d819693440000, 0x1a8969819693440000, 0x169135819693440000, 0x1b510d819693440000, 0x24a29819693440000, 0x12e235819693440000, 0x104a2c219693440000, 0x34b69819693440000, 0x170b29819693440000, 0x14412c219693440000, 0x104235819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 137], checked_leaf (checkRow_sound (codes := [0x1b592b009693440000, 0x1a4b2b009693440000, 0x174b43809693440000, 0x128928609693440000, 0x16cc1d809693440000, 0x24a1d809693440000, 0x1ad163809693440000, 0x17492b009693440000, 0x145904609693440000, 0x170b1d809693440000, 0x1b0b63809693440000, 0x10512b809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 140], checked_leaf (checkRow_sound (codes := [0x180b2b809693440000, 0x2ca2b809693440000, 0x2ca2b809693440000, 0x2596c609693440000, 0x12d12b809693440000, 0x240f5809693440000, 0x12e0f5809693440000, 0x25a2b809693440000, 0x2596c609693440000, 0x1458f5809693440000, 0x1040f5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 145], checked_leaf (checkRow_sound (codes := [0x146b4b121693440000, 0x2c7a9121693440000, 0x144141721693440000, 0x25303a21693440000, 0x2694ba21693440000, 0x2532d621693440000, 0x2d819a21693440000, 0x1ad14b821693440000, 0x16621ea21693440000, 0x14414ba21693440000, 0x14411d221693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 261], checked_leaf (checkRow_sound (codes := [0x3526b08a19693440000, 0x35a4b29019693440000, 0x3360b70819693440000, 0x3329d05819693440000, 0x322c345819693440000, 0x33681a5819693440000, 0x35a5b4c019693440000, 0x3225345819693440000, 0x35b0b61819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 265], checked_leaf (checkRow_sound (codes := [0x357594b021693440001, 0x4565771021693440000, 0x3335983a21693440001, 0x4328b70621693440000, 0x636182ba21693440000, 0x422c21ea21693440000, 0x43361aba21693440000, 0x643494ba21693440000, 0x622532d621693440000, 0x430435ea21693440000, 0x35041a9a21693440000, 0x43041aba21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274, 268], checked_leaf (checkRow_sound (codes := [0x6540acca21693440000, 0x65a8ae9821693440000, 0x4236a23a21693440000, 0x43a816c621693440000, 0x456e0cd821693440000, 0x442d0e1a21693440000, 0x43760f4a21693440000, 0x55708e1161693440000, 0x5545821621693440000, 0x45350e1161693440000, 0x43450f4a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274], checked_children (n := 0) [row480, row481, row482, row483, row484, row485, row486, row487, row488] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 131], checked_leaf (checkRow_sound (codes := [0x1acc2b809693440000, 0x1ac735009693440000, 0x175963009693440000, 0x12eb03809693440000, 0x1a8b63809693440000, 0x135961019693440000, 0x12ea21819693440000, 0x1a8b61819693440000, 0x170b33809693440000, 0x1647ac009693440000, 0x2eb2b809693440000, 0x18581d809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 133], checked_leaf (checkRow_sound (codes := [0x1acd48819693440000, 0x1a1b30a19693440000, 0x1a6b29019693440000, 0x1a6b29019693440000, 0x105928219693440000, 0x175961019693440000, 0x12eb01819693440000, 0x1b406d819693440000, 0x1b406d819693440000, 0x1a8b61819693440000, 0x144d41819693440000, 0x12882c219693440000, 0x2eb29819693440000, 0x2cb04219693440000, 0x1b0b61819693440000, 0x1b0b61819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 134], checked_leaf (checkRow_sound (codes := [0x1acba1019693440000, 0x165b8c019693440000, 0x165b8c019693440000, 0x105b84219693440000, 0x1acd61019693440000, 0x1a6169819693440000, 0x174075819693440000, 0x174075819693440000, 0x1acb0e019693440000, 0x1a6a29819693440000, 0x1b4169819693440000, 0x1b4169819693440000, 0x2c96c219693440000, 0x164d61019693440000, 0x25d60219693440000, 0x185829819693440000, 0x105b2c219693440000, 0x1a8875819693440000, 0x1a8875819693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 137], checked_leaf (checkRow_sound (codes := [0x1acd58809693440000, 0x1a5730a09693440000, 0x1a6b2b009693440000, 0x1a6b2b009693440000, 0x105928609693440000, 0x135963009693440000, 0x12ea23809693440000, 0x1b415d809693440000, 0x1b415d809693440000, 0x1a8b63809693440000, 0x2cd43809693440000, 0x16082c609693440000, 0x146b2b809693440000, 0x144b04609693440000, 0x1b0b63809693440000, 0x1b0b63809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 138], checked_leaf (checkRow_sound (codes := [0x1acb33009693440000, 0x165ba3009693440000, 0x165ba3009693440000, 0x105b84609693440000, 0x1acb1e009693440000, 0x1a6a2b809693440000, 0x1b416b809693440000, 0x1b416b809693440000, 0x2c96c609693440000, 0x1acd63009693440000, 0x1a616b809693440000, 0x1740f5809693440000, 0x1740f5809693440000, 0x165d63009693440000, 0x105d60609693440000, 0x18696b809693440000, 0x25b2c609693440000, 0x1a88f5809693440000, 0x1a88f5809693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 140], checked_leaf (checkRow_sound (codes := [0x168d59821693440000, 0x174a19a21693440000, 0x2e22b821693440000, 0x2e22b821693440000, 0x2ca6c621693440000, 0x145d4b821693440000, 0x17414ba21693440000, 0x2e0e9821693440000, 0x2e0e9821693440000, 0x2caec221693440000, 0x1459ab121693440000, 0x1419a8621693440000, 0x146963221693440000, 0x145821621693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 145], checked_leaf (checkRow_sound (codes := [0x170b99121693440000, 0x1ae94b021693440000, 0x160b43221693440000, 0x160b41621693440000, 0x175959021693440000, 0x1b5063a21693440000, 0x2eb59821693440000, 0x2c94d621693440000, 0x13594b021693440000, 0x1b5119a21693440000, 0x2eb4b821693440000, 0x2c95d221693440000, 0x170b99821693440000, 0x1647a9021693440000, 0x12882b221693440000, 0x160829621693440000, 0x1b0b4b821693440000, 0x1a0a5ea21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 146], checked_leaf (checkRow_sound (codes := [0x146d59121693440000, 0x1b594b021693440000, 0x145b03221693440000, 0x145b01621693440000, 0x350e9121693440000, 0x1b036b121693440000, 0x2dd59121693440000, 0x160060761693440000, 0x3522b121693440000, 0x1b0ae9121693440000, 0x2dd4b121693440000, 0x1600e0361693440000, 0x1a5b19021693440000, 0x1850e9821693440000, 0x2ca23221693440000, 0x144a21621693440000, 0x1b094ba21693440000, 0x1a82f5821693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 259], checked_leaf (checkRow_sound (codes := [0x15adc0c819693440000, 0x33a1b74019693440001, 0x53a91ac819693440000, 0x43a6a45819693440000, 0x5370da5819693440000, 0x1535961019693440000, 0x152ea21819693440000, 0x15a8b61819693440000, 0x142cd48819693440000, 0x4361bac019693440000, 0x150694ca19693440000, 0x338682d819693440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 265], checked_leaf (checkRow_sound (codes := [0x35adc19821693440000, 0x45a5771021693440001, 0x3361b73021693440000, 0x3361b73021693440000, 0x4305370621693440000, 0x53a99ab021693440000, 0x55ae819a21693440000, 0x433505ea21693440000, 0x433505ea21693440000, 0x3530da9a21693440000, 0x3560d59121693440000, 0x52253a8721693440000, 0x3426959a21693440000, 0x6225b0d621693440000, 0x33849aba21693440000, 0x33849aba21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276, 266], checked_leaf (checkRow_sound (codes := [0x1585873a21693440000, 0x15aeb0b021693440000, 0x15aeb0b021693440000, 0x1505941621693440000, 0x3528d19a21693440000, 0x352ea19821693440000, 0x3225c23a21693440000, 0x3225c23a21693440000, 0x63a516c621693440000, 0x1575b0b021693440000, 0x15ad0ce821693440000, 0x15b0ae1161693440000, 0x15b0ae1161693440000, 0x55739a9021693440000, 0x1560161621693440000, 0x55760e1161693440000, 0x1560a01721693440000, 0x6384af4a21693440000, 0x6384af4a21693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276], checked_children (n := 0) [row468, row469, row470, row471, row472, row473, row474, row475, row476, row477, row478] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 131], checked_leaf (checkRow_sound (codes := [0x1a9c0d81c693440000, 0x13584d01c693440000, 0x104c0d21c693440000, 0x12830521c693440000, 0x14436821c693440000, 0x144a4621c693440000, 0x14616831c693440000, 0x14480d21c693440000, 0x146a4d81c693440000, 0x145a4421c693440000, 0x1a8a0531c693440000, 0x12816885c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 133], checked_leaf (checkRow_sound (codes := [0x1a9d4881c693440000, 0x13584b02c693440000, 0x131b2901c693440000, 0x25d4821c693440000, 0x1a4a6901c693440000, 0x108b2821c693440000, 0x144a4621c693440000, 0x14586911c693440000, 0x14480d21c693440000, 0x146a4b82c693440000, 0x1419a521c693440000, 0x128d2921c693440000, 0x128c6981c693440000, 0x2832915c693440000, 0x128c3035c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 134], checked_leaf (checkRow_sound (codes := [0x1aea5880c693440000, 0x13586b00c693440000, 0x131b4b024693440000, 0x1d358224893440000, 0x1a4b4b00c693440000, 0x108b43224693440000, 0x14434322c693440000, 0x14614332c693440000, 0x14594b10c693440000, 0x145a43224693440000, 0x14196521c693440000, 0x128da1a0c693440000, 0x1a886521c693440000, 0x2892d05c693440000, 0x128ba521c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 137], checked_leaf (checkRow_sound (codes := [0x1a9d5880c693440000, 0x13586b00c693440000, 0x131b2b00c693440000, 0x25d5820c693440000, 0x1d32821c893440000, 0x1a4a6b00c693440000, 0x12832860c693440000, 0x144043b0c693440000, 0x141c2b94c693440000, 0x14182870c693440000, 0x14482b20c693440000, 0x146a6b80c693440000, 0x14590860c693440000, 0x12880334c693440000, 0x128da1a0c693440000, 0x128c6b80c693440000, 0x128a0394c693440000, 0x1283ab80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 138], checked_leaf (checkRow_sound (codes := [0x10e06ba24693440000, 0x12e26b024693440000, 0x13194b02c693440000, 0x2ea58224693440000, 0x1d95820c893440000, 0x12e34b024693440000, 0x128341624693440000, 0x144b4320c693440000, 0x144bab224693440000, 0x14594860c693440000, 0x146c5d224693440000, 0x144a73224693440000, 0x144d49624693440000, 0x28d8194c693440000, 0x12881834c693440000, 0x1a885d224693440000, 0x128143364693440000, 0x128b9d224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 140], checked_leaf (checkRow_sound (codes := [0x144781a0c693440000, 0x146b4b10c693440000, 0x14494860c693440000, 0x14406b224693440000, 0x141d2b224693440000, 0x145841624693440000, 0x28c4394c693440000, 0x12831ea0c693440000, 0x2894b14c693440000, 0x2885e14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 145], checked_leaf (checkRow_sound (codes := [0x18dd5880c693440000, 0x13532b00c693440000, 0x29d5880c693440000, 0x16604560c893440000, 0x16404560c693440000, 0x144a3320c693440000, 0x14533560c893440000, 0x14586b10c693440000, 0x14586860c693440000, 0x28c4394c693440000, 0x128a0334c693440000, 0x168d0d60c893440000, 0x2866870c893440000, 0x2832b14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 146], checked_leaf (checkRow_sound (codes := [0x13426b02c693440000, 0x13594b00c693440000, 0x19b58224893440000, 0x188b43224693440000, 0x12894160c693440000, 0x146a6b80c693440000, 0x145a2320c693440000, 0x14195d224693440000, 0x14590160c693440000, 0x128d19a0c693440000, 0x128d4b80c693440000, 0x1a891d20c693440000, 0x12814386c693440000, 0x2891d06c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 148], checked_leaf (checkRow_sound (codes := [0x1aea5880c693440000, 0x1ac26b024693440000, 0x13594b00c693440000, 0x1a534b024693440000, 0x10594320c693440000, 0x10594160c693440000, 0x145233224693440000, 0x144bab224693440000, 0x14434b12c693440000, 0x141948624693440000, 0x145c6b80c693440000, 0x14422b224693440000, 0x144d2b20c693440000, 0x144b0160c693440000, 0x128d4b80c693440000, 0x1a831d224693440000, 0x28983364693440000, 0x1a899d224693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 161], checked_leaf (checkRow_sound (codes := [0x10b3a8a1c893440000, 0x29d4881c893440000, 0x2c2e821c893440000, 0x1a52e901c893440000, 0x1488c521c893440000, 0x1708c521c893440000, 0x14330521c893440000, 0x29b8161c893440000, 0x1a972901c893440000, 0x2972821c893440000, 0x144ce821c893440000, 0x1750f505c893440000, 0x145630a5c893440000, 0x14513521c893440000, 0x145c2321c893440000, 0x14582865c893440000, 0x17582b05c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 262], checked_leaf (checkRow_sound (codes := [0x35aea5880c693440000, 0x353586b00c693440001, 0x353194b02c693440000, 0x543435821c893440000, 0x35a4b4b00c693440000, 0x4508b8521c693440000, 0x454434322c693440000, 0x1546da831c693440000, 0x354594b10c693440000, 0x654484521c693440000, 0x654196521c693440000, 0x3528da1a0c693440000, 0x55a886521c693440000, 0x142892d05c693440000, 0x1528ba521c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 266], checked_leaf (checkRow_sound (codes := [0x5570d4b80c693440000, 0x35b594b00c693440001, 0x353586b00c693440000, 0x5570d4b80c693440000, 0x641d95820c893440000, 0x55647a900c693440000, 0x556400d60c693440000, 0x4544b4320c693440000, 0x554580bd8c693440000, 0x454594860c693440000, 0x654498ba0c693440000, 0x3341d63c0c693440001, 0x634196660c693440000, 0x3428d8194c693440000, 0x452881834c693440000, 0x45a8959c0c693440000, 0x65a8a0bd0c693440000, 0x53a831dc0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 268], checked_leaf (checkRow_sound (codes := [0x5544781a0c693440000, 0x1546b4b10c693440000, 0x154494860c693440000, 0x354519980c693440000, 0x3345a63c0c693440000, 0x534484660c693440000, 0x1428c4394c693440000, 0x532831ea0c693440000, 0x142894b14c693440000, 0x522885e14c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 274], checked_leaf (checkRow_sound (codes := [0x3534b4b00c693440001, 0x657580d60c893440000, 0x642b8c8a0c893440000, 0x45a0b4160c893440000, 0x552894160c693440000, 0x6435b4b80c693440000, 0x642c94320c693440000, 0x4434b4160c893440000, 0x554590160c693440000, 0x65457610cc893440000, 0x45758290cc893440000, 0x45459402cc893440000, 0x45450cd60c893440000, 0x538522560c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321, 276], checked_leaf (checkRow_sound (codes := [0x15aea5880c693440000, 0x557395900c893440001, 0x15a3b4b00c893440000, 0x153594b00c693440000, 0x350594320c693440000, 0x150594160c693440000, 0x357519910c693440000, 0x5580781b0c693440000, 0x342c14330c693440000, 0x154414170c693440000, 0x342eb5980c693440000, 0x6543a2160c893440000, 0x342cb0320c693440000, 0x1544b0160c693440000, 0x1530a0d8cca93440000, 0x63b0a20acc893440000, 0x1528d4b80c693440000, 0x53a866560c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321], checked_children (n := 0) [row452, row453, row454, row455, row456, row457, row458, row459, row460, row461, row462, row463, row464, row465, row466] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552], checked_children (n := 1) [row451, row467, row479, row489, row495, row497] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 265, 133], checked_leaf (checkRow_sound (codes := [0x141c0d61c893440000, 0x14e725019893440000, 0x143cc5221893440000, 0x18b965019893440000, 0x103cc5221893440000, 0x1602c322c893440000, 0x1708e5219893440000, 0x1d16121d893440000, 0x140363629893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 265], checked_children (n := 0) [row449] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a834b624893440000, 0x1a52cd023893440000, 0x168a5b224893440000, 0x128d4e621893440000, 0x16d059624893440000, 0x1a86e9224893440000, 0x10660d223893440000, 0x1a1b59023893440000, 0x1ae70b029893440000, 0x14506421b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268, 137], checked_leaf (checkRow_sound (codes := [0x16894e621893440000, 0x145061623893440000, 0x1a86ec20c893440000, 0x145ae3221893440000, 0x10662c20b893440000, 0x1a1b5c00b893440000, 0x16061d221893440000, 0x10535880b893440000, 0x2d72b20c893440000, 0x2da5c21c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268, 138], checked_leaf (checkRow_sound (codes := [0x16ea0c60b893440000, 0x1a566c00b893440000, 0x168adc20c893440000, 0x17015c219893440000, 0x168159819893440000, 0x16d0cc60c893440000, 0x14510c60b893440000, 0x14574c21c893440000, 0x145b1c219893440000, 0x1ae85d019893440000, 0x14512320b893440000, 0x145b23219893440000, 0x145a21621893440000, 0x2d94b21c893440000, 0x2dae320c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268, 259], checked_leaf (checkRow_sound (codes := [0x153514b621893440000, 0x15a56cd021893440000, 0x3560a73223893440000, 0x1528d4e621893440000, 0x152d199621893440000, 0x35350e9223893440000, 0x350660d223893440000, 0x35a1b59023893440000, 0x15ae70b029893440000, 0x654306422b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268], checked_children (n := 0) [row444, row445, row446, row447] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 131], checked_leaf (checkRow_sound (codes := [0x6cc2b60c893440000, 0x458c560c893440000, 0xc4c0d21c893440000, 0xe830521c893440000, 0x143c0d21c893440000, 0x144cf322c893440000, 0x14532821c893440000, 0x143b2e21c893440000, 0x143a0c21c893440000, 0x14560b22c893440000, 0x14073066c893440000, 0x15816885c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 137], checked_leaf (checkRow_sound (codes := [0x18cd5860c893440000, 0x14e72b00c893440000, 0x15cd5820c893440000, 0x15830521c893440000, 0x18b96b00c893440000, 0xc8b2860c893440000, 0x143c2b20c893440000, 0x143333a0c893440000, 0x146873a0c893440000, 0x14586860c893440000, 0x1708eb20c893440000, 0x158c63a0c893440000, 0x17037560c893440000, 0x140a5874c893440000, 0x14035d60c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 138], checked_leaf (checkRow_sound (codes := [0x14160d624893440000, 0x14e94b01c893440000, 0x15ea58224893440000, 0x15881d20c893440000, 0x18bb4b024893440000, 0xc8b41624893440000, 0x143b73224893440000, 0x143a2320c893440000, 0x14536321c893440000, 0x14594160c893440000, 0x14080b35c893440000, 0x15881834c893440000, 0x140a6035c893440000, 0x140770664893440000, 0x140b6321c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 140], checked_leaf (checkRow_sound (codes := [0x14606b21c893440000, 0x14679d224893440000, 0x14679d20c893440000, 0x1462c1a1c893440000, 0x14597321c893440000, 0x14506321c893440000, 0x145ae320c893440000, 0x145a2160c893440000, 0x14080d2dc893440000, 0x1700602dc893440000, 0x170af505c893440000, 0x170ba305c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 161], checked_leaf (checkRow_sound (codes := [0x73a70a1c893440000, 0x173c6821c893440000, 0x1718c8a1c893440000, 0x17664d01c893440000, 0x148ac521c893440000, 0x1702c1a1c893440000, 0x173c4521c893440000, 0x1742cd01c893440000, 0x1718c8a1c893440000, 0x1452c521c893440000, 0x146641a1c893440000, 0x2e0c635c893440000, 0x2e63035c893440000, 0x2d04d61c893440000, 0x2d82b21c893440000, 0x2d20875c893440000, 0x2d02335c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 266], checked_leaf (checkRow_sound (codes := [0x45b566860c893440000, 0x154e94b01c893440000, 0x454605d21c893440000, 0x655881d20c893440000, 0x158b94b02c893440000, 0x42c8b8560c893440000, 0x4543d8ba0c893440000, 0x6543a2320c893440000, 0x65466e1a0c893440000, 0x454594160c893440000, 0x3570999a0c893440000, 0x455881834c893440000, 0x3540a2174c893440000, 0x454074874c893440000, 0x53402e560c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321, 268], checked_leaf (checkRow_sound (codes := [0x4545c19acc893440000, 0x4546799a0c893440000, 0x55459432cc893440000, 0x434534660c893440000, 0x6543999a0c893440000, 0x6545119a0c893440000, 0x6545ae320c893440000, 0x1545a2160c893440000, 0x1558873a0c893440000, 0x537031ba0c893440000, 0x157074b14c893440000, 0x4370a5b14c893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321], checked_children (n := 0) [row436, row437, row438, row439, row440, row441, row442] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560], checked_children (n := 1) [row435, row443, row448] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [row434, row450, row499, row613, row677, row791, row809, row839] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 259], checked_children (n := 1) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262], checked_children (n := 1) [row430, row431] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 137], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 261, 131], checked_leaf (checkRow_sound (codes := [0xe4c580c713440000, 0x18bb1501c313440000, 0x1abb1101c313440000, 0x33b11c1d313440000, 0x143b9681d313440000, 0x143b9181d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 261, 134], checked_leaf (checkRow_sound (codes := [0x1416e80ac313440000, 0x1816e50ac313440000, 0x1016c50ac313440000, 0xdaa871c313440000, 0x141b620dc313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 261, 137], checked_leaf (checkRow_sound (codes := [0xd4c580c713440000, 0x18d71501c313440000, 0x181b10a1c313440000, 0x131ad0a1c313440000, 0x1ae889c313440000, 0x1b03a9c313440000, 0x100ae8c9c313440000, 0x6ad09ab313440000, 0x158d5182b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 261], checked_children (n := 0) [row422, row423, row424] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266], checked_children (n := 1) [row421, row425, row426, row427, row428] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 138, 133], checked_leaf (checkRow_sound (codes := [0x14ad43821713440000, 0x1ad8a9023313440000, 0x1ad88e023313440000, 0x35888a23313440000, 0x2d898223313440000, 0x146ac80a3313440000, 0x18686d0a3313440000, 0x1468290a3313440000, 0x1280c8aa3313440000, 0x3588bc29713440000, 0x145cb3829713440000, 0x145c8b829713440000, 0x101ae2c29713440000, 0x28a888e9713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 138], checked_children (n := 0) [row417] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 259, 134], checked_leaf (checkRow_sound (codes := [0x1a2b4b01c313440000, 0x18a745821713440000, 0x1a2b4b01c313440000, 0x2d84461a313440000, 0x252a961cb13440000, 0x145298234713440000, 0x2d2ae123313440000, 0x1852a6a23313440000, 0x5c42d63313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 259, 138], checked_leaf (checkRow_sound (codes := [0x18a744829713440000, 0x1a52ab01c313440000, 0x1a52ab01c313440000, 0x35298a1c313440000, 0x1a2acd01c313440000, 0xa626829713440000, 0x1a205d62c313440000, 0x1320cda1c313440000, 0x25cb1a0c713440000, 0x145c9820c713440000, 0xc508194bb13440000, 0x145cb180bb13440000, 0x10563220c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 259], checked_children (n := 0) [row414, row415] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268], checked_children (n := 1) [row413, row416, row418, row419] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 137, 134], checked_leaf (checkRow_sound (codes := [0xe9d4281d313440000, 0x2e4e6a19313440000, 0x1dc84a19313440000, 0xc4d05099313440000, 0x144cc5099313440000, 0x158b00899313440000, 0x25ab4159313440000, 0x106a9ca19313440000, 0x18d42b19313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 137], checked_children (n := 0) [row408] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 138, 133], checked_leaf (checkRow_sound (codes := [0x1a5a8c033313440000, 0x1a5aac00b313440000, 0x34aa880b313440000, 0x145c2088b313440000, 0x185d6408b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 138], checked_children (n := 0) [row406] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 140, 131], checked_leaf (checkRow_sound (codes := [0x1a56ab021313440000, 0x2d843611913440000, 0x1a56ab021313440000, 0x1caa8819313440000, 0x16d623811313440000, 0x2a8e1c2b313440000, 0x2d81c611313440000, 0x2d8ae119313440000, 0x1858a6a19313440000, 0x5c22d59313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 140], checked_children (n := 0) [row404] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 145], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a5ad1023313440000, 0x3152860b913440000, 0x1a1ad5023313440000, 0x33b1111d313440000, 0x144b91625313440000, 0x144b96625313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 134], checked_leaf (checkRow_sound (codes := [0xc43050ab313440000, 0x1443050ab313440000, 0x18431d0ab313440000, 0x26a8c19d313440000, 0xc636215c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 137], checked_leaf (checkRow_sound (codes := [0x25cd4a0b313440000, 0x1a554460b313440000, 0x144ad080b313440000, 0xc43050ab313440000, 0x1443600ab313440000, 0x128a1868c313440000, 0x33b1310d313440000, 0x6b1074c313440000, 0x128d5560c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 138], checked_leaf (checkRow_sound (codes := [0x1a5a8c01b313440000, 0x1a1aac01b313440000, 0x144a8181b313440000, 0x18536509b313440000, 0x18536409b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 140], checked_leaf (checkRow_sound (codes := [0x1a56ac00b313440000, 0x2d84260b913440000, 0x1a56ac00b313440000, 0x2c6a880b313440000, 0x1858a860c313440000, 0xc482d08b313440000, 0x144b0508b313440000, 0x1848ed08b313440000, 0x358b310d313440000, 0x145ae210b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261, 145], checked_leaf (checkRow_sound (codes := [0x2950560b913440000, 0x1a98d5023313440000, 0x352d0a23313440000, 0x19d310a23313440000, 0x53286a3313440000, 0x52c4aa3313440000, 0x18b28ca3313440000, 0x6b107ac313440000, 0x128d5162c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261], checked_children (n := 0) [row396, row397, row398, row399, row400, row401] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a1755023313440000, 0x14db03611913440000, 0x131750a23313440000, 0x169ac4813313440000, 0x1314f5023313440000, 0x1064f5a23313440000, 0x25ad1163313440000, 0x184b11635313440000, 0x101ad6a23313440000, 0x130a137a5313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 133], checked_leaf (checkRow_sound (codes := [0x1a175402b313440000, 0x14db02619913440000, 0x14435082b313440000, 0x1453030a3313440000, 0x144ae008b313440000, 0x1408e0a8b313440000, 0x25ad414b313440000, 0x5b9070d313440000, 0x14095070d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 134], checked_leaf (checkRow_sound (codes := [0x169b8281b313440000, 0x1315ac01b313440000, 0x2c28581b313440000, 0x14530409b313440000, 0x144b0109b313440000, 0x1a830089b313440000, 0x25a8c15b313440000, 0x101ab4a1b313440000, 0x28342b1b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 138], checked_leaf (checkRow_sound (codes := [0x1a16ac02b313440000, 0x14428582b313440000, 0x131684a2b313440000, 0x1a9c1a82b313440000, 0x18429d82b313440000, 0x639d8ab313440000, 0x18031d8ab313440000, 0x184362c1d313440000, 0x17037281d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 140], checked_leaf (checkRow_sound (codes := [0x1a3aac00b313440000, 0x14d81a629913440000, 0x144a8580b313440000, 0x133a84a0b313440000, 0x16d62280b313440000, 0x1327ac00b313440000, 0x2c41d80b313440000, 0x14581c08b313440000, 0x10574408b313440000, 0x1a862888b313440000, 0x2568c16b313440000, 0x145ac280b313440000, 0x1056b4a0b313440000, 0x105aa880b313440000, 0x28a1ab0b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265, 145], checked_leaf (checkRow_sound (codes := [0x18dc1a629913440000, 0x184d5182b313440000, 0x1714f5023313440000, 0x35283a23313440000, 0x1064f4a2b313440000, 0x185ce90a3313440000, 0x1808e1aab313440000, 0x10635682b313440000, 0x170d51625313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265], checked_children (n := 0) [row389, row390, row391, row392, row393, row394] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 131], checked_leaf (checkRow_sound (codes := [0x34a8ca1b313440000, 0x2d843611913440000, 0x174aa101b313440000, 0x184aa981b313440000, 0x16d621813313440000, 0x1aa8e102b313440000, 0x2ea19611913440000, 0x2d8a911b313440000, 0x1858a1a1b313440000, 0x5c22d5b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 133], checked_leaf (checkRow_sound (codes := [0x34a8ba23313440000, 0x2d842619913440000, 0x174aa300b313440000, 0x105a81623313440000, 0x144898a0b313440000, 0x18562508b313440000, 0x106ac10a3313440000, 0x18576408b313440000, 0x2d8ab10b313440000, 0x145ae210b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 134], checked_leaf (checkRow_sound (codes := [0x16d60a823313440000, 0x2ad0ba23313440000, 0x2ea0a619913440000, 0x2d421623313440000, 0x17641ca23313440000, 0x1856290a3313440000, 0x1056290a3313440000, 0x1857610a3313440000, 0x130158aa3313440000, 0x2d54b123313440000, 0x145ad1123313440000, 0x18550ba23313440000, 0x5790d63313440000, 0x28a11ae3313440000, 0x28ad4163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 137], checked_leaf (checkRow_sound (codes := [0x36aab80b313440000, 0x1aa819629913440000, 0x105a8460b313440000, 0x184aab80b313440000, 0x16d62280b313440000, 0x1aa8e500b313440000, 0x2d42460b313440000, 0x14662c08b313440000, 0x106ac408b313440000, 0x2882b88b313440000, 0x2d88b12b313440000, 0x145ac280b313440000, 0x1858a3a0b313440000, 0x105a9880b313440000, 0x28a22acb313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 138], checked_leaf (checkRow_sound (codes := [0x3646b82b313440000, 0x17450b02b313440000, 0x10540c62b313440000, 0x18454b82b313440000, 0x1aa10b82b313440000, 0x1aa0ce629913440000, 0x18552162b313440000, 0x1851018ab313440000, 0x1857210ab313440000, 0x180721aab313440000, 0x186a1095d313440000, 0x599099d313440000, 0x106b9581d313440000, 0x170b9181d313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268, 145], checked_leaf (checkRow_sound (codes := [0x2d81a609913440000, 0x1aca8b023313440000, 0x146a8d623313440000, 0x185899a23313440000, 0x2a98ba23313440000, 0x2ea1a609913440000, 0x2d421623313440000, 0x176423a23313440000, 0x58c1aa3313440000, 0x5621aa3313440000, 0x106a9982b313440000, 0x106af282b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268], checked_children (n := 0) [row382, row383, row384, row385, row386, row387] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274], checked_children (n := 1) [row381, row388, row395, row402, row403, row405, row407, row409, row410, row411] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 138, 133], checked_leaf (checkRow_sound (codes := [0x2d60a823313440000, 0x17389d021313440000, 0x16e885621313440000, 0x2b8a8621313440000, 0x356a8819313440000, 0x143ae80a1313440000, 0x18372d0a1313440000, 0x10362d0a1313440000, 0x356b4629313440000, 0x145b1a0e1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 138], checked_children (n := 0) [row377] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 140, 131], checked_leaf (checkRow_sound (codes := [0x2d60c813313440000, 0x19ca84a0b313440000, 0x2d843611913440000, 0x19caac00b313440000, 0x296a9625913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 140], checked_children (n := 0) [row375] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 146, 133], checked_leaf (checkRow_sound (codes := [0x1ad68e01c313440000, 0xad44619913440000, 0x1ad6a901c313440000, 0x185681a1c313440000, 0x1456a021c313440000, 0x14662909c313440000, 0x146b0109c313440000, 0x18666d09c313440000, 0x198128a9c313440000, 0xd69cc29913440000, 0x145c8c629913440000, 0xc1b1ac29913440000, 0x145cb4629913440000, 0x140a81729913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 146, 137], checked_leaf (checkRow_sound (codes := [0x1732a501c313440000, 0x16d81a60c313440000, 0x143a8460c313440000, 0xeac2380d313440000, 0x1ad2ba0c313440000, 0x2b42d60c313440000, 0x1ad2ba0c313440000, 0xc5a1c08c313440000, 0x1456c408c313440000, 0x1700c468c313440000, 0x2d68c159913440000, 0x5c88729b13440000, 0xc1b02629913440000, 0x141aa0629913440000, 0x140a81729913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 146, 140], checked_leaf (checkRow_sound (codes := [0x15e46501c313440000, 0x19d56101c313440000, 0x14540c61c313440000, 0x1464c421c313440000, 0x19312981d313440000, 0x16771a1c313440000, 0x340ca60d913440000, 0x2a16961c313440000, 0x2a76521c313440000, 0x14314c09c313440000, 0x14560c09c313440000, 0x18336c09c313440000, 0x2b4cc169913440000, 0xc58d1169913440000, 0xc5811629913440000, 0x145501629913440000, 0x185995629913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 146], checked_children (n := 0) [row371, row372, row373] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259, 134], checked_leaf (checkRow_sound (codes := [0x19ab61023313440000, 0x2d60b822313440000, 0x19ab61023313440000, 0x18a82d619913440000, 0x2d2ae61c313440000, 0xc52b4a23313440000, 0x1d2a9123b13440000, 0x5c0ab23313440000, 0x1452a0233913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259, 138], checked_leaf (checkRow_sound (codes := [0x2d60c81a313440000, 0x19d8ac00b313440000, 0x19d8ac00b313440000, 0x103aa860c313440000, 0x19a96102b313440000, 0x2d62380a313440000, 0x16d81c60a313440000, 0x1d8a1a0bb13440000, 0xc58b4a0b313440000, 0x5c22b0b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259, 140], checked_leaf (checkRow_sound (codes := [0x2d60c81a313440000, 0x165c8c01b313440000, 0x2d84360a913440000, 0x1ac2ac01b313440000, 0x296ae62c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259, 146], checked_leaf (checkRow_sound (codes := [0x19d2ac023313440000, 0x18a82b629913440000, 0x19d2ac023313440000, 0x1852a0a23313440000, 0x19a06582b313440000, 0x19ab29023313440000, 0xa81e629913440000, 0x19a129a23313440000, 0x1dcb114b913440000, 0x145cb160cb13440000, 0xc583220b913440000, 0x145ca020b913440000, 0x10508174cb13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259], checked_children (n := 0) [row366, row367, row368, row369] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 131], checked_leaf (checkRow_sound (codes := [0x2d60c813313440000, 0x2eab380b313440000, 0x1acaa300b313440000, 0x185898a0b313440000, 0x1aa8e102b313440000, 0x2ea21813313440000, 0x16d819611913440000, 0x2d6a9621913440000, 0x185699a21913440000, 0x5c1ad61913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 133], checked_leaf (checkRow_sound (codes := [0x2ea0a81b313440000, 0x2eab181b313440000, 0x1acaa101b313440000, 0x185a8181b313440000, 0x185899a23313440000, 0x5901a9b313440000, 0x5a2189b313440000, 0x105a2509b313440000, 0x2d6ac609913440000, 0x145b1a0c9913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 134], checked_leaf (checkRow_sound (codes := [0x1aa70d023313440000, 0x2ea0a823313440000, 0x16d80a619913440000, 0x185421a23313440000, 0x135419a23313440000, 0x580baa3313440000, 0x5a0b8a3313440000, 0x105a2b0a3313440000, 0x180a1caa3313440000, 0x2d54c619913440000, 0x1854cca19913440000, 0x5990d59913440000, 0x145b110d9913440000, 0x140a11b19913440000, 0x140b13a19913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 137], checked_leaf (checkRow_sound (codes := [0x2d62280b313440000, 0x1acc9d00b313440000, 0x185a8380b313440000, 0x185a9e80b313440000, 0x1aa8e500b313440000, 0x2ea2280b313440000, 0x185424a0b313440000, 0x135423a0b313440000, 0x5903a8b313440000, 0x5a2388b313440000, 0xc6aa1629913440000, 0xc6b32629913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 140], checked_leaf (checkRow_sound (codes := [0x3559982b313440000, 0x1a551902b313440000, 0x18540b82b313440000, 0x1854ce82b313440000, 0x19470d02b313440000, 0x3510a82b313440000, 0x16c0ca629913440000, 0x182121a2b313440000, 0x132119a2b313440000, 0x480baab313440000, 0x510b8ab313440000, 0x10512b0ab313440000, 0x2b54c629913440000, 0xc5508629913440000, 0xc5810769913440000, 0x1458d10e9913440000, 0x145811629913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 145], checked_leaf (checkRow_sound (codes := [0x1aa62182b313440000, 0x1aca99023313440000, 0x35c8382b313440000, 0x184a99a23313440000, 0x1aa8cd023313440000, 0x16d81a609913440000, 0x185421a23313440000, 0x598baa3313440000, 0x105a230ab313440000, 0x180a23aa3313440000, 0x2d68c629913440000, 0x18569ca09913440000, 0xc5aa0609913440000, 0x145b02609913440000, 0x140a1ab09913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266, 146], checked_leaf (checkRow_sound (codes := [0x2e59982b313440000, 0x1ad559023313440000, 0x18540ba23313440000, 0x1854c1a23313440000, 0x1aa10e82b313440000, 0x1aa0cc629913440000, 0x35521a33313440000, 0x1851038ab313440000, 0x105d330ab313440000, 0x130118aab313440000, 0x57907a1b13440000, 0xc6b95621b13440000, 0x186a10761b13440000, 0x1a8b91621b13440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266], checked_children (n := 0) [row358, row359, row360, row361, row362, row363, row364] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276], checked_children (n := 1) [row357, row365, row370, row374, row376, row378, row379] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 137, 134], checked_leaf (checkRow_sound (codes := [0x18d541823713440000, 0x2d284223713440000, 0x6a098a3713440000, 0x140a0c2a3713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 137], checked_children (n := 0) [row352] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 138, 133], checked_leaf (checkRow_sound (codes := [0x14ea9c029713440000, 0x1a5a8c019713440000, 0x31aa8819713440000, 0x181a20899713440000, 0x141a24099713440000, 0x30b08899713440000, 0x5ab0959713440000, 0x6a88959713440000, 0x101d62159713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 138], checked_children (n := 0) [row350] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 140, 131], checked_leaf (checkRow_sound (codes := [0x1a52a9023713440000, 0x1a528d023713440000, 0x352a8223713440000, 0x18aa2580b713440000, 0x2d21c611913440000, 0x3212b80d713440000, 0x1450b580b713440000, 0x18508694b713440000, 0x1051a2a0b713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 140], checked_children (n := 0) [row348] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 145, 134], checked_leaf (checkRow_sound (codes := [0xd54161c913440000, 0x18168522c713440000, 0x105c0b0a1713440000, 0x14080c6a9713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 145, 138], checked_leaf (checkRow_sound (codes := [0x14dc9d00c713440000, 0x171c8560c713440000, 0x14da1a60c913440000, 0x18655ea0c713440000, 0x141a2308c713440000, 0x30741a8c713440000, 0x1a822068c713440000, 0x183a8e80d713440000, 0x10174280d713440000, 0x28aa070d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 145, 140], checked_leaf (checkRow_sound (codes := [0x1a52ac019713440000, 0x31aae21c713440000, 0x2d21a60c913440000, 0x14231d829713440000, 0x18142521c713440000, 0x18506109c713440000, 0x140335899713440000, 0x14529e829713440000, 0x105a0a819713440000, 0x28aa605d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 145], checked_children (n := 0) [row344, row345, row346] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 146, 133], checked_leaf (checkRow_sound (codes := [0x1b529d00c713440000, 0x17528d01c713440000, 0x141aa021c713440000, 0x5d61899713440000, 0x18166d0b4713440000, 0x28b0829c713440000, 0x6ab035c713440000, 0x145362119713440000, 0x5a8835c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 146, 137], checked_leaf (checkRow_sound (codes := [0x18d2a501c713440000, 0x1452a521c713440000, 0x169a22819713440000, 0x2d50d21c713440000, 0x6365899713440000, 0x14066c2ac713440000, 0x28b8c29c713440000, 0x6aa035c713440000, 0x145342819713440000, 0x28aa035c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 146, 140], checked_leaf (checkRow_sound (codes := [0x1894e502c713440000, 0x1a946501c713440000, 0x2950521c713440000, 0x18154421c713440000, 0x16d10a819713440000, 0x250ea629913440000, 0x2956521c713440000, 0x6b0d899713440000, 0x18136c09c713440000, 0x14036529c713440000, 0x145b11119713440000, 0x145a11819713440000, 0x5d10d59713440000, 0x105a10959713440000, 0x28b14159713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 146], checked_children (n := 0) [row340, row341, row342] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 148, 131], checked_leaf (checkRow_sound (codes := [0x17529d021713440000, 0x12d2b3021713440000, 0x1052a8621713440000, 0x2d063811713440000, 0x18a15d60c913440000, 0x14210b22c713440000, 0x185cab225713440000, 0x145c2260d713440000, 0x10508b225713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 148, 137], checked_leaf (checkRow_sound (codes := [0x2c2a6a19713440000, 0x1052b4a19713440000, 0x2d062819713440000, 0x2942c21c713440000, 0x18214c21c713440000, 0x6065899713440000, 0x180b0529c713440000, 0x50b435c713440000, 0x146b0221d713440000, 0x140aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 148, 138], checked_leaf (checkRow_sound (codes := [0x1754cc00c713440000, 0x3545ca0c713440000, 0x2b501a0c713440000, 0x3554c60c713440000, 0x32119829713440000, 0x16d0ca60c913440000, 0x1855a3a0c713440000, 0x183141a8c713440000, 0x18316908c713440000, 0x14016168c713440000, 0x5d1070d713440000, 0x183b9580d713440000, 0x103b1114d713440000, 0x103a1180d713440000, 0x100b1560d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 148], checked_children (n := 0) [row336, row337, row338] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 161], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 131], checked_leaf (checkRow_sound (codes := [0x166a53021713440000, 0x1a3a51025713440000, 0x141a1380d713440000, 0x144b93225713440000, 0x141b9680d713440000, 0x144a11225713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 134], checked_leaf (checkRow_sound (codes := [0x560d8a1713440000, 0x18560c0a1713440000, 0x18676214c713440000, 0x5742d4c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 137], checked_leaf (checkRow_sound (codes := [0x25c54a19713440000, 0x184a54a19713440000, 0x560c8a9713440000, 0x140a60899713440000, 0x180b2829c713440000, 0x143a1420d713440000, 0x6b1035c713440000, 0x100b5521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 138], checked_leaf (checkRow_sound (codes := [0x166a9c009713440000, 0x1a3a8c00d713440000, 0x356a8809713440000, 0x145620889713440000, 0x185624089713440000, 0x140b03889713440000, 0x5a98949713440000, 0x3ab0949713440000, 0x105762149713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 140], checked_leaf (checkRow_sound (codes := [0x1a52ac019713440000, 0x1a528c01d713440000, 0x352a8819713440000, 0x101aa821c713440000, 0x5065899713440000, 0x185064099713440000, 0x140305899713440000, 0x14508c21d713440000, 0x145a62119713440000, 0x1852ae819713440000, 0x185a72819713440000, 0x28aa605d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 145], checked_leaf (checkRow_sound (codes := [0x1a3a5400d713440000, 0x1a971022c713440000, 0x18560c0a1713440000, 0x14036388d713440000, 0x128a0328c713440000, 0x183a56829713440000, 0x5b1034c713440000, 0x28754075713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 146], checked_leaf (checkRow_sound (codes := [0x18d29d024713440000, 0x1ab28d024713440000, 0x1816a8224713440000, 0x5d63889713440000, 0x18166d0a4713440000, 0x30b482a4713440000, 0x6a98364713440000, 0x145762109713440000, 0x5a88364713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 148], checked_leaf (checkRow_sound (codes := [0x17529c021713440000, 0x19d28c025713440000, 0x332a8829713440000, 0x103aa820c713440000, 0x30658a9713440000, 0x1830640a9713440000, 0x1809432ac713440000, 0x14589e22c713440000, 0x143a62129713440000, 0x183a72829713440000, 0x588836c713440000, 0x100aab22c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261, 161], checked_leaf (checkRow_sound (codes := [0x2c650a21713440000, 0x144650a21713440000, 0x140a438a1713440000, 0x140843aa1713440000, 0x28755121713440000, 0x100b5322c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261], checked_children (n := 0) [row325, row326, row327, row328, row329, row330, row331, row332, row333] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a3355021713440000, 0x133350a21713440000, 0x16ba44811713440000, 0x103575221713440000, 0x101435a21713440000, 0x143a15221713440000, 0x184b93225713440000, 0x130a103a5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 133], checked_leaf (checkRow_sound (codes := [0x1a3354029713440000, 0x171750829713440000, 0x1457010a1713440000, 0x1286052a1713440000, 0x140860a99713440000, 0x143a14229713440000, 0x5b9031d713440000, 0x14095421d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 134], checked_leaf (checkRow_sound (codes := [0x16ba42821713440000, 0x1856ad809713440000, 0x145704089713440000, 0x1a8740889713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 138], checked_leaf (checkRow_sound (codes := [0x1a32ac029713440000, 0x133284a29713440000, 0x171685829713440000, 0x2bc0a829713440000, 0x1035ac229713440000, 0x18568d829713440000, 0x16258a9713440000, 0x1007442a9713440000, 0x18060d8a9713440000, 0x183a8e80d713440000, 0x18177280d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 140], checked_leaf (checkRow_sound (codes := [0x1a1aac019713440000, 0x131a84a19713440000, 0x171a85819713440000, 0x16d222819713440000, 0x102bac219713440000, 0x18554d819713440000, 0x14580c099713440000, 0x100b44299713440000, 0x1a8228899713440000, 0x1450ac219713440000, 0x145a42819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 145], checked_leaf (checkRow_sound (codes := [0x2b435221713440000, 0x101434a29713440000, 0x170a032a1713440000, 0x18022baa1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 146], checked_leaf (checkRow_sound (codes := [0x1a3aac009713440000, 0x133a84a09713440000, 0x16ba22809713440000, 0x1065aca09713440000, 0x14560c0a1713440000, 0x1a8628889713440000, 0x140903a89713440000, 0x185a9e225713440000, 0x145742809713440000, 0x140aa03a5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 148], checked_leaf (checkRow_sound (codes := [0x199aac021713440000, 0x173a85809713440000, 0x15dc22809713440000, 0x1835ad809713440000, 0x1021aca09713440000, 0x14382c089713440000, 0x140903a89713440000, 0x5c9832d713440000, 0x143a42829713440000, 0x140aa3225713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265, 161], checked_leaf (checkRow_sound (codes := [0x103354c29713440000, 0x181d53829713440000, 0x2b435221713440000, 0x2c681a21713440000, 0x101434a29713440000, 0x30a2b2a1713440000, 0x28701aa1713440000, 0x140843aa1713440000, 0x140b103a5713440000, 0x140953225713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265], checked_children (n := 0) [row315, row316, row317, row318, row319, row320, row321, row322, row323] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 131], checked_leaf (checkRow_sound (codes := [0x34a9ca09713440000, 0x1a1aab021713440000, 0x184aa3a09713440000, 0x16d223811713440000, 0x2d21c611913440000, 0x2a12b809713440000, 0x14509d809713440000, 0x185083949713440000, 0x1051a2a09713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 133], checked_leaf (checkRow_sound (codes := [0x34a99a21713440000, 0x1a1aac019713440000, 0x105aab221713440000, 0x1442a0a19713440000, 0x185225099713440000, 0x105161099713440000, 0x30b08899713440000, 0x145099829713440000, 0x145a62119713440000, 0x185081959713440000, 0x5a22359713440000, 0x28aa1119713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 134], checked_leaf (checkRow_sound (codes := [0x16d21a821713440000, 0x2d222619913440000, 0x2d423221713440000, 0x185421a21713440000, 0x18522b0a1713440000, 0x10514b0a1713440000, 0x30360aa1713440000, 0x145a53121713440000, 0x105191a21713440000, 0x5a13361713440000, 0x28a54161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 137], checked_leaf (checkRow_sound (codes := [0x2eab1819713440000, 0x146ab1819713440000, 0x105aac219713440000, 0x16d222819713440000, 0x2a129819713440000, 0x2d424219713440000, 0x14622c099713440000, 0x140b05899713440000, 0x1a8228899713440000, 0x1450a9819713440000, 0x145a42819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 138], checked_leaf (checkRow_sound (codes := [0x2e4f1829713440000, 0x1a155c029713440000, 0x146599829713440000, 0x10555c229713440000, 0x2a119829713440000, 0x1720e1629913440000, 0x182959829713440000, 0x10552b229713440000, 0x1851038a9713440000, 0x10510b0a9713440000, 0x14081d8a9713440000, 0x180123aa9713440000, 0x54c894d713440000, 0x1a1394d713440000, 0x18554e80d713440000, 0x10519420d713440000, 0x141b9380d713440000, 0x101a1580d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 145], checked_leaf (checkRow_sound (codes := [0x1a1a9c029713440000, 0x1858a3a09713440000, 0x2d21a621913440000, 0x2a11d809713440000, 0x185424a09713440000, 0x105163089713440000, 0x30b03889713440000, 0x509e949713440000, 0x5b82949713440000, 0x28aa3109713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 146], checked_leaf (checkRow_sound (codes := [0x254f4a09713440000, 0x1a555c009713440000, 0x10559ca09713440000, 0x144503a09713440000, 0x16d11a809713440000, 0x2d0e2609913440000, 0x1855a1a21713440000, 0x18512b089713440000, 0x185b23089713440000, 0x1a8143889713440000, 0x145b13109713440000, 0x145a13809713440000, 0x5d10d49713440000, 0x105a10949713440000, 0x28b14149713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 148], checked_leaf (checkRow_sound (codes := [0x354f1a21713440000, 0x18d55c021713440000, 0x14551d221713440000, 0x141503a21713440000, 0x16911a829713440000, 0x2e0ca621913440000, 0x2a163221713440000, 0x182121a29713440000, 0x18116b0a1713440000, 0x181143aa1713440000, 0x145313129713440000, 0x145213829713440000, 0x5113369713440000, 0x105210969713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268, 161], checked_leaf (checkRow_sound (codes := [0x184a99a21713440000, 0x144a9d221713440000, 0x144283a21713440000, 0x2a159821713440000, 0x2d423221713440000, 0x185421a21713440000, 0x30a438a1713440000, 0x28223aa1713440000, 0x28a8b121713440000, 0x28a62161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268], checked_children (n := 0) [row305, row306, row307, row308, row309, row310, row311, row312, row313] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a5a53021713440000, 0x34a55621713440000, 0x165a0b611913440000, 0x29423829713440000, 0x10542b221713440000, 0x181b9380d713440000, 0x144a13221713440000, 0x28a1470d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 133], checked_leaf (checkRow_sound (codes := [0x1a5a54019713440000, 0x31b5521c713440000, 0x18560c08c713440000, 0x140c65899713440000, 0x28960299713440000, 0x145a56819713440000, 0x144a14219713440000, 0x28d5405d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 134], checked_leaf (checkRow_sound (codes := [0x165a0a619913440000, 0x181685224713440000, 0x1856090a4713440000, 0x14082c689713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 137], checked_leaf (checkRow_sound (codes := [0x29425819713440000, 0x10542c219713440000, 0x140365899713440000, 0x128a04299713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a5a9c009713440000, 0x34aac609713440000, 0x165a1a609913440000, 0x14551d809713440000, 0x18562108c713440000, 0x30b03889713440000, 0x17022068c713440000, 0x6a98949713440000, 0x105742809713440000, 0x140aa0709713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a52ac019713440000, 0x31aae21c713440000, 0x25c1a609913440000, 0x2a11d809713440000, 0x18142521c713440000, 0x18506109c713440000, 0x140d2b889713440000, 0x14529e829713440000, 0x105a0a819713440000, 0x28aa605d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 146], checked_leaf (checkRow_sound (codes := [0x1ab2a5021713440000, 0x2d2a5621713440000, 0x31aab22c713440000, 0x25c0a629913440000, 0x2d51d221713440000, 0x1816a522c713440000, 0x18166c0a5713440000, 0x28b032a1713440000, 0x140d4c6a1713440000, 0x5a98361713440000, 0x10637280d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 148], checked_leaf (checkRow_sound (codes := [0x1ad29c021713440000, 0x352ac621713440000, 0x35aab20c713440000, 0x16d05a621913440000, 0x18215c221713440000, 0x18342520c713440000, 0x14506308c713440000, 0x28b032a1713440000, 0x14014c6a1713440000, 0x14509c221713440000, 0x103a0a829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273, 161], checked_leaf (checkRow_sound (codes := [0x2d855621713440000, 0x185313a21713440000, 0x2941d821713440000, 0x14441d221713440000, 0x144681a21713440000, 0x28c438a1713440000, 0x28b032a1713440000, 0x289416a1713440000, 0x140a50721713440000, 0x28353121713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273], checked_children (n := 0) [row295, row296, row297, row298, row299, row300, row301, row302, row303] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 131], checked_leaf (checkRow_sound (codes := [0x17529d021713440000, 0x1ad28b024713440000, 0x1052a8621713440000, 0x2d063811713440000, 0x2aa1c609913440000, 0x18214b224713440000, 0x185083364713440000, 0x145c22609713440000, 0x14508b224713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 133], checked_leaf (checkRow_sound (codes := [0x17529c029713440000, 0x1ad28c01c713440000, 0x352a8819713440000, 0x1458a0219713440000, 0x51a1899713440000, 0x145064099713440000, 0x28b0829c713440000, 0x18508435c713440000, 0x143a6210d713440000, 0x145a72819713440000, 0x14508c21c713440000, 0x140aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 134], checked_leaf (checkRow_sound (codes := [0x2d05a821713440000, 0x2aa21619913440000, 0x2942322c713440000, 0x18342c221713440000, 0x518b8a1713440000, 0x1450630a1713440000, 0x1408606a9713440000, 0x145c1460c713440000, 0x146b1318d713440000, 0x6a1394d713440000, 0x1a8a1070d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 137], checked_leaf (checkRow_sound (codes := [0x2c2a6a19713440000, 0x1052b4a19713440000, 0x2d062819713440000, 0x2942c21c713440000, 0x18214c21c713440000, 0x51a3889713440000, 0x180b0529c713440000, 0x50b435c713440000, 0x183b0222d713440000, 0x140aa521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 138], checked_leaf (checkRow_sound (codes := [0x1754ec009713440000, 0x1ad45c00c713440000, 0x35543809713440000, 0x105544609713440000, 0x2d11a809713440000, 0x16d0e2609913440000, 0x18656b809713440000, 0x185103889713440000, 0x145123089713440000, 0x170104689713440000, 0x5d10709713440000, 0x5a13949713440000, 0x103b1114d713440000, 0x103a15809713440000, 0x140b14609713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 140], checked_leaf (checkRow_sound (codes := [0x1a954c01c713440000, 0x1a946c01c713440000, 0x29585819713440000, 0x105544219713440000, 0x16e10a819713440000, 0x150e1629913440000, 0x2a16320c713440000, 0x18212c219713440000, 0xb0d899713440000, 0x140325099713440000, 0x14531310d713440000, 0x18581521d713440000, 0x145395819713440000, 0x105055819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 145], checked_leaf (checkRow_sound (codes := [0x1ad29c00c713440000, 0x352ac60c713440000, 0x35aab221713440000, 0x2aa19621913440000, 0x18215c20c713440000, 0x183425221713440000, 0x1450630a1713440000, 0x28b0328c713440000, 0x14014c68c713440000, 0x14509c20c713440000, 0x103a0a829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a94e5021713440000, 0x199465025713440000, 0x141505621713440000, 0x145503221713440000, 0x172119829713440000, 0x2a0e1629913440000, 0x182a5c22c713440000, 0x2b565221713440000, 0x632b8a9713440000, 0x18336c0a1713440000, 0x288432ac713440000, 0x1403606a1713440000, 0x18555e225713440000, 0x5d1030d713440000, 0x143b1110d713440000, 0x143a1180d713440000, 0x5458365713440000, 0x101a1094d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276, 161], checked_leaf (checkRow_sound (codes := [0x141a9d224713440000, 0x144a81621713440000, 0x145883221713440000, 0x2942b224713440000, 0x14205d224713440000, 0x2b52d221713440000, 0x28a432a4713440000, 0x1408686a1713440000, 0x140aab224713440000, 0x140a62621713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276], checked_children (n := 0) [row285, row286, row287, row288, row289, row290, row291, row292, row293] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290], checked_children (n := 1) [row284, row294, row304, row314, row324, row334, row335, row339, row343, row347, row349, row351, row353, row354, row355] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 138, 133], checked_leaf (checkRow_sound (codes := [0x1aea42819713440000, 0x6eb42819713440000, 0x25a88819713440000, 0xdca8819713440000, 0xd960099713440000, 0xda20899713440000, 0x145108899713440000, 0x2d182959713440000, 0x5c88959713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 138], checked_children (n := 0) [row280] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 140, 131], checked_leaf (checkRow_sound (codes := [0x16aa44819713440000, 0x191b4281972b440000, 0x21aa8819713440000, 0x15d70819713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 140], checked_children (n := 0) [row278] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 146, 133], checked_leaf (checkRow_sound (codes := [0x1ae283a0c713440000, 0x21aa8819713440000, 0xdaa521c713440000, 0x29160899713440000, 0x5b0829c713440000, 0x2ddaa21c713440000, 0x31b1a161713440000, 0x5c8835c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 146, 137], checked_leaf (checkRow_sound (codes := [0x76aa300c713440000, 0x14eb4340c723440000, 0x1ad15308c723440000, 0x1ad40b08c723440000, 0x14815854c723440000, 0x18d54308c723440000, 0xda1c08c713440000, 0x155c0a14c723440000, 0x29b2b08c713440000, 0x18dca300c713440000, 0xda8260c723440000, 0x155c0d08c723440000, 0x11a2b08c723440000, 0x156153a0c723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 146, 140], checked_leaf (checkRow_sound (codes := [0x1b055914c713440000, 0x2da4340c723440000, 0x17052914c713440000, 0x2da8b08c723440000, 0x16a0e908c723440000, 0x140ac854c723440000, 0x2d4e908c723440000, 0x2d0ec08c713440000, 0x1ad0e508c713440000, 0x176413a0c723440000, 0x2d41560c723440000, 0x1550f508c723440000, 0x1b04d4a0c72b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 146], checked_children (n := 0) [row274, row275, row276] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 148, 131], checked_leaf (checkRow_sound (codes := [0x14ad44819713440000, 0x175286819713440000, 0x161b70214713440000, 0x35843214713440000, 0x2e7a5214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 148, 138], checked_leaf (checkRow_sound (codes := [0x1a554b00c713440000, 0x2d44380c713440000, 0x2e501a0c713440000, 0x1a540ba0c713440000, 0x1ab86a00c713440000, 0x16c0f2a0c713440000, 0x1720cd80c713440000, 0x1aa0e6a0c713440000, 0x2b94108c713440000, 0x144ae908c713440000, 0x1ad0e108c713440000, 0x17354c00c713440000, 0x2d50860c713440000, 0x184ad6a0c713440000, 0x14095560c713440000, 0x28ad110c713440000, 0x186ad4a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 148], checked_children (n := 0) [row271, row272] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162, 133], checked_leaf (checkRow_sound (codes := [0x131b4a01c713440000, 0x21aa821c713440000, 0xdaac21c713440000, 0x25a0909c713440000, 0x169c0d09c713440000, 0x16e22109c713440000, 0x180b4a21c713440000, 0x16628d01c713440000, 0x18d54521c713440000, 0x16ec8421c713440000, 0x174a8505c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162, 137], checked_leaf (checkRow_sound (codes := [0x1a915c08d723440000, 0x1a915308d723440000, 0xd15088d723440000, 0x12d21aa0c713440000, 0x2d16220c713440000, 0x2540ea0c713440000, 0x17522308a723440000, 0x25a0b08c713440000, 0x14502328c713440000, 0x14521888c713440000, 0x16e22308c713440000, 0x2e15a20c713440000, 0x17222314c713440000, 0x25a4260c713440000, 0x2a22b10c713440000, 0x11a2b10a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162, 140], checked_leaf (checkRow_sound (codes := [0x18dc13a0a723440000, 0x25581a0a723440000, 0x2d54320a723440000, 0x2ca8b08d723440000, 0x4ac1a8a723440000, 0x594188a72b440000, 0x28ae828a723440000, 0x2d8e908a723440000, 0x161a03a8c713440000, 0x1ada4308c713440000, 0x29a2888c713440000, 0x185a1198a72b440000, 0x2a32b10d713440000, 0x14035074a723440000, 0x2b0b10d713440000, 0x52d510c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162, 145], checked_leaf (checkRow_sound (codes := [0x1a5283a0c713440000, 0x161c83a0c713440000, 0xe1aaa0c713440000, 0x1651aa20c713440000, 0x16141ea0c713440000, 0x1a9b4308c713440000, 0x4b4328c713440000, 0x2ca5d08c713440000, 0x175283a0c713440000, 0x169c83a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162, 148], checked_leaf (checkRow_sound (codes := [0x1a9d5a00c713440000, 0x1ae40ba0c713440000, 0x1a9423a0c713440000, 0x2d56320c713440000, 0x1b0acaa0c713440000, 0x2a0f1a0c713440000, 0x190b0ba0c713440000, 0x2aaec20c713440000, 0x2d0cc08c713440000, 0x2db0b08c713440000, 0x2d2ec08c713440000, 0x195b9900c713440000, 0x185cd1a0c713440000, 0x140ad420c713440000, 0x2aa2960c713440000, 0x18654ba0c713440000, 0x1452d6a0c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162], checked_children (n := 0) [row265, row266, row267, row268, row269] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 134], checked_leaf (checkRow_sound (codes := [0x6d1a981a713440000, 0x1aea4181a713440000, 0xd086b19713440000, 0x25cb521c713440000, 0x25c4221c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 138], checked_leaf (checkRow_sound (codes := [0x1aea4380a713440000, 0x6eb4380a713440000, 0x2d96020a713440000, 0x1ad15108c723440000, 0x1ad74808c723440000, 0x6d418a8c723440000, 0x1ad54808c723440000, 0x2e76020a713440000, 0x1606b114c713440000, 0x2d18194a713440000, 0x148d5e10a713440000, 0x16e0a110d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 140], checked_leaf (checkRow_sound (codes := [0x16ea4380a713440000, 0x171b4380a713440000, 0x21ba880a713440000, 0x1575080972b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 146], checked_leaf (checkRow_sound (codes := [0x12e2b102c713440000, 0x2e2a822c713440000, 0x1acb4420a713440000, 0x14ea1d80a713440000, 0x1ad10d222713440000, 0x2ddab222713440000, 0x25c1a20c713440000, 0x1851a0362713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 148], checked_leaf (checkRow_sound (codes := [0x172d43809713440000, 0x1752b1024713440000, 0x1a1b4422a713440000, 0x35843222713440000, 0x2e7a5222713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259, 162], checked_leaf (checkRow_sound (codes := [0x131b4b022713440000, 0x171b41822713440000, 0x1a9b44222713440000, 0x12d219a22713440000, 0x2d161222713440000, 0x18e161a22713440000, 0x180b4b222713440000, 0x1a034ba22713440000, 0x1a035d222713440000, 0x16ad84225713440000, 0x145185c62713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259], checked_children (n := 0) [row258, row259, row260, row261, row262, row263] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 131], checked_leaf (checkRow_sound (codes := [0x12e131a11713440000, 0x1aaa4181c713440000, 0x35081b19713440000, 0x2eaac21c713440000, 0x2aa4521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 133], checked_leaf (checkRow_sound (codes := [0x29b0809c713440000, 0x29a4509c713440000, 0x35aa9119713440000, 0x35ba2159713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 137], checked_leaf (checkRow_sound (codes := [0x12e132a09713440000, 0x12d982a09713440000, 0x25585809713440000, 0x25584a09713440000, 0x25103a89713440000, 0x25943089713440000, 0x5945889713440000, 0x2a143949713440000, 0x5586949713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 138], checked_leaf (checkRow_sound (codes := [0x6db0308e723440000, 0x6d403a8e723440000, 0x185108a8e723440000, 0x185a2888e723440000, 0xdb0308c713440000, 0xda0388c713440000, 0x185a2028c713440000, 0x1a916c08c713440000, 0x2d50320c713440000, 0x17050b14c713440000, 0x148d5310c713440000, 0x105c1034c713440000, 0x2919414c713440000, 0x1a9c1510a723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 140], checked_leaf (checkRow_sound (codes := [0x1b544314a723440000, 0x30343d4a723440000, 0x140948d4a723440000, 0x14615034a723440000, 0x18546508c72b440000, 0x2d84308c713440000, 0x14034388c713440000, 0x180360a8c713440000, 0x185a8198a72b440000, 0x3654b10d713440000, 0x2aa6b10c713440000, 0x6350d0a72b440000, 0x685510d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 145], checked_leaf (checkRow_sound (codes := [0x12d10ac29713440000, 0x25581829713440000, 0x18d42d224713440000, 0x29b0308c713440000, 0x5c452a4713440000, 0x2eaab224713440000, 0x35aab109713440000, 0x5c42364713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 146], checked_leaf (checkRow_sound (codes := [0x14aa2b80c713440000, 0x2640d829713440000, 0x18d42c22c713440000, 0x29a2b08c713440000, 0x181160a8c713440000, 0x10516828c713440000, 0x2aa2b20c713440000, 0x35b93161713440000, 0x145b91c21713440000, 0x18556c20c713440000, 0x6b94161713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 148], checked_leaf (checkRow_sound (codes := [0x17098aa21713440000, 0x156a0b80c713440000, 0x2ac29821713440000, 0x2ac21a21713440000, 0x1aa16c20c713440000, 0xd8430ac713440000, 0xd22b0ac713440000, 0x1003682ac713440000, 0x3556322c713440000, 0x3554b129713440000, 0x1522b22c713440000, 0x2dd13171713440000, 0x18236c22c713440000, 0x102d7522c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 161], checked_leaf (checkRow_sound (codes := [0x132b4b021713440000, 0x29545224713440000, 0x18d545224713440000, 0x352430a4713440000, 0x1690750a4713440000, 0x1460682a4713440000, 0x2d283224713440000, 0x166a8b021713440000, 0x18daa8224713440000, 0x16ec22a21713440000, 0x16ec2a064713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262, 162], checked_leaf (checkRow_sound (codes := [0x13214ba21713440000, 0x25431a21713440000, 0x166431a21713440000, 0x25a0b0a1713440000, 0x1681418a1713440000, 0x1ac1690a1713440000, 0x26a13a21713440000, 0x160193a21713440000, 0x5d55121713440000, 0x144b96a21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262], checked_children (n := 0) [row247, row248, row249, row250, row251, row252, row253, row254, row255, row256] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274, 133], checked_leaf (checkRow_sound (codes := [0x6e283a24713440000, 0x21aa8819713440000, 0xdaa521c713440000, 0x29160899713440000, 0x5b0829c713440000, 0x2eaab224713440000, 0x25b1a149713440000, 0x5c8835c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274, 134], checked_leaf (checkRow_sound (codes := [0x14aa2b821713440000, 0x25429819713440000, 0xd56521c713440000, 0x31145899713440000, 0x1968899713440000, 0x146804299713440000, 0x25816219713440000, 0x25b11159713440000, 0x6a11b19713440000, 0x144a10319713440000, 0x1b15119713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274, 161], checked_leaf (checkRow_sound (codes := [0x2d342224713440000, 0x18d283a24713440000, 0xdaab224713440000, 0x2aa6b224713440000, 0xd55d224713440000, 0x16e1590a1713440000, 0x14400baa1713440000, 0x1441582a1713440000, 0x17214ba21713440000, 0x169c1aa21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274, 162], checked_leaf (checkRow_sound (codes := [0x18d423a21713440000, 0xd543821713440000, 0x1ada22221713440000, 0x1a9423a21713440000, 0x12d0caa21713440000, 0x32b0ba21713440000, 0x294f4a21713440000, 0x350cc0a1713440000, 0x1450c18a1713440000, 0x16cc290a1713440000, 0x1680c42a1713440000, 0x16654b021713440000, 0x166a13221713440000, 0x1600d1a21713440000, 0x25a11621713440000, 0x2a14b121713440000, 0x1ad5121713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274], checked_children (n := 0) [row242, row243, row244, row245] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 276, 131], checked_leaf (checkRow_sound (codes := [0x14ad44819713440000, 0x175286819713440000, 0x161b70214713440000, 0x35843214713440000, 0x2e7a5214713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 276, 134], checked_leaf (checkRow_sound (codes := [0x168d4a819713440000, 0x156a0b821713440000, 0x2a22981c713440000, 0x2ac29819713440000, 0x2a96c219713440000, 0xd84509c713440000, 0xc23509c713440000, 0x14036029c713440000, 0x2ed2a21c713440000, 0x2d5ac219713440000, 0x2e21421c713440000, 0x2d85115c713440000, 0x14521031c713440000, 0x18695521c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 276, 162], checked_leaf (checkRow_sound (codes := [0x18da5a024713440000, 0xd543224713440000, 0x14db82224713440000, 0x2d563221713440000, 0x1690caa24713440000, 0xa0ee224713440000, 0x190b0ba21713440000, 0x2aaec221713440000, 0x2d0cc0a1713440000, 0x14010baa1713440000, 0x1402c4aa1713440000, 0x175463021713440000, 0x171a13224713440000, 0x140ad4221713440000, 0x2d211624713440000, 0x17542b064713440000, 0x1450d0a64713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 276], checked_children (n := 0) [row238, row239, row240] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296], checked_children (n := 1) [row237, row241, row246, row257, row264, row270, row273, row277, row279, row281, row282] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 138, 133], checked_leaf (checkRow_sound (codes := [0x176284a0b913440000, 0xba85621913440000, 0x29a9d223913440000, 0xd1586a1913440000, 0x5ac12a3913440000, 0x2ddaa223913440000, 0xeae2159913440000, 0x5c81363913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 138], checked_children (n := 0) [row233] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 140, 131], checked_leaf (checkRow_sound (codes := [0x14ac2b621913440000, 0x171a86621913440000, 0x15d370213913440000, 0x3560c213913440000, 0x2e99d213913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 140], checked_children (n := 0) [row231] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 146, 133], checked_leaf (checkRow_sound (codes := [0x172a0c619913440000, 0x14e684a19913440000, 0x2e681a19913440000, 0x296b0a19913440000, 0x2e941099913440000, 0x29620a99913440000, 0x1450c16a1913440000, 0x2d182761913440000, 0x5c81761913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 146, 137], checked_leaf (checkRow_sound (codes := [0x18e162a19913440000, 0x29c84a19913440000, 0x18ba84a19913440000, 0x18d7aa019913440000, 0x1a941ea19913440000, 0x367aaa19913440000, 0x29744099913440000, 0x29765099913440000, 0x1b5741099913440000, 0x18d6ac019913440000, 0x29aa8819913440000, 0x181d5aa19913440000, 0x186ca9a19913440000, 0x306aca19913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 146, 140], checked_leaf (checkRow_sound (codes := [0x19d54c019913440000, 0x2d40c619913440000, 0x19d40ca19913440000, 0x2e4c1a19913440000, 0x1ac74a019913440000, 0x16b132a19913440000, 0x172129619913440000, 0x1aa11ea19913440000, 0x2e60c099913440000, 0x143b29099913440000, 0x1ad119099913440000, 0x17454b019913440000, 0x2d4c1819913440000, 0x183b16a19913440000, 0x140755819913440000, 0x28b110d9913440000, 0x1ae113a19913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 146], checked_children (n := 0) [row227, row228, row229] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 148, 131], checked_leaf (checkRow_sound (codes := [0x16aa0b621913440000, 0x19d283a21913440000, 0x1d2a8621913440000, 0x15d70621913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 148, 138], checked_leaf (checkRow_sound (codes := [0x175599019913440000, 0x2e40ba19913440000, 0x17640ba19913440000, 0x354c1a19913440000, 0x196131a19913440000, 0x2a131a19913440000, 0x1aa119a19913440000, 0x2d12b099913440000, 0x1ad11d099913440000, 0x1a8d13a19913440000, 0x2ea15819913440000, 0x186b16a19913440000, 0x6b13a19913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 148], checked_children (n := 0) [row224, row225] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162, 133], checked_leaf (checkRow_sound (codes := [0x19d34a023913440000, 0x29aab223913440000, 0xbaa8223913440000, 0x173a410a3913440000, 0x1430292a3913440000, 0x169c290a3913440000, 0x15e28d023913440000, 0x1a9545223913440000, 0x180b4a223913440000, 0x173a85223913440000, 0x175a83063913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162, 137], checked_leaf (checkRow_sound (codes := [0x199a84a0b913440000, 0x14bc84a0b913440000, 0x15d1aa20b913440000, 0x14b426a0b913440000, 0xe1aaa0b913440000, 0x3b4428b913440000, 0x2b36508b913440000, 0x1a9b4308b913440000, 0x302aca0b913440000, 0x1caba0b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162, 140], checked_leaf (checkRow_sound (codes := [0x18d55c00b913440000, 0x18d41ca0b913440000, 0x2d55c20b913440000, 0x1ae40ba0b913440000, 0x1b510aa0b913440000, 0x190a5ca0b913440000, 0x2ab2b20b913440000, 0x2a131a0b913440000, 0x28b0b08b913440000, 0x2da5c08b913440000, 0x29b2b08b913440000, 0x195a5c00b913440000, 0x186b11a0b913440000, 0x140b1320b913440000, 0x2a16980b913440000, 0x1ae40ba0b913440000, 0x28316a0b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162, 145], checked_leaf (checkRow_sound (codes := [0x19d36200b913440000, 0x17534260b913440000, 0x1a9c83a0b913440000, 0x15d062a0b913440000, 0x18a15ca0b913440000, 0x2d15a20b913440000, 0x2b40ea0b913440000, 0x2e06308b913440000, 0x1a9b4308b913440000, 0x16ea1c08b913440000, 0x168a0868b913440000, 0x17629c00b913440000, 0x2d09c20b913440000, 0x2ba0a80b913440000, 0x2a22c60b913440000, 0x1a9c83a0b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162, 148], checked_leaf (checkRow_sound (codes := [0x1a941ca0b913440000, 0x1a941ca0b913440000, 0x2954460b913440000, 0x2d54320b913440000, 0xe8332a0b913440000, 0x15a131a0b913440000, 0x30d4aa0b913440000, 0x1a13520b913440000, 0x2832b08b913440000, 0x1ada0b08b913440000, 0x2d22868b913440000, 0x1a8313a0b913440000, 0x30559a0b913440000, 0x1d05580b913440000, 0x654ba0b913440000, 0x531560b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162], checked_children (n := 0) [row218, row219, row220, row221, row222] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168, 131], checked_leaf (checkRow_sound (codes := [0x1ae385213913440000, 0x16e341c13913440000, 0x175281c23913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168, 134], checked_leaf (checkRow_sound (codes := [0x172231a23913440000, 0x14ac2e223913440000, 0x6ac2e223913440000, 0x35c01a8b913440000, 0x185c01a8b913440000, 0x146a55223913440000, 0x146355223913440000, 0x36a10363913440000, 0x36a10a63913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168, 146], checked_leaf (checkRow_sound (codes := [0x14e583a0b913440000, 0x1b540ba0b913440000, 0x1b542b20b913440000, 0x14e433a0b913440000, 0x1720f1a0b913440000, 0x190d4ba0b913440000, 0x420f036b913440000, 0x170ae908b913440000, 0x17514b08b913440000, 0x28ae828b913440000, 0x36ad1a0b913440000, 0x3654ba0b913440000, 0x146ad520b913440000, 0x18654ba0b913440000, 0x14e0d6a0b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168, 148], checked_leaf (checkRow_sound (codes := [0x171433a0b913440000, 0x171433a0b913440000, 0x171583a0b913440000, 0x17554320b913440000, 0x175a0b08b913440000, 0x16d4ba0b913440000, 0x16d4ba0b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168], checked_children (n := 0) [row213, row214, row215, row216] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 134], checked_leaf (checkRow_sound (codes := [0x14d18d622913440000, 0x176a0961a913440000, 0x1dcb5223913440000, 0xd086ae1913440000, 0x1dc0a223913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 138], checked_leaf (checkRow_sound (codes := [0x15e2b102b913440000, 0x1abb4320a913440000, 0x2e2a822b913440000, 0x6ea1d60a913440000, 0x1ad0e921a913440000, 0x2ddab21a913440000, 0x1dc2220b913440000, 0x185198a5a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 140], checked_leaf (checkRow_sound (codes := [0x172c2b609913440000, 0x171ab101b913440000, 0x19d34322a913440000, 0x3560c21a913440000, 0x2e99d21a913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 146], checked_leaf (checkRow_sound (codes := [0x176a0b60a913440000, 0x14eb4460a913440000, 0xf6a81a0b913440000, 0x2d75820a913440000, 0x1ad6e900a913440000, 0x18dc1d60a913440000, 0x1750e960a913440000, 0x1588b114b913440000, 0x2e75820a913440000, 0x14ea2218b913440000, 0x2d18174a913440000, 0x16e09960d913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 148], checked_leaf (checkRow_sound (codes := [0x16ea0b60a913440000, 0xddc84a09913440000, 0x1dca8609913440000, 0x15970609913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 162], checked_leaf (checkRow_sound (codes := [0x1ad34b01a913440000, 0x1ad34321a913440000, 0x17534161a913440000, 0x15d061a1a913440000, 0x18e14ba1a913440000, 0x2d14b21a913440000, 0x188d4ba1a913440000, 0x198a6521a913440000, 0x180b4b21a913440000, 0x14518539a913440000, 0x172b4305e913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259, 168], checked_leaf (checkRow_sound (codes := [0x1ae38521a913440000, 0x16e341c1a913440000, 0x175281c1b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259], checked_children (n := 0) [row205, row206, row207, row208, row209, row210, row211] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304], checked_children (n := 1) [row204, row212, row217, row223, row226, row230, row232, row234, row235] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 133], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 134], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 137, 134], checked_leaf (checkRow_sound (codes := [0x18bb63021513440000, 0xe629823513440000, 0x1ab363021513440000, 0x2d644621513440000, 0x31b43819513440000, 0x168225223513440000, 0x14320b125513440000, 0x16ec25223513440000, 0x128c1ca19513440000, 0x135008363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 137], checked_children (n := 0) [row199] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 138, 133], checked_leaf (checkRow_sound (codes := [0x17060d621513440000, 0x2bc3310d513440000, 0x16e80d0e1513440000, 0x129018ae1513440000, 0x145c0d119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 138], checked_children (n := 0) [row197] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 140, 131], checked_leaf (checkRow_sound (codes := [0x1a574b021513440000, 0x18ba2580b513440000, 0x1a574b021513440000, 0x26a19621513440000, 0x1d10d819513440000, 0x14060c729513440000, 0x2e035959513440000, 0x141833129513440000, 0x2e633129513440000, 0x128c6b0e1513440000, 0x169c35819513440000, 0x16cc0c0e9513440000, 0x2c380959513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 140], checked_children (n := 0) [row195] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 145, 134], checked_leaf (checkRow_sound (codes := [0x1a535c019513440000, 0x1a1b5c019513440000, 0x3194161c513440000, 0x144a0b819513440000, 0x185344621513440000, 0x16020c61d513440000, 0x16ec1d21c513440000, 0x2821cb19513440000, 0x16821d21c513440000, 0x19d04035c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 145, 138], checked_leaf (checkRow_sound (codes := [0x1a1aec019513440000, 0x14d81d60c513440000, 0x14422d819513440000, 0x1310eca19513440000, 0x17060d60c513440000, 0x2881e35c513440000, 0x2821d959513440000, 0x1a800e8cd513440000, 0x1291408cd513440000, 0x14522b119513440000, 0x1450602ec513440000, 0x14581d21c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 145, 140], checked_leaf (checkRow_sound (codes := [0x31bab819513440000, 0x17432b019513440000, 0x2c21d60c513440000, 0x105065619513440000, 0x18532b819513440000, 0x14480ba19513440000, 0x173819a0c513440000, 0xee833a0c513440000, 0xeec3560c513440000, 0x168d590cc513440000, 0x16823560c513440000, 0x1ac61914c513440000, 0x1a884074c513440000, 0x18563314c513440000, 0x145633a0c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 145], checked_children (n := 0) [row191, row192, row193] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 146, 133], checked_leaf (checkRow_sound (codes := [0x17080d719513440000, 0x16e60d119513440000, 0xe8220b19513440000, 0x2cc340cd513440000, 0x1d829119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 146, 137], checked_leaf (checkRow_sound (codes := [0x169625819513440000, 0x1317ac019513440000, 0x2c21d819513440000, 0x1067aca19513440000, 0x14660d119513440000, 0x1a800e729513440000, 0xe8340729513440000, 0x16e62521c513440000, 0x128235819513440000, 0x3505835c513440000, 0x2d829119513440000, 0x2d62505c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 146, 140], checked_leaf (checkRow_sound (codes := [0x1ad10b819513440000, 0x1ac70d019513440000, 0x2e0cd60c513440000, 0x2d121619513440000, 0x17611ca19513440000, 0x1430e114c513440000, 0x2ec0474c513440000, 0xe8c0674c513440000, 0x281a98cd513440000, 0x16810d60c513440000, 0x2c0c18cd513440000, 0x2ec0174c513440000, 0x185c058cd513440000, 0x18580570d513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 146], checked_children (n := 0) [row187, row188, row189] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 148, 131], checked_leaf (checkRow_sound (codes := [0x19d961019513440000, 0xeea21819513440000, 0x19d961019513440000, 0x18c15d60c513440000, 0x1050e9621513440000, 0x141634629513440000, 0xe8d4c119513440000, 0x169c35621513440000, 0x14080b729513440000, 0x16bc0b129513440000, 0x2bc40761513440000, 0x2e035761513440000, 0x2e8340e9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 148, 137], checked_leaf (checkRow_sound (codes := [0x2e7a9819513440000, 0x2b065819513440000, 0x1ad761019513440000, 0x18505d819513440000, 0x185675819513440000, 0x183161a19513440000, 0x168d61119513440000, 0x168235819513440000, 0x174621159513440000, 0x1ab821159513440000, 0x1a8608959513440000, 0x12e634a19513440000, 0x12ec35819513440000, 0x35834159513440000, 0x2d634159513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 148, 138], checked_leaf (checkRow_sound (codes := [0x1ac70d019513440000, 0x2e10d819513440000, 0x1ad0cc60c513440000, 0x185121a19513440000, 0x135119a19513440000, 0x144119a19513440000, 0x281a9729513440000, 0x1680e9819513440000, 0x2b101729513440000, 0x2ec01959513440000, 0x2ec03959513440000, 0x128c06959513440000, 0x35c05729513440000, 0x185605729513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 148], checked_children (n := 0) [row183, row184, row185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161, 134], checked_leaf (checkRow_sound (codes := [0x16674c00b513440000, 0x1a334c02b513440000, 0x3574180b513440000, 0x181744223513440000, 0x16821d21c513440000, 0xecc3521c513440000, 0x2860cb0b513440000, 0x1a801e35c513440000, 0x12860ca0b513440000, 0x16823521c513440000, 0x15d020a5c513440000, 0x1d98035c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161, 138], checked_leaf (checkRow_sound (codes := [0x1a3a6c00b513440000, 0x13306ca0b513440000, 0x17162d80b513440000, 0x16861d20c513440000, 0x16cc3521c513440000, 0x2860d94b513440000, 0x145c3521c513440000, 0x1ad02035c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161, 140], checked_leaf (checkRow_sound (codes := [0x2bda980b513440000, 0x1a566c00b513440000, 0x1467a980b513440000, 0x105ae520b513440000, 0x144819a0b513440000, 0x2b02994b513440000, 0x2e00c70d513440000, 0xe800d74c513440000, 0x168d590cc513440000, 0x1ad62980b513440000, 0x16882b20c513440000, 0x16880d60c513440000, 0x18580c60d513440000, 0x145840b0b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161, 146], checked_leaf (checkRow_sound (codes := [0x1a574c00b513440000, 0x34b4c60b513440000, 0x31b5d223513440000, 0x16bc35223513440000, 0x16862520b513440000, 0x1a862522b513440000, 0x2dc35063513440000, 0x175018a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161, 148], checked_leaf (checkRow_sound (codes := [0x173b4c00b513440000, 0x1a974c023513440000, 0x35a1980b513440000, 0x10514c60b513440000, 0x14581c20b513440000, 0x168ba110b513440000, 0x1ad82960c513440000, 0xe882b20c513440000, 0xe8a2960c513440000, 0x2e00b8cd513440000, 0x2c02974c513440000, 0x2882974c513440000, 0x3560b10d513440000, 0x2d64074c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161], checked_children (n := 0) [row177, row178, row179, row180, row181] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162, 133], checked_leaf (checkRow_sound (codes := [0x2e21d10b513440000, 0x16e21d10b513440000, 0x28660b0b513440000, 0x16e2250cc513440000, 0x2c058acc513440000, 0x2e2250cc513440000, 0x145634a0b513440000, 0x2d82314b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162, 137], checked_leaf (checkRow_sound (codes := [0x16b22580b513440000, 0x103bac20b513440000, 0x18574d80b513440000, 0x1011aca0b513440000, 0x16e01d30b513440000, 0x16e21d10b513440000, 0x1a874032b513440000, 0x2dc3505c513440000, 0x2d22314b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162, 140], checked_leaf (checkRow_sound (codes := [0x28b1980b513440000, 0x1a8ae160c513440000, 0x2895980b513440000, 0x2d12320b513440000, 0x185121a0b513440000, 0x2b15910d513440000, 0x28303b0b513440000, 0xe820570d513440000, 0x1ad1610cc513440000, 0x2ea018cc513440000, 0x1680c42cc513440000, 0x1282058cd513440000, 0x18514c60c513440000, 0x18520570c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162, 145], checked_leaf (checkRow_sound (codes := [0x16505d60c513440000, 0x2911d80b513440000, 0x10515c20b513440000, 0x181625223513440000, 0x16e2250cc513440000, 0x16e0252cc513440000, 0x1ac0282ec513440000, 0x145c35223513440000, 0x185c2b223513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162, 148], checked_leaf (checkRow_sound (codes := [0x1ad11980b513440000, 0x2d0e160c513440000, 0x29163223513440000, 0x180a5c223513440000, 0x18312c20b513440000, 0x1ad15910b513440000, 0x2ea0170b513440000, 0x16810330b513440000, 0xe804570d513440000, 0x282c4acc513440000, 0x2c1610cd513440000, 0x1280458cd513440000, 0x3514b10b513440000, 0x18520570b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162], checked_children (n := 0) [row171, row172, row173, row174, row175] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 131], checked_leaf (checkRow_sound (codes := [0x686b1a23523440000, 0x18ea1d80b513440000, 0x2d1a9223513440000, 0x1ad08d223523440000, 0x141635223513440000, 0x1489ab14b513440000, 0x165635223513440000, 0x14dc2b10b513440000, 0x14ea2b10b513440000, 0x140358363513440000, 0x12dc35223513440000, 0x2dc35063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 133], checked_leaf (checkRow_sound (codes := [0x170d2b14b513440000, 0x170634a0b513440000, 0x17522b10b513440000, 0x17522b10b513440000, 0x170058b0b513440000, 0x16e23510b513440000, 0x2c23510b513440000, 0x16e834a0b513440000, 0x2ea3510b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 134], checked_leaf (checkRow_sound (codes := [0x12898ba0b513440000, 0x1ad20b823513440000, 0x25c2980b513440000, 0x25c21a0b513440000, 0x18d16c223513440000, 0x14514b80b513440000, 0x1401a3363513440000, 0x16010ba0b513440000, 0x145203323513440000, 0x170c03b0b513440000, 0x2ec0194b513440000, 0x1a8204363513440000, 0x168806b0b513440000, 0x2ec04363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 145], checked_leaf (checkRow_sound (codes := [0x6898ba23513440000, 0x21a1d80b513440000, 0x2c14b223513440000, 0x2d8ab20b523440000, 0xd95d223513440000, 0x170ba310b513440000, 0x17582b223513440000, 0x14882b223513440000, 0x148a29623513440000, 0x16e22b10b513440000, 0x2ca2b10b513440000, 0x1a8218363513440000, 0x1aca2b223513440000, 0x28a2332b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 146], checked_leaf (checkRow_sound (codes := [0x14d12b80b513440000, 0x250e980b513440000, 0x2d86b223513440000, 0xdae5223513440000, 0x17514b10b513440000, 0x14510330b513440000, 0x141103b0b513440000, 0x141a0570b513440000, 0x282c532b513440000, 0x2c14b10b513440000, 0x2ca0530b513440000, 0x2d12b063513440000, 0x1680c4a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168, 148], checked_leaf (checkRow_sound (codes := [0x146d4b80b513440000, 0x17510b80b513440000, 0x290e9823513440000, 0x2e0e980b513440000, 0x1a886b223513440000, 0x2caec20b513440000, 0x16e12b223513440000, 0x14416320b513440000, 0x14516160b513440000, 0x17515910b513440000, 0x161a03363513440000, 0x14510330b513440000, 0x14614170b513440000, 0x2e14b10b513440000, 0x29a05323513440000, 0x2e14b10b513440000, 0x2e0c4363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168], checked_children (n := 0) [row164, row165, row166, row167, row168, row169] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 176, 131], checked_leaf (checkRow_sound (codes := [0x15e38d01c513440000, 0x18e15d60c513440000, 0xf0ba921c513440000, 0x2d18d21c513440000, 0x14877414c513440000, 0x15d83521c513440000, 0x14183521c513440000, 0x14ea2c0cc513440000, 0x140a6035c513440000, 0x14dc2c0cc513440000, 0x2dc3521c513440000, 0xedc3505c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 176], checked_children (n := 0) [row162] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 193], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 131], checked_leaf (checkRow_sound (codes := [0x1602c5621513440000, 0xec135159513440000, 0x143305119513440000, 0x2ba45119513440000, 0x168046729513440000, 0x1ab12e159513440000, 0x1680468e9513440000, 0x2ca450e1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 134], checked_leaf (checkRow_sound (codes := [0x16022c619513440000, 0x1ae01ca19513440000, 0x14322b121513440000, 0x286c8b21513440000, 0x2e033959513440000, 0x2c108ad9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 137], checked_leaf (checkRow_sound (codes := [0x16c1acc19513440000, 0x143303129513440000, 0x2ba43129513440000, 0x1a8046729513440000, 0x2812e959513440000, 0x2e0c6959513440000, 0x35046959513440000, 0x2d845119513440000, 0x2d8c4159513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 138], checked_leaf (checkRow_sound (codes := [0x16062c609513440000, 0x2ba2b109513440000, 0x1680358c9513440000, 0x2c118ac9513440000, 0x1456250c9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 140], checked_leaf (checkRow_sound (codes := [0x173821a0b513440000, 0xee821a0b513440000, 0x14582910b513440000, 0x2d62910b513440000, 0xe8060b0b513440000, 0x1689a90cb513440000, 0x16882520b513440000, 0x1ac62114b513440000, 0x2c8c034b513440000, 0x14560d10b513440000, 0x145621a0b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 145], checked_leaf (checkRow_sound (codes := [0x1602c4629513440000, 0x280ee761513440000, 0x28d06761513440000, 0x16b1abc21513440000, 0x1a80468e9513440000, 0x2ca440e9513440000, 0x1456450e1513440000, 0x185046761513440000, 0x145703a21513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 146], checked_leaf (checkRow_sound (codes := [0x14382b109513440000, 0x168035709513440000, 0x286e0b09513440000, 0x2ca2c0c9513440000, 0x2d82b109513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 148], checked_leaf (checkRow_sound (codes := [0x143821a0b513440000, 0xe8d2914b513440000, 0xe882c20b513440000, 0x14082970b513440000, 0x1aba2910b513440000, 0x16862030b513440000, 0x28821acb513440000, 0x2e64094b513440000, 0x2ba2114b513440000, 0x1dc2910b513440000, 0x3562910b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 161], checked_leaf (checkRow_sound (codes := [0x1ac1ac159513440000, 0x1ae104629513440000, 0x12b174159513440000, 0x1a8cc3829513440000, 0x145704a19513440000, 0x185145719513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 162], checked_leaf (checkRow_sound (codes := [0x2b22b129513440000, 0x2822e729513440000, 0x28660b19513440000, 0x2822e8e9513440000, 0x2c058ae1513440000, 0x2c22c0e9513440000, 0x14561ca21513440000, 0x18501d729513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 168], checked_leaf (checkRow_sound (codes := [0x148b8b11c513440000, 0x14882c21b513440000, 0x17522b119513440000, 0x17522b119513440000, 0x170058b19513440000, 0x16e235119513440000, 0x2c235119513440000, 0x28a2531b513440000, 0x29c2911b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 176], checked_leaf (checkRow_sound (codes := [0x170b8c0e3513440000, 0x141835223513440000, 0x17522c0e1513440000, 0x170058ae1513440000, 0x17522c0e1513440000, 0x2b2350e1513440000, 0x16e22e0e1513440000, 0x29631a23513440000, 0x28a1d664513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261, 193], checked_leaf (checkRow_sound (codes := [0x2ba4b12c513440000, 0x144784629513440000, 0x186adc169513440000, 0x25a4c62b513440000, 0xc5a0c22b513440000, 0x18464ca2b513440000, 0x181aec22b513440000, 0x143833829513440000, 0x184ce3169513440000, 0x10664ca2b513440000, 0x10535c22b513440000, 0x14460c22b513440000, 0x1406468e9513440000, 0x28870729513440000, 0x180b60729513440000, 0x1408e3a29513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261], checked_children (n := 0) [row147, row148, row149, row150, row151, row152, row153, row154, row155, row156, row157, row158, row159] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 131], checked_leaf (checkRow_sound (codes := [0x1aba6c019513440000, 0xe62c80b513440000, 0x1ab32c019513440000, 0x1d82c219513440000, 0x101a1d621513440000, 0x1682c422b513440000, 0xe91ac119513440000, 0x14330111d513440000, 0x2ba4111d513440000, 0x1a8041735513440000, 0x281ab2e1513440000, 0x1280c6363513440000, 0x2d70406b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 133], checked_leaf (checkRow_sound (codes := [0xe91acc19513440000, 0x14330310d513440000, 0x2ba4310d513440000, 0x1a804670d513440000, 0x281ac2d9513440000, 0x2e0458d9513440000, 0x2d0c5319513440000, 0x1d845119513440000, 0x352c5119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 134], checked_leaf (checkRow_sound (codes := [0x1abb63009513440000, 0xe629823513440000, 0x1ab363021513440000, 0x2d644621513440000, 0x1adc1b809513440000, 0x16822521b513440000, 0x14320b125513440000, 0x12803435b513440000, 0x2e02b8c9513440000, 0x2d14831b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 138], checked_leaf (checkRow_sound (codes := [0xdcf5819513440000, 0xd62580b513440000, 0x184a0d819513440000, 0x105aec219513440000, 0x146b8b819513440000, 0x16862520b513440000, 0x16901d819513440000, 0x2ba0b10d513440000, 0x28da831d513440000, 0x2d02b319513440000, 0x2d15830b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 140], checked_leaf (checkRow_sound (codes := [0x1ad363019513440000, 0x14ea23819513440000, 0x1718e5019513440000, 0x2d224619513440000, 0x184b63219513440000, 0x35a0b819513440000, 0x1ad62980b513440000, 0x1aea2980b513440000, 0x14462114b513440000, 0x2ba2114b513440000, 0x2866894b513440000, 0x128d6114b513440000, 0x1ad62980b513440000, 0x12862c20b513440000, 0x128a2980b513440000, 0x105c0c14b513440000, 0x3521894b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 145], checked_leaf (checkRow_sound (codes := [0x1aba6b021513440000, 0x1ab32b021513440000, 0x2d644621513440000, 0x1d82b221513440000, 0x14181d621513440000, 0xe919dc21513440000, 0xe9145621513440000, 0x16e19d221513440000, 0x1a8c45621513440000, 0x350c3361513440000, 0x1dc43161513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 146], checked_leaf (checkRow_sound (codes := [0x1aba23809513440000, 0x2b9a3a09513440000, 0x2d624609513440000, 0x34aec609513440000, 0x14380b10d513440000, 0x168035709513440000, 0xe834070d513440000, 0x28626363513440000, 0x2c025749513440000, 0x2d05832b513440000, 0x1d82b109513440000, 0x2d625063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 148], checked_leaf (checkRow_sound (codes := [0x19d963009513440000, 0x3316180b513440000, 0x19d963009513440000, 0x2ba24609513440000, 0x35a1b809513440000, 0x1050ec609513440000, 0x168766109513440000, 0xe8a2c609513440000, 0x14081d709513440000, 0x1aba1910d513440000, 0xe8c28709513440000, 0x2e02b8c9513440000, 0x28825749513440000, 0x1dc2b109513440000, 0x3562b109513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 161], checked_leaf (checkRow_sound (codes := [0x18d725019513440000, 0x1ab325019513440000, 0x2b825219513440000, 0x1adc19819513440000, 0x101a2c619513440000, 0x1682c5223513440000, 0x169166119513440000, 0xe9145621513440000, 0x2819d2e1513440000, 0x1a80c6363513440000, 0x2e0438e9513440000, 0x2c045761513440000, 0x2d705063513440000, 0x352c3129513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 162], checked_leaf (checkRow_sound (codes := [0x18da2181b513440000, 0x1d163221513440000, 0x18574d819513440000, 0x1410e5621513440000, 0x29c1911d513440000, 0x1a9a1911d513440000, 0x1a874031d513440000, 0x2d82505b513440000, 0x3522b119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 168], checked_leaf (checkRow_sound (codes := [0x1a83ab819513440000, 0x1ad223819513440000, 0x2521d819513440000, 0x2c163219513440000, 0x35c0d819513440000, 0x18c163a19513440000, 0x14522b819513440000, 0x148d63119513440000, 0x148a2c619513440000, 0x140a33319513440000, 0x17621d119513440000, 0x170068719513440000, 0x28a2b319513440000, 0x2ec08959513440000, 0x2c22b119513440000, 0x2c22b119513440000, 0x29c2b119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 176], checked_leaf (checkRow_sound (codes := [0x14878ca23513440000, 0xb165621513440000, 0x1706ec221513440000, 0x29765223513440000, 0x2b14c223513440000, 0x170b9c0e1513440000, 0x17562c223513440000, 0x14162c223513440000, 0x141a29823513440000, 0x2ba2c0e1513440000, 0x1a8058363513440000, 0x16e22c0e1513440000, 0x1aba2c063513440000, 0x28a1c665513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265, 193], checked_leaf (checkRow_sound (codes := [0xc6a73829513440000, 0x1710769523440000, 0xc1a30729513440000, 0x25a5c629513440000, 0xc5a13229523440000, 0x185a54629523440000, 0xc4b08629513440000, 0x18381322952b440000, 0x62d8969513440000, 0x144a630e9513440000, 0x144a60629513440000, 0x1407422e9523440000, 0x158c6b829513440000, 0x1a8a62629523440000, 0x140858729513440000, 0x18035a629523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265], checked_children (n := 0) [row133, row134, row135, row136, row137, row138, row139, row140, row141, row142, row143, row144, row145] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a572b009513440000, 0x14ea2181b513440000, 0x17470b029513440000, 0x34a1c609513440000, 0x2b12b809513440000, 0x14062c709513440000, 0x1ad62b809513440000, 0x14582b109513440000, 0x2d62b109513440000, 0x1689ab0c9513440000, 0x1ad62b809513440000, 0x1aca2c0c9513440000, 0x2cd408c9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 133], checked_leaf (checkRow_sound (codes := [0x173821a19513440000, 0xee821a19513440000, 0x145829119513440000, 0x2d629119513440000, 0xe8060b19513440000, 0x1689a90d9513440000, 0x168825219513440000, 0x1ac621159513440000, 0x2c8c0359513440000, 0x14560d119513440000, 0x145621a19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a5959019513440000, 0x14ea0b823513440000, 0x17485d019513440000, 0x34a21619513440000, 0x2ca0b819513440000, 0x2d623221513440000, 0x185a21621513440000, 0x140161719513440000, 0x1ad159819513440000, 0x280ccb19513440000, 0x1440e1159513440000, 0xe8046b19513440000, 0x16e0e9819513440000, 0x12815c219513440000, 0x2ca018d9513440000, 0x1688042d9513440000, 0x35203959513440000, 0x145803b19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 137], checked_leaf (checkRow_sound (codes := [0x1a5729019513440000, 0x14ea2380b513440000, 0x17470d019513440000, 0x2ca19819513440000, 0x2b129819513440000, 0x2d624219513440000, 0x1ad629819513440000, 0x1aea29819513440000, 0x144621159513440000, 0x2ba21159513440000, 0x28668959513440000, 0x128d61159513440000, 0x1ad629819513440000, 0x12862c219513440000, 0x128a29819513440000, 0x105c0c159513440000, 0x35218959513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 138], checked_leaf (checkRow_sound (codes := [0x2e7a9819513440000, 0xd12b80b513440000, 0x1ac0e1629513440000, 0x14414d819513440000, 0x1467a9819513440000, 0x105b1d219513440000, 0x174119a19513440000, 0x280e9959513440000, 0x280cd959513440000, 0x2d159119513440000, 0x2ec06959513440000, 0x1ac119159513440000, 0x2ca01959513440000, 0x2c803359513440000, 0x128141959513440000, 0x14506b119513440000, 0x185206959513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 145], checked_leaf (checkRow_sound (codes := [0x16671d009513440000, 0x17471d009513440000, 0x34a19621513440000, 0x2ca1b809513440000, 0x1d12b809513440000, 0x185a24609513440000, 0x140625709513440000, 0x2e02c709513440000, 0xe8025749513440000, 0x16895e0c9513440000, 0x168825609513440000, 0x1aca210e9513440000, 0x128d408c9513440000, 0x14562b109513440000, 0x18582c609513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 146], checked_leaf (checkRow_sound (codes := [0xed12b809513440000, 0x17385d021513440000, 0x2c0e5609513440000, 0x2c0eb809513440000, 0x176161621513440000, 0x144159129513440000, 0xe8103b09513440000, 0xe8a05709513440000, 0x16e1ab809513440000, 0x16810d621513440000, 0x2c0c58c9513440000, 0x128a058c9513440000, 0x145c058c9513440000, 0x185805709513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 148], checked_leaf (checkRow_sound (codes := [0x1ab959021513440000, 0x17510b80b513440000, 0x173c5c021513440000, 0x350cc621513440000, 0x2d0cb821513440000, 0x350e3221513440000, 0x184169621513440000, 0x15e199a21513440000, 0xee10ba21513440000, 0xe810d761513440000, 0x14e19c161513440000, 0x2c206761513440000, 0xec206761513440000, 0x2812b2e1513440000, 0x1ad10d621513440000, 0x2c603361513440000, 0x2ca01761513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 161], checked_leaf (checkRow_sound (codes := [0x1a5759021513440000, 0x17465d021513440000, 0x2b159821513440000, 0x2d623221513440000, 0x185a21621513440000, 0x2b029959513440000, 0x2e00c729513440000, 0xe800d761513440000, 0x168d590e1513440000, 0x1ad629819513440000, 0x16882b221513440000, 0x16880d621513440000, 0x18580c629513440000, 0x145840b19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 162], checked_leaf (checkRow_sound (codes := [0x28b19819513440000, 0x1a8ae1621513440000, 0x28959819513440000, 0x2d123219513440000, 0x184169621513440000, 0x2b159129513440000, 0x28303b19513440000, 0xe8205729513440000, 0x1ad1610e1513440000, 0x2ea018e1513440000, 0x1680c42e1513440000, 0x1282058e9513440000, 0x18514c621513440000, 0x185205721513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 168], checked_leaf (checkRow_sound (codes := [0x185c6b819513440000, 0x16912b819513440000, 0x250cd819513440000, 0x2886b819513440000, 0x2d0d5219523440000, 0x1a88d1a19523440000, 0x2ba8181952b440000, 0x33a8c11952b440000, 0x2da88619523440000, 0x1b5a19119513440000, 0x2d32b119513440000, 0x28368719513440000, 0x175a43119513440000, 0x140ae8d19513440000, 0x5b0b119513440000, 0x42ea11952b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 176], checked_leaf (checkRow_sound (codes := [0x146c6c621513440000, 0x170acc621513440000, 0x8b29623513440000, 0x1a874c223513440000, 0x2bb2b221513440000, 0x2e129621513440000, 0x16e0ec223513440000, 0x1441ab221513440000, 0x14518d621513440000, 0x1751610e1513440000, 0x145303363513440000, 0x1450c42e1513440000, 0x146a018e1513440000, 0x2e06c0e1513440000, 0x2d2052e3513440000, 0x2e14c621513440000, 0x2e103a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268, 193], checked_leaf (checkRow_sound (codes := [0x2d26312b513440000, 0x14190322b513440000, 0x1456cc129513440000, 0xc4b08629513440000, 0x2525c62d513440000, 0x14406322b513440000, 0x14172c22b513440000, 0x14564182b513440000, 0x4c198e9513440000, 0x18090336b513440000, 0x59032e9513440000, 0x5908769513440000, 0x18527382b513440000, 0x10506322b513440000, 0x105ae3229513440000, 0x144829629513440000, 0x1a8673829513440000, 0x1280602eb513440000, 0x2870b129513440000, 0x289ab06b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268], checked_children (n := 0) [row119, row120, row121, row122, row123, row124, row125, row126, row127, row128, row129, row130, row131] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 131], checked_leaf (checkRow_sound (codes := [0x1a52eb021513440000, 0x1a5a6b021513440000, 0x3194360c513440000, 0x19a25819513440000, 0x10562b221513440000, 0x1602c1625513440000, 0xec1ab221513440000, 0xe810635c513440000, 0x1291ab0e1513440000, 0x1682c322c513440000, 0x1a80418f5513440000, 0x2ca410e5513440000, 0x1458c322c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 133], checked_leaf (checkRow_sound (codes := [0x1602c460d513440000, 0xec1ac219513440000, 0xec044a19513440000, 0x1291acc19513440000, 0x1a80468cd513440000, 0x2ca440cd513440000, 0x1452c5119513440000, 0x1d945119513440000, 0x1452c4a19513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 134], checked_leaf (checkRow_sound (codes := [0x1a535c019513440000, 0x1a5b5c009513440000, 0x3194161c513440000, 0x144a0b819513440000, 0x1adc24609513440000, 0x16020c61d513440000, 0xe8033364513440000, 0x1ae02c609513440000, 0x16821d21c513440000, 0x1450682e4513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 137], checked_leaf (checkRow_sound (codes := [0x1a52ec019513440000, 0x1a5a6c019513440000, 0x144a0b819513440000, 0x29625819513440000, 0x10562c219513440000, 0x16e1a5219513440000, 0x1ae045819513440000, 0x1291a5c19513440000, 0x128345819513440000, 0x105c44159513440000, 0x185104359513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 138], checked_leaf (checkRow_sound (codes := [0x2579ca09513440000, 0x1a5a1c609513440000, 0x144a1b809513440000, 0x183b2b809513440000, 0x16060c60d513440000, 0x2881e35c513440000, 0xec025609513440000, 0x1680358c9513440000, 0x1291408cd513440000, 0x14522b119513440000, 0x1450602ec513440000, 0x14581d21c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 140], checked_leaf (checkRow_sound (codes := [0x1a575c009513440000, 0x1a575c009513440000, 0x34a1960c513440000, 0x2ca1b809513440000, 0x1d12b809513440000, 0x185a24609513440000, 0x140625709513440000, 0x2e02c709513440000, 0xe8025749513440000, 0x16895e0c9513440000, 0x168825609513440000, 0x1aca210cd513440000, 0x128d408c9513440000, 0x14562b109513440000, 0x18582c609513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 146], checked_leaf (checkRow_sound (codes := [0x29d35621513440000, 0x2981d60c513440000, 0x3560d621513440000, 0x1db2b221513440000, 0x2dd8c621513440000, 0x16861d20c513440000, 0x168225621513440000, 0x2ca0c0cd513440000, 0x2e1a82e5513440000, 0x14502c2e1513440000, 0x1451602cc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 148], checked_leaf (checkRow_sound (codes := [0x17171d021513440000, 0x1ad35c021513440000, 0xea1c621513440000, 0x14505b821513440000, 0x18315c221513440000, 0x185a0c621513440000, 0x143819a0c513440000, 0xe8d5914c513440000, 0x1ad82960c513440000, 0xe882b20c513440000, 0xe8a2960c513440000, 0x1ad82960c513440000, 0x1aea2960c513440000, 0x2ba1914c513440000, 0x2894874c513440000, 0x1dc0b14c513440000, 0x18506074c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 161], checked_leaf (checkRow_sound (codes := [0x1a52dd021513440000, 0x1a98dd021513440000, 0x19a2b821513440000, 0x14461d221513440000, 0x1adc21621513440000, 0xec15e221513440000, 0x1a80c635c513440000, 0x28c44729513440000, 0xec045621513440000, 0x16915e0e1513440000, 0x1682c521c513440000, 0x168305621513440000, 0x1458c521c513440000, 0x185304629513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 162], checked_leaf (checkRow_sound (codes := [0xda19624513440000, 0x2911d819513440000, 0x10515c219513440000, 0x184a0d621513440000, 0x1a9a210e5513440000, 0x29c210e5513440000, 0x1ac0282e5513440000, 0x14561d224513440000, 0x18522c621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 168], checked_leaf (checkRow_sound (codes := [0x6898ba1c513440000, 0x21a1d819513440000, 0x2c14b21c513440000, 0x2d8ab219523440000, 0xd95d21c513440000, 0x170ba3119513440000, 0x17582b21c513440000, 0x14882b21c513440000, 0x148a2961c513440000, 0x16e22b119513440000, 0x2ca2b119513440000, 0x1a821835c513440000, 0x1aca2b21c513440000, 0x28a2331d513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 176], checked_leaf (checkRow_sound (codes := [0x1703ac621513440000, 0x17505c621513440000, 0x2b065621513440000, 0xf03aba21513440000, 0x2b15c221513440000, 0x2ec0d621513440000, 0x148d5c0e1513440000, 0x14522c621513440000, 0x141a35621513440000, 0x1762250e1513440000, 0x140a342e1513440000, 0x1461488e1513440000, 0x2b22c0e1513440000, 0x28a2c2e1513440000, 0x2e188761513440000, 0x2b22c621513440000, 0x29c2c621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273, 193], checked_leaf (checkRow_sound (codes := [0x2ba63129513440000, 0xc481322952b440000, 0x6a5072952b440000, 0x14565c129513440000, 0xc5350629523440000, 0x19988e9513440000, 0x184a5462952b440000, 0x5320769513440000, 0x183a73829513440000, 0x185a13229523440000, 0x144b01629513440000, 0x1a82f3829513440000, 0x128a042e9513440000, 0x128d4c629513440000, 0x140660729513440000, 0x282e3129513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273], checked_children (n := 0) [row105, row106, row107, row108, row109, row110, row111, row112, row113, row114, row115, row116, row117] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 131], checked_leaf (checkRow_sound (codes := [0x1738e1029513440000, 0x33163809513440000, 0x19d8e5009513440000, 0xea19624513440000, 0x1050e9621513440000, 0x14562c609513440000, 0x168774109513440000, 0x1ad82c609513440000, 0x14082b709513440000, 0x1aba2b109513440000, 0x2bd40709513440000, 0x1ad82c609513440000, 0x2d82c0c9513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 133], checked_leaf (checkRow_sound (codes := [0x143821a19513440000, 0xe8d29159513440000, 0xe882c219513440000, 0x140829719513440000, 0x1aba29119513440000, 0x168620319513440000, 0x28821ad9513440000, 0x2e640959513440000, 0x2ba21159513440000, 0x1dc29119513440000, 0x35629119513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 134], checked_leaf (checkRow_sound (codes := [0x17370d021513440000, 0x33159821513440000, 0x19d729021513440000, 0xea0c61c513440000, 0x2ba21621513440000, 0x35a19819513440000, 0x14581c219513440000, 0x145161619513440000, 0x16e129621513440000, 0x1680ec219513440000, 0x1740e1159513440000, 0x16ba01721513440000, 0xe8804359513440000, 0x12e0cca19513440000, 0x1ad161621513440000, 0x128044ad9513440000, 0x185044761513440000, 0x2d604761513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 137], checked_leaf (checkRow_sound (codes := [0x1738e5009513440000, 0x33161819513440000, 0x16e6e5009513440000, 0x2ba24609513440000, 0x35a1b809513440000, 0x1050ec609513440000, 0x168766109513440000, 0xe8a2c609513440000, 0x14081d709513440000, 0x1aba19129513440000, 0xe8c28709513440000, 0x2e02b8c9513440000, 0x28825749513440000, 0x1dc2b109513440000, 0x3562b109513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 138], checked_leaf (checkRow_sound (codes := [0x17470d019513440000, 0x2b11d809513440000, 0x12d0ec609513440000, 0x143125609513440000, 0x1ae159819513440000, 0x143161629513440000, 0x16e1ac609513440000, 0xe81a5609513440000, 0x2b105709513440000, 0xe8a05709513440000, 0x1280c4ac9513440000, 0x128a058c9513440000, 0x2dc05709513440000, 0x185605709513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 140], checked_leaf (checkRow_sound (codes := [0x1acb0b019513440000, 0x17510b819513440000, 0x1acb0b019513440000, 0x350cc60c513440000, 0x2d121619513440000, 0x33169819513440000, 0x18511c219513440000, 0x14e1a3a19513440000, 0x280ec319513440000, 0x1ad0e9819513440000, 0x1661a1159513440000, 0x2b804359513440000, 0x2b141959513440000, 0x12e0cca19513440000, 0x1280e9959513440000, 0x2b206959513440000, 0x12b046959513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 145], checked_leaf (checkRow_sound (codes := [0x1738cd021513440000, 0x19d8e9021513440000, 0xea1c60c513440000, 0x2ba21621513440000, 0x1440e9621513440000, 0x14581b221513440000, 0x143819a21513440000, 0xe8d59161513440000, 0x1ad829621513440000, 0xe882b221513440000, 0xe8a29621513440000, 0x1ad829621513440000, 0x1aea29621513440000, 0x2ba19161513440000, 0x28948761513440000, 0x1dc0b161513440000, 0x185060761513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 146], checked_leaf (checkRow_sound (codes := [0x1ab119829513440000, 0x2e971621513440000, 0xd0ec60c513440000, 0x2b169621513440000, 0x2e771621513440000, 0x35add221513440000, 0x1730e1161513440000, 0x1ab0e1161513440000, 0x2ba01761513440000, 0x2e603361513440000, 0xe8141761513440000, 0x28129761513440000, 0x28129761513440000, 0x2d1610e1513440000, 0x2ec06761513440000, 0x2d14c0e1513440000, 0x35206761513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 161], checked_leaf (checkRow_sound (codes := [0x17390d019513440000, 0x19d929019513440000, 0x35a19819513440000, 0x10514c619513440000, 0x14581c219513440000, 0x168ba1119513440000, 0x1ad829621513440000, 0xe882b221513440000, 0xe8a29621513440000, 0x2e00b8e9513440000, 0x2c029761513440000, 0x28829761513440000, 0x3560b129513440000, 0x2d640761513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 162], checked_leaf (checkRow_sound (codes := [0x1ad119819513440000, 0x2d0e1621513440000, 0x33169819513440000, 0x140729621513440000, 0x1450dc221513440000, 0x1ad159119513440000, 0x2ea01719513440000, 0x168103319513440000, 0xe8045729513440000, 0x282c4ae1513440000, 0x2c1610e9513440000, 0x1280458e9513440000, 0x3514b119513440000, 0x185205719513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 168], checked_leaf (checkRow_sound (codes := [0x146d4b819513440000, 0x17510b819513440000, 0x290e981c513440000, 0x2e0e9819513440000, 0x1a886b21c513440000, 0x2caec219513440000, 0x16e12b21c513440000, 0x144163219513440000, 0x145161619513440000, 0x175159119513440000, 0x161a0335c513440000, 0x145103319513440000, 0x146141719513440000, 0x2e14b119513440000, 0x29a0531c513440000, 0x2e14b119513440000, 0x2e0c435c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276, 193], checked_leaf (checkRow_sound (codes := [0x1d26312d513440000, 0x31a1729513440000, 0x1806c436c513440000, 0xc59a3229513440000, 0xc53a0629513440000, 0x2d25c62c513440000, 0x18525462d523440000, 0xc422b22c513440000, 0xc5b1c229513440000, 0xc5b01629513440000, 0x14590b0e9513440000, 0x141b0322c513440000, 0x145901629513440000, 0x1418eb22c513440000, 0x14305c22c513440000, 0x14580962c513440000, 0x17098c629513440000, 0x1702282ec513440000, 0x1408cc629513440000, 0x14095b22c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276], checked_children (n := 0) [row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 131], checked_leaf (checkRow_sound (codes := [0x166669023513440000, 0x1a52e9023513440000, 0x12e0e9223513440000, 0x101a29623513440000, 0x1682c322c513440000, 0x1ac1a9623513440000, 0x1a80c4373513440000, 0x12b18c22b513440000, 0x1a80c3374513440000, 0x1682c422b513440000, 0x1458c422b513440000, 0x2d70306c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 133], checked_leaf (checkRow_sound (codes := [0x1ac1ac60b513440000, 0x1ae0c4a0b513440000, 0x12b1ac18b513440000, 0x168cc580b513440000, 0x145704a0b513440000, 0x18514570b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 134], checked_leaf (checkRow_sound (codes := [0x16674c00b513440000, 0x1a534c01b513440000, 0x1adc1980b513440000, 0x141b0421b513440000, 0x1a822c21b513440000, 0x1aca2c21b513440000, 0x16902c21b513440000, 0x12803435b513440000, 0x168c2981b513440000, 0x12822c21b513440000, 0x15d020a5c513440000, 0x17502831b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 137], checked_leaf (checkRow_sound (codes := [0x16666c00b513440000, 0x1a52ec00b513440000, 0x12e0ec20b513440000, 0x1adc1980b513440000, 0x101a2c60b513440000, 0x1682c521c513440000, 0x1691a560b513440000, 0x1690c580b513440000, 0x12b1a520b513440000, 0x1a80c635c513440000, 0x128644a0b513440000, 0x12864580b513440000, 0x2d70505c513440000, 0x2d30414b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 138], checked_leaf (checkRow_sound (codes := [0xdd8d81b513440000, 0x105b4c21b513440000, 0x146b8981b513440000, 0x16861d20c513440000, 0x16cc2c21b513440000, 0x1ae02521b513440000, 0x105a2c21b513440000, 0x35d4031b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 140], checked_leaf (checkRow_sound (codes := [0x1a534c01b513440000, 0x1a1b4c01b513440000, 0x3514c21b513440000, 0x35a0981b513440000, 0x181a2421b513440000, 0x2b02994b513440000, 0x2e00c70d513440000, 0xe800d74c513440000, 0x168d590cc513440000, 0x1ad62980b513440000, 0x16882b20c513440000, 0x16880d60c513440000, 0x18580c60d513440000, 0x145840b0b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 145], checked_leaf (checkRow_sound (codes := [0x18d70d023513440000, 0x1ab30d023513440000, 0x2b80d223513440000, 0x14180d623513440000, 0x141b03223513440000, 0x1ae14e623513440000, 0x1a80c6363513440000, 0x1690c422b513440000, 0x1a8605363513440000, 0x12b06622b513440000, 0x1682c5223513440000, 0x1a8745223513440000, 0x1458c5223513440000, 0x10574422b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 146], checked_leaf (checkRow_sound (codes := [0x1a574c00b513440000, 0x34b4c60b513440000, 0x31b5d223513440000, 0x16bc2b224513440000, 0x16862520b513440000, 0x1a862522b513440000, 0x1da2b064513440000, 0x185d40664513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 148], checked_leaf (checkRow_sound (codes := [0x173b4c00b513440000, 0x1a974c023513440000, 0x35a1980b513440000, 0x10514c60b513440000, 0x14581c20b513440000, 0x168ba110b513440000, 0x1ad82960c513440000, 0xe882b20c513440000, 0xe8a2960c513440000, 0x2e00b8cd513440000, 0x2c02974c513440000, 0x2882974c513440000, 0x3560b10d513440000, 0x2d64074c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 162], checked_leaf (checkRow_sound (codes := [0x2b10d223513440000, 0x1442ed223513440000, 0x141129623513440000, 0x141a1c223513440000, 0x145625223513440000, 0x145634223513440000, 0x2d81d05c513440000, 0x351a066c513440000, 0x14502c663513440000, 0x18519832b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 168], checked_leaf (checkRow_sound (codes := [0x13534b01c513440000, 0x2d14b21c513440000, 0x21a1d21c513440000, 0x17086b21c513440000, 0xdb1d21c513440000, 0x2994321c513440000, 0x16634321c513440000, 0x1a534b01c513440000, 0x14882b21c513440000, 0x2534861c513440000, 0x2d02b31c513440000, 0x28a2b31c513440000, 0x2d82b05c513440000, 0x168118a5c513440000, 0x2ca2b05c513440000, 0x2cc1835c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 176], checked_leaf (checkRow_sound (codes := [0x1a974c023513440000, 0x17074c223513440000, 0x29ae5223513440000, 0xd14c623513440000, 0xda1d223513440000, 0x15ea44223513440000, 0x19d34c023513440000, 0x14162c223513440000, 0x29744223513440000, 0x2b341823513440000, 0x2d62c223513440000, 0x2ba2c223513440000, 0x2d02c663513440000, 0x2ec18a63513440000, 0x28a2c663513440000, 0x1680e0363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289, 193], checked_leaf (checkRow_sound (codes := [0x14334422b513440000, 0x14423422b513440000, 0x6ce036b513440000, 0x14564c12b513440000, 0x18576022b513440000, 0x14305422b523440000, 0x1452ce82b513440000, 0x141aca82b523440000, 0x1442c422b513440000, 0x10564182b513440000, 0x30af032b513440000, 0x2873406b513440000, 0x12814466b513440000, 0x28d2b06b513440000, 0x128a0466b513440000, 0x100b5c22b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289], checked_children (n := 0) [row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 131], checked_leaf (checkRow_sound (codes := [0x1a83a981b513440000, 0x1ad22181b513440000, 0x2c16121b513440000, 0x2d88d21b523440000, 0x14182521b513440000, 0x148b8c11b513440000, 0x17582c21b513440000, 0x17522911b513440000, 0x17522911b513440000, 0x14522031b513440000, 0x1aca2c21b513440000, 0x2d82505b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 133], checked_leaf (checkRow_sound (codes := [0x148b8b123513440000, 0x14882c21b513440000, 0x17522b10b513440000, 0x17522b10b513440000, 0x170058b0b513440000, 0x16e23510b513440000, 0x2c23510b513440000, 0x28a2531b513440000, 0x29c2911b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 134], checked_leaf (checkRow_sound (codes := [0x1a8d4b80b513440000, 0x1ad20b823513440000, 0x2522981b513440000, 0x35c2980b513440000, 0xd96c21b513440000, 0x14112b223513440000, 0x1651ac21b513440000, 0x1481ac21b513440000, 0x14620531b513440000, 0x148a03323513440000, 0x16804531b513440000, 0x2c20531b513440000, 0x168104a5b513440000, 0x1a814531b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 137], checked_leaf (checkRow_sound (codes := [0x1a83ab80b513440000, 0x1ad22380b513440000, 0x2521d80b513440000, 0x2c16320b513440000, 0x35c0d80b513440000, 0x18c163a0b513440000, 0x14522b80b513440000, 0x148d6310b513440000, 0x148a2c60b513440000, 0x140a3330b513440000, 0x17621d10b513440000, 0x17006870b513440000, 0x28a2b30b513440000, 0x2ec0894b513440000, 0x2c22b10b513440000, 0x2c22b10b513440000, 0x29c2b10b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 138], checked_leaf (checkRow_sound (codes := [0x17486b00b513440000, 0x7512b80b513440000, 0x1660cd80b513440000, 0x17086b80b513440000, 0x14e0d580b523440000, 0x2cb0320b513440000, 0x1acb0b00b513440000, 0x25b0860b513440000, 0x1ada0b10b513440000, 0x18d12b10b513440000, 0xda2870b513440000, 0x175a4310b513440000, 0x1450e830b513440000, 0x1740e910b513440000, 0x170b0b10b513440000, 0x1710ea10b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 140], checked_leaf (checkRow_sound (codes := [0x185c6b80b513440000, 0x16912b80b513440000, 0x250cd80b513440000, 0x2886b80b513440000, 0x2d0d520b523440000, 0x1a88d1a0b523440000, 0x2ba8180b52b440000, 0x33a8c10b52b440000, 0x2da8860b523440000, 0x1b5a1910b513440000, 0x2d32b10b513440000, 0x2836870b513440000, 0x175a4310b513440000, 0x140ae8d0b513440000, 0x5b0b10b513440000, 0x42ea10b52b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 145], checked_leaf (checkRow_sound (codes := [0x6898ba23513440000, 0x21a1d80b513440000, 0x2c14b223513440000, 0x2d8ab20b523440000, 0xd95d223513440000, 0x170ba310b513440000, 0x17582b223513440000, 0x14882b223513440000, 0x148a29623513440000, 0x16e22b10b513440000, 0x2ca2b10b513440000, 0x1a8218363513440000, 0x1aca2b223513440000, 0x28a2332b513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 146], checked_leaf (checkRow_sound (codes := [0x14d12b80b513440000, 0x250e980b513440000, 0x2d86b223513440000, 0xdae5223513440000, 0x17514b10b513440000, 0x14510330b513440000, 0x141103b0b513440000, 0x141a0570b513440000, 0x282c532b513440000, 0x2c14b10b513440000, 0x2ca0530b513440000, 0x2d12b063513440000, 0x1680c4a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 148], checked_leaf (checkRow_sound (codes := [0x146d4b80b513440000, 0x17510b80b513440000, 0x290e9823513440000, 0x2e0e980b513440000, 0x1a886b223513440000, 0x2caec20b513440000, 0x16e12b223513440000, 0x14416320b513440000, 0x14516160b513440000, 0x17515910b513440000, 0x161a03363513440000, 0x14510330b513440000, 0x14614170b513440000, 0x2e14b10b513440000, 0x29a05323513440000, 0x2e14b10b513440000, 0x2e0c4363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 161], checked_leaf (checkRow_sound (codes := [0x6898ba23513440000, 0x2d14b223513440000, 0x25c09a23513440000, 0x2d86b213523440000, 0xdb1d223513440000, 0x14182b223513440000, 0x16039d223513440000, 0x17582b223513440000, 0x14882b223513440000, 0x160c35223513440000, 0x2d02b323513440000, 0x28a2b323513440000, 0x2d82b063513440000, 0x168118a63513440000, 0x2ca2b063513440000, 0x2cc18363513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 162], checked_leaf (checkRow_sound (codes := [0x12e04ba23513440000, 0x28b0b223513440000, 0x210ee223513440000, 0x188b0ba23513440000, 0xdaec223513440000, 0x28a63223513440000, 0x31a63a23513440000, 0x2116b223513440000, 0xdaec223513440000, 0x25229623513440000, 0x180a23363513440000, 0x186a23363513440000, 0x140a0bb23513440000, 0x1450e8323513440000, 0x174a33063513440000, 0x1440e8c63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 176], checked_leaf (checkRow_sound (codes := [0x1710f1a23513440000, 0x185b8b223513440000, 0x14e0ee223513440000, 0x70b8ba23513440000, 0x6e0ee223513440000, 0x185b8b223513440000, 0x1852ee223513440000, 0x181b8ba23513440000, 0x181aee223513440000, 0x1b5a33223513440000, 0x1ada33223513440000, 0x1b5a33063513440000, 0x1850e8c63513440000, 0x1ada33063513440000, 0x2d0e8c63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296, 193], checked_leaf (checkRow_sound (codes := [0x2990322b513440000, 0x2421322b52b440000, 0x30b8332b513440000, 0x3168c12b52b440000, 0x29a8862b523440000, 0x2c06322b513440000, 0x34263a2b513440000, 0x2d22322b513440000, 0xdd6322b513440000, 0x2584162b513440000, 0x146b0a22b523440000, 0x146d4982b513440000, 0x14630ba2b513440000, 0x18535c22b513440000, 0x140b0332b513440000, 0x1b0b12b513440000, 0x140903a6b513440000, 0x5b1c06b513440000, 0x5a8332b523440000, 0x18495a22b52b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296], checked_children (n := 0) [row64, row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 131], checked_leaf (checkRow_sound (codes := [0x17038d624513440000, 0x175059624513440000, 0x1706e9224513440000, 0x2b14b224513440000, 0x170b8b0e4513440000, 0x17562b224513440000, 0x14161d224513440000, 0x1752290e4513440000, 0x1450582e4513440000, 0x1752290e4513440000, 0x2d61d224513440000, 0x1aba2b064513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 133], checked_leaf (checkRow_sound (codes := [0x170b8c0dc513440000, 0x14183521c513440000, 0x17522c0cc513440000, 0x170058acc513440000, 0x17522c0cc513440000, 0x2b2350cc513440000, 0x16e22e0cc513440000, 0x29631a1c513440000, 0x28a1d664513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 134], checked_leaf (checkRow_sound (codes := [0x170c6c60c513440000, 0x17504c61c513440000, 0xb169624513440000, 0x1a916b21c513440000, 0x2ec2960c513440000, 0x14019c35c513440000, 0x14115c21c513440000, 0x1410ec21c513440000, 0x1450442dc513440000, 0x141a042dc513440000, 0x1a804335c513440000, 0x1682052e4513440000, 0x2ec03a5c513440000, 0x28745664513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 137], checked_leaf (checkRow_sound (codes := [0x14878ca1c513440000, 0xb16560c513440000, 0x1706ec20c513440000, 0x2976521c513440000, 0x2b14c21c513440000, 0x170b9c0cc513440000, 0x17562c21c513440000, 0x14162c21c513440000, 0x141a2981c513440000, 0x2ba2c0cc513440000, 0x1a805835c513440000, 0x16e22c0cc513440000, 0x1aba2c05c513440000, 0x28a1c66c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 138], checked_leaf (checkRow_sound (codes := [0x6d0ec60c513440000, 0x2b10d60c513440000, 0x2d74c21c513440000, 0x29b1d21c513440000, 0x17514c0cc513440000, 0x1450c42cc513440000, 0x1480c4acc513440000, 0x148a058cc513440000, 0x2b06c0cc513440000, 0x2ba052cc513440000, 0x283052ec513440000, 0x2d0ec21c513440000, 0x2870566c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 140], checked_leaf (checkRow_sound (codes := [0x146c6c60c513440000, 0x170acc60c513440000, 0x8b2961c513440000, 0x1a874c21c513440000, 0x2bb2b20c513440000, 0x2e12960c513440000, 0x16e0ec21c513440000, 0x1441ab20c513440000, 0x14518d60c513440000, 0x1751610cc513440000, 0x14530335c513440000, 0x1450c42cc513440000, 0x146a018cc513440000, 0x2e06c0cc513440000, 0x2d2052dc513440000, 0x2e14c60c513440000, 0x2e103a5c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 145], checked_leaf (checkRow_sound (codes := [0x1703ac60c513440000, 0x17505c60c513440000, 0x2b06560c513440000, 0xf03aba0c513440000, 0x2b15c20c513440000, 0x2ec0d60c513440000, 0x148d5c0cc513440000, 0x14522c60c513440000, 0x141a3560c513440000, 0x1762250cc513440000, 0x140a342cc513440000, 0x1461488cc513440000, 0x2b22c0cc513440000, 0x28a2c2cc513440000, 0x2e18874c513440000, 0x2b22c60c513440000, 0x29c2c60c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 146], checked_leaf (checkRow_sound (codes := [0x1ab74c00c513440000, 0x18d0ec60c513440000, 0x17312960c513440000, 0x17074c60c513440000, 0x17113560c513440000, 0x1abacc00c513440000, 0x2bac420c513440000, 0x2bac180c513440000, 0x18d0ec0cc513440000, 0x1ada0c0cc513440000, 0x29a288cc513440000, 0x1731290cc513440000, 0x175a0c0cc513440000, 0x1451282cc513440000, 0x170acc60c513440000, 0x17112e60c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 161], checked_leaf (checkRow_sound (codes := [0x1a974c01c513440000, 0x17074c21c513440000, 0x29ae521c513440000, 0xd14c61c513440000, 0xda1d21c513440000, 0x15ea4421c513440000, 0x19d34c01c513440000, 0x14162c21c513440000, 0x2974421c513440000, 0x2b34181c513440000, 0x2d62c21c513440000, 0x2ba2c21c513440000, 0x2d02c65c513440000, 0x2ec18a5c513440000, 0x28a2c65c513440000, 0x1680e035c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 162], checked_leaf (checkRow_sound (codes := [0x15e04ca1c513440000, 0x188a5ca1c513440000, 0x29b2b21c513440000, 0x28a5c21c513440000, 0xb12e21c513440000, 0x31a5ca1c513440000, 0x1836c21c513440000, 0x29b2b21c513440000, 0x28a5c21c513440000, 0x2b06981c513440000, 0x140a0c75c513440000, 0x1b5a3321c513440000, 0x180a1ca5c513440000, 0x170128c5c513440000, 0x186a1ca5c513440000, 0x14512865c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 168], checked_leaf (checkRow_sound (codes := [0x1710f1a1c513440000, 0x185b8b21c513440000, 0x14e0ee21c513440000, 0x70b8ba1c513440000, 0x6e0ee21c513440000, 0x185b8b21c513440000, 0x1852ee21c513440000, 0x181b8ba1c513440000, 0x181aee21c513440000, 0x1b5a3321c513440000, 0x1ada3321c513440000, 0x1b5a3305c513440000, 0x1850e8c5c513440000, 0x1ada3305c513440000, 0x2d0e8c5c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304, 193], checked_leaf (checkRow_sound (codes := [0x1b07422c513440000, 0x306c436c513440000, 0x2b2cc16c513440000, 0x296c422c513440000, 0x2b2c182c513440000, 0x3325ca2c513440000, 0x1d06322c513440000, 0x29ae322c513440000, 0x2d06322c513440000, 0x2ea0962c513440000, 0x14625ca2c513440000, 0x185a5b22c513440000, 0x146a5c22c513440000, 0x146b8962c513440000, 0x3b8466c513440000, 0x14618466c513440000, 0x140ac466c513440000, 0x146d5b06c513440000, 0x1acc62c513440000, 0x5ae322c513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304], checked_children (n := 0) [row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322], checked_children (n := 1) [row50, row63, row77, row91, row104, row118, row132, row146, row160, row161, row163, row170, row176, row182, row186, row190, row194, row196, row198, row200, row201, row202] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 131], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 138, 133], checked_leaf (checkRow_sound (codes := [0x1886a3a29523440000, 0x1b045ba0d523440000, 0x855c629523440000, 0x284e122b523440000, 0x45622629523440000, 0x140d72a0b523440000, 0x17540c0e9523440000, 0xea80959523440000, 0x146a0d099523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 138], checked_children (n := 0) [row47] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 140, 131], checked_leaf (checkRow_sound (codes := [0x1a9621615523440000, 0x1a9613225523440000, 0x16870d213523440000, 0x16e613225523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 140], checked_children (n := 0) [row45] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162, 133], checked_leaf (checkRow_sound (codes := [0x585ba0a523440000, 0x185a5c60a523440000, 0x18b6121a523440000, 0x19d61a1a523440000, 0x14035ca0a523440000, 0x1b035ca0a523440000, 0x17006d60a523440000, 0x1ad22c0ca523440000, 0x35a408ca523440000, 0x3522c0ca523440000, 0x143a1c22a523440000, 0x1da3505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162, 137], checked_leaf (checkRow_sound (codes := [0x58cba0a523440000, 0x30aa320b523440000, 0x18585d21a523440000, 0x29ae560a523440000, 0x180b5a20b523440000, 0x18895aa0b523440000, 0xe806d60a523440000, 0x35c2c05a523440000, 0x2ea3505a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162, 140], checked_leaf (checkRow_sound (codes := [0x42d9a2a523440000, 0x144acd60a523440000, 0x14570d21a523440000, 0x14435d21a523440000, 0x183a5c22a523440000, 0xc89ab22a523440000, 0xc89a962a523440000, 0x16e1290ca523440000, 0x2c0c1aca523440000, 0x1450c52ca523440000, 0x1858052ea523440000, 0x1450e521a523440000, 0x18580566a523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162, 145], checked_leaf (checkRow_sound (codes := [0x185a59622523440000, 0x30a8b223523440000, 0x29acd622523440000, 0x31a5ba22523440000, 0x1ad20c0ea523440000, 0xdc290e2523440000, 0x185b002ea523440000, 0x14521ca0a523440000, 0x143a1d222523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162], checked_children (n := 0) [row40, row41, row42, row43] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168, 131], checked_leaf (checkRow_sound (codes := [0x29615223523440000, 0x16846b223523440000, 0x1a9611a23523440000, 0x16e211a23523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168, 134], checked_leaf (checkRow_sound (codes := [0x18650ba0b523440000, 0x18294ba0b523440000, 0x6951a0b523440000, 0x185991a0b523440000, 0x3508ba0b523440000, 0x175a8b00b523440000, 0x14608ba0b523440000, 0x1ae832a0b523440000, 0x140533a0b523440000, 0x17096908b523440000, 0x2896908b523440000, 0x170d32a0b523440000, 0x1ae16a10b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168, 146], checked_leaf (checkRow_sound (codes := [0x182a4ba23523440000, 0x52d5223523440000, 0x2d46b223523440000, 0x2aaec20b523440000, 0x182a5ca0b523440000, 0x142aec20b523440000, 0x4056b223523440000, 0x14056960b523440000, 0x350c1a8b523440000, 0x2d12908b523440000, 0x1450c428b523440000, 0x2e08b14b523440000, 0x1850c2363523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168, 148], checked_leaf (checkRow_sound (codes := [0x3350da0b523440000, 0x3454ba0b523440000, 0x1730a1a0b523440000, 0x2b0a520b523440000, 0x290a560b523440000, 0x2c14b08b523440000, 0x2a14b10b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168], checked_children (n := 0) [row35, row36, row37, row38] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 176, 131], checked_leaf (checkRow_sound (codes := [0xe870d215523440000, 0x1ac61d215523440000, 0x2c219a15523440000, 0x2b211625523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 176], checked_children (n := 0) [row33] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194, 137], checked_leaf (checkRow_sound (codes := [0x14321aa0d523440000, 0x14872a60d523440000, 0xc8c1460d523440000, 0x2c21a14d523440000, 0x2a61c14d523440000, 0x18b81a14d523440000, 0xc544074d523440000, 0x15872a20d523440000, 0x31014acd523440000, 0x14521380d523440000, 0x14521460d523440000, 0x14562308d523440000, 0x2b808a8d523440000, 0x1d22308d523440000, 0x2b21414d523440000, 0x2961310d523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194, 140], checked_leaf (checkRow_sound (codes := [0x1b306a60d523440000, 0x173099a0d523440000, 0xf308dc0d523440000, 0xee08d60d523440000, 0xe19a14d523440000, 0x1319914d523440000, 0x32203d4d523440000, 0xc220674d523440000, 0x18b09ca0d523440000, 0x14309d20d523440000, 0x14408d60d523440000, 0x19305c14d523440000, 0x140c1acd523440000, 0x1420c52cd523440000, 0x2a80174d523440000, 0x14306b08d523440000, 0x290c3a8d523440000, 0x14608d60d523440000, 0x2e20274d523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194, 161], checked_leaf (checkRow_sound (codes := [0x14161c215523440000, 0xe835c215523440000, 0x1b320ca15523440000, 0xc8625215523440000, 0x1a8625215523440000, 0x15886b215523440000, 0x16e61c215523440000, 0x14161d215523440000, 0x14420ba15523440000, 0x145c23215523440000, 0x14320c615523440000, 0x145623215523440000, 0x1e82b055523440000, 0x145d00655523440000, 0x3562b055523440000, 0x185780655523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194, 168], checked_leaf (checkRow_sound (codes := [0xb0ac21d523440000, 0x18b08ca1d523440000, 0x430a521d523440000, 0x14108d61d523440000, 0x15005c35d523440000, 0x19105c15d523440000, 0x110c435d523440000, 0x6a80335d523440000, 0x2a20175d523440000, 0x17112909d523440000, 0x1402c529d523440000, 0x2910b09d523440000, 0x1410c429d523440000, 0x17108ba1d523440000, 0x1aa16321d523440000, 0x340ab05d523440000, 0x1808c235d523440000, 0x2e0ab05d523440000, 0x1460c2a5d523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194, 176], checked_leaf (checkRow_sound (codes := [0x60ac2e552b440000, 0xc0ab22552b440000, 0xc0ab22552b440000, 0x310a962552b440000, 0x19114c0e552b440000, 0x102c42e552b440000, 0xa0c42e552b440000, 0x19114c0e552b440000, 0x32c052e552b440000, 0xb06b0a552b440000, 0x1802c32a552b440000, 0x3006b2a552b440000, 0xc10c52a552b440000, 0x130ec22552b440000, 0x1b0ac22552b440000, 0x100ec66552b440000, 0x3610266552b440000, 0x20ec66552b440000, 0x18310266552b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194], checked_children (n := 0) [row27, row28, row29, row30, row31] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324], checked_children (n := 1) [row26, row32, row34, row39, row44, row46, row48] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [row25, row49, row203, row236, row283, row356, row380, row412, row420, row429, row432] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row24, row433, row926, row927, row928, row929, row930, row931] ?_⟩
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
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row19, row23, row932, row940, row946, row960, row962, row970] ?_⟩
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
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row18, row972, row1010] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row1013, row1049] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
