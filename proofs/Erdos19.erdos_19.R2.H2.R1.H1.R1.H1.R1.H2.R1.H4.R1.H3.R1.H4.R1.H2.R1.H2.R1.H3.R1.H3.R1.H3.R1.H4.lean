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
  decide ((583357320076083780 < prefixKey xs) ∧ xs[1]?.getD 0 = 2054)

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
private def row795 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row794 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row795] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row793 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row792 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row791 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row792, row793] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row790 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row789 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row790] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row788 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row787 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row786 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row785 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row786, row787, row788] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row784 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row783 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row784] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row782 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row783, row785, row789] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row781 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row780 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row779 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row780, row781] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row778 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row779] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row777 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row776 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row777] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row775 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row774 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row773 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row772 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row771 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row770 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row771, row772, row773, row774, row775] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row769 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row768 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row767 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row766 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row765 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row766, row767, row768, row769] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row764 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row763 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row762 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row761 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row760 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row761, row762, row763, row764] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row759 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row760, row765, row770, row776] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row758 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row759, row778, row782, row791] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row757 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row756 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row757] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row755 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row756] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row754 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row753 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row752 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row751 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row752, row753] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row750 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row749 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row748 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row749, row750] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row747 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row746 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row745 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row746, row747] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row744 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row743 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row742 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row741 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row740 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row741, row742, row743, row744] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row739 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row738 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row737 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row736 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row735 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row736, row737, row738, row739] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row734 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row733 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row732 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row731 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row730 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row729 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row728 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row727 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row728, row729, row730, row731, row732, row733, row734] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row726 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row725 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row724 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row723 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row724, row725, row726] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row722 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row721 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row720 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row719 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row718 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row719, row720, row721, row722] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row717 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row718, row723, row727, row735, row740, row745, row748, row751, row754] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row716 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row715 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row716] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row714 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row713 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row712 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row711 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row710 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row709 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row708 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row707 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row708, row709, row710, row711, row712, row713, row714] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row706 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row705 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row706] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row704 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row703 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row702 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row701 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row700 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row699 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row698 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row697 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row696 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row695 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row694 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row693 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row692 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row691 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row692, row693, row694, row695, row696, row697, row698, row699, row700, row701, row702, row703, row704] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row690 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row689 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row688 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row687 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row686 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row685 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row686, row687, row688, row689, row690] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row684 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row683 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row682 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row681 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row680 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row679 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row678 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row677 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row678, row679, row680, row681, row682, row683, row684] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row676 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row675 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row674 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row673 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row672 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row671 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row670 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row669 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row668 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row669, row670, row671, row672, row673, row674, row675, row676] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row667 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row666 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row665 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row664 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row665, row666, row667] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row663 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row664, row668, row677, row685, row691, row705, row707, row715] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row662 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row661 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row660 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 3) [row661, row662] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row659 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row658 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row657 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row656 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row655 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row654 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row653 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row652 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row651 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row650 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row649 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 261, 131], checked_leaf (checkRow_sound (codes := [0x29a1070c89b440000, 0x18544312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row648 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 261], checked_children (n := 0) [row649] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row647 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 265, 131], checked_leaf (checkRow_sound (codes := [0x1a156500b89b440000, 0x18dc2981389b440000, 0x1615b102389b440000, 0x141a10b0b89b440000, 0x185a4111389b440000, 0x16958380d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row646 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 265, 133], checked_leaf (checkRow_sound (codes := [0x1853690a389b440000, 0x1453080a389b440000, 0x1052680a389b440000, 0x18544510b89b440000, 0x12828522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row645 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 265], checked_children (n := 0) [row646, row647] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row644 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266, 131], checked_leaf (checkRow_sound (codes := [0x1a8b4b0a191b440000, 0x1480ab0a191b440000, 0x170a816a191b440000, 0xa8a2161191b440000, 0x16842322989b440000, 0x1ac09916189b440000, 0xe91ae11189b440000, 0x150a202d191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row643 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266, 133], checked_leaf (checkRow_sound (codes := [0x16c12b08989b440000, 0x16c12b08989b440000, 0x150b460991b440000, 0xa8a2260991b440000, 0x151508c991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row642 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266, 137], checked_leaf (checkRow_sound (codes := [0x160d0a15989b440000, 0x14812a15989b440000, 0x12e0a915989b440000, 0x1a9020b9989b440000, 0x16e1a981989b440000, 0x16e1a981989b440000, 0x2d1a421989b440000, 0x16842521989b440000, 0x1ad1a221989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row641 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266, 261], checked_leaf (checkRow_sound (codes := [0x536902b8a189b440000, 0x636912b0a189b440000, 0x42110ac62991b440000, 0x4288a2262991b440000, 0x23511408e991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row640 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266], checked_children (n := 0) [row641, row642, row643, row644] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row639 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268, 131], checked_leaf (checkRow_sound (codes := [0x1ad14b81189b440000, 0x16294314989b440000, 0x162d8b02189b440000, 0x3294460989b440000, 0x2a14470989b440000, 0x1ae0ab10989b440000, 0x1adc9810989b440000, 0x1aaa2b80989b440000, 0x2a9408c989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row638 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268, 133], checked_leaf (checkRow_sound (codes := [0x16800b8a189b440000, 0x1458430a189b440000, 0x1053430a189b440000, 0x1858406a189b440000, 0x2a14172189b440000, 0x145a9912189b440000, 0x182a1912989b440000, 0xc6d4a12989b440000, 0x12842b22189b440000, 0x1685002e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row637 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268, 137], checked_leaf (checkRow_sound (codes := [0x14600a95989b440000, 0x16294115989b440000, 0x162d8c01989b440000, 0x2c54181989b440000, 0x1a850035989b440000, 0x16800c89989b440000, 0x14584409989b440000, 0x16e90809989b440000, 0x1a884089989b440000, 0x145081b1989b440000, 0x1adc8111989b440000, 0x1aaa2981989b440000, 0x12842c21989b440000, 0x28a42b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row636 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268, 138], checked_leaf (checkRow_sound (codes := [0xe2c4416989b440000, 0xc0501aa991b440000, 0x1405a10a991b440000, 0x1c0688a995b440000, 0x1d0a82a991b440000, 0x28a5c82989b440000, 0x3045a82995b440000, 0x16846262991b440000, 0x14587382989b440000, 0x2ab1162991b440000, 0xc2a8182995b440000, 0x14282982989b440000, 0x16811422989b440000, 0x1a0688a995b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row635 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268, 259], checked_leaf (checkRow_sound (codes := [0x19ad14b81189b440000, 0x536684315189b440000, 0x15a2b4b02189b440000, 0x6222a4562189b440000, 0x1b8500c71189b440000, 0x6375033b1189b440000, 0x438521d11189b440000, 0x537235302191b440000, 0x6332a450e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row634 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268], checked_children (n := 0) [row635, row636, row637, row638, row639] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row633 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 131], checked_leaf (checkRow_sound (codes := [0x1615a302989b440000, 0x1615b302189b440000, 0x3152860c89b440000, 0xda1470d89b440000, 0x185d6b21489b440000, 0x16844322c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row632 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 133], checked_leaf (checkRow_sound (codes := [0xc53680a189b440000, 0x12836b0a189b440000, 0x53606a189b440000, 0x25a5460d89b440000, 0x181b5322589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row631 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 137], checked_leaf (checkRow_sound (codes := [0x1615a501989b440000, 0x1615b401989b440000, 0x144a8181989b440000, 0x18536c09989b440000, 0x17032509989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row630 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 138], checked_leaf (checkRow_sound (codes := [0x1a8b5c08991b440000, 0x300ac68991b440000, 0x15e16508991b440000, 0x16e19c80989b440000, 0x150b160c91b440000, 0x2d32b08c89b440000, 0xa8a0a60c91b440000, 0x16e09d10989b440000, 0x1d82a10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row629 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 140], checked_leaf (checkRow_sound (codes := [0x1ad15a80989b440000, 0x162d9c00989b440000, 0x3294160c89b440000, 0x2c54380989b440000, 0x2daa308991b440000, 0x16801c88989b440000, 0x17091d08989b440000, 0x3584068c89b440000, 0x18502270989b440000, 0x145a9c10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row628 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 266], checked_leaf (checkRow_sound (codes := [0x438db5a00c89b440000, 0x634db0260c89b440000, 0x4341b4340c91b440000, 0x4b45cc108c89b440000, 0x5341d0508c89b440000, 0x622d32b08c89b440000, 0x4aa8a0a60c91b440000, 0x4351d5a00c91b440000, 0x421a22d08c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row627 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273, 268], checked_leaf (checkRow_sound (codes := [0x45aab5900c89b440000, 0x434639a14c89b440000, 0x622d84260c89b440000, 0x422da4340c91b440000, 0x422da8b08c91b440000, 0x43b5b5808c89b440000, 0x437039d08c89b440000, 0x523584068c89b440000, 0x4c2ab5160c91b440000, 0x43b541aa0c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row626 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273], checked_children (n := 0) [row627, row628, row629, row630, row631, row632, row633] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row625 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 131], checked_leaf (checkRow_sound (codes := [0xe9b8581189b440000, 0x16153302989b440000, 0x2950462989b440000, 0x185a1911189b440000, 0xc4b8222189b440000, 0x16943382989b440000, 0x18555022191b440000, 0x1b82ae189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row624 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 133], checked_leaf (checkRow_sound (codes := [0x1453030a189b440000, 0x1053430a189b440000, 0x1053406a189b440000, 0x18541d10989b440000, 0xc4b6214989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row623 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 137], checked_leaf (checkRow_sound (codes := [0x169b8281989b440000, 0x16153501989b440000, 0x1ca8580989b440000, 0x14530409989b440000, 0x14430509989b440000, 0x1a830089989b440000, 0x185a0a11989b440000, 0x16943581989b440000, 0x28342b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row622 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 138], checked_leaf (checkRow_sound (codes := [0x14809d08c91b440000, 0x28a8868c91b440000, 0x15e14d08c91b440000, 0xe916c08c89b440000, 0x16900468c89b440000, 0x2a0b320c91b440000, 0x1d36508c89b440000, 0xd1172a0c91b440000, 0x150a022cc91b440000, 0x2a14328c91b440000, 0x1aa2908c91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row621 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 140], checked_leaf (checkRow_sound (codes := [0x16281914d89b440000, 0x16299d00989b440000, 0x2a82560989b440000, 0x2c42b80989b440000, 0x2da9c08991b440000, 0x14581c08989b440000, 0x14481d08989b440000, 0x18580468989b440000, 0x1a880388989b440000, 0x1850ea10989b440000, 0xc6d5510989b440000, 0x1aa15e80989b440000, 0x2a8058c989b440000, 0x28a13b0989b440000, 0x28b1310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row620 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 145], checked_leaf (checkRow_sound (codes := [0x16151d03189b440000, 0x2950562189b440000, 0x1ca8182989b440000, 0x19aac22c89b440000, 0x17031d08c89b440000, 0x534468c89b440000, 0x28b032a189b440000, 0x16841d22189b440000, 0x18b8236189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row619 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 261], checked_leaf (checkRow_sound (codes := [0x53453030a189b440000, 0x43053430a189b440000, 0x43053406a189b440000, 0x4381a1a12989b440000, 0x22c636216189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row618 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274, 265], checked_leaf (checkRow_sound (codes := [0x4369b8281989b440000, 0x436153501989b440000, 0x522c28581989b440000, 0x534530409989b440000, 0x434430509989b440000, 0x53a830089989b440000, 0x4b85a0a11989b440000, 0x436943581989b440000, 0x2228342b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row617 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274], checked_children (n := 0) [row618, row619, row620, row621, row622, row623, row624, row625] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row616 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x18ab2b00c89b440000, 0x2ea0b81189b440000, 0x14accd02489b440000, 0xad4162489b440000, 0x2d08470989b440000, 0x186a9d22489b440000, 0x1aab5810989b440000, 0xc5c4222489b440000, 0x14529822489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row615 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 133], checked_leaf (checkRow_sound (codes := [0xc1b080ac89b440000, 0x1418430ac89b440000, 0x1413030ac89b440000, 0x1418290ac89b440000, 0x2d2ac60c89b440000, 0x185a9d22189b440000, 0x35d8a12989b440000, 0xc5b0a14c89b440000, 0x16942323489b440000, 0x1b022ec89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row614 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 137], checked_leaf (checkRow_sound (codes := [0x18ab2901c89b440000, 0x2ea0a81989b440000, 0x14accc02c89b440000, 0x14540981c89b440000, 0x3154421c89b440000, 0x181b0d09c89b440000, 0x14184509c89b440000, 0x14130509c89b440000, 0x1aab4111989b440000, 0x16942621c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row613 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x145d5c08991b440000, 0x14055c08991b440000, 0x18054468991b440000, 0x1a8b2b08991b440000, 0x1a808388991b440000, 0x16815c88989b440000, 0x16895c08989b440000, 0x1056560991b440000, 0x2d95c08989b440000, 0x8512a60991b440000, 0x1684f510989b440000, 0xe8d7210989b440000, 0x150a058c991b440000, 0x1d19510989b440000, 0x3515310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row612 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0x19595900c89b440000, 0x14159a0c89b440000, 0x15666c00c89b440000, 0x34a0a60c89b440000, 0x2aa0b80c89b440000, 0x32a2320c89b440000, 0x142819a0c89b440000, 0xc584508c89b440000, 0x14421d08c89b440000, 0x14181d08c89b440000, 0x2ca0868c89b440000, 0x155d4160c89b440000, 0xee508a0c89b440000, 0x1814eca0c89b440000, 0xe8856a0c89b440000, 0x16e51820c89b440000, 0x289502cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row611 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 145], checked_leaf (checkRow_sound (codes := [0x18ab5c00c89b440000, 0x14acec00c89b440000, 0xad4460c89b440000, 0x14540b80c89b440000, 0x14550322189b440000, 0xc1b0508c89b440000, 0x169d1808c89b440000, 0x14182d08c89b440000, 0x288432ac89b440000, 0x2d28c62c89b440000, 0x186a9c22c89b440000, 0x185a9c22989b440000, 0x1b521a22c89b440000, 0x18a4232c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row610 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0x1ae05a82989b440000, 0x14a7ac00c89b440000, 0xaa2c60c89b440000, 0x1d42980c89b440000, 0x1d56522189b440000, 0x14181d08c89b440000, 0x14181d08c89b440000, 0x14180568c89b440000, 0x14095828c89b440000, 0x1aaac112989b440000, 0xc5c1420c89b440000, 0xc5b1114c89b440000, 0x1454c420c89b440000, 0x158a1030c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row609 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 259], checked_leaf (checkRow_sound (codes := [0x458ab2b00c89b440000, 0x422dc0b81189b440000, 0x154ad0b02c89b440000, 0x658a82d60c89b440000, 0x2a0d08470d89b440000, 0x1986b5e21489b440000, 0x162eb4e11189b440000, 0x56c684521489b440000, 0x594635821489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row608 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276, 265], checked_leaf (checkRow_sound (codes := [0x458ab2901c89b440000, 0x422ea0a81989b440000, 0x154accc02c89b440000, 0x554540981c89b440000, 0x443154421c89b440000, 0x1d81b0d09c89b440000, 0x534184509c89b440000, 0x434130509c89b440000, 0x45aab4111989b440000, 0x456942621c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row607 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276], checked_children (n := 0) [row608, row609, row610, row611, row612, row613, row614, row615, row616] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row606 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 131], checked_leaf (checkRow_sound (codes := [0x1a156b00c89b440000, 0x16158b02c89b440000, 0x141a16b0b89b440000, 0x144b9522389b440000, 0x16958580b89b440000, 0x18546822291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row605 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 133], checked_leaf (checkRow_sound (codes := [0x1853480a389b440000, 0x1052450a389b440000, 0x181b5522389b440000, 0x12828522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row604 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 137], checked_leaf (checkRow_sound (codes := [0x1a156901c89b440000, 0x16158d01c89b440000, 0x342a821c89b440000, 0x18434d09c89b440000, 0x16e30809c89b440000, 0x30348a9c89b440000, 0x185a5421d89b440000, 0x16958182b89b440000, 0x12828422b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row603 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 138], checked_leaf (checkRow_sound (codes := [0x1a8a6c08b91b440000, 0x3101588b91b440000, 0x16c15908c89b440000, 0x1ad02328c89b440000, 0x2d32c08b89b440000, 0x16841d20c89b440000, 0x16e08d10b89b440000, 0x3522a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row602 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 140], checked_leaf (checkRow_sound (codes := [0x1ad06a80b89b440000, 0x162c5d00c89b440000, 0x2c58320c89b440000, 0x2daa108b91b440000, 0x1b506888b89b440000, 0x16e85808c89b440000, 0x28c43a8c89b440000, 0x1b50a910b89b440000, 0x145a8c10b89b440000, 0x1aaa1980d89b440000, 0x12841c20d89b440000, 0x28b0a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row601 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 145], checked_leaf (checkRow_sound (codes := [0x16159d00c89b440000, 0x16159d00c89b440000, 0x141aa022389b440000, 0x18534408b89b440000, 0x17031d08c89b440000, 0x28b082a389b440000, 0x185d6a22389b440000, 0x181b5422b89b440000, 0x16844522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row600 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 146], checked_leaf (checkRow_sound (codes := [0x16159d00c89b440000, 0x19aad22489b440000, 0x14421d08c89b440000, 0x17022888b89b440000, 0x28b0428b89b440000, 0x16943580b89b440000, 0x18554420a91b440000, 0x2836210b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row599 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 148], checked_leaf (checkRow_sound (codes := [0x18ab5902489b440000, 0x14ac6c02389b440000, 0x3154322489b440000, 0x14550420b89b440000, 0x181a450a389b440000, 0x14121d0a489b440000, 0x1408682a389b440000, 0x186aac22389b440000, 0x185aac20b89b440000, 0x16941e22489b440000, 0x14528422389b440000, 0x14052d22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row598 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 266], checked_leaf (checkRow_sound (codes := [0x2da8a6c08b91b440000, 0x523101588b91b440000, 0x4d6c15908c89b440000, 0x6bad02328c89b440000, 0x622d32c08b89b440000, 0x456841d20c89b440000, 0x296e08d10b89b440000, 0x223522a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row597 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 268], checked_leaf (checkRow_sound (codes := [0x19ad06a80b89b440000, 0x1562c5d00c89b440000, 0x442c58320c89b440000, 0x182daa108b91b440000, 0x19b506888b89b440000, 0x1b6e85808c89b440000, 0x4228c43a8c89b440000, 0x29b50a910b89b440000, 0x1b45a8c10b89b440000, 0x45aaa1980d89b440000, 0x452841c20d89b440000, 0x2228b0a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row596 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 274], checked_leaf (checkRow_sound (codes := [0x436159d00c89b440000, 0x6581aad22389b440000, 0x434421d08c89b440000, 0x437022888b89b440000, 0x6a28b0428b89b440000, 0x436943580b89b440000, 0x578554420a91b440000, 0x222836210b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row595 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289, 276], checked_leaf (checkRow_sound (codes := [0x158a06ca2389b440000, 0x154ac6c02389b440000, 0x543150522389b440000, 0x554550420b89b440000, 0x1981a450a389b440000, 0x1969c680a389b440000, 0x69408682a389b440000, 0x1d86aac22389b440000, 0x2d85aac20b89b440000, 0x456942e22389b440000, 0x2b4528422389b440000, 0x154052d22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row594 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289], checked_children (n := 0) [row595, row596, row597, row598, row599, row600, row601, row602, row603, row604, row605, row606] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row593 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290, 137], checked_leaf (checkRow_sound (codes := [0xe5a42a0c89b440000, 0x1842ad21c89b440000, 0x14524409c89b440000, 0x1a824089c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row592 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290, 138], checked_leaf (checkRow_sound (codes := [0x14815c08a91b440000, 0x18814468a91b440000, 0x1a900388a91b440000, 0x16c15908c89b440000, 0x151a160a91b440000, 0x1ad00328c89b440000, 0x2d95908c89b440000, 0xf11aa10d89b440000, 0x150a042ca91b440000, 0x151418ca91b440000, 0x2d21310a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row591 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290, 145], checked_leaf (checkRow_sound (codes := [0xd54162489b440000, 0x141a8322489b440000, 0x18522c08c89b440000, 0x28a432a489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row590 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290, 146], checked_leaf (checkRow_sound (codes := [0xe5a0aa0c89b440000, 0x29a2260c89b440000, 0x18529ca0c89b440000, 0x14521c08c89b440000, 0x18520468c89b440000, 0x1a820388c89b440000, 0x17081828c89b440000, 0xf416a20c89b440000, 0xec011a0c89b440000, 0x31a028cc89b440000, 0x2835310c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row589 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290, 148], checked_leaf (checkRow_sound (codes := [0x2d05aa0c89b440000, 0x2aa2160c89b440000, 0x18156b22489b440000, 0x14541c20c89b440000, 0x1462190a489b440000, 0x14114d0a489b440000, 0x1403582a489b440000, 0xf036a22489b440000, 0xe815420c89b440000, 0x145a540cc89b440000, 0x14056b22489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row588 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290], checked_children (n := 0) [row589, row590, row591, row592, row593] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row587 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 131], checked_leaf (checkRow_sound (codes := [0x6d1a981389b440000, 0x1aea4181389b440000, 0xd086b0b89b440000, 0x25cb522389b440000, 0x25c4222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row586 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 133], checked_leaf (checkRow_sound (codes := [0x29b480a389b440000, 0x298450a389b440000, 0xdab522389b440000, 0x25b0a14b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row585 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 137], checked_leaf (checkRow_sound (codes := [0x6d1aa80b89b440000, 0x1aea4280b89b440000, 0x2544580b89b440000, 0xd58580b89b440000, 0xd14488b89b440000, 0xdb0408b89b440000, 0x14584088b89b440000, 0x2e14294b89b440000, 0x5c4294b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row584 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 138], checked_leaf (checkRow_sound (codes := [0x1ada4408b91b440000, 0x6d404a8b91b440000, 0x185108a8b91b440000, 0xd0a888b91b440000, 0x2594108b89b440000, 0x35a0188b89b440000, 0x14512028b89b440000, 0x1aca2108b89b440000, 0x2eb0220b89b440000, 0x17058d10b89b440000, 0x148d7210b89b440000, 0x145a1030b89b440000, 0x2c15110b89b440000, 0x1116a10b91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row583 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 140], checked_leaf (checkRow_sound (codes := [0x5d4188b95b440000, 0x2941a8b91b440000, 0x2036888b95b440000, 0x2856828b91b440000, 0x2d52908b91b440000, 0x2da4408b89b440000, 0x18034588b89b440000, 0x436888b89b440000, 0x15a8180b95b440000, 0x2d54c10b89b440000, 0x36a5510b89b440000, 0x1036888b95b440000, 0x585510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row582 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 145], checked_leaf (checkRow_sound (codes := [0x6e18aa2389b440000, 0x2154580b89b440000, 0xd52d22389b440000, 0x29b4408b89b440000, 0x58452a389b440000, 0x2ddaa22389b440000, 0xdab422b89b440000, 0x5c4236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row581 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 146], checked_leaf (checkRow_sound (codes := [0x14ea2a80b89b440000, 0x2542980b89b440000, 0xd56522389b440000, 0x2982c08b89b440000, 0x196888b89b440000, 0x14680428b89b440000, 0x25c1420b89b440000, 0x25b1114b89b440000, 0x6a11b0b89b440000, 0x144a1030b89b440000, 0x1b1510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row580 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 148], checked_leaf (checkRow_sound (codes := [0x168d4a80b89b440000, 0x156a3180b89b440000, 0x2a22982389b440000, 0x2ac2980b89b440000, 0x2a96c20b89b440000, 0xd8450a389b440000, 0xc2350a389b440000, 0x1403602a389b440000, 0x2ed2a22389b440000, 0x2d5ac20b89b440000, 0x2e21422389b440000, 0x2d85116389b440000, 0x14521032389b440000, 0x18695522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row579 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 161], checked_leaf (checkRow_sound (codes := [0x76b4a02389b440000, 0x2154522389b440000, 0xd56522389b440000, 0x1662680a389b440000, 0x1690750a389b440000, 0x1440682a389b440000, 0x18522a22389b440000, 0x16628d02389b440000, 0x18daa822389b440000, 0x16ec2222389b440000, 0x17442d06389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row578 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 259], checked_leaf (checkRow_sound (codes := [0x166d1a981389b440000, 0x47aea4181389b440000, 0x260d086b0b89b440000, 0x1625cb522389b440000, 0x2625c4222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row577 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 261], checked_leaf (checkRow_sound (codes := [0x1629b480a389b440000, 0x52298450a389b440000, 0x260dab522389b440000, 0x2625b0a14b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row576 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 273], checked_leaf (checkRow_sound (codes := [0x166e18aa2389b440000, 0x142154580b89b440000, 0x640d52d22389b440000, 0x1629b4408b89b440000, 0x56058452a389b440000, 0x162ddaa22389b440000, 0x260dab422b89b440000, 0x2605c4236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row575 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 274], checked_leaf (checkRow_sound (codes := [0x434ea2a80b89b440000, 0x542542980b89b440000, 0x640d56522389b440000, 0x522982c08b89b440000, 0x620196888b89b440000, 0x574680428b89b440000, 0x2625c1420b89b440000, 0x2625b1114b89b440000, 0x2606a11b0b89b440000, 0x2744a1030b89b440000, 0x2201b1510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row574 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296, 276], checked_leaf (checkRow_sound (codes := [0x1768d4a80b89b440000, 0x4556a3180b89b440000, 0x542a22982389b440000, 0x142ac2980b89b440000, 0x642a96c20b89b440000, 0x160d8450a389b440000, 0x520c2350a389b440000, 0x47403602a389b440000, 0x162ed2a22389b440000, 0x262d5ac20b89b440000, 0x262e21422389b440000, 0x262d85116389b440000, 0x274521032389b440000, 0x178695522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row573 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296], checked_children (n := 0) [row574, row575, row576, row577, row578, row579, row580, row581, row582, row583, row584, row585, row586, row587] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row572 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 131], checked_leaf (checkRow_sound (codes := [0x18ab4b02489b440000, 0x172a0962489b440000, 0x1ad29902489b440000, 0x2d29822489b440000, 0x1aa14d0e489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row571 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 133], checked_leaf (checkRow_sound (codes := [0xdac10a489b440000, 0x1481486a489b440000, 0x14142b22489b440000, 0x1414282e489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row570 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 137], checked_leaf (checkRow_sound (codes := [0x18ab4c01c89b440000, 0x35409a1c89b440000, 0x1a942d21c89b440000, 0xdac408c89b440000, 0x170073a8c89b440000, 0x1ad29c00c89b440000, 0x1a9aa821c89b440000, 0x18554d21c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row569 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 138], checked_leaf (checkRow_sound (codes := [0x6aa2c60c89b440000, 0x3540ba0c89b440000, 0x14e433a0c89b440000, 0xda2c08c89b440000, 0xe8a0528c89b440000, 0x1a9a1d08c89b440000, 0x2aa2c20c89b440000, 0xd56c0cc89b440000, 0x18556b20c89b440000, 0xc6d51a0c89b440000, 0x1d53a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row568 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 140], checked_leaf (checkRow_sound (codes := [0x170c5aa0c89b440000, 0x15614c60c89b440000, 0x1aac0ba0c89b440000, 0x1aa16b20c89b440000, 0x2ac19a0c89b440000, 0x175a5808c89b440000, 0x2d20468c89b440000, 0x1a836b08c89b440000, 0x17155c00c89b440000, 0x1ad55820c89b440000, 0x1463540cc89b440000, 0x142a042cc89b440000, 0x186353a0c89b440000, 0x1ae053a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row567 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 145], checked_leaf (checkRow_sound (codes := [0x14e19aa0c89b440000, 0x172a0c60c89b440000, 0x3540ba0c89b440000, 0x29583a0c89b440000, 0x141b5c08c89b440000, 0x1a8a0c68c89b440000, 0x1b5a0b08c89b440000, 0x182a1ca0c89b440000, 0xc6d4aa0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row566 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 146], checked_leaf (checkRow_sound (codes := [0x1ad74a00c89b440000, 0x18dc2a60c89b440000, 0xee431a0c89b440000, 0x1a941ea0c89b440000, 0x29a1c08c89b440000, 0x29a0468c89b440000, 0x1a916b08c89b440000, 0x185a1828c89b440000, 0x14e55c00c89b440000, 0x2d4c420c89b440000, 0x148d540cc89b440000, 0x181d53a0c89b440000, 0xe8d5520c89b440000, 0x1a9c13a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row565 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 148], checked_leaf (checkRow_sound (codes := [0x19074ca0c89b440000, 0x15506c60c89b440000, 0x2a1b1a0c89b440000, 0x172c19a0c89b440000, 0x2aa1d20c89b440000, 0x2d60c08c89b440000, 0x140a4468c89b440000, 0x1ad05d08c89b440000, 0x1aa0cca0c89b440000, 0x354c1a0c89b440000, 0x2aa6c0cc89b440000, 0xc6a56a0c89b440000, 0x6a53a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row564 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 161], checked_leaf (checkRow_sound (codes := [0x1ad34a01c89b440000, 0x1a954521c89b440000, 0xd54521c89b440000, 0xda0c09c89b440000, 0x14614829c89b440000, 0x16e14909c89b440000, 0x1ad28c01c89b440000, 0x1a9aa821c89b440000, 0x2d28421c89b440000, 0x16ec2a21c89b440000, 0x169c0a15c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row563 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x172231a1c89b440000, 0x14ac2e21c89b440000, 0x6ac2e21c89b440000, 0x14504529c89b440000, 0x14520529c89b440000, 0x146a5521c89b440000, 0x14635521c89b440000, 0x36a1035c89b440000, 0x36a10a5c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row562 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 259], checked_leaf (checkRow_sound (codes := [0x198eb4b01489b440000, 0x1976a0961489b440001, 0x29ad29903489b440000, 0x698521d21489b440000, 0x69461482d489b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row561 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 261], checked_leaf (checkRow_sound (codes := [0x583534308c89b440000, 0x69a806868c89b440000, 0x1585433a0c89b440000, 0x45a854d0cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row560 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304, 265], checked_leaf (checkRow_sound (codes := [0x158ab4c01c89b440000, 0x4435409a1c89b440000, 0x45a942d21c89b440000, 0x1a0dac408c89b440000, 0x5970073a8c89b440000, 0x2bad29c00c89b440000, 0x29a9aa821c89b440000, 0x458554d21c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row559 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304], checked_children (n := 0) [row560, row561, row562, row563, row564, row565, row566, row567, row568, row569, row570, row571, row572] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row558 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 131], checked_leaf (checkRow_sound (codes := [0x14116c10a89b440000, 0x2916b10a89b440000, 0x1a915d10a89b440000, 0xdb1c14a89b440000, 0xe913514a89b440000, 0x181b23a0a89b440000, 0x141b18a0a89b440000, 0x281a92e289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row557 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 133], checked_leaf (checkRow_sound (codes := [0x16004474a89b440000, 0x1ae018b0a89b440000, 0xeb9912a89b440000, 0xec021a0a89b440000, 0x10536b22289b440000, 0x2c021aca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 137], checked_leaf (checkRow_sound (codes := [0x2916911a89b440000, 0xeba911a89b440000, 0x181b21a1a89b440000, 0x10536c21a89b440000, 0x14520d11a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 138], checked_leaf (checkRow_sound (codes := [0x14802570a89b440000, 0x16801d30a89b440000, 0x16e0cd10a89b440000, 0xe90b414a91b440000, 0x281ac2ca89b440000, 0x2e0298ca89b440000, 0x2d02b30a89b440000, 0x1d82910a89b440000, 0x3522b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 140], checked_leaf (checkRow_sound (codes := [0x2d02170a89b440000, 0x145019b0a89b440000, 0x145acc10a89b440000, 0x2dcf110a89b440000, 0xc6b8d10a89b440000, 0x145ce980a89b440000, 0x105b5c20a89b440000, 0x55818ca95b440000, 0x5b042ca89b440000, 0x28a43b0a89b440000, 0x28b0b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x17006570a89b440000, 0x16e05d10a89b440000, 0xe8204b0a89b440000, 0x184a5c22a89b440000, 0x1d82910a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 146], checked_leaf (checkRow_sound (codes := [0x25acc14a89b440000, 0xec12e14a89b440000, 0xe902c22289b440000, 0x106acca0a89b440000, 0x144ac420a89b440000, 0x2818d2e289b440000, 0x14522b10a89b440000, 0x1d82d10a89b440000, 0x2d02332a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x140a2170a89b440000, 0x1a8ae910a89b440000, 0x1680c430a89b440000, 0x35ce910a89b440000, 0xe8d2914a89b440000, 0xe816420a89b440000, 0x141b1d22289b440000, 0x1452c422289b440000, 0x2810caca89b440000, 0x1d18d10a89b440000, 0x3514b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 161], checked_leaf (checkRow_sound (codes := [0x291a911a89b440000, 0x1a916911a89b440000, 0x16900431a89b440000, 0x181b31a1a89b440000, 0x10536c21a89b440000, 0x144a4421a89b440000, 0x2d02531a89b440000, 0x3522911a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 162], checked_leaf (checkRow_sound (codes := [0xec07522289b440000, 0xe902c22289b440000, 0x1691a90e289b440000, 0x16822c22289b440000, 0x2d02b32289b440000, 0x1d82d06289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 168], checked_leaf (checkRow_sound (codes := [0x148b7111a89b440000, 0x148b7111a89b440000, 0x14814431a89b440000, 0x1489a915a89b440000, 0x14816421a89b440000, 0x16907511a89b440000, 0x2c14911a89b440000, 0x2812d31a89b440000, 0x2c17405a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x352cca2289b440000, 0x29b5c22289b440000, 0x2d2c422289b440000, 0x2d18c2e289b440000, 0x29a342e289b440000, 0x185b8b22289b440000, 0xf0b89a2289b440000, 0xf5a3522289b440000, 0xf5a3506289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 266], checked_leaf (checkRow_sound (codes := [0x234802570a89b440000, 0x296801d30a89b440000, 0x296e0cd10a89b440000, 0x52e90b414a91b440000, 0x2a281ac2ca89b440000, 0x2a2e0298ca89b440000, 0x2a2d02b30a89b440000, 0x261d82910a89b440000, 0x223522b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 268], checked_leaf (checkRow_sound (codes := [0x2a2d02170a89b440000, 0x2945019b0a89b440000, 0x1b45acc10a89b440000, 0x2a2dcf110a89b440000, 0x22c6b8d10a89b440000, 0x2d45ce980a89b440000, 0x2d05b5c20a89b440000, 0x4a055818ca95b440000, 0x2a05b042ca89b440000, 0x2228a43b0a89b440000, 0x2228b0b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 274], checked_leaf (checkRow_sound (codes := [0x2c25acc14a89b440000, 0x22ec12e14a89b440000, 0x26e902c22289b440000, 0x2d06acca0a89b440000, 0x2b44ac420a89b440000, 0x282818d2e289b440000, 0x234522b10a89b440000, 0x221d82d10a89b440000, 0x2a2d02332a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 276], checked_leaf (checkRow_sound (codes := [0x2b40a2170a89b440000, 0x29a8ae910a89b440000, 0x2b680c430a89b440000, 0x2c35ce910a89b440000, 0x26e8d2914a89b440000, 0x26e816420a89b440000, 0x2d41b1d22289b440000, 0x2b452c422289b440000, 0x222810caca89b440000, 0x221d18d10a89b440000, 0x223514b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 296], checked_leaf (checkRow_sound (codes := [0x2748b7111a89b440000, 0x2748b7111a89b440000, 0x274814431a89b440000, 0x27489a915a89b440000, 0x274816421a89b440000, 0x236907511a89b440000, 0x262c14911a89b440000, 0x262812d31a89b440000, 0x262c17405a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321, 304], checked_leaf (checkRow_sound (codes := [0x2c352cca2289b440000, 0x2c29b5c22289b440000, 0x2a2d2c422289b440000, 0x2a2d18c2e289b440000, 0x2a29a342e289b440000, 0x2985b8b22289b440000, 0x26f0b89a2289b440000, 0x26f5a3522289b440000, 0x26f5a3506289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321], checked_children (n := 0) [row541, row542, row543, row544, row545, row546, row547, row548, row549, row550, row551, row552, row553, row554, row555, row556, row557, row558] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 131], checked_leaf (checkRow_sound (codes := [0x1711ab80a89b440000, 0x171d4380a89b440000, 0x161d8b02289b440000, 0x3194460a89b440000, 0x16022962289b440000, 0x1a822b22289b440000, 0x1aca1d22289b440000, 0x18db5810a89b440000, 0xe806836289b440000, 0x169c1d80a89b440000, 0x18535022291b440000, 0x128a082e289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 133], checked_leaf (checkRow_sound (codes := [0x16022c60a89b440000, 0x1ae01ca0a89b440000, 0x18521d10a89b440000, 0xee008b0a89b440000, 0x12822b22289b440000, 0x2c108aca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 137], checked_leaf (checkRow_sound (codes := [0x1711a981a89b440000, 0x171d4181a89b440000, 0x161d8c01a89b440000, 0x144a0981a89b440000, 0x2c30621a89b440000, 0x16822521a89b440000, 0x18db4111a89b440000, 0x169c1982a89b440000, 0x12822c21a89b440000, 0x2d14831a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 138], checked_leaf (checkRow_sound (codes := [0x35c5d80a89b440000, 0xdc1d80a89b440000, 0x1a5a0c60a89b440000, 0x144a0b80a89b440000, 0x181b5380a91b440000, 0x16014c60a89b440000, 0x1a815c20a89b440000, 0x174acc00a89b440000, 0xf1a2e10a89b440000, 0x128a042ca89b440000, 0x2e1418ca89b440000, 0x2d14330a89b440000, 0x15e82910a89b440000, 0x1ae22b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 140], checked_leaf (checkRow_sound (codes := [0x170d5980a89b440000, 0x2e15980a89b440000, 0x166c5c00a89b440000, 0x34a2160a89b440000, 0x2ca0b80a89b440000, 0x2c83320a89b440000, 0x144819a0a89b440000, 0x14016170a89b440000, 0x1ad15980a89b440000, 0x145acc10a89b440000, 0x1850e910a89b440000, 0xf0c6a10a95b440000, 0x1ad15980a89b440000, 0x12815c20a89b440000, 0x2ca018ca89b440000, 0x1688042ca89b440000, 0x3520394a89b440000, 0x2886b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 145], checked_leaf (checkRow_sound (codes := [0x16919d80a89b440000, 0x161d9c00a89b440000, 0x3194162289b440000, 0x144a0b80a89b440000, 0x141b0322289b440000, 0x16020c62a89b440000, 0x16ec1d22289b440000, 0x16901c22a89b440000, 0x16821d22289b440000, 0x19d04036289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 146], checked_leaf (checkRow_sound (codes := [0x169c1d80a89b440000, 0x16199d00a89b440000, 0x2982560a89b440000, 0x1ca2980a89b440000, 0x19b6522289b440000, 0x1850cd10a89b440000, 0xe8c0530a89b440000, 0xee001b0a89b440000, 0x16919d80a89b440000, 0x185a8420a91b440000, 0x1680452e289b440000, 0x2d04332a89b440000, 0x1d80530a89b440000, 0x15d004a6289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 148], checked_leaf (checkRow_sound (codes := [0x18d95902289b440000, 0x1adc1980a89b440000, 0x14e66c02289b440000, 0xea0c62289b440000, 0x14504b82289b440000, 0x31a2322289b440000, 0x14581c20a89b440000, 0x14516160a89b440000, 0x1ad0ec22289b440000, 0x1680ec20a89b440000, 0x1adac110a89b440000, 0xe834436289b440000, 0xe880434a89b440000, 0x16911e22289b440000, 0x141ac422289b440000, 0x128044aca89b440000, 0x1d20532289b440000, 0x2d80336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 161], checked_leaf (checkRow_sound (codes := [0x17115983289b440000, 0x161c5d02289b440000, 0x2c30323289b440000, 0x141b0421a89b440000, 0x1a822c21a89b440000, 0x1aca2c21a89b440000, 0x16902c21a89b440000, 0x169c2981a89b440000, 0x12822c21a89b440000, 0x18534421291b440000, 0x15d020a6289b440000, 0x17502831a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 162], checked_leaf (checkRow_sound (codes := [0x21159a2289b440000, 0xda2162289b440000, 0x18436b22289b440000, 0x141a1c22289b440000, 0xc422e22289b440000, 0xc1b6c22289b440000, 0x1680452e289b440000, 0x1682042e289b440000, 0x175003a6289b440000, 0x2d80336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 168], checked_leaf (checkRow_sound (codes := [0x6858ca1a91b440000, 0x18ea2981a89b440000, 0x2522981a89b440000, 0xdc2981a89b440000, 0xd96c21a89b440000, 0x1411ac21a89b440000, 0x1651ac21a89b440000, 0x1481ac21a89b440000, 0x14620531a89b440000, 0x170041b1a89b440000, 0x16804531a89b440000, 0x2c20531a89b440000, 0x168104a5a89b440000, 0x1a814531a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 176], checked_leaf (checkRow_sound (codes := [0x18da5c02289b440000, 0x17504c62289b440000, 0x3504ba2289b440000, 0x1a916b22289b440000, 0xda1d22289b440000, 0x1a9acc02289b440000, 0x14115c22289b440000, 0x29ac422289b440000, 0x1450442e289b440000, 0x141a042e289b440000, 0x185a6b22289b440000, 0xf036e22289b440000, 0x2ec03a6289b440000, 0x168c0336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 193], checked_leaf (checkRow_sound (codes := [0xeb9112a95b440000, 0x531836a89b440000, 0x6ce036a89b440000, 0x1452cc12a89b440000, 0x298e1a2a89b440000, 0xc4a4422a89b440000, 0xc1b6422a89b440000, 0x185a9c22a91b440000, 0x18431a22a95b440000, 0x18528422a91b440000, 0x105a0c22a89b440000, 0x14632c22a89b440000, 0x130b4b22a89b440000, 0x198a6c22a89b440000, 0x18b6406a89b440000, 0x14092b22a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 261], checked_leaf (checkRow_sound (codes := [0x556022c60a89b440000, 0x15ae01ca0a89b440000, 0x458521d10a89b440000, 0x44ee008b0a89b440000, 0x452822b22289b440000, 0x642c108aca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 265], checked_leaf (checkRow_sound (codes := [0x55711a981a89b440000, 0x4571d4181a89b440000, 0x1561d8c01a89b440000, 0x5544a0981a89b440000, 0x542c30621a89b440000, 0x456822521a89b440000, 0x458db4111a89b440000, 0x4569c1982a89b440000, 0x452822c21a89b440000, 0x642d14831a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 268], checked_leaf (checkRow_sound (codes := [0x5570d5980a89b440000, 0x442e15980a89b440000, 0x1566c5c00a89b440000, 0x6434a2160a89b440000, 0x142ca0b80a89b440000, 0x542c83320a89b440000, 0x1544819a0a89b440000, 0x554016170a89b440000, 0x45ad15980a89b440000, 0x1545acc10a89b440000, 0x45850e910a89b440000, 0x42f0c6a10a95b440000, 0x45ad15980a89b440000, 0x452815c20a89b440000, 0x642ca018ca89b440000, 0x55688042ca89b440000, 0x423520394a89b440000, 0x522886b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 273], checked_leaf (checkRow_sound (codes := [0x156919d80a89b440000, 0x1561d9c00a89b440000, 0x643194162289b440000, 0x5544a0b80a89b440000, 0x5541b0322289b440000, 0x556020c62a89b440000, 0x156ec1d22289b440000, 0x456901c22a89b440000, 0x456821d22289b440000, 0x459d04036289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 276], checked_leaf (checkRow_sound (codes := [0x458d95902289b440000, 0x45adc1980a89b440000, 0x154e66c02289b440000, 0x140ea0c62289b440000, 0x554504b82289b440000, 0x4431a2322289b440000, 0x554581c20a89b440000, 0x454516160a89b440000, 0x15ad0ec22289b440000, 0x45680ec20a89b440000, 0x45adac110a89b440000, 0x64e834436289b440000, 0x54e880434a89b440000, 0x456911e22289b440000, 0x5541ac422289b440000, 0x4328044aca89b440000, 0x541d20532289b440000, 0x142d80336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 289], checked_leaf (checkRow_sound (codes := [0x45a1b5902289b440000, 0x157185d02289b440000, 0x443434322289b440000, 0x5541b0421a89b440000, 0x55a822c21a89b440000, 0x15aca2c21a89b440000, 0x456902c21a89b440000, 0x4569c2981a89b440000, 0x452822c21a89b440000, 0x554434421a89b440000, 0x155d020a6289b440000, 0x157502831a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 296], checked_leaf (checkRow_sound (codes := [0x166858ca1a91b440000, 0x458ea2981a89b440000, 0x542522981a89b440000, 0x140dc2981a89b440000, 0x640d96c21a89b440000, 0x55411ac21a89b440000, 0x15651ac21a89b440000, 0x45481ac21a89b440000, 0x454620531a89b440000, 0x4570041b1a89b440000, 0x556804531a89b440000, 0x542c20531a89b440000, 0x1568104a5a89b440000, 0x15a814531a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322, 304], checked_leaf (checkRow_sound (codes := [0x158da5c02289b440000, 0x657504c62289b440000, 0x443504ba2289b440000, 0x45a916b22289b440000, 0x440da1d22289b440000, 0x55a9acc02289b440000, 0x454115c22289b440000, 0x5429ac422289b440000, 0x65450442e289b440000, 0x4541a042e289b440000, 0x4585a6b22289b440000, 0x44f036e22289b440000, 0x142ec03a6289b440000, 0x1568c0336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322], checked_children (n := 0) [row519, row520, row521, row522, row523, row524, row525, row526, row527, row528, row529, row530, row531, row532, row533, row534, row535, row536, row537, row538, row539] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x14522161291b440000, 0x18522b21291b440000, 0x18d21ca1291b440000, 0x140359a1291b440000, 0xe846d22291b440000, 0x17581d21291b440000, 0x14521c21291b440000, 0x1451082d291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 133], checked_leaf (checkRow_sound (codes := [0x52a3a0a91b440000, 0x550ba0a91b440000, 0x282a3a0a91b440000, 0x18554c60a91b440000, 0x14522260a91b440000, 0xe8c14a0a91b440000, 0x14035aa0a91b440000, 0xe808ea0a91b440000, 0x145a1380a91b440000, 0x145a808ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 137], checked_leaf (checkRow_sound (codes := [0x52a1a1a91b440000, 0x5509a1a91b440000, 0x302a5a0a91b440000, 0x185b0a21a91b440000, 0x14521421a91b440000, 0x14034aa1a91b440000, 0x17581a22a91b440000, 0x141a1521a91b440000, 0x35b0029a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x5519a0a91b440000, 0x5519a0a91b440000, 0x18556160a91b440000, 0x185b1320a91b440000, 0x140519a0a91b440000, 0x14510a60a91b440000, 0x18515a20a91b440000, 0x18d0e2a0a91b440000, 0xc8b32a0a91b440000, 0x1451022ca91b440000, 0x145a018ca91b440000, 0x145a0328a91b440000, 0x1d12908a91b440000, 0x1916a10a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x645da0a91b440000, 0x235ea0a91b440000, 0x18445da0a91b440000, 0x14294d60a91b440000, 0x185393a0a91b440000, 0x1b506a60a91b440000, 0x1b5099a0a91b440000, 0xee08ea0a91b440000, 0x181ceaa0a91b440000, 0xc852e22a91b440000, 0x1a909ca0a91b440000, 0x14509d20a91b440000, 0x1429690ca91b440000, 0x285682ca91b440000, 0x14036b08a91b440000, 0x140c72a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x1b029da0a91b440000, 0x28299a2291b440000, 0x18554962291b440000, 0x14046b22291b440000, 0x14520a62291b440000, 0x18d21aa2291b440000, 0xc8a1522291b440000, 0x14581aa0a91b440000, 0x158a402a291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x5459a2291b440000, 0x28519a0a91b440000, 0x2856160a91b440000, 0x185a5322291b440000, 0x14055c20a91b440000, 0x140acaa0a91b440000, 0xe856c20a91b440000, 0xc80ae22291b440000, 0x1750ea22291b440000, 0x1450e220a91b440000, 0xd404aca91b440000, 0x29a03a8a91b440000, 0x158a0428a91b440000, 0x28a8336291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0x18151da0a91b440000, 0xc294ea0a91b440000, 0x650da0a91b440000, 0x2a6560a91b440000, 0x182a5ca0a91b440000, 0x2912a60a91b440000, 0x1a90e2a0a91b440000, 0xc50a520a91b440000, 0x4c6aa0a91b440000, 0xc5872a0a91b440000, 0xc053520a91b440000, 0x17508d80a91b440000, 0x1b50a1a0a91b440000, 0x284688ca91b440000, 0x18a6c08a91b440000, 0x18a6a10a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 161], checked_leaf (checkRow_sound (codes := [0x5319a1291b440000, 0x28319a1291b440000, 0x185b0b21291b440000, 0x14046c21a91b440000, 0x18522a21a91b440000, 0x18d222a1a91b440000, 0xc8a2521291b440000, 0x17582a21a91b440000, 0x141a1d21291b440000, 0x14523421291b440000, 0x28aa035a91b440000, 0x170a80a5a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x5859a1291b440000, 0x185a6161291b440000, 0x18586b21291b440000, 0x14035c21291b440000, 0xe836c21291b440000, 0xc812e21291b440000, 0x1450442d291b440000, 0x141a052d291b440000, 0x28b0335291b440000, 0x170a03a5291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 168], checked_leaf (checkRow_sound (codes := [0x181529a1a91b440000, 0x182871a1a91b440000, 0x585521a91b440000, 0x2a36c21a91b440000, 0x290ac21a91b440000, 0x1a908ca1a91b440000, 0x450a521a91b440000, 0x14236c21a91b440000, 0x4052e21a91b440000, 0x14504529a91b440000, 0x14520429a91b440000, 0x18510235a91b440000, 0x145c02a5a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x6e50816a91b440000, 0x18236162a91b440000, 0x18285d22a91b440000, 0x235c22a91b440000, 0x1ac0ea22a91b440000, 0xd09d22a91b440000, 0x290e222a91b440000, 0x17206c22a91b440000, 0x2846982a91b440000, 0x18686b22a91b440000, 0xc636c22a91b440000, 0x2852b22a91b440000, 0x185403a6a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x2830a16a91b440000, 0x2829c16a91b440000, 0x1882e216a91b440000, 0xd0a036a91b440000, 0x1402caa2a91b440000, 0xe846c22a91b440000, 0xc80a622a91b440000, 0x308c236a91b440000, 0x2909836a91b440000, 0x288ca16a91b440000, 0x168d0a22a91b440000, 0x14508982a91b440000, 0x1460690aa91b440000, 0x1d1090aa91b440000, 0x1450a322a91b440000, 0x350ab06a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x14110a62a91b440000, 0x18115a22a91b440000, 0x1890e2a2a91b440000, 0xc80a522a91b440000, 0x290ca16a91b440000, 0xc220436a91b440000, 0xc840636a91b440000, 0x1740ea22a91b440000, 0x14109d22a91b440000, 0x1410e222a91b440000, 0x1408422ea91b440000, 0x1414052ea91b440000, 0x358032aa91b440000, 0x1582042aa91b440000, 0x2850336a91b440000, 0x170403a6a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 259], checked_leaf (checkRow_sound (codes := [0x658522962291b440000, 0x2b4521322291b440000, 0x26f5211a2291b440000, 0x6540359a2291b440000, 0x64e846d22291b440000, 0x1b6dc1322291b440000, 0x2745c14a0a91b440000, 0x640d500aca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 265], checked_leaf (checkRow_sound (codes := [0x2a052a1a1a91b440000, 0x5405509a1a91b440000, 0x26302a5a0a91b440000, 0x2985b0a21a91b440000, 0x2b4521421a91b440000, 0x694034aa1a91b440000, 0x197581a22a91b440000, 0x2941a1521a91b440000, 0x1835b0029a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 273], checked_leaf (checkRow_sound (codes := [0x29b029da0a91b440000, 0x2a28299a2291b440000, 0x458554962291b440000, 0x454046b22291b440000, 0x4b4520a62291b440000, 0x438d21aa2291b440000, 0x26c8a1522291b440000, 0x194581aa0a91b440000, 0x4758a402a291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 289], checked_leaf (checkRow_sound (codes := [0x45b0329a1a91b440000, 0x443030da1a91b440000, 0x543050d21a91b440000, 0x454046c21a91b440000, 0x698522a21a91b440000, 0x438d222a1a91b440000, 0x4548a2521a91b440000, 0x197582a21a91b440000, 0x4541a3521a91b440000, 0x4b4522221a91b440000, 0x6428aa035a91b440000, 0x4570a80a5a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 296], checked_leaf (checkRow_sound (codes := [0x2781529a1a91b440000, 0x5582871a1a91b440000, 0x260585521a91b440000, 0x442a36c21a91b440000, 0x26290ac21a91b440000, 0x27a908ca1a91b440000, 0x26450a521a91b440000, 0x654236c21a91b440000, 0x544052e21a91b440000, 0x474504529a91b440000, 0x474520429a91b440000, 0x278510235a91b440000, 0x2745c02a5a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324, 304], checked_leaf (checkRow_sound (codes := [0x166e50816a91b440000, 0x458236162a91b440000, 0x558285d22a91b440000, 0x440235c22a91b440000, 0x19ac0ea22a91b440000, 0x280d09d22a91b440000, 0x4a290e222a91b440000, 0x557206c22a91b440000, 0x542846982a91b440000, 0x558686b22a91b440000, 0x44c636c22a91b440000, 0x542852b22a91b440000, 0x4585403a6a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324], checked_children (n := 0) [row498, row499, row500, row501, row502, row503, row504, row505, row506, row507, row508, row509, row510, row511, row512, row513, row514, row515, row516, row517] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 261], checked_leaf (checkRow_sound (codes := [0x2a29a1072189b440000, 0x458544310d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 265], checked_leaf (checkRow_sound (codes := [0x45a956c01989b440000, 0x438dc2981a89b440000, 0x4b8d55401991b440000, 0x2941a10b1989b440000, 0x4b85a4111a89b440000, 0x45a954581989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 266], checked_leaf (checkRow_sound (codes := [0x6835b4b80a89b440000, 0x620db03a0a89b440000, 0x6965b0160a89b440000, 0x4aa8a2160a91b440000, 0x6990a2b20a91b440000, 0x439115c14a91b440000, 0x42f11ad10a89b440000, 0x6950a202ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 268], checked_leaf (checkRow_sound (codes := [0x19ad14b80a89b440000, 0x656294314989b440000, 0x45a2b0314989b440000, 0x643294460989b440000, 0x542a14470989b440000, 0x29ae0ab10989b440000, 0x2badc9810989b440000, 0x45aaa2b80989b440000, 0x642a9408c989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 273], checked_leaf (checkRow_sound (codes := [0x45a956b02189b440000, 0x458155e16189b440000, 0x640d52862189b440000, 0x2c0da1472989b440000, 0x1d85d6b22289b440000, 0x4b50a4322291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 274], checked_leaf (checkRow_sound (codes := [0x42e9b8580a89b440000, 0x557150316189b440000, 0x640d54562189b440000, 0x4b85a1910a89b440000, 0x56c4d0520a89b440000, 0x557156302189b440000, 0x4b50a1c20a91b440000, 0x2801b82ae189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 276], checked_leaf (checkRow_sound (codes := [0x458ab6302989b440000, 0x422ea0b80a89b440000, 0x4baaaa300991b440000, 0x642a94460989b440000, 0x2a2d08470989b440000, 0x194615832a89b440000, 0x45aab5810989b440000, 0x56c684522289b440000, 0x4b9521c22a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 289], checked_leaf (checkRow_sound (codes := [0x45a156b02189b440000, 0x4b8d56301191b440000, 0x2941a16b1989b440000, 0x1945c2831a89b440000, 0x45a954382989b440000, 0x4b50a4421a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 290], checked_leaf (checkRow_sound (codes := [0x642142ba2189b440000, 0x640d54462189b440000, 0x66f406d22289b440000, 0x2a01b828e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 296], checked_leaf (checkRow_sound (codes := [0x166d1a981a89b440000, 0x47aea4181a89b440000, 0x260d086b1989b440000, 0x162e17031a89b440000, 0x562684521a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 304], checked_leaf (checkRow_sound (codes := [0x198eb4b02289b440000, 0x1976a0962289b440001, 0x29ad29902689b440000, 0x698521d22289b440000, 0x69461482e289b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 321], checked_leaf (checkRow_sound (codes := [0x2a29a0471189b440000, 0x2941a03b1189b440000, 0x29a915d11189b440000, 0x2c0db1c15189b440000, 0x66e90a515191b440000, 0x2d81b23a1189b440000, 0x2941b18a1189b440000, 0x6801aa0ad191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 322], checked_leaf (checkRow_sound (codes := [0x4ba9aa301191b440000, 0x4571d4381189b440000, 0x4b8daa301191b440000, 0x640d94461189b440000, 0x4548a2c61189b440000, 0x45a8a2b81189b440000, 0x46f1b5401191b440000, 0x458db5811189b440000, 0x44f1c2d11189b440000, 0x45a9a2b81189b440000, 0x45b0a1ca1189b440000, 0x64299408d189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515, 324], checked_leaf (checkRow_sound (codes := [0x4b4522161291b440000, 0x698522b21291b440000, 0x438d21ca1291b440000, 0x6940359a1291b440000, 0x46eea4521291b440000, 0x197581d21291b440000, 0x2745c14a1191b440000, 0x640d500ad191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515], checked_children (n := 0) [row483, row484, row485, row486, row487, row488, row489, row490, row491, row492, row493, row494, row495, row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 259], checked_leaf (checkRow_sound (codes := [0x556044562189b440000, 0x458544312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 265], checked_leaf (checkRow_sound (codes := [0x4d6c06509989b440000, 0x696c12909989b440000, 0x4b44a6009989b440000, 0x458544511989b440000, 0x596828322a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 266], checked_leaf (checkRow_sound (codes := [0x4d6c12b08989b440000, 0x696c12b08989b440000, 0x44150b460991b440000, 0x4aa8a2260991b440000, 0x64151508c991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 268], checked_leaf (checkRow_sound (codes := [0x1828d8ba0a91b440000, 0x422846ba0a91b440000, 0x183598ba0a91b440000, 0x196852960a91b440000, 0x4c2ab6160a91b440000, 0x19b5419a0a91b440000, 0x682a959a0a91b440000, 0x42ee08ea0a91b440000, 0x596841d20a91b440000, 0x69684282ca91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 273], checked_leaf (checkRow_sound (codes := [0x4db506b0a189b440000, 0x4d84a630a989b440000, 0x643510d62189b440000, 0x45a844562189b440000, 0x15b5083a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 274], checked_leaf (checkRow_sound (codes := [0x69ac12b08989b440000, 0x4b44b0308989b440000, 0x642c12d60989b440000, 0x458541d10989b440000, 0x26c4b6214989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 276], checked_leaf (checkRow_sound (codes := [0x46c53280a189b440000, 0x696894b0a189b440000, 0x4b453030a189b440000, 0x59458406a189b440000, 0x698522a62189b440000, 0x15a841ea2189b440000, 0x4c3635a12989b440000, 0x26e810aa2189b440000, 0x596941d23291b440000, 0x2945b0a0e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 289], checked_leaf (checkRow_sound (codes := [0x45ac075a1989b440000, 0x4b44a430a189b440000, 0x1984b9615989b440000, 0x596828521a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 290], checked_leaf (checkRow_sound (codes := [0x696c14b0a189b440000, 0x642c06d62189b440000, 0x26ec00aa2189b440000, 0x2944b4a0e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 296], checked_leaf (checkRow_sound (codes := [0x462532809989b440000, 0x5625808a9989b440000, 0x1625ca615989b440000, 0x2625b0a15989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 304], checked_leaf (checkRow_sound (codes := [0x58353430a189b440000, 0x69a80686a189b440000, 0x1585433a2189b440000, 0x45a854d0e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 321], checked_leaf (checkRow_sound (codes := [0x2b6004475189b440000, 0x19b0b5d11189b440000, 0x2c25a5c15189b440000, 0x26c4b6115189b440000, 0x1db0b6b81189b440000, 0x282c021ad189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 322], checked_leaf (checkRow_sound (codes := [0x556022c61189b440000, 0x15ae01ca1189b440000, 0x458521d11189b440000, 0x44ee008b1189b440000, 0x596821d21291b440000, 0x642c108ad189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517, 324], checked_leaf (checkRow_sound (codes := [0x2a052a3a1191b440000, 0x540550ba1191b440000, 0x2a282a3a1191b440000, 0x458554c61191b440000, 0x4b4522261191b440000, 0x16e8c14a1191b440000, 0x694035aa1191b440000, 0x44e808ea1191b440000, 0x1b45a1381191b440000, 0x1545a808d191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517], checked_children (n := 0) [row468, row469, row470, row471, row472, row473, row474, row475, row476, row477, row478, row479, row480, row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 259], checked_leaf (checkRow_sound (codes := [0x4ba5a6301189b440000, 0x1d41d2315189b440000, 0x65a554162189b440000, 0x1c29d6c61189b440000, 0x2bac05316189b440000, 0x1d84d53a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 261], checked_leaf (checkRow_sound (codes := [0x142836b82189b440000, 0x1d2836b0a189b440000, 0x15683a562189b440000, 0x154140572189b440000, 0x1b4535312189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 265], checked_leaf (checkRow_sound (codes := [0x6835a6a81989b440000, 0x1d41d2215989b440000, 0x5544a8181989b440000, 0x142836c81989b440000, 0x1d7032509989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 266], checked_leaf (checkRow_sound (codes := [0x2da8b5c08991b440000, 0x6828aa068991b440000, 0x2835023a8991b440000, 0x4b6e19c08989b440000, 0x643412d60989b440000, 0x597590308989b440000, 0x55a042c60989b440000, 0x2bac09c14989b440000, 0x261d82a10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 268], checked_leaf (checkRow_sound (codes := [0x19ad15a80989b440000, 0x1d4691a14989b440000, 0x182eb0260989b440000, 0x142c54380989b440000, 0x182daa308991b440000, 0x1b6801c88989b440000, 0x1d7091d08989b440000, 0x1a05b0468989b440000, 0x1b8502270989b440000, 0x1b45a9c10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 274], checked_leaf (checkRow_sound (codes := [0x1d41d1a16189b440000, 0x5946c0a76189b440000, 0x15702ab16189b440000, 0x182d3530a191b440000, 0x1d682ec0a189b440000, 0x1b6822c6a189b440000, 0x642aa8b16191b440000, 0x1950a1aa2191b440000, 0x561aa0d0a191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 276], checked_leaf (checkRow_sound (codes := [0x4b7531a02189b440000, 0x158aaec02189b440000, 0x696d80a62189b440000, 0x554540b82189b440000, 0x1541503a2189b440000, 0x1ba9b180a189b440000, 0x1ba9b180a189b440000, 0x18299406a189b440000, 0x597580b0a189b440000, 0x2b7628462189b440000, 0x2b6e29c02189b440000, 0x16e9ca0a2189b440000, 0x15b2a1ca2189b440000, 0x261d14a12189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 289], checked_leaf (checkRow_sound (codes := [0x4b66a5a02189b440000, 0x1d41d1a16189b440000, 0x182d35409991b440000, 0x1b8534409989b440000, 0x1d7031d0a189b440000, 0x597590109989b440000, 0x2bac05415989b440000, 0x1b4535411989b440000, 0x1d84d54a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 290], checked_leaf (checkRow_sound (codes := [0x6965a0a62189b440000, 0x182d36309191b440000, 0x174422d0a189b440000, 0x682d94b0a189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 296], checked_leaf (checkRow_sound (codes := [0x27ad34409991b440000, 0x2785108a9991b440000, 0x1629aa509991b440000, 0x1629b4409989b440000, 0x47aca0c09989b440000, 0x27602b415989b440000, 0x1629aac11989b440000, 0x262c14a11989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 304], checked_leaf (checkRow_sound (codes := [0x194e19aa2189b440000, 0x6572a0c62189b440000, 0x443540ba2189b440000, 0x1429583a2189b440000, 0x1d41b5c0a189b440000, 0x4ba8a0c6a189b440000, 0x69b5a0b0a189b440000, 0x1582a1ca2189b440000, 0x26c6d4aa2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 321], checked_leaf (checkRow_sound (codes := [0x2d7006571189b440000, 0x2bac05c15189b440000, 0x1b4535c11189b440000, 0x1d84d5ca1189b440000, 0x261d82911189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 322], checked_leaf (checkRow_sound (codes := [0x6b6e29c01191b440000, 0x15a1aec01189b440000, 0x65a5a0c61189b440000, 0x5544a0b81189b440000, 0x1544303a1189b440000, 0x154102571189b440000, 0x557435c01189b440000, 0x154535c11189b440000, 0x1530a1ca1189b440000, 0x555e80d11189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529, 324], checked_leaf (checkRow_sound (codes := [0x29b029da1191b440000, 0x198189da1191b440000, 0x154152d61191b440000, 0x554050ba1191b440000, 0x698522a61191b440000, 0x26f5214a1191b440000, 0x16e8c16a1191b440000, 0x194581aa1191b440000, 0x561d10d09191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529], checked_children (n := 0) [row453, row454, row455, row456, row457, row458, row459, row460, row461, row462, row463, row464, row465, row466] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 259], checked_leaf (checkRow_sound (codes := [0x63a154316189b440000, 0x55a54e902189b440000, 0x622154562189b440000, 0x4b85a1911189b440000, 0x64c454522189b440000, 0x537155302191b440000, 0x578555022191b440000, 0x63315450e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 261], checked_leaf (checkRow_sound (codes := [0x53453030a189b440000, 0x43053430a189b440000, 0x53853006a189b440000, 0x458541d10989b440000, 0x44f0aad10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 265], checked_leaf (checkRow_sound (codes := [0x436958581989b440000, 0x55a54ec00989b440000, 0x541ca8580989b440000, 0x534530409989b440000, 0x434430509989b440000, 0x53a830089989b440000, 0x4b85a0a11989b440000, 0x537155401991b440000, 0x53ae28511989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 266], checked_leaf (checkRow_sound (codes := [0x66e808c0a991b440000, 0x63010ac0a995b440000, 0x221c2288a995b440000, 0x423029a82995b440000, 0x44150a162991b440000, 0x641d12982989b440000, 0x454209c22991b440000, 0x42d6c2a12995b440000, 0x639112a82995b440000, 0x434222b0a991b440000, 0x421aa2c0a991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 268], checked_leaf (checkRow_sound (codes := [0x536681a14989b440000, 0x53a255c00995b440000, 0x6222a2c60989b440000, 0x522c42b80989b440000, 0x422da9c08991b440000, 0x534581c08989b440000, 0x434481d08989b440000, 0x538580468989b440000, 0x53a880388989b440000, 0x43850ea10989b440000, 0x22c6d5510989b440000, 0x5372a9c00991b440000, 0x6332a2c0c989b440000, 0x2228a13b0989b440000, 0x2228b1310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 273], checked_leaf (checkRow_sound (codes := [0x4d46cca16189b440000, 0x6229b0262189b440000, 0x422d34342191b440000, 0x422d3530a191b440000, 0x4d68ce90a189b440000, 0x52353006a189b440000, 0x575d1002a189b440000, 0x456841d22189b440000, 0x475a1402a191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 276], checked_leaf (checkRow_sound (codes := [0x66ed80aa2189b440000, 0x643274ca2189b440000, 0x620d82a62189b440000, 0x541d42982189b440000, 0x634151ea2189b440000, 0x59468190a189b440000, 0x4b458190a189b440000, 0x59458016a189b440000, 0x69409582a189b440000, 0x6980acaa2189b440000, 0x26c6a1422189b440000, 0x26e8111a2189b440000, 0x2b454c422189b440000, 0x2758a1032189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 289], checked_leaf (checkRow_sound (codes := [0x55a554c01989b440000, 0x422d35409991b440000, 0x434421d0a189b440000, 0x6a28d0189989b440000, 0x6a28b0429989b440000, 0x537155c01191b440000, 0x578554421191b440000, 0x222836211989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 290], checked_leaf (checkRow_sound (codes := [0x64e540dc2189b440000, 0x622942562189b440000, 0x422d35c09191b440000, 0x534521c0a189b440000, 0x53852046a189b440000, 0x53a82038a189b440000, 0x59708182a189b440000, 0x64c443522189b440000, 0x44f0aa912989b440000, 0x62294058e189b440000, 0x222835312189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 296], checked_leaf (checkRow_sound (codes := [0x672d80aa1989b440000, 0x542542981989b440000, 0x4229aac09991b440000, 0x563580c09989b440000, 0x574580189989b440000, 0x576880429989b440000, 0x6422a2c21989b440000, 0x458556911989b440000, 0x2605c1195989b440000, 0x554442831989b440000, 0x2201b1511989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 304], checked_leaf (checkRow_sound (codes := [0x69ad74a02189b440000, 0x438dc2a62189b440000, 0x44ee431a2189b440000, 0x43a941ea2189b440000, 0x4229a1c0a189b440000, 0x4229a046a189b440000, 0x43a916b0a189b440000, 0x6985a182a189b440000, 0x234e55c02189b440000, 0x2a2d4c422189b440000, 0x2348d540e189b440000, 0x2381d53a2189b440000, 0x26e8d5522189b440000, 0x23a9c13a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 321], checked_leaf (checkRow_sound (codes := [0x2c25acc15189b440000, 0x66c5a8421191b440000, 0x26c5d7111189b440000, 0x2d06acca1189b440000, 0x2b44ac421189b440000, 0x6201a84ad191b440000, 0x2228343b1189b440000, 0x275894031189b440000, 0x222836311189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 322], checked_leaf (checkRow_sound (codes := [0x4369c1d81189b440000, 0x55a574c01189b440000, 0x6221a2c61189b440000, 0x541ca2981189b440000, 0x623531ca1189b440000, 0x45460cd11189b440000, 0x44e8c0531189b440000, 0x44f0b6911189b440000, 0x5371a9c01191b440000, 0x5785a8421191b440000, 0x62298058d189b440000, 0x423520395189b440000, 0x541d80531189b440000, 0x522832b11189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530, 324], checked_leaf (checkRow_sound (codes := [0x45b0559a1191b440000, 0x2a28519a1191b440000, 0x442856161191b440000, 0x4430559a1191b440000, 0x454055c21191b440000, 0x6940acaa1191b440000, 0x64e856c21191b440000, 0x44e80b1a1191b440000, 0x238d09ca1191b440000, 0x4b450e221191b440000, 0x634856c0d191b440000, 0x434116b09191b440000, 0x4758a0429191b440000, 0x23411b2a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530], checked_children (n := 0) [row438, row439, row440, row441, row442, row443, row444, row445, row446, row447, row448, row449, row450, row451] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 259], checked_leaf (checkRow_sound (codes := [0x23453ab0a191b440000, 0x634054b0a191b440000, 0x1baeae101189b440000, 0x23861486a191b440000, 0x428522561191b440000, 0x26f5cac00989b440000, 0x2c2d89c14989b440000, 0x42e8d4e11189b440000, 0x2945898a0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 261], checked_leaf (checkRow_sound (codes := [0x536822b8a189b440000, 0x636894b0a189b440000, 0x1b458c10a189b440000, 0x421054c62991b440000, 0x428522262991b440000, 0x26d0a1422991b440000, 0x2c2d89916189b440000, 0x54d00a622991b440000, 0x1535419a2189b440000, 0x2350a088e991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 265], checked_leaf (checkRow_sound (codes := [0x23453ac09991b440000, 0x634054c09991b440000, 0x1baeae200989b440000, 0x23a8b0d09991b440000, 0x53a808889991b440000, 0x536822c89989b440000, 0x636894c09989b440000, 0x1b458c408989b440000, 0x2c2d8a115989b440000, 0x1d05c9ca0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 266], checked_leaf (checkRow_sound (codes := [0x2345d5c08991b440000, 0x634055c08991b440000, 0x638054468991b440000, 0x23a8b2b08991b440000, 0x53a808388991b440000, 0x536815c88989b440000, 0x636895c08989b440000, 0x421056560991b440000, 0x622d95c08989b440000, 0x428512a60991b440000, 0x4356ae200991b440000, 0x42e8d7210989b440000, 0x2350a058c991b440000, 0x421a16c08991b440000, 0x223515310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 268], checked_leaf (checkRow_sound (codes := [0x16e8d4a82989b440000, 0x423505a82989b440000, 0x1bb570a02989b440000, 0x6414a2162989b440000, 0x538206b82989b440000, 0x1432a1982989b440000, 0x554281c22989b440000, 0x16c0a0c8a989b440000, 0x16c580c0a989b440000, 0x1b4460c0a989b440000, 0x430506c0a989b440000, 0x262e56112989b440000, 0x23854ec12989b440000, 0x2c2c4e116989b440000, 0x26c5d1422989b440000, 0x1d064cca2989b440000, 0x2386854a2989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 273], checked_leaf (checkRow_sound (codes := [0x43ad35a02189b440000, 0x45aab5902189b440000, 0x636d80a62189b440000, 0x4345a0b42191b440000, 0x554550322189b440000, 0x43b53580a189b440000, 0x1bb5ac80a189b440000, 0x534680d0a189b440000, 0x622d94b0a189b440000, 0x428522a62191b440000, 0x26f5ca902189b440000, 0x4b6841a22191b440000, 0x45b2a19a2189b440000, 0x421a14d0a191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 274], checked_leaf (checkRow_sound (codes := [0x69754190a191b440000, 0x196e60d0a191b440000, 0x654214176189b440000, 0x175814156191b440000, 0x555842036189b440000, 0x16c5a0c0a189b440000, 0x1b4560c0a189b440000, 0x53680446a189b440000, 0x621da650a189b440000, 0x2b404e1a2189b440000, 0x66c5411a2191b440000, 0x26e815422189b440000, 0x29454c1a2189b440000, 0x521a0750a191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 289], checked_leaf (checkRow_sound (codes := [0x1d45d4c09991b440000, 0x1baeb0a01989b440000, 0x1ba8a3189991b440000, 0x4a280ac29991b440000, 0x437039d0a189b440000, 0x1b4580c09989b440000, 0x622d94c09989b440000, 0x26f5ca102989b440000, 0x26d0a2521191b440000, 0x1d05c8ca1989b440000, 0x2945881a1989b440000, 0x223514a11989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 290], checked_leaf (checkRow_sound (codes := [0x6340a5c09191b440000, 0x6380a4469191b440000, 0x53a804389191b440000, 0x597011829191b440000, 0x6368a5c0a189b440000, 0x4210a6561191b440000, 0x622da5c0a189b440000, 0x42f0c6a12989b440000, 0x54d013521191b440000, 0x6210a458d191b440000, 0x522d05311191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 296], checked_leaf (checkRow_sound (codes := [0x1635b8c09991b440000, 0x1602d4c09991b440000, 0x2345c6509991b440000, 0x174054189991b440000, 0x474540429991b440000, 0x168554c81995b440000, 0x174294aa1991b440000, 0x622ca6c09989b440000, 0x4795aa101991b440000, 0x26850a521991b440000, 0x4346a7211989b440000, 0x548053521991b440000, 0x4210a6c09991b440000, 0x2210a6a11991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 304], checked_leaf (checkRow_sound (codes := [0x159074ca2189b440000, 0x635506c62189b440000, 0x142a1b1a2189b440000, 0x1572c19a2189b440000, 0x442aa1d22189b440000, 0x1a2d60c0a189b440000, 0x4340a446a189b440000, 0x43ad05d0a189b440000, 0x15aa0cca2189b440000, 0x28354c1a2189b440000, 0x422aa6c0e189b440000, 0x22c6a56a2189b440000, 0x2206a53a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 321], checked_leaf (checkRow_sound (codes := [0x2b40a2171189b440000, 0x29a8ae911189b440000, 0x2b680c431189b440000, 0x2c2d8e115189b440000, 0x26e8d2915189b440000, 0x26e816421189b440000, 0x1b75ac881189b440000, 0x29458c1a1189b440000, 0x222810cad189b440000, 0x221d18d11189b440000, 0x223514b11189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 322], checked_leaf (checkRow_sound (codes := [0x15a878d81189b440000, 0x45adc1981189b440000, 0x152e74c01189b440000, 0x642ca2161189b440000, 0x538506b81189b440000, 0x1435a1981189b440000, 0x554581c21189b440000, 0x454516161189b440000, 0x46f5aa101191b440000, 0x45680ec21189b440000, 0x442daf111189b440000, 0x44f616911189b440000, 0x54e880435189b440000, 0x1d45aca81191b440000, 0x45b50e1a1189b440000, 0x4328044ad189b440000, 0x535e06e11189b440000, 0x53ae06b11189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532, 324], checked_leaf (checkRow_sound (codes := [0x238151da1191b440000, 0x14c294ea1191b440000, 0x160650da1191b440000, 0x4202a6561191b440000, 0x4382a5ca1191b440000, 0x422912a61191b440000, 0x43a90e2a1191b440000, 0x26c50a521191b440000, 0x1604c6aa1191b440000, 0x62c5872a1191b440000, 0x54c053521191b440000, 0x177508d81191b440000, 0x27b50a1a1191b440000, 0x52284688d191b440000, 0x4218a6c09191b440000, 0x2218a6a11191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532], checked_children (n := 0) [row423, row424, row425, row426, row427, row428, row429, row430, row431, row432, row433, row434, row435, row436] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 259], checked_leaf (checkRow_sound (codes := [0x198da2981389b440000, 0x19a950b02a91b440000, 0x2941a16b0b89b440000, 0x1d44b9522389b440000, 0x456958580b89b440000, 0x578546822291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 261], checked_leaf (checkRow_sound (codes := [0x1b853480a389b440000, 0x1b41b010a389b440000, 0x2d81b5522389b440000, 0x452828522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 265], checked_leaf (checkRow_sound (codes := [0x198da2a80b89b440000, 0x19a950d01a91b440000, 0x1431aa0a0b89b440000, 0x1b81a0488b89b440000, 0x1b41b0408b89b440000, 0x6a30b0888b89b440000, 0x19b5a1610b89b440000, 0x456958182b89b440000, 0x452828422b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 266], checked_leaf (checkRow_sound (codes := [0x2da8a6c08b91b440000, 0x523101588b91b440000, 0x2d5511914a91b440000, 0x29aa02334a91b440000, 0x692dc2908b89b440000, 0x6b6841c20a91b440000, 0x296e08d10b89b440000, 0x223522a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 268], checked_leaf (checkRow_sound (codes := [0x19ad06a80b89b440000, 0x4d42d1914a91b440000, 0x582d58320a91b440000, 0x182daa108b91b440000, 0x19b506888b89b440000, 0x19aca6808b89b440000, 0x523084588b89b440000, 0x29b50a910b89b440000, 0x1b45a8c10b89b440000, 0x597295900a91b440000, 0x2950a1d20a91b440000, 0x2228b0a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 273], checked_leaf (checkRow_sound (codes := [0x198da0a82b89b440000, 0x19a951d00a91b440000, 0x5541aa022389b440000, 0x1b8534408b89b440000, 0x1d81b0c0ab89b440000, 0x6a28b082a389b440000, 0x1d85d6a22389b440000, 0x2d81b5422b89b440000, 0x456844522389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 274], checked_leaf (checkRow_sound (codes := [0x43a951d00a91b440000, 0x6581aad22389b440000, 0x1b41a0c0a389b440000, 0x437022888b89b440000, 0x6a28b0428b89b440000, 0x436943580b89b440000, 0x578554420a91b440000, 0x222836210b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 276], checked_leaf (checkRow_sound (codes := [0x19ad14a80b89b440000, 0x154ac6c02389b440000, 0x1435501a0b89b440000, 0x554550420b89b440000, 0x1981a450a389b440000, 0x1b4580c08b89b440000, 0x69408682a389b440000, 0x1d86aac22389b440000, 0x2d85aac20b89b440000, 0x456942e22389b440000, 0x2b4528422389b440000, 0x154052d22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 290], checked_leaf (checkRow_sound (codes := [0x543428522389b440000, 0x5541a8422389b440000, 0x62302688a389b440000, 0x6a28a442a389b440000, 0x222834a12389b440000, 0x15408ad22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 296], checked_leaf (checkRow_sound (codes := [0x1672b4c01a91b440000, 0x160d54181a91b440000, 0x478d54421a91b440000, 0x26b0329a1a91b440000, 0x2610b0d21a91b440000, 0x2790b09a1a91b440000, 0x562a34421a91b440000, 0x1772a2c21a91b440000, 0x478d56021a91b440000, 0x1768420a5a91b440000, 0x17a854031a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 304], checked_leaf (checkRow_sound (codes := [0x69ad34a02389b440000, 0x45a954522389b440000, 0x440d54522389b440000, 0x1a0da0c0a389b440000, 0x69461482a389b440000, 0x696e1490a389b440000, 0x2bad28c02389b440000, 0x29a9aa822389b440000, 0x2a2d28422389b440000, 0x296ec2a22389b440000, 0x2369c0a16389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 321], checked_leaf (checkRow_sound (codes := [0x28291a911389b440000, 0x29a916911389b440000, 0x2b6900431389b440000, 0x2d41ba981389b440000, 0x2d0536c21389b440000, 0x2b44a4421389b440000, 0x2a2d02531389b440000, 0x222d22115389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 322], checked_leaf (checkRow_sound (codes := [0x4ba9b1901291b440000, 0x19a985d01291b440000, 0x683534321291b440000, 0x5541b0421389b440000, 0x55a822c21389b440000, 0x15aca2c21389b440000, 0x456902c21389b440000, 0x4569c2981389b440000, 0x452822c21389b440000, 0x578534421291b440000, 0x1575020a5389b440000, 0x157502831389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545, 324], checked_leaf (checkRow_sound (codes := [0x2a05319a1291b440000, 0x2a28319a1291b440000, 0x2985b0b21291b440000, 0x454046c21391b440000, 0x698522a21391b440000, 0x438d222a1391b440000, 0x26c8a2521291b440000, 0x197582a21391b440000, 0x2941a1d21291b440000, 0x274523421291b440000, 0x6428aa035391b440000, 0x4570a80a5391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545], checked_children (n := 0) [row408, row409, row410, row411, row412, row413, row414, row415, row416, row417, row418, row419, row420, row421] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546, 273], checked_leaf (checkRow_sound (codes := [0x678514c08a91b440000, 0x4a2902b2a291b440000, 0x582e10a60a91b440000, 0x454206b22291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546, 274], checked_leaf (checkRow_sound (codes := [0x634805d0a291b440000, 0x674504d0a291b440000, 0x5941a182a291b440000, 0x422835aa0a91b440000, 0x582e04a62291b440000, 0x5582a6b22291b440000, 0x454215c20a91b440000, 0x66c5a1420a91b440000, 0x56f102a22291b440000, 0x63691540ca91b440000, 0x5542a2b22291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546, 276], checked_leaf (checkRow_sound (codes := [0x697581908a91b440000, 0x6380a4468a91b440000, 0x53a804388a91b440000, 0x594511828a91b440000, 0x16e894aa0a91b440000, 0x4228a6260a91b440000, 0x4382a5ca0a91b440000, 0x66c5811a0a91b440000, 0x56f012a20a91b440000, 0x522e0508ca91b440000, 0x522d05310a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546, 321], checked_leaf (checkRow_sound (codes := [0x66c5a4421291b440000, 0x56f102521291b440000, 0x69691290d291b440000, 0x682e2282d291b440000, 0x434520ba1291b440000, 0x522d20b11291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546, 324], checked_leaf (checkRow_sound (codes := [0x5405859a1291b440000, 0x4585a6161291b440000, 0x558586b21291b440000, 0x454035c21291b440000, 0x64e836c21291b440000, 0x54c812e21291b440000, 0x65450442d291b440000, 0x4541a052d291b440000, 0x6428b0335291b440000, 0x4570a03a5291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546], checked_children (n := 0) [row402, row403, row404, row405, row406] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584], checked_children (n := 1) [row401, row407, row422, row437, row452, row467, row482, row497, row518, row540, row559, row573, row588, row594, row607, row617, row626, row634, row640, row645, row648, row650] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 522, 259], checked_leaf (checkRow_sound (codes := [0x434d8f501429b440006, 0x16e5c6501429b440001, 0x1d2d063a1429b440001, 0x1c31b5d11429b440000, 0x6618b41b1429b440000, 0x182cd73a1429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 522, 261], checked_leaf (checkRow_sound (codes := [0x6b2d05842429b440000, 0x534dcea02429b440006, 0x16eea6a02429b440001, 0x271ea5502429b440000, 0x153156b02429b440000, 0x1dad21d0a429b440000, 0x675ea290a429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 522, 517], checked_leaf (checkRow_sound (codes := [0x13192915842c29b440020, 0xf434dce202c29b4400e6, 0x1716e6a6202c29b440041, 0x7275ea5402c29b440020, 0x13153156302c29b440020, 0x9955c234a2c29b440000, 0x9955c23582c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 522], checked_children (n := 0) [row396, row397, row398] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 524, 259], checked_leaf (checkRow_sound (codes := [0x19a9958a1429b440000, 0x1d698e881429b440000, 0x16e9d7081429b440000, 0x2b35a5302429b440000, 0x1759c3581429b440000, 0x675d94881429b440000, 0x6b6e85c01429b440000, 0x161dd6511429b440000, 0x174197511429b440000, 0x4d28c63a1429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 524, 266], checked_leaf (checkRow_sound (codes := [0x16199a216c29b440000, 0x161ed0a16c29b440001, 0x454308c16c29b440000, 0x15432b416c29b440000, 0x161d3600ac29b440000, 0x161d3808ac29b440000, 0x4743a0c0ac29b440000, 0x161dd2a12c29b440000, 0x2743b8a12c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 524, 515], checked_leaf (checkRow_sound (codes := [0xf19a9958a1429b440040, 0x1a9d698e881429b4400c0, 0x756ee860a1429b440020, 0x176bad86301429b440000, 0x171b7181ca1429b440020, 0x6e75d94881429b440020, 0x176b6e85c01429b440000, 0x71b8516311429b440020, 0x7577084511429b440020, 0x7592e843a1429b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 524], checked_children (n := 0) [row392, row393, row394] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 259], checked_leaf (checkRow_sound (codes := [0x1d0cd44a1329b440000, 0x1d6530581329b440001, 0x1d6406d81329b440001, 0x1c21b6581329b440000, 0x1d6992881329b440000, 0x6bad90c01329b440000, 0x1ba1b04a1329b440000, 0x6b6e90c01329b440000, 0x1ba512881329b440000, 0x592e908a1329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 261], checked_leaf (checkRow_sound (codes := [0x6b2d06042329b440000, 0x1d8eb4282329b440000, 0x5d7634282329b440000, 0x1b31d6202329b440000, 0x1db1a8582329b440000, 0x1b0036a12329b440000, 0x1b303408a329b440000, 0x1ba5220aa329b440000, 0x1b7036a12329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 266], checked_leaf (checkRow_sound (codes := [0x6b2d04442329b440000, 0x434d9aa02329b440006, 0x5dae06a82329b440000, 0x159957502429b440000, 0x1c31b6a12329b440000, 0x153035512329b440000, 0x1dac2250a329b440000, 0x57ab801aa429b440000, 0x15ad08582329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 268], checked_leaf (checkRow_sound (codes := [0x1c29962a2329b440000, 0x1d6994282329b440000, 0x2b35a5402329b440000, 0x1a3535082329b440000, 0x1759832a2429b440000, 0x6b6e86202329b440000, 0x142b2b0a2429b440000, 0x161d3680a429b440000, 0x19683050a329b440000, 0x4743a0d0a429b440000, 0x161dd6212529b440000, 0x4d28c62a2329b440000, 0x1d6839582329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 274], checked_leaf (checkRow_sound (codes := [0x6b2d10440b29b440000, 0x5daea2280b29b440000, 0x2a36b1080b29b440000, 0x4da0b6a80b29b440000, 0x6bad92200b29b440000, 0x6bad92200b29b440000, 0x5928d0508b29b440000, 0x6906b0508b29b440000, 0x4d289a2a0b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 522], checked_leaf (checkRow_sound (codes := [0x176b2d04442329b440000, 0xf434d9aa02329b4400e6, 0x131d2d062a2329b4400c1, 0x151d29c14a2329b4400c0, 0x171da916a12329b4400c0, 0x1a953035512329b440000, 0x1a9dac2250a329b4400c0, 0x75935801aa329b440020, 0x715ad08582329b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545, 530], checked_leaf (checkRow_sound (codes := [0x176b2d10440b29b440000, 0xcddaea2280b29b440160, 0x72a36b1080b29b440020, 0x74da0b6a80b29b4400c0, 0x176bad92200b29b440000, 0x176bad92200b29b440000, 0x135928d0508b29b440000, 0x12e906b0508b29b440000, 0x6cd289a2a0b29b4400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545], checked_children (n := 0) [row384, row385, row386, row387, row388, row389, row390] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 259], checked_leaf (checkRow_sound (codes := [0x16e636501429b440001, 0x682d203b1429b440000, 0x1799b6881429b440000, 0x56ee861014a9b440000, 0x6b7586301429b440000, 0x679eb4811429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 261], checked_leaf (checkRow_sound (codes := [0x1c29a1c52c29b440000, 0x16e636202c29b440001, 0x2c34d5322c89b440000, 0x56ee86200ca9b440000, 0x275c05022c89b440000, 0x579894808c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 266], checked_leaf (checkRow_sound (codes := [0x6bacac140c89b440000, 0x56e6b4a00c89b440001, 0x2a2dc9820c89b440000, 0x2b74a9900c89b440000, 0x6381b42a0c89b440000, 0x63b0353a0c89b440000, 0x679d82908c89b440000, 0x576b80028c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 268], checked_leaf (checkRow_sound (codes := [0x1799b4282c29b440000, 0x56ee30a024a9b440000, 0x6b7531a02429b440000, 0x2a2d89820c89b440000, 0x659e44512c29b440000, 0x542b88520c89b440000, 0x535884508c89b440000, 0x5835043aa429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 273], checked_leaf (checkRow_sound (codes := [0x6a2d21852429b440000, 0x5798a4282c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 274], checked_leaf (checkRow_sound (codes := [0x6a2d0e050c29b440000, 0x16e6b2a00c29b440001, 0x597615a10c29b440000, 0x5798a2a80c29b440000, 0x56ee90a00ca9b440000, 0x6b7591a00c29b440000, 0x679d02a10c29b440000, 0x579894108c89b440000, 0x576314088c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 289], checked_leaf (checkRow_sound (codes := [0x654036511c29b440000, 0x694036a11c29b440000, 0x1941d5511c29b440000, 0x1c29962a1c29b440000, 0x5c2e862a1c29b440000, 0x182d310a1c29b440000, 0x156039515c29b440000, 0x6b7014129c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 517], checked_leaf (checkRow_sound (codes := [0x176b74c5840c89b440001, 0x1756e6a6a00c89b440041, 0x172b74a5300c89b440020, 0x756e0a72a0c89b4400e0, 0xb179c150a0c89b440000, 0x1ad79894808c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 524], checked_leaf (checkRow_sound (codes := [0xb65acac1a0c89b440000, 0x1726f4aa900c89b440040, 0x17537435a00c89b440020, 0x172a2d89820c89b440000, 0x15d35cc42a0c89b440020, 0x19d42b88520c89b440000, 0x19d35884508c89b440000, 0x1ae37086b08c89b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546, 529], checked_leaf (checkRow_sound (codes := [0x7575c04540c89b440020, 0xf1c2c35aa0c89b4400e0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546], checked_children (n := 0) [row373, row374, row375, row376, row377, row378, row379, row380, row381, row382] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 259], checked_leaf (checkRow_sound (codes := [0x1675b8481329b440000, 0x176636c01329b440001, 0x176616881329b440000, 0x178d96881329b440000, 0x174ed4481329b440000, 0x5774860a1329b440000, 0x57ac86501329b440000, 0x178db2c01329b440000, 0x67b5a0c81329b440000, 0x17a894581329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 261], checked_leaf (checkRow_sound (codes := [0x1b4895842429b440000, 0x1675b8282329b440000, 0x176636a02329b440001, 0x178e95502329b440000, 0x154ad6b02429b440000, 0x174ed4282329b440000, 0x6635a6a12329b440000, 0x2730a5512329b440000, 0x172915612329b440000, 0x1701a288a329b440000, 0x1701b280a329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 266], checked_leaf (checkRow_sound (codes := [0x572834442329b440000, 0x1672d28a2329b440000, 0x177536202329b440001, 0x27352ac02329b440000, 0x17b514282329b440000, 0x178eaa502329b440000, 0x160dbaa12329b440000, 0x65b540d82329b440000, 0x5500a8d12329b440000, 0x15b10ac16329b440000, 0x1621b600a329b440000, 0x1621a288a329b440000, 0x5744a0c0a329b440000, 0x15a842e82329b440000, 0x2770b4a82329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 268], checked_leaf (checkRow_sound (codes := [0x178d902a2329b440000, 0x174cd4282329b440000, 0x174eb8282329b440000, 0x1629ca882329b440000, 0x276e2a502329b440000, 0x1629ca882329b440000, 0x174e1aa82329b440000, 0x676ca4282329b440000, 0x542e44582329b440000, 0x142958582329b440000, 0x1629b600a329b440000, 0x1629c288a329b440000, 0x474506c0a329b440000, 0x162eb2a12329b440000, 0x2745c6a12329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 273], checked_leaf (checkRow_sound (codes := [0x562c22852329b440000, 0x1675b8212329b440000, 0x274635512329b440000, 0x178d16a12329b440000, 0x174ed4212329b440000, 0x277085516329b440000, 0x178db2a02329b440000, 0x442d888a2329b440000, 0x1a21d580a429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 274], checked_leaf (checkRow_sound (codes := [0x572894440b29b440000, 0x1766b6200b29b440001, 0x272e884a0b29b440000, 0x1774b4280b29b440001, 0x4705a2a80b29b440000, 0x57a5902a0b29b440000, 0x2634aa880b29b440000, 0x577594280b29b440000, 0x676c94280b29b440000, 0x5424a8580b29b440000, 0x673512c08b29b440000, 0x5744a2408b29b440000, 0x2770b6280b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 276], checked_leaf (checkRow_sound (codes := [0x170594440b29b440000, 0x1776a2280b29b440000, 0x14b4ba0a0b29b440000, 0x17b4aac00b29b440000, 0x17b4aac00b29b440000, 0x17acb4280b29b440000, 0x1776a2280b29b440000, 0x17ad96200b29b440000, 0x17b4a8580b29b440000, 0x17b4a8580b29b440000, 0x17ad96200b29b440000, 0x1776a2280b29b440000, 0x15b442d80b29b440000, 0x15b442d80b29b440000, 0x162596008b29b440000, 0x1705b0408b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 289], checked_leaf (checkRow_sound (codes := [0x160d82852329b440000, 0x166ed4212329b440000, 0x477036a12329b440000, 0x178eb1502329b440000, 0x6625a6a12329b440000, 0x174ed4212329b440000, 0x277505512329b440000, 0x17b115512329b440000, 0x178db2a02329b440000, 0x15b1a84a2329b440000, 0x1621b280a329b440000, 0x5744a0c0a329b440000, 0x17a0b02a2329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 290], checked_leaf (checkRow_sound (codes := [0x576020d42389b440000, 0x1731b2a02329b440001, 0x577034222389b440000, 0x2766a8522389b440000, 0x178db4282329b440000, 0x577430a023a9b440000, 0x276e28582329b440000, 0x262c2a822389b440000, 0x67b5a4212329b440000, 0x65402a836389b440000, 0x5784a410a389b440000, 0x576c0082a389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 515], checked_leaf (checkRow_sound (codes := [0x129675b8481329b440160, 0x13176636c01329b440041, 0x7176616881329b440020, 0x13178d96881329b440040, 0x12974ed4481329b4400e0, 0x75774860a1329b440020, 0x757ac86501329b440020, 0x13178db2c01329b440020, 0x6e7b5a0c81329b440020, 0x717a894581329b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 529], checked_leaf (checkRow_sound (codes := [0x7562c22852329b440020, 0x16166ed4212329b4400c0, 0x13274635512329b440000, 0x7662c86a16329b440020, 0x12974ed4212329b4400c0, 0x13277085516329b440000, 0x13178db2a02329b440020, 0x19c42d888a2329b440000, 0x171621b280a329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 530], checked_leaf (checkRow_sound (codes := [0x7572894440b29b440020, 0x131766b6200b29b440041, 0x7272e884a0b29b440020, 0x171774b4280b29b440021, 0x74705a2a80b29b440020, 0x757a5902a0b29b440020, 0x172634aa880b29b440000, 0x7577594280b29b440020, 0x6e76c94280b29b440020, 0x19d424a8580b29b440000, 0x6e73512c08b29b440020, 0x1ad744a2408b29b440000, 0x1aa770b6280b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552, 532], checked_leaf (checkRow_sound (codes := [0x17170594440b29b440020, 0x129776a2280b29b440160, 0x1594b4ba0a0b29b440020, 0xb17b4aac00b29b440000, 0xb17b4aac00b29b440000, 0x1317acb4280b29b440040, 0x129776a2280b29b4400e0, 0x1317ad96200b29b440040, 0xb17b4a8580b29b440000, 0xb17b4a8580b29b440000, 0x1317ad96200b29b440020, 0x129776a2280b29b440020, 0x1995b442d80b29b440000, 0x1995b442d80b29b440000, 0x17162596008b29b440000, 0x1a9705b0408b29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552], checked_children (n := 0) [row359, row360, row361, row362, row363, row364, row365, row366, row367, row368, row369, row370, row371] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 259], checked_leaf (checkRow_sound (codes := [0x2da94e812429b440000, 0x1d68323a1429b440001, 0x59b505d11429b440000, 0x59b506b11429b440000, 0x43a9a58114a9b440000, 0x2b66c5302429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 266], checked_leaf (checkRow_sound (codes := [0x6b682c442429b440000, 0x26c4a8e14c89b440000, 0x1d6831aa2429b440001, 0x2db409d22c89b440000, 0x5418a8d12429b440000, 0x459d28522c89b440000, 0x59ac00baa429b440000, 0x279d12a20c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 268], checked_leaf (checkRow_sound (codes := [0x59b02ea12c29b440000, 0x26f02ac12c29b440000, 0x29b029d12c29b440000, 0x1d8109cb2c29b440000, 0x43ad2c210ca9b440000, 0x541846512c29b440000, 0x459d42d20c89b440000, 0x43052c408ca9b440000, 0x582d0730a429b440000, 0x236629d00c89b440000, 0x2b7589820c89b440000, 0x441c54d22c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 289], checked_leaf (checkRow_sound (codes := [0x6b6830441c29b440000, 0x2da954411c29b440000, 0x1d68322a1c29b440001, 0x1d4e114a1c29b440000, 0x1948142b1c29b440000, 0x5970042b1c29b440000, 0x1569004b1c29b440000, 0x43a9a4211ca9b440000, 0x15a9084b1c29b440000, 0x598584109ca9b440000, 0x59ac00ca9c29b440000, 0x2b66c5401c29b440000, 0x2b7531021c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 290], checked_leaf (checkRow_sound (codes := [0x46e820c42ca9b440000, 0x66e034222c89b440000, 0x282e29912ca9b440000, 0x46c522a82c29b440000, 0x26e6284a2c29b440000, 0x26e028522c89b440000, 0x1541ca312c29b440000, 0x475c0082ac89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 296], checked_leaf (checkRow_sound (codes := [0x476820c41ca9b440000, 0x262528e15c89b440000, 0x672834221c89b440000, 0x27a5c8521c89b440000, 0x462d22a81c29b440000, 0x27852ac11c29b440000, 0x2735284a1c29b440000, 0x2701a8521c89b440000, 0x540546511c29b440000, 0x458154035c89b440000, 0x4760a0829c89b440000, 0x27a894a21c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 515], checked_leaf (checkRow_sound (codes := [0x668290f511429b4400c0, 0x131d68323a1429b4400c1, 0x759b505d11429b440020, 0x759b506b11429b440020, 0xf43a9a58114a9b440040, 0x74d84a63a1429b4400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 522], checked_leaf (checkRow_sound (codes := [0x174b68cc140c89b440000, 0x726f4a8d00c89b440020, 0x132b66a9820c89b440020, 0x132baca9900c89b440020, 0x19c586a81a0c89b440000, 0x114381ab3a0c89b440020, 0x1ac75c14028c89b440000, 0x1aa79d12a20c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560, 524], checked_leaf (checkRow_sound (codes := [0x1343b52c2a0c89b440020, 0xb16e5c88a0c89b440000, 0x1743a535a00c89b440020, 0x1326e0a8520c89b440000, 0x131bac0caa0c89b440020, 0x11955d581a0c89b440000, 0x1ac57554320c89b440000, 0x131b65cc808c89b440000, 0x1ac374a4308c89b440000, 0x132b74a9900c89b440020, 0x172b7589820c89b440000, 0x19a39886aa0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560], checked_children (n := 0) [row349, row350, row351, row352, row353, row354, row355, row356, row357] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 259], checked_leaf (checkRow_sound (codes := [0x158dce812229b440000, 0x14e637502229b440001, 0x5531ce812229b440000, 0x653522b12229b440000, 0x159997502229b440000, 0x659e80da2229b440000, 0x55a4a5d02229b440000, 0x15a4143a2229b440000, 0x6504c75a2229b440000, 0x5534a6b02229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 261], checked_leaf (checkRow_sound (codes := [0x158dac682229b440000, 0x16ee36a02429b440001, 0x5429af082229b440000, 0x179999502529b440000, 0x1b61d5302429b440000, 0x6545c7582229b440000, 0x157036b12229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 266], checked_leaf (checkRow_sound (codes := [0x158e728a2229b440000, 0x64f53a882229b440000, 0x551e3ac02229b440000, 0x643535882229b440000, 0x1599ba502229b440000, 0x1599ba502229b440000, 0x659e14896229b440000, 0x550314d12229b440000, 0x153036b12229b440000, 0x15ad01d82229b440000, 0x557314d82229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 268], checked_leaf (checkRow_sound (codes := [0x17591a2a2429b440000, 0x455dc4582229b440000, 0x552e2ec02229b440000, 0x542bc4582229b440000, 0x142b38582229b440000, 0x1435b1e12229b440000, 0x1741baa12429b440000, 0x552839ca2229b440000, 0x156839d82229b440000, 0x6543a6e12229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 273], checked_leaf (checkRow_sound (codes := [0x430dcea02429b440006, 0x45a9cc512229b440000, 0x275839512529b440000, 0x179996a02429b440000, 0x6b6e85a02429b440000, 0x442bb08a2229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 274], checked_leaf (checkRow_sound (codes := [0x14ed96600a29b440001, 0x543676080a29b440000, 0x551d97400a29b440000, 0x643595880a29b440000, 0x659ea2580a29b440000, 0x55a4aec00a29b440000, 0x542394580a29b440000, 0x6545da580a29b440000, 0x5534b5c00a29b440000, 0x557316580a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 276], checked_leaf (checkRow_sound (codes := [0x15ad7a080a29b440000, 0x14ecd60c0a29b440000, 0x142e72880a29b440000, 0x155cb7400a29b440000, 0x153595c00a29b440000, 0x159cbac00a29b440000, 0x1585c2580a29b440000, 0x15340eca0a29b440000, 0x15b082d80a29b440000, 0x1434b4380a29b440000, 0x1546da580a29b440000, 0x1574b5880a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 289], checked_leaf (checkRow_sound (codes := [0x158dba081a29b440000, 0x5431d6081a29b440000, 0x643532881a29b440000, 0x1531b2c01a29b440000, 0x15a1a2cc1a29b440000, 0x55a4a6c01a29b440000, 0x143436881a29b440000, 0x15ad10581a29b440000, 0x5534a6c01a29b440000, 0x157436881a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 290], checked_leaf (checkRow_sound (codes := [0x44cdda902289b440001, 0x542901eb2229b440000, 0x6434b9d22289b440000, 0x659ea4512229b440000, 0x542b84522289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 296], checked_leaf (checkRow_sound (codes := [0x146e728c2229b440000, 0x156996601a29b440001, 0x154cb7401a29b440000, 0x6421b7081a29b440000, 0x154cb7401a29b440000, 0x158cbac01a29b440000, 0x65b506581a29b440000, 0x5424a4581a29b440000, 0x15b182d81a29b440000, 0x15a883581a29b440000, 0x5570a6581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 304], checked_leaf (checkRow_sound (codes := [0x558e74412229b440000, 0x26c528e16489b440000, 0x1d4191aa2529b440001, 0x2db0a9d22489b440000, 0x43a92c6122a9b440000, 0x5418a6512229b440000, 0x459d22d22289b440000, 0x556639c02229b440000, 0x456021d22289b440000, 0x441cb4d22289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 321], checked_leaf (checkRow_sound (codes := [0x158d7a882229b440000, 0x14e532e02229b440001, 0x140c7a8a2229b440000, 0x155997502229b440000, 0x6435318a2229b440000, 0x1531b1d02229b440000, 0x15ad81d12229b440000, 0x65ac07582229b440000, 0x453585d02229b440000, 0x153031d16229b440000, 0x453310da2229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 517], checked_leaf (checkRow_sound (codes := [0x17158daf082229b4400c0, 0x1994ed32e02229b440021, 0x17140caf0a2229b4400c0, 0x19955996e02229b440000, 0x171531b2b02229b440020, 0x5e545c7582229b440020, 0x17157036b12229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 524], checked_leaf (checkRow_sound (codes := [0x1a15710f582229b440000, 0x5c55dc4582229b440020, 0x7552e2ec02229b440020, 0x19d42bc4582229b440000, 0x15942b38582229b440000, 0x715ad11d12229b440020, 0x15957190616229b440000, 0x7552839ca2229b4400c0, 0x1a956839d82229b4400c0, 0x19c533a4416229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 529], checked_leaf (checkRow_sound (codes := [0x16154ecc512229b4400c0, 0x13140dce882229b4400c0, 0x199599b3502229b440000, 0x199599b3502229b440000, 0x745ad85d02229b440020, 0x19c42bb08a2229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 532], checked_leaf (checkRow_sound (codes := [0x1715ad7a080a29b4400c0, 0x1594ecd60c0a29b440020, 0x13142e72880a29b4400c0, 0x19955cb7400a29b440000, 0x17153595c00a29b440020, 0x19959cbac00a29b440000, 0x119585c2580a29b440020, 0x1715340eca0a29b440020, 0x1995b082d80a29b440000, 0x1a9434b4380a29b440000, 0x159546da580a29b440020, 0x171574b5880a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 545], checked_leaf (checkRow_sound (codes := [0x17158dba081a29b4400c0, 0x75431d6081a29b4400c0, 0x7643532881a29b440020, 0x171531b2c01a29b440020, 0x1715a1a2cc1a29b440000, 0x755a4a6c01a29b440020, 0x1a943436881a29b440000, 0x715ad10581a29b440020, 0x75534a6c01a29b440020, 0x17157436881a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 552], checked_leaf (checkRow_sound (codes := [0x1a146e728c2229b4400c0, 0x19956996601a29b440021, 0x19954cb7401a29b440000, 0x5e421b7081a29b440020, 0x19954cb7401a29b440000, 0x19958cbac01a29b440000, 0x5e5b506581a29b440020, 0x19d424a4581a29b440000, 0x1995b182d81a29b440000, 0x1995a883581a29b440000, 0x19d570a6581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578, 560], checked_leaf (checkRow_sound (codes := [0x7558e74412229b4400c0, 0x19c4f538c022a9b440000, 0xcd54191ea2229b440160, 0x745b0b9d22289b4400c0, 0x755742ec02229b440020, 0x19d418a6512229b440000, 0x19c59d22d22289b440000, 0x755a535c02229b440020, 0x17456021d22289b440000, 0x19c41cb4d22289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578], checked_children (n := 0) [row329, row330, row331, row332, row333, row334, row335, row336, row337, row338, row339, row340, row341, row342, row343, row344, row345, row346, row347] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 259], checked_leaf (checkRow_sound (codes := [0x16cda3581429b440000, 0x46f5d4881429b440000, 0x1b8dd5c01429b440000, 0x16c5c2895429b440000, 0x160db3415429b440000, 0x4d45c6b81429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 261], checked_leaf (checkRow_sound (codes := [0x16c1a288a429b440000, 0x16c1b600a429b440000, 0x1b41b180a429b440000, 0x4785a4216429b440000, 0x1530a83a2429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 266], checked_leaf (checkRow_sound (codes := [0x16c802e8ac35b440000, 0x66e808c0ac31b440000, 0x261c00d8ac35b440000, 0x17590108ac31b440000, 0x16d10ac82c35b440000, 0x16f10b282c35b440000, 0x641d10d82c29b440000, 0x14f0434a2c29b440000, 0x455e08d82c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 268], checked_leaf (checkRow_sound (codes := [0x16cd1aa82c29b440000, 0x46f6a4282c29b440000, 0x1b8eae202c29b440000, 0x541c44582c29b440000, 0x141958582c29b440000, 0x16c11448ac29b440000, 0x16c1b040ac29b440000, 0x1b418c40ac29b440000, 0x57588408ac29b440000, 0x16c614296c29b440000, 0x160d9a216c29b440000, 0x4d4635a82c29b440000, 0x1d01c9ca2c29b440000, 0x2618c4296c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 273], checked_leaf (checkRow_sound (codes := [0x16ced6a02429b440000, 0x2d45c5d0a431b440000, 0x441ea88a2429b440000, 0x1db115d0a429b440000, 0x2d70a5a16431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 274], checked_leaf (checkRow_sound (codes := [0x46f5d4280c29b440000, 0x1b8dce202c29b440000, 0x541ca8580c29b440000, 0x16c1b440a429b440000, 0x1b41ac40a429b440000, 0x5758b0088c29b440000, 0x160dba216429b440000, 0x4d45d5a80c29b440000, 0x2618b8294c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 276], checked_leaf (checkRow_sound (codes := [0x16ed1aa80c29b440000, 0x16edd02a0c29b440000, 0x1baeae200c29b440000, 0x141d58580c29b440000, 0x141d58580c29b440000, 0x16c514488c29b440000, 0x16c5b0408c29b440000, 0x1b458c408c29b440000, 0x162d9a214c29b440000, 0x1d05c9ca0c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 289], checked_leaf (checkRow_sound (codes := [0x16cdc32a2429b440000, 0x1b8dd6201c29b440000, 0x1419ab0a2429b440000, 0x16c1a048ac29b440000, 0x1b41b0409c29b440000, 0x5618b088ac29b440000, 0x16c5a329ac29b440000, 0x4d45c6a81c29b440000, 0x1d01b94a1c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 290], checked_leaf (checkRow_sound (codes := [0x66e5a42a2429b440000, 0x1419a86a2429b440000, 0x16c1b440a429b440000, 0x5758a408a429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 296], checked_leaf (checkRow_sound (codes := [0x166d1aa81c29b440000, 0x47aea4281c29b440000, 0x542544581c29b440000, 0x140d58581c29b440000, 0x160d14489c29b440000, 0x160db0409c29b440000, 0x574584089c29b440000, 0x162e14295c29b440000, 0x2605c4295c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 304], checked_leaf (checkRow_sound (codes := [0x69ad2ea02429b440000, 0x44ee446a2429b440000, 0x154e583a2429b440000, 0x1a0dac40a429b440000, 0x69b5a430a429b440000, 0x2bad29c02429b440000, 0x158541ca2429b440000, 0x26c6c6aa2429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 321], checked_leaf (checkRow_sound (codes := [0x19b5a1e11429b440000, 0x27a5a4415429b440000, 0x2b35a5c01429b440000, 0x1b71b5881429b440000, 0x275eb4811429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 322], checked_leaf (checkRow_sound (codes := [0x16cd0b4a1431b440000, 0x44f5c4581429b440000, 0x55a52ec01429b440000, 0x541ca4581429b440000, 0x1419b8581429b440000, 0x1568c1d81429b440000, 0x160db5611439b440000, 0x454539d81429b440000, 0x1d41b5a81431b440000, 0x441dc4095429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 324], checked_leaf (checkRow_sound (codes := [0x16c8ca5a1431b440000, 0x14c852ea1431b440000, 0x26302a5a1431b440000, 0x443046ba1431b440000, 0x1986a1aa1431b440000, 0x16409aaa1431b440000, 0x27b5214a1431b440000, 0x1746a1581431b440000, 0x474606d09431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 515], checked_leaf (checkRow_sound (codes := [0x13198da1d81429b440020, 0x666e5b08a1429b440020, 0x74b75a5c01429b440020, 0x1316f5a0599429b440000, 0x74785a4415429b440020, 0x74b75a4381429b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 517], checked_leaf (checkRow_sound (codes := [0xb1a30b9ca1431b440000, 0x1a16e90a5a1431b440000, 0xb182911da1431b440000, 0x727a806ca1431b440020, 0x1a9d41aab81431b4400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 530], checked_leaf (checkRow_sound (codes := [0x666e5b02a0c29b440020, 0x1369a5aea00c29b440000, 0x19d41ca8580c29b440000, 0x1ad6c6b0408c29b440000, 0x174b06ac408c29b440000, 0x1ad758b0088c29b440000, 0x74635ba214c29b4400c0, 0x6cd45d5a80c29b4400c0, 0x132618b8294c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 532], checked_leaf (checkRow_sound (codes := [0x1a16ed1aa80c29b440000, 0x1a16edd02a0c29b440020, 0x131baeae200c29b440000, 0x15941d58580c29b440000, 0x15941d58580c29b440000, 0x1716c514488c29b440000, 0x1a96c5b0408c29b440000, 0x171b458c408c29b440000, 0xf162d9a214c29b4400e0, 0x191d05c9ca0c29b4400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 545], checked_leaf (checkRow_sound (codes := [0x1a16cda3282c29b440000, 0x131b8dd6201c29b440000, 0x159419ab082c29b440000, 0x1716c1a048ac29b440000, 0x171b41b0409c29b440000, 0x75618b088ac29b440020, 0xa16f5a1612c29b440000, 0x6cd45c6a81c29b4400c0, 0x191d01b94a1c29b4400c0]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584, 546], checked_leaf (checkRow_sound (codes := [0x6e6f5a4409431b440020, 0x199419b4581431b440000, 0x1a16e912aa1431b440000, 0x1a443206ba1431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584], checked_children (n := 0) [row308, row309, row310, row311, row312, row313, row314, row315, row316, row317, row318, row319, row320, row321, row322, row323, row324, row325, row326, row327] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033], checked_children (n := 1) [row307, row328, row348, row358, row372, row383, row391, row395, row399] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 577, 259], checked_leaf (checkRow_sound (codes := [0x5525d5902229b440006, 0x2348d5d12229b440000, 0x2d36a2962229b440000, 0x271ea0522229b440000, 0x2a26b4862229b440000, 0x2b30b5822229b440000, 0x2ba4b5902229b440000, 0x239c235a2229b440000, 0x2720ba822229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 577, 265], checked_leaf (checkRow_sound (codes := [0x556498d01a29b440006, 0x234cd6881a29b440000, 0x2b2e94c01a29b440000, 0x2a2cd6021a29b440000, 0x2dac821a1a29b440000, 0x2c24b6c21a29b440000, 0x294496c21a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 577, 289], checked_leaf (checkRow_sound (codes := [0x5564d0d01a29b440006, 0x2a2e96021a29b440000, 0x2bacb2101a29b440000, 0x2b30b4421a29b440000, 0x2ba4b4c01a29b440000, 0x237006c81a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 577], checked_children (n := 0) [row303, row304, row305] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578, 289], checked_leaf (checkRow_sound (codes := [0x556dd0881a29b440000, 0x642cb6021a29b440000, 0x55ac96101a29b440000, 0x5534b4c01a29b440000, 0x65a4b4421a29b440000, 0x556414181a29b440000, 0x658686ca1a29b440000, 0x63b032d81a29b440000, 0x5530b4421a29b440000, 0x55a4b4c01a29b440000, 0x537006581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578, 296], checked_leaf (checkRow_sound (codes := [0x456cb0e01a29b440001, 0x45a5a6601a29b440000, 0x6425ba021a29b440000, 0x5564ba101a29b440000, 0x55a5b8c01a29b440000, 0x45acc0d81a29b440000, 0x55b4a2981a29b440000, 0x652c16c21a29b440000, 0x55a882981a29b440000, 0x55acc6c01a29b440000, 0x434cc3581a29b440000, 0x55b580d81a29b440000, 0x537183581a29b440000, 0x5505d4421a29b440000, 0x5565d4c01a29b440000, 0x5341d3581a29b440001, 0x5544b2c21a29b440000, 0x55b0b2981a29b440000, 0x53a833581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578, 321], checked_leaf (checkRow_sound (codes := [0x5576ac882229b440000, 0x452e8cd02229b440001, 0x643594862229b440000, 0x45a4a5d02229b440000, 0x6434b5822229b440000, 0x45a4ae902229b440000, 0x542894872229b440000, 0x554095832229b440000, 0x45a58cd02229b440000, 0x4398366a2229b440001, 0x64289602e229b440000, 0x55758210e229b440000, 0x5574a2322229b440000, 0x45b3129a2229b440000, 0x5370063a2229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578, 545], checked_leaf (checkRow_sound (codes := [0x13556dd0881a29b4400c0, 0x13642cb6021a29b440020, 0x1755ac96101a29b440020, 0xf5534b4c01a29b440040, 0x1ae5a4b4421a29b440020, 0x1ad56414181a29b440000, 0x7658686ca1a29b440020, 0x1563b032d81a29b440020, 0x135530b4421a29b440020, 0x755a4b4c01a29b440020, 0x19537006581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578, 552], checked_leaf (checkRow_sound (codes := [0x19c56cb0e01a29b440021, 0x19c5a5a6601a29b440000, 0x11e425ba021a29b440020, 0x19d564ba101a29b440000, 0x19d5a5b8c01a29b440000, 0x15c5acc0d81a29b440040, 0x19d5b4a2981a29b440000, 0x19e52c16c21a29b440020, 0x19d5a882981a29b440000, 0x19d5acc6c01a29b440000, 0x15434cc3581a29b440020, 0x19d5b580d81a29b440000, 0x19537183581a29b440000, 0x19d505d4421a29b440000, 0x19d565d4c01a29b440000, 0x195341d3581a29b440021, 0x19d544b2c21a29b440000, 0x19d5b0b2981a29b440000, 0x1953a833581a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578], checked_children (n := 0) [row297, row298, row299, row300, row301] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 261], checked_leaf (checkRow_sound (codes := [0x4d6c12b08c29b440000, 0x696c12b08c29b440000, 0x44150b460c31b440000, 0x4aa8a2260c31b440000, 0x64151508cc31b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 273], checked_leaf (checkRow_sound (codes := [0x2da8b5c08c31b440000, 0x6a300ac68c31b440000, 0x275e16508c31b440000, 0x556e19c80c29b440000, 0x44150b162431b440000, 0x622d32b0a429b440000, 0x4aa8a0a62431b440000, 0x296e09d10c29b440000, 0x261d82a10c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 276], checked_leaf (checkRow_sound (codes := [0x2345d5c08c31b440000, 0x634055c08c31b440000, 0x638054468c31b440000, 0x23a8b2b08c31b440000, 0x53a808388c31b440000, 0x536815c88c29b440000, 0x636895c08c29b440000, 0x421056560c31b440000, 0x622d95c08c29b440000, 0x428512a60c31b440000, 0x23684f510c29b440000, 0x42e8d7210c29b440000, 0x2350a058cc31b440000, 0x221d19510c29b440000, 0x223515310c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 289], checked_leaf (checkRow_sound (codes := [0x2da8a6c09c31b440000, 0x523101589c31b440000, 0x4d6c1590a429b440000, 0x6bad0232a429b440000, 0x622d32c09c29b440000, 0x456841d22429b440000, 0x296e08d11c29b440000, 0x223522a11c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 290], checked_leaf (checkRow_sound (codes := [0x634815c09431b440000, 0x638814469431b440000, 0x53a900389431b440000, 0x696c1590a429b440000, 0x44151a161431b440000, 0x59ad0032a429b440000, 0x682d9590a429b440000, 0x42f11aa12c29b440000, 0x6550a042d431b440000, 0x64151418d431b440000, 0x522d21311431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 304], checked_leaf (checkRow_sound (codes := [0x626aa2c62429b440000, 0x443540ba2429b440000, 0x434e433a2429b440000, 0x420da2c0a429b440000, 0x46e8a052a429b440000, 0x43a9a1d0a429b440000, 0x642aa2c22429b440000, 0x420d56c0e429b440000, 0x458556b22429b440000, 0x26c6d51a2429b440000, 0x2201d53a2429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 321], checked_leaf (checkRow_sound (codes := [0x234802571429b440000, 0x296801d31429b440000, 0x296e0cd11429b440000, 0x52e90b415431b440000, 0x2a281ac2d429b440000, 0x2a2e0298d429b440000, 0x2a2d02b31429b440000, 0x261d82911429b440000, 0x223522b11429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 322], checked_leaf (checkRow_sound (codes := [0x6435c5d81429b440000, 0x420dc1d81429b440000, 0x65a5a0c61429b440000, 0x5544a0b81429b440000, 0x6381b5381431b440000, 0x556014c61429b440000, 0x55a815c21429b440000, 0x5574acc01429b440000, 0x42f1a2e11429b440000, 0x6528a042d429b440000, 0x642e1418d429b440000, 0x642d14331429b440000, 0x555e82911429b440000, 0x53ae22b11429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 324], checked_leaf (checkRow_sound (codes := [0x2a05519a1431b440000, 0x5405519a1431b440000, 0x458556161431b440000, 0x2985b1321431b440000, 0x5540519a1431b440000, 0x4b4510a61431b440000, 0x698515a21431b440000, 0x438d0e2a1431b440000, 0x62c8b32a1431b440000, 0x69451022d431b440000, 0x6545a018d431b440000, 0x6945a0329431b440000, 0x561d12909431b440000, 0x221916a11431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 517], checked_leaf (checkRow_sound (codes := [0x1acd6c12b08c29b4400c0, 0x1ae96c12b08c29b440020, 0x1ac4150b460c31b440020, 0x174aa8a2260c31b440040, 0x1ae4151508cc31b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 529], checked_leaf (checkRow_sound (codes := [0x72da8b5c08c31b4400c0, 0x6e828aa068c31b440020, 0x72835023a8c31b440020, 0x6cb6e19c08c29b4400c0, 0xa643412d60c29b440000, 0x1ad97590308c29b440000, 0x755a042c60c29b440020, 0x72bac09c14c29b440020, 0x1aa61d82a10c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 532], checked_leaf (checkRow_sound (codes := [0x172345d5c08c31b4400c0, 0x1ae34055c08c31b440020, 0x1ae38054468c31b440020, 0x1a23a8b2b08c31b440000, 0x1ad3a808388c31b440000, 0xf536815c88c29b440080, 0x1ae36895c08c29b440020, 0x19421056560c31b440000, 0x12e22d95c08c29b440020, 0x17428512a60c31b440040, 0x174356ae200c31b440000, 0x11c2e8d7210c29b440020, 0x192350a058cc31b440000, 0x19c21a16c08c31b440000, 0x1aa23515310c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 545], checked_leaf (checkRow_sound (codes := [0x72da8a6c09c31b4400c0, 0x17523101589c31b440020, 0x1a2d5511915431b4400c0, 0x1729aa02335431b440020, 0x12e92dc2909c29b440000, 0x176b6841c21431b440000, 0x7296e08d11c29b440020, 0x1aa23522a11c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584, 546], checked_leaf (checkRow_sound (codes := [0x1ae34815c09431b440020, 0x76a3014c69431b440020, 0x1ad3a900389431b440000, 0x1a5410b19a1431b440000, 0x1ad82e10a61431b440000, 0x1a5582b2b21431b440000, 0x1a5542119a1431b440000, 0x9e2f1154a1431b440020, 0xb6a281542d431b440020, 0x176a2e0118d431b440000, 0x1ad22d21311431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584], checked_children (n := 0) [row282, row283, row284, row285, row286, row287, row288, row289, row290, row291, row292, row293, row294, row295] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034], checked_children (n := 1) [row281, row296, row302] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 2) [row280, row306, row400] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 517], checked_children (n := 1) [row278] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 261, 131], checked_leaf (checkRow_sound (codes := [0x19020ba22b1b440000, 0x1622b302991b440000, 0xaeb0b01191b440000, 0x12a2f1022b1b440000, 0x19020ba14b1b440000, 0x1ac2ab00a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 261], checked_children (n := 0) [row276] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 265, 133], checked_leaf (checkRow_sound (codes := [0x19020ca13b1b440000, 0x1622b500b91b440000, 0xaeb0a00b91b440000, 0x156b0902351b440000, 0x19554880bb1b440000, 0x12a2f4011b1b440000, 0x19020aa23b1b440000, 0x1ac2a901391b440000, 0x15094840b91b440000, 0x1a5050213b1b440000, 0x15b0d40b91b440000, 0x195883c21b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 265], checked_children (n := 0) [row274] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 273, 133], checked_leaf (checkRow_sound (codes := [0x1542e8a1191b440000, 0x16229e00d91b440000, 0x156b0b02151b440000, 0x19194022c51b440000, 0x12a2ce014b1b440000, 0x19021aa2991b440000, 0x19086b42991b440000, 0x19112842991b440000, 0x1718ab02151b440000, 0x1a222b22c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 273], checked_children (n := 0) [row272] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 289, 133], checked_leaf (checkRow_sound (codes := [0x8421da0a91b440000, 0x16239d00a91b440000, 0x1a940b832b1b440000, 0x151a2022351b440000, 0x12a38c013b1b440000, 0x84219a2a91b440000, 0x160351813b1b440000, 0x1a10a822b51b440000, 0x1718a902351b440000, 0x1a222c22b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x842f5a0a91b440000, 0x1622f500a91b440000, 0x19194522351b440000, 0x2c46822351b440000, 0x1718ac00b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 289], checked_children (n := 0) [row269, row270] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577], checked_children (n := 1) [row268, row271, row273, row275] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 261, 131], checked_leaf (checkRow_sound (codes := [0x151af102291b440000, 0x81423a0d91b440000, 0x16156300e51b440000, 0x166a5c01151b440000, 0xb5a5c01191b440000, 0x25a81a2151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 261], checked_children (n := 0) [row265] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x151af202191b440000, 0x81425a0b91b440000, 0x16156600b51b440000, 0x17152102b51b440000, 0x1a956880b51b440000, 0x16844142391b440000, 0x16884222b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 265, 133], checked_leaf (checkRow_sound (codes := [0x151af401191b440000, 0x81421a2b91b440000, 0x16156103351b440000, 0x144a6040b51b440000, 0x1a82a822351b440000, 0x1aa21e16151b440000, 0x16c05510b51b440000, 0x16c0a910b51b440000, 0x14ca0142351b440000, 0x1ac403a2151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 265], checked_children (n := 0) [row262, row263] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0x166ae200951b440000, 0x358e2a0951b440000, 0x25a84a0951b440000, 0x146b0440951b440000, 0x146b5380951b440000, 0x2dcab10951b440000, 0x16c0ab10951b440000, 0x15516308991b440000, 0x2cb6340951b440000, 0x2eb5380951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 266], checked_children (n := 0) [row260] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0x16655c00951b440000, 0x8211da0991b440000, 0x162b1e00951b440000, 0x162d4b02151b440000, 0x1aab4380951b440000, 0x116ae500951b440000, 0x1aaae200991b440000, 0x2442aa09b1b440000, 0x1421ac40991b440000, 0x14442b80951b440000, 0x2ab6340991b440000, 0x2cb5380951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 268, 133], checked_leaf (checkRow_sound (codes := [0x16655902151b440000, 0x82119a2991b440000, 0x162b1903151b440000, 0x18534342151b440000, 0x1a854322151b440000, 0x116ae102951b440000, 0x1aaae101191b440000, 0x24429a11b1b440000, 0x18582942151b440000, 0x15042b22991b440000, 0x17508b12951b440000, 0x16b4b0a1b1b440000, 0x17444312951b440000, 0x16500b42151b440000, 0x16501322151b440000, 0x17291902951b440000, 0x34519a11b1b440000, 0x1ac08ca3151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 268], checked_children (n := 0) [row257, row258] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x151aca03491b440000, 0x81c1da1191b440000, 0x17152302951b440000, 0x15a6b21491b440000, 0x166a5901451b440000, 0xb5a5901491b440000, 0x18542942191b440000, 0x16520321451b440000, 0x16844342191b440000, 0x16cc6301151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 273, 133], checked_leaf (checkRow_sound (codes := [0x151ace01491b440000, 0x181a1aa2151b440000, 0x18436342951b440000, 0x166a5a00c51b440000, 0xb5a5a00c91b440000, 0x146b0142151b440000, 0x18ad5812951b440000, 0x16c05310d51b440000, 0x14ca0342151b440000, 0x14c57302151b440000, 0x16908321491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x151ad600c91b440000, 0x81c2aa1991b440000, 0x17152501951b440000, 0x2c36041951b440000, 0x1aa21e10d51b440000, 0x16c05111d51b440000, 0x144a8111951b440000, 0x14ca0441951b440000, 0x16844441991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 273], checked_children (n := 0) [row253, row254, row255] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x15578c01191b440000, 0x16151903551b440000, 0x144b0340951b440000, 0x16e2ea00c51b440000, 0x18142ca1191b440000, 0x146b4942451b440000, 0x18aaf012951b440000, 0x16c08b10d51b440000, 0x18d00b42451b440000, 0x14c59902551b440000, 0x16901622451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 274], checked_children (n := 0) [row251] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0x2d41ca0951b440000, 0x14ab1e00c51b440000, 0x16ad6300951b440000, 0x14235822451b440000, 0xad2e601191b440000, 0x1ad10ca1151b440000, 0x1aaa0d42191b440000, 0x182a2340991b440000, 0x16e31d01151b440000, 0x1a846d22451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 276, 133], checked_leaf (checkRow_sound (codes := [0x2d419a2151b440000, 0x14ab1903451b440000, 0x14530340c51b440000, 0x17150322c51b440000, 0xad2e203191b440000, 0x1ad10aa2151b440000, 0x14580e42151b440000, 0x145b8a83151b440000, 0x1682ab10c51b440000, 0x1a850b16151b440000, 0x16841c21191b440000, 0x1680a622151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 276], checked_children (n := 0) [row248, row249] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 131], checked_leaf (checkRow_sound (codes := [0x151b8a02391b440000, 0xda1ca0a51b440000, 0x14547182b51b440000, 0x14446822351b440000, 0x166a6101351b440000, 0xb5a6101391b440000, 0x145a8122351b440000, 0x16520421351b440000, 0x16884322a51b440000, 0x16cc6101351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 133], checked_leaf (checkRow_sound (codes := [0x151b8c01391b440000, 0xda19a2251b440000, 0x141aa981391b440000, 0x166a6200b51b440000, 0xb5a6200b91b440000, 0x146b5180b51b440000, 0x18ad4812b51b440000, 0x16c06b10a51b440000, 0x18856022b51b440000, 0x14c57102351b440000, 0x16908421391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 137], checked_leaf (checkRow_sound (codes := [0x151b9400b91b440000, 0xda21a1a51b440000, 0x14547580b51b440000, 0x141aaa80b91b440000, 0x1aa22e10b51b440000, 0x16c06911a51b440000, 0x140b8131a51b440000, 0x1ac404a0b51b440000, 0x16884521a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 138], checked_leaf (checkRow_sound (codes := [0x166b0a00b51b440000, 0x3590aa0b51b440000, 0x145a8420b51b440000, 0x146b5180b51b440000, 0x2dd5910a51b440000, 0x16c15910a51b440000, 0x1ad02b30a51b440000, 0x2d8a910b51b440000, 0x2eb5980a51b440000, 0x2a908a0b51b440000, 0x16881d20a51b440000, 0x16cd0a00b51b440000, 0x2d21414b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 140], checked_leaf (checkRow_sound (codes := [0x166ae100a51b440000, 0x240e9a0a51b440000, 0x18535e80a51b440000, 0x184b1d20a51b440000, 0x116b2900b51b440000, 0x1aab1100b91b440000, 0x14442980b51b440000, 0x15042d20b91b440000, 0x17505d10a51b440000, 0x2ca5810a51b440000, 0x1a8a43b0a51b440000, 0x16501c20a51b440000, 0x17290d00b51b440000, 0x2cb5980a51b440000, 0x34508a0ab1b440000, 0x1a8c8c14b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 145], checked_leaf (checkRow_sound (codes := [0x151a5602391b440000, 0x21ceca0a51b440000, 0x15a6a22391b440000, 0x166a4a02351b440000, 0xb5a4a02391b440000, 0x18ad4510b51b440000, 0x16c05912a51b440000, 0x14200d2a391b440000, 0x16520222351b440000, 0x14c57400b51b440000, 0x16cc6200b51b440000, 0x17110522251b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 146], checked_leaf (checkRow_sound (codes := [0x155c5400b91b440000, 0x14558d80b51b440000, 0x14454420b51b440000, 0x16e34a02351b440000, 0x145c8d22351b440000, 0x18ab8510b51b440000, 0x140b8b36251b440000, 0x14202c28b91b440000, 0x16502220b51b440000, 0x14c58c02b51b440000, 0x180b1532b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289, 148], checked_leaf (checkRow_sound (codes := [0x2d0e1a0a51b440000, 0x14554a80b91b440000, 0x14234422351b440000, 0xad33200b91b440000, 0x145b8e80a51b440000, 0x16835912251b440000, 0x14046832351b440000, 0x16e32a00b51b440000, 0x17082520a51b440000, 0x1408ad22351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289], checked_children (n := 0) [row239, row240, row241, row242, row243, row244, row245, row246] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290, 133], checked_leaf (checkRow_sound (codes := [0x14d78c01291b440000, 0x161b1903251b440000, 0x1a834322251b440000, 0x16e2ec00a51b440000, 0x21829a12b1b440000, 0x141b4b81291b440000, 0x18eac812a51b440000, 0x16c14b10a51b440000, 0x188b1822a51b440000, 0x14cb9902251b440000, 0x1ac00ca0a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x14d65602291b440000, 0x17191d00a51b440000, 0x1a828522291b440000, 0x16e2cc02a51b440000, 0x1a182ea0a51b440000, 0x18eac510a51b440000, 0x144a0b10a51b440000, 0x14080bb0a51b440000, 0x21b5822251b440000, 0x14cb9c00a51b440000, 0x144302a0ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0x1618f102a51b440000, 0x17151d00a91b440000, 0x1a9c1d80a51b440000, 0x144ac420a51b440000, 0x17166502251b440000, 0x31d54a0a91b440000, 0x181966a0a51b440000, 0x145c5d22251b440000, 0x18d78510a51b440000, 0x16c05912a51b440000, 0x176a2114a51b440000, 0x170a1994a51b440000, 0x16881830a51b440000, 0x25ae020a51b440000, 0x14cccc02a51b440000, 0x1ac16c20a51b440000, 0x1a902c22251b440000, 0x176214a0a91b440000, 0x17032b10a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290, 148], checked_leaf (checkRow_sound (codes := [0x14d8f102251b440000, 0x16eb1900a51b440000, 0x298e822251b440000, 0x141ac422251b440000, 0x2d054a0a91b440000, 0x18e14ca2251b440000, 0x145a5a80a91b440000, 0x1a885c14a51b440000, 0x14506314a51b440000, 0x140c58b0a51b440000, 0x1a836c22251b440000, 0x1a812c20a51b440000, 0x145a5380a91b440000, 0x14582c20a51b440000, 0x140a63a0a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290], checked_children (n := 0) [row234, row235, row236, row237] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x2d119a1291b440000, 0x1ad35901291b440000, 0x35c9d22291b440000, 0x2d35c21291b440000, 0x1ad2e101291b440000, 0x2d109a1291b440000, 0x16d10b21291b440000, 0x1ad29822291b440000, 0x16e29902291b440000, 0x1aaa4522291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292, 133], checked_leaf (checkRow_sound (codes := [0x2d11aa0a91b440000, 0x1ad35a00a91b440000, 0x1852a3a0a91b440000, 0x185a8380a91b440000, 0x2e2e2a0a91b440000, 0x2d10aa0a91b440000, 0x1ae40ca0a91b440000, 0x14540b80a91b440000, 0x16836308a91b440000, 0x168b0b08a91b440000, 0x1a841ca0a91b440000, 0x1a818aa0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292, 145], checked_leaf (checkRow_sound (codes := [0xa0eca0a91b440000, 0x29898a0a91b440000, 0x2d35a22291b440000, 0x1ad2ca02291b440000, 0x1ae409a2291b440000, 0x1b52c10a291b440000, 0x14010ba8a91b440000, 0x16e29c00a91b440000, 0xda9822291b440000, 0x140b0aa0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x175aca00a91b440000, 0x29518a0a91b440000, 0x354cca0a91b440000, 0x2dae220a91b440000, 0x2d04aa2291b440000, 0x1855a1a0a91b440000, 0x16d05a22291b440000, 0x16ea1908a91b440000, 0x14615908a91b440000, 0x14015c28a91b440000, 0x1aaa2c20a91b440000, 0x14815522291b440000, 0x145a5322291b440000, 0x14056c20a91b440000, 0x141c13a0a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x1ae46c00a91b440000, 0x2e508a0a91b440000, 0x2d4c880a91b440000, 0x1ac4c1a0a91b440000, 0x1a972a00a91b440000, 0x168872a0a91b440000, 0x1aa066a0a91b440000, 0x17205d80a91b440000, 0x29b1808a91b440000, 0x14585d08a91b440000, 0x1ad05c08a91b440000, 0x1714ec00a91b440000, 0x2d4e020a91b440000, 0x185856a0a91b440000, 0x140b1520a91b440000, 0x186a54a0a91b440000, 0x28a5310a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292], checked_children (n := 0) [row228, row229, row230, row231, row232] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 131], checked_leaf (checkRow_sound (codes := [0x15178a02591b440000, 0x8111da0a91b440000, 0x16155e00c51b440000, 0x17150b02c51b440000, 0x1a954380d51b440000, 0x18545822291b440000, 0x1a221c22ab1b440000, 0x2956340d91b440000, 0x170c6b21451b440000, 0x16cc5901451b440000, 0x174d4821451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 133], checked_leaf (checkRow_sound (codes := [0x15178c01591b440000, 0x81119a2a91b440000, 0x16155903451b440000, 0x144a4340c51b440000, 0x1a828322551b440000, 0x2d86b40c51b440000, 0x18855822c51b440000, 0x14c55902651b440000, 0x19115c22a91b440000, 0x16901423451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x15179400d91b440000, 0x81129a1a91b440000, 0x16157101c51b440000, 0x17150d01c51b440000, 0x2c34841c51b440000, 0x1a954181d51b440000, 0x1a828421d51b440000, 0x2d86941c51b440000, 0x1ac41cc0d51b440000, 0xe57440d91b440000, 0x168c5521c51b440000, 0x141b9181d51b440000, 0x140b4129c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x2d95940c51b440000, 0x2e599a0c51b440000, 0x2a8c8a0c51b440000, 0x1a845c40d91b440000, 0x170d5a20c51b440000, 0x16ccca00c51b440000, 0x1911aca0a91b440000, 0x1a919314c51b440000, 0x2d02328c51b440000, 0x2d82908c51b440000, 0x2d21314c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 140], checked_leaf (checkRow_sound (codes := [0x162ce900c51b440000, 0x808e9a0a91b440000, 0x162af100c51b440000, 0x162c5c00d51b440000, 0x2ca5840c51b440000, 0x1aaa1980d51b440000, 0x1a841c20d51b440000, 0x184a4540c51b440000, 0x17509d20c51b440000, 0x1728cd00c51b440000, 0x2ab1940d91b440000, 0x2ca9980d51b440000, 0x148c8a0ab1b440000, 0x1ac08ea0c51b440000, 0x16cc8320c51b440000, 0x1a8ca114c51b440000, 0x1adc4308c51b440000, 0x1a8c8b14c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x15165602591b440000, 0x21ceaa0c51b440000, 0x17151d00c51b440000, 0x2c35840c51b440000, 0x1a844522291b440000, 0x18894540c51b440000, 0x3235822291b440000, 0x14c55c00e51b440000, 0x2955c40d91b440000, 0x16cc5a00c51b440000, 0x11b5822291b440000, 0x141b1022551b440000, 0x14210d222b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0x153c5400d91b440000, 0x1614f102c51b440000, 0x17151d00a91b440000, 0x2c35840c51b440000, 0x1a941e80d51b440000, 0x1854c420a91b440000, 0x2d35942451b440000, 0x32ae020a91b440000, 0x14c4cc02e51b440000, 0x174d4220c51b440000, 0x16901622451b440000, 0x141b5622451b440000, 0x140b4b2a451b440000, 0x1420ac20d91b440000, 0x180b1332d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0x2a0e1a0d51b440000, 0x14aaf102451b440000, 0x16ad1900d51b440000, 0x29a5842451b440000, 0x294e822451b440000, 0x1852c222451b440000, 0x32b1940d91b440000, 0x16e2ea00c51b440000, 0x15ae020a91b440000, 0x16e44522451b440000, 0x1680a620c51b440000, 0x145c8b80d51b440000, 0x14588420d51b440000, 0x1408682a551b440000, 0x1408ab22551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 161], checked_leaf (checkRow_sound (codes := [0x151c5401d91b440000, 0x210e9a1451b440000, 0x14544e81d51b440000, 0x141a8a81d91b440000, 0x18544421a91b440000, 0x18854521c51b440000, 0x3236021a91b440000, 0x14c54c01e51b440000, 0x170c5a22c51b440000, 0x16cc4a01c51b440000, 0x11b6021a91b440000, 0x140b1031d51b440000, 0x14091521d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 162], checked_leaf (checkRow_sound (codes := [0x14bc5401591b440000, 0x161af101451b440000, 0x17185d01451b440000, 0x1a9a1981551b440000, 0x1a821c21551b440000, 0x1852c421291b440000, 0x188ac521451b440000, 0x31ae021291b440000, 0x14cacc01651b440000, 0x16cc4521451b440000, 0x1ac009a1451b440000, 0x17434321451b440000, 0x141b0421551b440000, 0x170b6305451b440000, 0x14092b21551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321, 164], checked_leaf (checkRow_sound (codes := [0x18b941a1291b440000, 0x18d8e901291b440000, 0x35308a1291b440000, 0x35cec21291b440000, 0x29ae821291b440000, 0x352ec21291b440000, 0x2d35c21291b440000, 0x352cca1291b440000, 0xdae021291b440000, 0x188b8ca1291b440000, 0x14816521291b440000, 0x145b0b21291b440000, 0x140b09a1291b440000, 0x145a2321291b440000, 0x140a0bb1291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321], checked_children (n := 0) [row216, row217, row218, row219, row220, row221, row222, row223, row224, row225, row226] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0x1752e200c51b440000, 0xb52e500a91b440000, 0x2540ca0d51b440000, 0x146a0c40c51b440000, 0x146a8b80d51b440000, 0x14d00b42451b440000, 0x18ab5822451b440000, 0x172c1d22451b440000, 0x16901c21291b440000, 0x15116622a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x14d00c41c51b440000, 0x14a02c21c51b440000, 0x16820c41a91b440000, 0x16821521c51b440000, 0x141a8e81d51b440000, 0x140a0d29c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x35711a0a91b440000, 0x1ad71100a91b440000, 0x80961a0ab1b440000, 0x140d6140a91b440000, 0x18514c40c51b440000, 0x150d5980ab1b440000, 0x15015d20a91b440000, 0x16805c40c51b440000, 0x16809c20c51b440000, 0x155ccc00c51b440000, 0x2db1940a91b440000, 0x35c99a0a91b440000, 0x148c8a0ab1b440000, 0x35474a0c51b440000, 0x2c40334c51b440000, 0x2c57114c51b440000, 0x16820388c51b440000, 0x1a8a7210c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0x1752e200c51b440000, 0xb52cd02291b440000, 0x18514c40a91b440000, 0x146a0c40c51b440000, 0x14d01c40c51b440000, 0x16901a22451b440000, 0x172c1c22c51b440000, 0x16821c40a91b440000, 0x16c39a00c51b440000, 0x17101522451b440000, 0x141a8522451b440000, 0x14206d22291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0xa973200d91b440000, 0x1a8862a0d51b440000, 0x1ad06c40a91b440000, 0x14507440c51b440000, 0x145c5680d51b440000, 0x18511940a91b440000, 0x169ce200c51b440000, 0x1700a520c51b440000, 0x16a23522451b440000, 0x150b3520a91b440000, 0x14547380d51b440000, 0x14542c20c51b440000, 0x142366222b1b440000, 0x18216b32a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x17530a01c51b440000, 0xb530d01a91b440000, 0x14540d21c51b440000, 0x146a8981d51b440000, 0x18ab4421c51b440000, 0x16902221c51b440000, 0x172c2c21c51b440000, 0x16821d21451b440000, 0x16c38a01c51b440000, 0x17102521451b440000, 0x140a8531c51b440000, 0x14202d31a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0x1a970d01291b440000, 0x3034ca1291b440000, 0x1ae061a1291b440000, 0x1ad05c21291b440000, 0x14505981291b440000, 0x1a9ac421291b440000, 0x1760ec21291b440000, 0xdae021291b440000, 0x1ad22c21291b440000, 0x188b2e21291b440000, 0x14586b21291b440000, 0x14036c21291b440000, 0x28b0335291b440000, 0x2da0331291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x2d31942c51b440000, 0x18aac422c51b440000, 0x11ce021591b440000, 0x2aaf422c51b440000, 0x29b1942a91b440000, 0x17035a23451b440000, 0x16c2ca03451b440000, 0x11ae021591b440000, 0x174a4223451b440000, 0x19116622a91b440000, 0x141a8b83551b440000, 0x141a8422c51b440000, 0x140a0b2ac51b440000, 0x14206c22a91b440000, 0x140a8332c51b440000, 0x14202b32a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322], checked_children (n := 0) [row207, row208, row209, row210, row211, row212, row213, row214] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 261], checked_leaf (checkRow_sound (codes := [0x1951ce101591b440006, 0x2c81423a2991b440000, 0x456156303151b440000, 0x456ac5d00c51b440001, 0x4ab5a5c00a91b440000, 0x6425a81a0c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 265], checked_leaf (checkRow_sound (codes := [0x1951ce200d91b440006, 0x2c81425a1991b440000, 0x456156601951b440000, 0x157152101d51b440000, 0x45a956881951b440000, 0x4c2956c41991b440000, 0x296884221d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 266], checked_leaf (checkRow_sound (codes := [0x456ace900c51b440001, 0x2625cb1a0c51b440000, 0x6425a81a0c51b440000, 0x674542140d91b440000, 0x6545a8320c51b440000, 0x142ad99a0c51b440001, 0x696840b40d91b440000, 0x296881320d51b440000, 0x276cd1100d51b440000, 0x6211ba6a0a91b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 268], checked_leaf (checkRow_sound (codes := [0x556655c00951b440006, 0x2c8211da0991b440000, 0x4562b1e00951b440000, 0x1562d4b00c51b440000, 0x45aab4380951b440000, 0x4516ae500951b440001, 0x4baaae200991b440000, 0x662442aa09b1b440000, 0x47421ac40991b440000, 0x654442b80951b440000, 0x4c2ab6340991b440000, 0x2c2cb5380951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 273], checked_leaf (checkRow_sound (codes := [0x1951cca02591b440006, 0x18b1b98a0a91b440000, 0x157152300d51b440000, 0x4c15a6b22291b440000, 0x456ac5902c51b440001, 0x4ab5a5902291b440000, 0x678142542991b440000, 0x6ba5203222b1b440000, 0x4c2956b42191b440000, 0x276cc6200d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 274], checked_leaf (checkRow_sound (codes := [0x195670a00d91b440006, 0x456151e02951b440000, 0x45755a100d51b440000, 0x43a958380d51b440000, 0x554455820c51b440000, 0x45722f102c51b440001, 0x628182ca0ab1b440000, 0x678142d42191b440000, 0x4545c8b22551b440001, 0x6ba501c20ab1b440000, 0x456cc8420d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 276], checked_leaf (checkRow_sound (codes := [0x2c2d41ca0951b440000, 0x454ab1e02151b440000, 0x456ad6300951b440000, 0x554235822451b440000, 0x42ad2e600a91b440000, 0x622d40ea0c51b440000, 0x67b212d40991b440000, 0x4c0ab6342991b440000, 0x276e31102551b440000, 0x65a846d22451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 289], checked_leaf (checkRow_sound (codes := [0x1951d0a01d91b440006, 0x2c0da1ca1151b440000, 0x454547181d51b440000, 0x554446821c51b440000, 0x456ac6901c51b440001, 0x4ab5a6101a91b440000, 0x6545a8121c51b440000, 0x6ba520421ab1b440000, 0x296884321551b440000, 0x276cc6101551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 290], checked_leaf (checkRow_sound (codes := [0x194e70a01591b440006, 0x4561b1e01151b440000, 0x157190b01551b440000, 0x45a9b4381151b440000, 0x554435821451b440000, 0x456e2e901451b440001, 0x662182aa11b1b440000, 0x15a1829a1651b440000, 0x6545a0b21451b440000, 0x65a901d21451b440000, 0x65ac06d21451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 292], checked_leaf (checkRow_sound (codes := [0x2d8a728a1191b440000, 0x298d89d01191b440000, 0x280d89ea1191b440000, 0x2c0dc9ca1191b440000, 0x4bad2e101291b440000, 0x662d109a1291b440000, 0x696d10b21291b440000, 0x698522b21291b440000, 0x438d21ca1291b440000, 0x640ab36a1191b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 321], checked_leaf (checkRow_sound (codes := [0x195170e01591b440006, 0x2c8111da1191b440000, 0x456155e02151b440000, 0x157150b02551b440000, 0x45a954382951b440000, 0x554445822c51b440000, 0x4d8635c22a91b440000, 0x4c2956342991b440000, 0x2d68c5322551b440000, 0x276cc5102551b440000, 0x456cc8822551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515, 322], checked_leaf (checkRow_sound (codes := [0x45562e902c51b440001, 0x4ab52e102a91b440000, 0x6425409a2c51b440000, 0x678112d41191b440000, 0x654540b22c51b440000, 0x6ba901c222b1b440000, 0x4c29b6341191b440000, 0x296821322551b440000, 0x276c39102551b440000, 0x656c44622551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515], checked_children (n := 0) [row194, row195, row196, row197, row198, row199, row200, row201, row202, row203, row204, row205] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 259], checked_leaf (checkRow_sound (codes := [0x1b51af202191b440006, 0x2c81425a0b91b440000, 0x456156600b51b440000, 0x157152102b51b440000, 0x45a956880b51b440000, 0x6b6844142391b440000, 0x296884222b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 261], checked_leaf (checkRow_sound (codes := [0x1b51af401191b440006, 0x2c81421a2b91b440000, 0x456156103351b440000, 0x4b44a6040b51b440000, 0x45a82a822351b440000, 0x45aa21e16151b440000, 0x2d6c05510b51b440000, 0x656c0a910b51b440000, 0x1b4ca0142351b440000, 0x15ac403a2151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 266], checked_leaf (checkRow_sound (codes := [0x2c2dca910b51b440000, 0x2d6c0a910b51b440000, 0x695516108b91b440000, 0x442c0a9a0b51b440000, 0x282d1a220b51b440000, 0x4c2cb6140b51b440001, 0x2c2eb5180b51b440000, 0x6b6840c40b91b440000, 0x296881520b51b440000, 0x522919094b51b440000, 0x682d12828b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 268], checked_leaf (checkRow_sound (codes := [0x556656100b51b440006, 0x2c82129a0b91b440000, 0x4562b3100b51b440000, 0x1562d4c00b51b440000, 0x1a2cb0840b51b440000, 0x45aab4180b51b440000, 0x45a854420b51b440000, 0x1d6e08d10b51b440000, 0x1815b4808b91b440000, 0x537444510b51b440000, 0x156c58110b51b440000, 0x23a8a42b0b51b440000, 0x1b6500c40b51b440000, 0x2b6501420b51b440000, 0x4c2ab6140b91b440000, 0x2c2cb5180b51b440000, 0x542c88034b51b440000, 0x536884088b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 273], checked_leaf (checkRow_sound (codes := [0x1951ad602191b440006, 0x1881c2aa0b91b440000, 0x157152500b51b440000, 0x1a2c36040b51b440000, 0x55aa21e12951b440000, 0x2d6c05112b51b440000, 0x5544a8110b51b440000, 0x1b4ca0440b51b440000, 0x6b6844440b91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 274], checked_leaf (checkRow_sound (codes := [0x1b5579400991b440006, 0x456153102b51b440000, 0x43714a500b91b440000, 0x422c32840b51b440000, 0x43a958580b51b440000, 0x55aa0ee10951b440000, 0x656c08912b51b440000, 0x6546a8916351b440000, 0x2940b8a36351b440000, 0x1b8d00c42351b440000, 0x6b40b4c2a351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 276], checked_leaf (checkRow_sound (codes := [0x1c2d622a0951b440000, 0x454ab3102351b440000, 0x456ad6100b51b440000, 0x1a29b0842351b440000, 0x443152822351b440000, 0x2d682a912351b440000, 0x63a850c14b51b440000, 0x434540c14b51b440000, 0x4b82a2140b91b440000, 0x5345c8d80b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 289], checked_leaf (checkRow_sound (codes := [0x1b51b9401991b440006, 0x2c0da21a1351b440000, 0x454547581951b440000, 0x1d41aaa81991b440000, 0x55aa22e11951b440000, 0x2d6c06911351b440000, 0x2b40b8131351b440000, 0x15ac404a1951b440000, 0x296884521351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 290], checked_leaf (checkRow_sound (codes := [0x1b4d79401191b440006, 0x4561b3101351b440000, 0x157190d01351b440000, 0x45a9b4181351b440000, 0x45a834421351b440000, 0x55a90ee11151b440000, 0x656c14911351b440000, 0x5544a0911351b440000, 0x4570a4395151b440000, 0x15ac01ca1151b440000, 0x457434421351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 292], checked_leaf (checkRow_sound (codes := [0x1c2d10aa1391b440000, 0x69ad34a01391b440000, 0x26352a0a1191b440000, 0x2c3529ca1191b440000, 0x1a0da9881191b440000, 0x1d88ae509191b440000, 0x6968b0909391b440000, 0x694606b09191b440000, 0x698522a21391b440000, 0x2945b0a21391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 321], checked_leaf (checkRow_sound (codes := [0x1b5179402991b440006, 0x2c81129a1391b440000, 0x456157102351b440000, 0x157150d02351b440000, 0x1a2c34842351b440000, 0x45a954182b51b440000, 0x45a828422b51b440000, 0x4c2d86942351b440001, 0x15ac41cc2951b440000, 0x160e57442991b440000, 0x2d68c5522351b440000, 0x5341b9182b51b440000, 0x4b40b412a351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521, 322], checked_leaf (checkRow_sound (codes := [0x1b4d00c42351b440000, 0x554a02c22351b440000, 0x6b6820c41391b440000, 0x296821522351b440000, 0x6341a8e82b51b440000, 0x5940a0d2a351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521], checked_children (n := 0) [row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 261], checked_leaf (checkRow_sound (codes := [0x4b66ae200951b440001, 0x6a358e2a0951b440000, 0x6425a84a0951b440000, 0x5746b0440951b440000, 0x6546b5380951b440000, 0x2c2dcab10951b440000, 0x2d6c0ab10951b440000, 0x695516308991b440000, 0x4c2cb6340951b440001, 0x2c2eb5380951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 289], checked_leaf (checkRow_sound (codes := [0x4b66b0a01951b440001, 0x6a3590aa1951b440000, 0x6545a8421951b440000, 0x6546b5181951b440000, 0x2c2dd5911151b440000, 0x2d6c15911151b440000, 0x2bad02b31151b440000, 0x642d8a911951b440000, 0x2c2eb5981151b440000, 0x642a908a1951b440000, 0x296881d21151b440000, 0x4b6cd0a01951b440000, 0x422d21415951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 290], checked_leaf (checkRow_sound (codes := [0x456e74c01151b440001, 0x6425a0ca1151b440000, 0x65a6a0ca1151b440000, 0x6545a1c21151b440000, 0x6341b5a81191b440000, 0x642db9911151b440000, 0x656c15911151b440000, 0x5544a0b11151b440000, 0x55ad00331151b440000, 0x642d95911151b440000, 0x2c2d55981191b440001, 0x642c8c8a1151b440000, 0x4231bb4a1151b440001, 0x6341b5381191b440000, 0x422d22315151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 292], checked_leaf (checkRow_sound (codes := [0x4a2e70aa1191b440000, 0x662d10aa1191b440000, 0x45ae421a1191b440000, 0x696d11a21191b440000, 0x554541981191b440000, 0x4bb570109191b440000, 0x6968b1909191b440000, 0x534611d09191b440000, 0x596e11909191b440000, 0x2bad4c421191b440000, 0x2b6e4cc01191b440000, 0x2388d54a1191b440000, 0x2945b1321191b440000, 0x2740b11a1191b440000, 0x222915311191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 321], checked_leaf (checkRow_sound (codes := [0x4c2d95942151b440001, 0x442e599a2151b440000, 0x642a8c8a2151b440000, 0x5da845c42991b440000, 0x4d70d5a22151b440000, 0x4b6ccca02151b440000, 0x23911aca1191b440000, 0x43a919316151b440000, 0x6a2d0232a151b440000, 0x462d8290a151b440000, 0x422d21316151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522, 322], checked_leaf (checkRow_sound (codes := [0x4b7570a02151b440001, 0x6a3570aa2151b440000, 0x642540ca2951b440000, 0x678514c41191b440000, 0x5746a2142151b440000, 0x654541d22151b440000, 0x6546a9982951b440000, 0x4c2db1942151b440001, 0x282ec99a2151b440000, 0x64148c8a2951b440000, 0x6b6805c41191b440000, 0x296809d22151b440000, 0x596ccca02151b440000, 0x6211d74a1191b440001, 0x53a90b316151b440000, 0x682d1432a151b440000, 0x662d9710a151b440000, 0x23ad23216151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522], checked_children (n := 0) [row174, row175, row176, row177, row178, row179] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 259], checked_leaf (checkRow_sound (codes := [0x1b51cca02591b440006, 0x1881c1da1191b440000, 0x157152302951b440000, 0x4d85a6b21451b440000, 0x4b66a5901451b440001, 0x68b5a5901591b440000, 0x678542942191b440000, 0x6b6520321451b440000, 0x6b6844342191b440000, 0x4b6cc6301151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 261], checked_leaf (checkRow_sound (codes := [0x1b51ccc01591b440006, 0x1d81a1aa2151b440000, 0x1d8436342951b440000, 0x4b66a5a00c51b440001, 0x68b5a5a00d91b440000, 0x5746b0142151b440000, 0x158ad5812951b440000, 0x2d6c05310d51b440000, 0x1b4ca0342151b440000, 0x154c57302151b440000, 0x277110222c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 265], checked_leaf (checkRow_sound (codes := [0x1b51cd400d91b440006, 0x1881c2aa1991b440000, 0x157152501951b440000, 0x1a2c36041951b440000, 0x55aa21e10d51b440000, 0x2d6c05111d51b440000, 0x5544a8111951b440000, 0x1b4ca0441951b440000, 0x6b6844441991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 266], checked_leaf (checkRow_sound (codes := [0x4b66aca00c51b440001, 0x6a358e2a0951b440000, 0x674542540991b440000, 0x5746b0440951b440000, 0x2c2dc9910d51b440000, 0x2d6c09910d51b440000, 0x442c0aba0951b440000, 0x642d8ab10951b440000, 0x4c2cb5940c51b440001, 0x642a918a0951b440000, 0x6b6841c40991b440000, 0x4b6cd1a00951b440000, 0x462d82c08951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 268], checked_leaf (checkRow_sound (codes := [0x55664e100d51b440006, 0x18860eaa0991b440000, 0x1562d5c00951b440000, 0x1a2cb1840951b440000, 0x4516ae900c51b440001, 0x1baaad400991b440000, 0x17421ac40991b440000, 0x178582c40951b440000, 0x1d7509d10951b440000, 0x1815b5808991b440000, 0x142c543b0951b440000, 0x1b6501c40951b440000, 0x157291d00951b440000, 0x1c2ab5c40991b440000, 0x1634510a09b1b440000, 0x15a8ca414951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 274], checked_leaf (checkRow_sound (codes := [0x1b5665400d91b440006, 0x157151d02151b440000, 0x1a3531842151b440000, 0x4d85b5a20c51b440000, 0x1b6e2e202151b440001, 0x674540d42191b440000, 0x6746b4c42151b440000, 0x638aac610d51b440000, 0x6546a8b16151b440000, 0x4b4202b28cb1b440000, 0x1b8d01c42151b440000, 0x6b6501a20c51b440000, 0x154c59c02951b440000, 0x5541b1523451b440000, 0x658512d20c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 276], checked_leaf (checkRow_sound (codes := [0x620e4eca2151b440006, 0x154ad5c02151b440000, 0x1a29b1842151b440000, 0x4d8535a22c51b440000, 0x42ad2f200d91b440000, 0x178a12e42991b440000, 0x574580e42151b440000, 0x2d6829912551b440000, 0x554540b12151b440000, 0x158042b3ac51b440000, 0x6b4221c42991b440000, 0x4b6e31a02151b440000, 0x262e95020c51b440000, 0x554588520c51b440000, 0x178082d2ac51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 289], checked_leaf (checkRow_sound (codes := [0x1b51c5401d91b440006, 0x1da1ac4a1151b440000, 0x4d85a6a21c51b440000, 0x4b66a4a01c51b440001, 0x68b5a4a01d91b440000, 0x158ad4511951b440000, 0x2d6c05911551b440000, 0x4b4200d29cb1b440000, 0x6b6520221c51b440000, 0x154c57401951b440000, 0x4b6cc6201951b440000, 0x2629d2821451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 290], checked_leaf (checkRow_sound (codes := [0x1b4e65401591b440006, 0x157191d01151b440000, 0x4770285214b1b440000, 0x456e2cc01551b440001, 0x15a182ea1151b440000, 0x158eac511151b440000, 0x5544a0b11151b440000, 0x554080bb1151b440000, 0x6421b5821451b440000, 0x154cb9c01151b440000, 0x1744302a11b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 292], checked_leaf (checkRow_sound (codes := [0x1c0a0eca1191b440000, 0x1829898a1191b440000, 0x1c36a9ca1191b440000, 0x158aaec01191b440000, 0x658550ea1191b440000, 0x1829b5809191b440000, 0x682db0b09191b440000, 0x2b6e29c01191b440000, 0x1829c98a1191b440000, 0x2740b0aa1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 321], checked_leaf (checkRow_sound (codes := [0x1b5167401591b440006, 0x6221ceaa2151b440006, 0x157151d02151b440000, 0x1a2c35842151b440000, 0x4d85a5a22c51b440000, 0x178894542151b440000, 0x642235822c51b440000, 0x154c55c03151b440000, 0x1c2955c42991b440000, 0x4b6cc5a02151b440000, 0x2631b1022c51b440000, 0x5541b1022c51b440000, 0x658510d22c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529, 322], checked_leaf (checkRow_sound (codes := [0x1b752e202151b440001, 0x54b52cc01591b440000, 0x678514c41191b440000, 0x5746a0c42151b440000, 0x1b4d01c42151b440000, 0x6b6901a22451b440000, 0x5572c1c22551b440000, 0x6b6821c41191b440000, 0x596c39a02151b440000, 0x2629d5022451b440000, 0x5541a8522451b440000, 0x658506d22451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529], checked_children (n := 0) [row161, row162, row163, row164, row165, row166, row167, row168, row169, row170, row171, row172] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 261], checked_leaf (checkRow_sound (codes := [0x1b5578c01191b440006, 0x456151903551b440000, 0x4b44b0340951b440000, 0x696e2ea00c51b440001, 0x638142ca1191b440000, 0x6746b4942451b440000, 0x638aaf012951b440000, 0x656c08b10d51b440000, 0x1b8d00b42451b440000, 0x154c59902551b440000, 0x55a901522451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 289], checked_leaf (checkRow_sound (codes := [0x1b55c5401991b440006, 0x454558d81951b440000, 0x554454421951b440000, 0x696e34a01c51b440001, 0x4545c8d21c51b440001, 0x638ab8511951b440000, 0x2940b8b35451b440000, 0x4b4202c29991b440000, 0x6b6502221951b440000, 0x154c58c01d51b440000, 0x6580b1531d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 290], checked_leaf (checkRow_sound (codes := [0x45618f101551b440000, 0x437151d01191b440000, 0x43a9c1d81151b440000, 0x5544ac421151b440000, 0x157166501451b440001, 0x5231d54a1191b440001, 0x4381966a1151b440001, 0x4545c5d21451b440001, 0x638d78511151b440000, 0x656c05911551b440000, 0x4576a2115151b440000, 0x4570a1995151b440000, 0x556881831151b440000, 0x6425ae021151b440000, 0x154cccc01551b440000, 0x65ac16c21151b440000, 0x55a902c21451b440000, 0x4376214a1191b440000, 0x537032b11151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 292], checked_leaf (checkRow_sound (codes := [0x6975aca01191b440000, 0x2229518a1191b440000, 0x2c354cca1191b440000, 0x4c2dae221191b440000, 0x643214ca1191b440000, 0x45855a1a1191b440000, 0x638a15ca1191b440000, 0x696ea1909191b440000, 0x694615909191b440000, 0x4a2da1c29191b440000, 0x65aaa2c21191b440000, 0x27a8191a1191b440000, 0x2381d53a1191b440000, 0x454056c21191b440000, 0x2341c13a1191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 321], checked_leaf (checkRow_sound (codes := [0x1b53c5402991b440006, 0x45614f102551b440000, 0x437151d01191b440000, 0x422c35842151b440000, 0x43a941e82951b440000, 0x6b854c421191b440000, 0x4c2d35942451b440001, 0x4a32ae021191b440000, 0x154c4cc03551b440000, 0x4774d4222151b440000, 0x55a901422c51b440000, 0x6541b5622451b440000, 0x6b40b4b2a451b440000, 0x45420ac22991b440000, 0x6580b1332d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530, 322], checked_leaf (checkRow_sound (codes := [0x697174a02c51b440001, 0x6381154a1191b440000, 0x638116c41191b440000, 0x63a836c42151b440000, 0x6945c5a22c51b440001, 0x6ba811942151b440000, 0x6b680e222151b440000, 0x55aaae102151b440000, 0x6774a3222151b440000, 0x65b10a522c51b440000, 0x6541aa622c51b440000, 0x6b40a632ac51b440000, 0x454216c21191b440000, 0x6580aab32551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530], checked_children (n := 0) [row154, row155, row156, row157, row158, row159] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 259], checked_leaf (checkRow_sound (codes := [0x1b51b8a02391b440006, 0x1c35a19a2291b440000, 0x454547182b51b440000, 0x554446822351b440000, 0x4b66a6101351b440001, 0x4ab5a6101391b440000, 0x6545a8122351b440000, 0x6b6520421351b440000, 0x597084321551b440000, 0x4b6cc6101351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 261], checked_leaf (checkRow_sound (codes := [0x1b51b8c01391b440006, 0x1c35a1ca0a91b440000, 0x1d41aa981391b440000, 0x4b66a6200b51b440001, 0x4ab5a6200b91b440000, 0x6546b5180b51b440000, 0x158ad4812b51b440000, 0x557407310d51b440000, 0x458856022b51b440000, 0x154c57102351b440000, 0x4b6908421391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 265], checked_leaf (checkRow_sound (codes := [0x1b51b9400b91b440006, 0x1c35a0ca1a91b440000, 0x454547580b51b440000, 0x1d41aaa80b91b440000, 0x55aa22e10b51b440000, 0x2dae06115a91b440000, 0x5580a8131d51b440000, 0x15ac404a0b51b440000, 0x6b6844421a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 266], checked_leaf (checkRow_sound (codes := [0x4b66b0a00b51b440001, 0x6a3590aa0b51b440000, 0x6545a8420b51b440000, 0x6546b5180b51b440000, 0x642ab9910d51b440000, 0x557419910d51b440000, 0x542e0a320d51b440000, 0x642d8a910b51b440000, 0x642d59980d51b440000, 0x642a908a0b51b440000, 0x597081a20d51b440000, 0x4b6cd0a00b51b440000, 0x422d21414b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 268], checked_leaf (checkRow_sound (codes := [0x65768e900a91b440006, 0x2a240f1a0ab1b440000, 0x238535e80ad1b440000, 0x2b84b1e20ab1b440000, 0x4516b2900b51b440001, 0x4baab1100b91b440000, 0x654442980b51b440000, 0x455042d20b91b440000, 0x155505e10d51b440000, 0x1a34a5810ab1b440000, 0x43a844398d51b440000, 0x556201c20d51b440000, 0x157290d00b51b440000, 0x682ab59c0a91b440000, 0x1634508a0ab1b440000, 0x43a8c8c14b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 273], checked_leaf (checkRow_sound (codes := [0x1951a5602391b440006, 0x2235acea2291b440006, 0x4c15a6a22391b440000, 0x4b66a4a02351b440001, 0x4ab5a4a02391b440000, 0x158ad4510b51b440000, 0x557405913551b440000, 0x4b4200d2a391b440000, 0x6b6520222351b440000, 0x154c57400b51b440000, 0x4b6cc6200b51b440000, 0x557110522351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 274], checked_leaf (checkRow_sound (codes := [0x1b55c5400b91b440006, 0x454558d80b51b440000, 0x554454420b51b440000, 0x696e34a02351b440001, 0x4545c8d22351b440001, 0x638ab8510b51b440000, 0x6580a8b32d51b440000, 0x4b4202c28b91b440000, 0x6b6502220b51b440000, 0x154c58c02b51b440000, 0x6580b1532b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 276], checked_leaf (checkRow_sound (codes := [0x28360e9a0a91b440000, 0x1d4554a80b91b440000, 0x554234422351b440000, 0x42ad33200b91b440000, 0x6345a8e80b51b440000, 0x557039912551b440000, 0x654046832351b440000, 0x436e32a00b51b440000, 0x557082520b51b440000, 0x15408ad22351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 290], checked_leaf (checkRow_sound (codes := [0x1b4dc5401391b440006, 0x454538d81351b440000, 0x1d41b4a81391b440000, 0x554434421351b440000, 0x456e34c01351b440001, 0x6545a0c21351b440000, 0x6341b4a81391b440000, 0x158ea4511351b440000, 0x5570a0831351b440000, 0x556884031351b440000, 0x4588b0521351b440000, 0x6421b6021351b440000, 0x154cb8c01351b440000, 0x1570b6405351b440000, 0x154092d21351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 292], checked_leaf (checkRow_sound (codes := [0x1c6d842a1391b440000, 0x1c35cac21391b440000, 0x2829aa821391b440000, 0x4c2d36221391b440000, 0x4bad30a01391b440000, 0x696d10a21391b440000, 0x554540981391b440000, 0x4bb530109391b440000, 0x694606909391b440000, 0x596e10909391b440000, 0x2bad28421391b440000, 0x2b6e28c01391b440000, 0x2a0daa021391b440000, 0x2945a2221391b440000, 0x457642d05391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 321], checked_leaf (checkRow_sound (codes := [0x1b51c5402b91b440006, 0x1c350cca2a91b440000, 0x454544e82b51b440000, 0x1d41a8a82b91b440000, 0x6b8544421391b440000, 0x458854522351b440000, 0x4a3236021391b440000, 0x154c54c03351b440000, 0x4d70c5a22551b440000, 0x4b6cc4a02351b440000, 0x2a11b6021391b440000, 0x5540b1032b51b440000, 0x154091522b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 322], checked_leaf (checkRow_sound (codes := [0x4b7530a02351b440001, 0x44b530d01391b440000, 0x654540d22351b440000, 0x6546a8982b51b440000, 0x658ab4422351b440000, 0x6b6902222351b440000, 0x5572c2c22351b440000, 0x597021a22551b440000, 0x596c38a02351b440000, 0x557102522351b440000, 0x5540a8532351b440000, 0x154202d31391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 522], checked_leaf (checkRow_sound (codes := [0xf4b66b0a00b51b440041, 0x136a3590aa0b51b440020, 0x12e545a8420b51b440020, 0x12e546b5180b51b440020, 0x1a642ab9910d51b440160, 0x15557419910d51b4400c0, 0x1a542e0a320d51b440000, 0x6e42d8a910b51b440020, 0x1a642d59980d51b440160, 0x7642a908a0b51b440020, 0x13597081a20d51b440020, 0x174b6cd0a00b51b440000, 0x19422d21414b51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545, 530], checked_leaf (checkRow_sound (codes := [0xf1b55c5400b91b4400e6, 0x7454558d80b51b4400c0, 0x17554454420b51b440020, 0x13696e34a02351b440021, 0x1a4545c8d22351b440021, 0x11638ab8510b51b440020, 0x1a5580a8b3a551b440020, 0x174b4202c28b91b440020, 0x136b6502220b51b440020, 0x1a954c58c02b51b440000, 0x76580b1532b51b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545], checked_children (n := 0) [row139, row140, row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546, 273], checked_leaf (checkRow_sound (codes := [0x194d65602291b440006, 0x4b4dc9902291b440000, 0x47a828522291b440000, 0x6ba82d4a0a91b440000, 0x1586b0ea0a91b440001, 0x457535902291b440000, 0x422914ba2291b440000, 0x45ad07322291b440000, 0x4a31a9822291b440000, 0x4b70b9a22291b440000, 0x4741b4222291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546, 274], checked_leaf (checkRow_sound (codes := [0x5371ad400a91b440000, 0x594d59902291b440000, 0x53a94ec00a91b440000, 0x6b854c420a91b440000, 0x196965602291b440001, 0x3585a4ea2291b440002, 0x1586a4ea2291b440001, 0x6545a5e22291b440001, 0x4571b1902a91b440000, 0x5381a5aa2291b440000, 0x4229063a2a91b440000, 0x542e06b22291b440000, 0x45ad19c20a91b440000, 0x4a354e020a91b440000, 0x4b70ce222a91b440000, 0x67aea1420a91b440000, 0x57a902a22291b440000, 0x6741b5622291b440000, 0x582e01336291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546, 276], checked_leaf (checkRow_sound (codes := [0x582ccd1a0a91b440000, 0x4b6e51900a91b440000, 0x1d45aca80a91b440000, 0x59444c1a0a91b440000, 0x622d054a0a91b440000, 0x45b6161a0a91b440000, 0x6345a5a80a91b440000, 0x538585aa0a91b440000, 0x4228a63a0a91b440000, 0x43b0a5ca0a91b440000, 0x2236a54a0a91b440001, 0x57a812a20a91b440000, 0x6345a5380a91b440000, 0x4745a1420a91b440000, 0x522d05310a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546, 321], checked_leaf (checkRow_sound (codes := [0x2b4dccc01291b440006, 0x5c352cca1291b440000, 0x4b4dd1901291b440000, 0x59a98e901291b440000, 0x58352e821291b440000, 0x6b852c421291b440000, 0x2c2d35981291b440001, 0x4a31ae021291b440000, 0x4bad2e101291b440000, 0x67aea4421291b440000, 0x47ae009a1291b440000, 0x6341b4b81291b440000, 0x4741b4421291b440000, 0x582e02335291b440000, 0x522d20b11291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546], checked_children (n := 0) [row134, row135, row136, row137] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580], checked_children (n := 1) [row133, row138, row153, row160, row173, row180, row193, row206, row215, row227, row233, row238, row247, row250, row252, row256, row259, row261, row264, row266] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 261, 131], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 261], checked_children (n := 0) [row131] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 289, 133], checked_leaf (checkRow_sound (codes := [0x8ea0b12ab1b440000, 0xac06b10ab1b440000, 0x8ca03222b1b440000, 0x18c551023b1b440000, 0x129084213b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 289, 145], checked_leaf (checkRow_sound (codes := [0x5581912ab1b440000, 0x1a845d10ab1b440000, 0x1a83110a3b1b440000, 0xa5202223b1b440000, 0x18c55400bb1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 289], checked_children (n := 0) [row128, row129] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x14ad6300ab1b440000, 0x7610ba12b1b440000, 0x10222b222b1b440000, 0x12e299022b1b440000, 0x26a44212b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 133], checked_leaf (checkRow_sound (codes := [0x12836308ab1b440000, 0xeb010a2b1b440000, 0x10841c22ab1b440000, 0x10816222ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 145], checked_leaf (checkRow_sound (codes := [0x14ad59022b1b440000, 0x29503a0ab1b440000, 0x18e543222b1b440000, 0x1283590a2b1b440000, 0x16610b08ab1b440000, 0x12e29c00ab1b440000, 0x10841d222b1b440000, 0x1b047422ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x7605aa22b1b440000, 0x29423a0ab1b440000, 0xe55d222b1b440000, 0x29a1c08ab1b440000, 0x181a0388ab1b440000, 0x25a590a2b1b440000, 0x26a2220ab1b440000, 0x108155222b1b440000, 0x160c53222b1b440000, 0x1b05a520ab1b440000, 0x195310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x56b1902ab1b440000, 0x1b085aa0ab1b440000, 0xac0ba22b1b440000, 0xac2b222b1b440000, 0x1b2a1c20ab1b440000, 0x101b190aab1b440000, 0x3580c08ab1b440000, 0x1a505c08ab1b440000, 0x1314ec00ab1b440000, 0x1020e520ab1b440000, 0x35222222b1b440000, 0x100b1520ab1b440000, 0x1823a5222b1b440000, 0x20a5310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 161], checked_leaf (checkRow_sound (codes := [0x7410aa1ab1b440000, 0xe54181ab1b440000, 0x18e54421ab1b440000, 0x2634109ab1b440000, 0x14610829ab1b440000, 0x16610909ab1b440000, 0x3428521ab1b440000, 0x12e28c01ab1b440000, 0x10842521ab1b440000, 0x194a11ab1b440000, 0x2114a11ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x14a81912ab1b440000, 0xe41982ab1b440000, 0xe51d22ab1b440000, 0xe80c0aab1b440000, 0x68582aab1b440000, 0x258590aab1b440000, 0x2622222ab1b440000, 0x10811522ab1b440000, 0x185312ab1b440000, 0x2519306ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 259], checked_leaf (checkRow_sound (codes := [0x454ad6300ab1b440000, 0x527218ba22b1b440000, 0x550222b222b1b440000, 0x2b2e299022b1b440000, 0x2626a42222b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 273], checked_leaf (checkRow_sound (codes := [0x454ad59022b1b440000, 0x1429503a0ab1b440000, 0x458e543222b1b440000, 0x4d283590a2b1b440000, 0x596610b08ab1b440000, 0x2b2e29c00ab1b440000, 0x450841d222b1b440000, 0x45b047422ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292, 274], checked_leaf (checkRow_sound (codes := [0x527605aa22b1b440000, 0x4229423a0ab1b440000, 0x640e55d222b1b440000, 0x4229a1c08ab1b440000, 0x4381a0388ab1b440000, 0x6825a590a2b1b440000, 0x4626a2220ab1b440000, 0x2708155222b1b440000, 0x2960c53222b1b440000, 0x45b05a520ab1b440000, 0x220195310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292], checked_children (n := 0) [row117, row118, row119, row120, row121, row122, row123, row124, row125, row126] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 304, 133], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 304], checked_children (n := 0) [row115] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 133], checked_leaf (checkRow_sound (codes := [0x18cc0ba22b1b440000, 0x18c42b222b1b440000, 0x18c559022b1b440000, 0x19111d222b1b440000, 0x11102c22ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 137], checked_leaf (checkRow_sound (codes := [0x34204d4ab1b440000, 0x13641d80ab1b440000, 0x161d9080ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x18cc1ca0ab1b440000, 0x1a221d222b1b440000, 0x18c55c00ab1b440000, 0x161c16222b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x36244a22b1b440000, 0x1942e500ab1b440000, 0x1908ec20ab1b440000, 0x2c445222b1b440000, 0x11016520ab1b440000, 0x171883222b1b440000, 0x1660b420ab1b440000, 0x142876222b1b440000, 0x2508b10ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 161], checked_leaf (checkRow_sound (codes := [0x10858521ab1b440000, 0x1a222521ab1b440000, 0x18c54c01ab1b440000, 0x531111ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 164], checked_leaf (checkRow_sound (codes := [0x342c5212b1b440000, 0x1a42cd012b1b440000, 0x1888ec212b1b440000, 0x26a44212b1b440000, 0x108165212b1b440000, 0x1b094b212b1b440000, 0x146874212b1b440000, 0x194b112b1b440000, 0x2114b112b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x1a188322ab1b440000, 0x10ec8422ab1b440000, 0x18188b12ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 276], checked_leaf (checkRow_sound (codes := [0x2636244a22b1b440000, 0x23942e500ab1b440000, 0x2d908ec20ab1b440000, 0x662c445222b1b440000, 0x271016520ab1b440000, 0x5971883222b1b440000, 0x47660b420ab1b440000, 0x2742876222b1b440000, 0x522508b10ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321, 292], checked_leaf (checkRow_sound (codes := [0x28342c522ab1b440000, 0x238c2e502ab1b440000, 0x2d888ec22ab1b440000, 0x662444522ab1b440000, 0x57880a422ab1b440000, 0x29a0d0b22ab1b440000, 0x27b087422ab1b440000, 0x18068ab06ab1b440000, 0x522108b12ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321], checked_children (n := 0) [row105, row106, row107, row108, row109, row110, row111, row112, row113] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x12901c212b1b440000, 0x10420ba12b1b440000, 0x14421322ab1b440000, 0x166319012b1b440000, 0x1a6a44212b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 133], checked_leaf (checkRow_sound (codes := [0x3428ba22b1b440000, 0x1882b3a22b1b440000, 0x18850ba22b1b440000, 0x6500b422b1b440000, 0x65013222b1b440000, 0x7291902ab1b440000, 0x148815222b1b440000, 0x1880a422ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 137], checked_leaf (checkRow_sound (codes := [0x1a90b510ab1b440000, 0xe085b0ab1b440000, 0x166440d0ab1b440000, 0x1a644510ab1b440000, 0x1ae44310ab1b440000, 0x1a102c40ab1b440000, 0x1a201ca0ab1b440000, 0x741a214ab1b440000, 0x3401a94ab1b440000, 0x18ec84a0ab1b440000, 0x14684088ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x3445ca0ab1b440000, 0x16055910ab1b440000, 0x16055910ab1b440000, 0x2054ba0ab1b440000, 0x28d1320ab1b440000, 0x2c55910ab1b440000, 0x3499914ab1b440000, 0x26c9914ab1b440000, 0x148cd14ab1b440000, 0x10405aa0ab1b440000, 0x14409d20ab1b440000, 0x1a08ca14ab1b440000, 0x88d3214cb1b440000, 0x8c8394ab1b440000, 0x2894328ab1b440000, 0x2c16108ab1b440000, 0x290a314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x1a845d10ab1b440000, 0x2041db0ab1b440000, 0x1a221d10ab1b440000, 0x162c0b10ab1b440000, 0x185213b0ab1b440000, 0x12805c40ab1b440000, 0x12809c20ab1b440000, 0x1948cd00ab1b440000, 0x13099914ab1b440000, 0x2009994ab1b440000, 0x2688d14ab1b440000, 0x18447414ab1b440000, 0x2440334ab1b440000, 0x18652114ab1b440000, 0x14420388ab1b440000, 0x18646314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x3429ca0ab1b440000, 0x18829da22b1b440000, 0x2054ba0ab1b440000, 0x1a8473222b1b440000, 0x6501c40ab1b440000, 0x12901a222b1b440000, 0x7291d00ab1b440000, 0x10421aa0ab1b440000, 0x16631a00ab1b440000, 0x14881422ab1b440000, 0x18ec8422ab1b440000, 0x2c14c08ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x3145ca22b1b440000, 0x18845ca22b1b440000, 0x3044ba22b1b440000, 0x28c53222b1b440000, 0x1a859c20ab1b440000, 0x6015c40ab1b440000, 0x1280e220ab1b440000, 0x728cd022b1b440000, 0x1a6a2220ab1b440000, 0x1880a5222b1b440000, 0x18e0a5222b1b440000, 0x14180388ab1b440000, 0x290650a2b1b440000, 0x181ca314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0x18159ca0ab1b440000, 0x18285ca0ab1b440000, 0x2a63a0ab1b440000, 0x2a39d222b1b440000, 0x2111aa0ab1b440000, 0x1718ea00ab1b440000, 0x1440ac20ab1b440000, 0x1b5222222b1b440000, 0x18052520ab1b440000, 0x1b0463a0ab1b440000, 0x1b642520ab1b440000, 0x2886508ab1b440000, 0x2846314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 161], checked_leaf (checkRow_sound (codes := [0x3425ca12b1b440000, 0x18839ca12b1b440000, 0x28d0b212b1b440000, 0x1a847421ab1b440000, 0x6501c212b1b440000, 0x12902221ab1b440000, 0x7290d01ab1b440000, 0x14421d212b1b440000, 0x16630a01ab1b440000, 0x14882c212b1b440000, 0x181c8c15ab1b440000, 0x2908c15ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1a9b19012b1b440000, 0x18885ca12b1b440000, 0x20a4ba12b1b440000, 0x3086b212b1b440000, 0x1a839c212b1b440000, 0x6015c212b1b440000, 0x1080e5212b1b440000, 0x748cd012b1b440000, 0x166225212b1b440000, 0x188125212b1b440000, 0x18e063a12b1b440000, 0x18ec25212b1b440000, 0x181c63152b1b440000, 0x29063152b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x10155912ab1b440000, 0x102a5912ab1b440000, 0x239982ab1b440000, 0x2239d22ab1b440000, 0x2109d22ab1b440000, 0x1318ca02ab1b440000, 0x440ac22ab1b440000, 0x13222522ab1b440000, 0x4053422ab1b440000, 0x4a432aab1b440000, 0x20a610aab1b440000, 0x3652306ab1b440000, 0x846316ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x13204b12ab1b440000, 0xa198d2ab1b440000, 0x2221832ab1b440000, 0x10e42322ab1b440000, 0x7443422ab1b440000, 0xc2038aab1b440000, 0x342042aab1b440000, 0xc47312ab1b440000, 0x3640332ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x4219562b1b440000, 0x1822c1a22b1b440000, 0x142cd162b1b440000, 0x6886362b1b440000, 0x13025a162b1b440000, 0x18021a362b1b440000, 0x1a02ca162b1b440000, 0x188085362b1b440000, 0x18850e162b1b440000, 0x1880a5222b1b440000, 0x18e08ba22b1b440000, 0x1880a0362b1b440000, 0x2810b2a2b1b440000, 0x2c1490a2b1b440000, 0x30162362b1b440000, 0x2908b162b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x6805c422b1b440000, 0x6809c222b1b440000, 0x1480e2222b1b440000, 0x300b4362b1b440000, 0x10105aa22b1b440000, 0x14109d222b1b440000, 0x1800e2362b1b440000, 0x1480ac222b1b440000, 0x26202362b1b440000, 0x188404362b1b440000, 0x21403362b1b440000, 0x8544362b1b440000, 0x1462018a2b1b440000, 0x1a82042a2b1b440000, 0x28543322b1b440000, 0x2c403362b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 259], checked_leaf (checkRow_sound (codes := [0x651101c22ab1b440000, 0x550620ba22b1b440000, 0x294421322ab1b440000, 0x276631102ab1b440000, 0x456644422ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 265], checked_leaf (checkRow_sound (codes := [0x27a90b510ab1b440000, 0x160e085b0ab1b440000, 0x5566440d0ab1b440000, 0x55a644510ab1b440000, 0x55ae44310ab1b440000, 0x57a102c40ab1b440000, 0x15a201ca0ab1b440000, 0x16741a214ab1b440000, 0x1a3401a94ab1b440000, 0x158ec84a0ab1b440000, 0x574684088ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 266], checked_leaf (checkRow_sound (codes := [0x2a3445ca0ab1b440000, 0x2d6055910ab1b440000, 0x656055910ab1b440000, 0x442054ba0ab1b440000, 0x2828d1320ab1b440000, 0x642c55910ab1b440000, 0x543499914ab1b440000, 0x2826c9914ab1b440000, 0x64148cd14ab1b440000, 0x590405aa0ab1b440000, 0x294409d20ab1b440000, 0x4ba08ca14ab1b440000, 0x5288d3214cb1b440000, 0x5208c8394ab1b440000, 0x682894328ab1b440000, 0x462c16108ab1b440000, 0x42290a314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 273], checked_leaf (checkRow_sound (codes := [0x2a3429ca0ab1b440000, 0x238829da22b1b440000, 0x442054ba0ab1b440000, 0x45a8473222b1b440000, 0x1a6501c40ab1b440000, 0x6b2901a222b1b440000, 0x147291d00ab1b440000, 0x590421aa0ab1b440000, 0x4b6631a00ab1b440000, 0x274881422ab1b440000, 0x458ec8422ab1b440000, 0x462c14c08ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 274], checked_leaf (checkRow_sound (codes := [0x2a3145ca22b1b440000, 0x538845ca22b1b440000, 0x543044ba22b1b440000, 0x2828c53222b1b440000, 0x45a859c20ab1b440000, 0x526015c40ab1b440000, 0x6b280e220ab1b440000, 0x14728cd022b1b440000, 0x47a6a2220ab1b440000, 0x55880a5222b1b440000, 0x558e0a5222b1b440000, 0x534180388ab1b440000, 0x52290650a2b1b440000, 0x4381ca314ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 289], checked_leaf (checkRow_sound (codes := [0x4411d8ca1ab1b440000, 0x1588d8ca1ab1b440000, 0x442847181ab1b440000, 0x45a847421ab1b440000, 0x4442d0521ab1b440000, 0x6b2902221ab1b440000, 0x147290d01ab1b440000, 0x4b7630221ab1b440000, 0x4b6630a01ab1b440000, 0x554882c21ab1b440000, 0x4381c8c15ab1b440000, 0x422908c15ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324, 290], checked_leaf (checkRow_sound (codes := [0x1c7045d12ab1b440000, 0x55a0c5912ab1b440001, 0x65a604b12ab1b440000, 0x238139382ab1b440000, 0x278421032ab1b440000, 0x2a6009c22ab1b440000, 0x6b080e222ab1b440000, 0x167488d02ab1b440000, 0x47a622222ab1b440000, 0x658813422ab1b440000, 0x45a1c2322ab1b440000, 0x658e83422ab1b440000, 0x238187212ab1b440000, 0x17849b222ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324], checked_children (n := 0) [row83, row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 259], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 289], checked_leaf (checkRow_sound (codes := [0x1d8aa0b12ab1b440000, 0x2cac06b111b1b440000, 0x598c40322ab1b440000, 0x1b8ab2101ab1b440000, 0x4b2908421ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 290], checked_leaf (checkRow_sound (codes := [0x44b5363011b1b440000, 0x533110ba12b1b440000, 0x548c02b214b1b440000, 0x1b8ca99014b1b440000, 0x57a9024212b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 292], checked_leaf (checkRow_sound (codes := [0x4d28363091b1b440000, 0x6928b0b091b1b440000, 0x1b06c9c151b1b440000, 0x442658c151b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 304], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 321], checked_leaf (checkRow_sound (codes := [0x2b84c63151b1b440000, 0x6b00443951b1b440000, 0x4b3645c011b1b440000, 0x1b10d9c151b1b440000, 0x2614d31151b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 322], checked_leaf (checkRow_sound (codes := [0x190c00ba12b1b440000, 0x4b8d013214b1b440000, 0x1b8d919012b1b440000, 0x4b2901c212b1b440000, 0x57a91a4212b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517, 324], checked_leaf (checkRow_sound (codes := [0x44163a3a11b1b440000, 0x2d602ab111b1b440000, 0x656054b111b1b440000, 0x54263a3151b1b440000, 0x2826393151b1b440000, 0x45b231d011b1b440000, 0x1626d16151b1b440000, 0x4426c8c151b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517], checked_children (n := 0) [row74, row75, row76, row77, row78, row79, row80, row81] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 261], checked_leaf (checkRow_sound (codes := [0x28b586b00ab1b440000, 0x22b1073a22b1b440000, 0x2a8ca03222b1b440000, 0x178ab2102ab1b440000, 0x26a9105222b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 265], checked_leaf (checkRow_sound (codes := [0x5796234a0ab1b440000, 0x174e42cc0ab1b440000, 0x1629cb080ab1b440000, 0x16b4c04a0ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 268], checked_leaf (checkRow_sound (codes := [0x2cac15910ab1b440001, 0x4a32019b0ab1b440000, 0x4b8554330ab1b440000, 0x178556110ab1b440000, 0x1cae05d10ab1b440000, 0x228401db0ab1b440000, 0x2390a43b0ab1b440000, 0x2aa501c20ab1b440000, 0x179590d00ab1b440000, 0x2a8401994ab1b440000, 0x178450d14ab1b440000, 0x43b054c14ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 273], checked_leaf (checkRow_sound (codes := [0x699085da0ab1b440000, 0x1ba141ca0ab1b440000, 0x47a9c85222b1b440000, 0x671520422ab1b440000, 0x178ab2500ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 276], checked_leaf (checkRow_sound (codes := [0x1b8a05ca22b1b440000, 0x6831543222b1b440000, 0x47ae42c20ab1b440000, 0x22b039ca0ab1b440000, 0x2790a75222b1b440000, 0x47aa30d022b1b440000, 0x26a882c20ab1b440000, 0x43b540c14ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 292], checked_leaf (checkRow_sound (codes := [0x4d8225d12ab1b440000, 0x538e40b82ab1b440000, 0x578842032ab1b440000, 0x2ca035912ab1b440000, 0x239614b12ab1b440000, 0x279414912ab1b440000, 0x6b0221c22ab1b440000, 0x47a230d02ab1b440000, 0x268882c22ab1b440000, 0x2796c2422ab1b440000, 0x53a140e12ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 304], checked_leaf (checkRow_sound (codes := [0x59a143322ab1b440000, 0x578842032ab1b440000, 0x26b083032ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 321], checked_leaf (checkRow_sound (codes := [0x4d8aa1d222b1b440000, 0x47953a8222b1b440000, 0x178ab0d022b1b440000, 0x43b02a9162b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545, 324], checked_leaf (checkRow_sound (codes := [0x29ac359012b1b440000, 0x238839ca12b1b440000, 0x2830b0b212b1b440000, 0x2785a74212b1b440000, 0x2a6501c212b1b440000, 0x27a902c212b1b440000, 0x167590d012b1b440000, 0x294421d212b1b440000, 0x276630d012b1b440000, 0x274882c212b1b440000, 0x2381d4c152b1b440000, 0x23a9c0c152b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545], checked_children (n := 0) [row64, row65, row66, row67, row68, row69, row70, row71, row72] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 259], checked_leaf (checkRow_sound (codes := [0x454ad6300ab1b440000, 0x527610ba12b1b440000, 0x550222b222b1b440000, 0x2b2e299022b1b440000, 0x4626a44212b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 261], checked_leaf (checkRow_sound (codes := [0x4d2836308ab1b440000, 0x160eb010a2b1b440000, 0x450841c22ab1b440000, 0x270816222ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 265], checked_leaf (checkRow_sound (codes := [0x1a740e2a0ab1b440000, 0x5734c42a0ab1b440000, 0x442e444a0ab1b440000, 0x140e54380ab1b440000, 0x1a0e0c4a8ab1b440000, 0x160eb0408ab1b440000, 0x4a06a4388ab1b440000, 0x1b3609c14ab1b440000, 0x27a6c4214ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 266], checked_leaf (checkRow_sound (codes := [0x4d46a5a10ab1b440000, 0x6240b1a10ab1b440000, 0x557050b10ab1b440000, 0x438855e10ab1b440000, 0x4530d19a0ab1b440000, 0x5530d19a0ab1b440000, 0x5420d2b20ab1b440000, 0x596611908ab1b440000, 0x550215c20ab1b440000, 0x2b304cc14ab1b440000, 0x538a12614ab1b440000, 0x2960d1320ab1b440000, 0x262511114ab1b440000, 0x222115310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 268], checked_leaf (checkRow_sound (codes := [0x1a3005ab0ab1b440000, 0x655581910ab1b440000, 0x142a80ba0ab1b440000, 0x4582a0330ab1b440000, 0x142ab1910ab1b440000, 0x1b8005ca8ab1b440000, 0x422d21c08ab1b440000, 0x438520388ab1b440000, 0x2a2041994ab1b440000, 0x1b844cc14ab1b440000, 0x2384c5414ab1b440000, 0x220421394ab1b440000, 0x2204a5310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 273], checked_leaf (checkRow_sound (codes := [0x454ad59022b1b440000, 0x1429503a0ab1b440000, 0x458e543222b1b440000, 0x4d283590a2b1b440000, 0x596610b08ab1b440000, 0x2b2e29c00ab1b440000, 0x450841d222b1b440000, 0x45b047422ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 274], checked_leaf (checkRow_sound (codes := [0x527605aa22b1b440000, 0x4229423a0ab1b440000, 0x640e55d222b1b440000, 0x4229a1c08ab1b440000, 0x4381a0388ab1b440000, 0x6825a590a2b1b440000, 0x4626a2220ab1b440000, 0x2708155222b1b440000, 0x2960c53222b1b440000, 0x45b05a520ab1b440000, 0x220195310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 276], checked_leaf (checkRow_sound (codes := [0x4456b1902ab1b440000, 0x53b085aa0ab1b440000, 0x140ac0ba22b1b440000, 0x440ac2b222b1b440000, 0x45b2a1c20ab1b440000, 0x4d01b190aab1b440000, 0x163580c08ab1b440000, 0x43a505c08ab1b440000, 0x23314ec00ab1b440000, 0x45020e520ab1b440000, 0x4635222222b1b440000, 0x2700b1520ab1b440000, 0x45823a5222b1b440000, 0x2220a5310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 289], checked_leaf (checkRow_sound (codes := [0x1a7410aa1ab1b440000, 0x140e54181ab1b440000, 0x458e54421ab1b440000, 0x582634109ab1b440000, 0x594610829ab1b440000, 0x596610909ab1b440000, 0x283428521ab1b440000, 0x2b2e28c01ab1b440000, 0x450842521ab1b440000, 0x220194a11ab1b440000, 0x222114a11ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 290], checked_leaf (checkRow_sound (codes := [0x654a81912ab1b440000, 0x140e41982ab1b440000, 0x640e51d22ab1b440000, 0x160e80c0aab1b440000, 0x68068582aab1b440000, 0x68258590aab1b440000, 0x462622222ab1b440000, 0x270811522ab1b440000, 0x220185312ab1b440000, 0x282519306ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 304], checked_leaf (checkRow_sound (codes := [0x558284b12ab1b440000, 0x4232058d2ab1b440000, 0x544211832ab1b440000, 0x58308582aab1b440000, 0x59308590aab1b440000, 0x558286322ab1b440000, 0x278439422ab1b440000, 0x293611322ab1b440000, 0x230e05312ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 321], checked_leaf (checkRow_sound (codes := [0x28342c5212b1b440000, 0x29a42cd012b1b440000, 0x2d888ec212b1b440000, 0x2626a44212b1b440000, 0x2708165212b1b440000, 0x29b094b212b1b440000, 0x2746874212b1b440000, 0x220194b112b1b440000, 0x222114b112b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 322], checked_leaf (checkRow_sound (codes := [0x454eb19012b1b440000, 0x5270c5ca12b1b440000, 0x142980ba12b1b440000, 0x4421c2b212b1b440000, 0x458ea1c212b1b440000, 0x550115c212b1b440000, 0x45a18cd012b1b440000, 0x45080e5212b1b440000, 0x4426225212b1b440000, 0x6588b25212b1b440000, 0x5570863212b1b440000, 0x45b03a5212b1b440000, 0x4201a63152b1b440000, 0x43b1063152b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 324], checked_leaf (checkRow_sound (codes := [0x144670da22b1b440000, 0x5586859a22b1b440000, 0x540686b222b1b440000, 0x442d39c222b1b440000, 0x541115c222b1b440000, 0x2b714cc022b1b440000, 0x44420e5222b1b440000, 0x2775214222b1b440000, 0x2640b15222b1b440000, 0x2946853222b1b440000, 0x45423b4222b1b440000, 0x220ea53162b1b440000, 0x2208a53122b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 515], checked_leaf (checkRow_sound (codes := [0x1ac40a033b0ab1b440000, 0x1ae54ab0310ab1b440020, 0x172a0c08394ab1b440020, 0x17458ad1d00ab1b440000, 0x11d58a13414ab1b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 529], checked_leaf (checkRow_sound (codes := [0x7593435a00ab1b440020, 0x1a1429503a0ab1b440000, 0x1a942956310ab1b440000, 0x6cda835c08ab1b4400c0, 0x6e825b0b08ab1b440020, 0x72b3029c14ab1b440020, 0xb1b8189c14ab1b440000, 0x1a262510a14ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548, 530], checked_leaf (checkRow_sound (codes := [0x1ac34ea1a10ab1b440020, 0x194229423a0ab1b440000, 0x19438155d10ab1b440000, 0x1ac229a1c08ab1b440000, 0x1ac381a0388ab1b440000, 0x134a05a1c28ab1b440020, 0x1ac626a2220ab1b440020, 0x15c4265a114ab1b440000, 0x17220181394ab1b440020, 0x19c42540434ab1b440000, 0x1aa20195310ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548], checked_children (n := 0) [row46, row47, row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59, row60, row61, row62] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 560, 261], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 560, 321], checked_leaf (checkRow_sound (codes := [0x59a1883216b1b440000, 0x470ec84216b1b440000, 0x538188b116b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 560, 324], checked_leaf (checkRow_sound (codes := [0x553204b116b1b440000, 0x520a198b16b1b440000, 0x5422218316b1b440000, 0x450e423216b1b440000, 0x5474434216b1b440000, 0x520c203896b1b440000, 0x562c204296b1b440000, 0x520c473116b1b440000, 0x142e403316b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 560], checked_children (n := 0) [row42, row43, row44] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584], checked_children (n := 1) [row41, row45, row63, row73, row82, row104, row114, row116, row127, row130] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 259], checked_leaf (checkRow_sound (codes := [0x2c0da83a2231b440001, 0x2b61cab02231b440006, 0x44ae86302a31b440001, 0x4aaea5c01431b440001, 0x5594a5d02231b440000, 0x6710a21a1531b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 265], checked_leaf (checkRow_sound (codes := [0x2c0da84a1a31b440001, 0x2b61cac01a31b440006, 0x44ae86501a31b440001, 0x4415c74a1a31b440000, 0x6595a6881a31b440000, 0x4c15a6c41c31b440001, 0x59a940521c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 266], checked_leaf (checkRow_sound (codes := [0x2c2441da0a31b440001, 0x2b6655c00a31b440006, 0x44ae91d00a31b440001, 0x4415da3a0a31b440000, 0x6595b4380a31b440000, 0x4aaeae200c31b440001, 0x5594aec00a31b440000, 0x6710a22a0d31b440000, 0x579094540c31b440000, 0x556214380a31b440000, 0x4c15b6340c31b440001, 0x2c25b5380a31b440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 274], checked_leaf (checkRow_sound (codes := [0x2c2d41ca0a31b440001, 0x44ae31d02231b440001, 0x555630b022b1b440000, 0x4c2955c22c51b440001, 0x68ae2ea02531b440001, 0x6710a0aa2531b440000, 0x675614e42531b440000, 0x4c1536342c31b440001, 0x537149c00cb1b440000, 0x674539622c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 289], checked_leaf (checkRow_sound (codes := [0x2c0da1ca1231b440001, 0x2b61d5c01231b440006, 0x4dac063a1231b440000, 0x4c2956c21c51b440001, 0x4aaea6201c31b440001, 0x5594a6c01a31b440000, 0x556214181a31b440000, 0x59a940521c51b440000, 0x537145401cb1b440000, 0x4b6520421a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 290], checked_leaf (checkRow_sound (codes := [0x5d8a728a1431b440000, 0x296629d01431b440001, 0x682c29ea1431b440000, 0x2c2e29ca1431b440001, 0x4b4eae101451b440001, 0x6744229a1451b440000, 0x696886b21451b440000, 0x59a902b21451b440000, 0x537129c014b1b440000, 0x641598ea1431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 321], checked_leaf (checkRow_sound (codes := [0x2c2141da2231b440001, 0x296155e02231b440006, 0x44ae85d02231b440001, 0x4415c63a3231b440000, 0x6595a4382a31b440000, 0x4c2955c22c51b440001, 0x4c15a6342c31b440001, 0x682e473a1431b440000, 0x2c2e45ca1431b440001, 0x4da521c22a51b440000, 0x674539523451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 521], checked_leaf (checkRow_sound (codes := [0x132c0da84a1a31b4400c1, 0x172b61cac01a31b4400e6, 0x1744ae86501a31b440041, 0x164415c74a1a31b440160, 0x136595a6881a31b440020, 0x74c15a6c41c31b440101, 0x1359a940521c51b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578, 545], checked_leaf (checkRow_sound (codes := [0x152831c1da1431b440160, 0xb6561d5c01531b4400c6, 0xb29ac073a1431b4400c0, 0xf4c2956c21c51b4400e1, 0xf4aaea6201c31b440041, 0xf5594a6c01a31b440040, 0x1ad56214181a31b440000, 0x1359a940521c51b440020, 0xb537145401cb1b440020, 0x174b6520421a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578], checked_children (n := 0) [row30, row31, row32, row33, row34, row35, row36, row37, row38] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 259], checked_leaf (checkRow_sound (codes := [0x1b51af102451b440006, 0x2c218c5a0d51b440000, 0x597152b00c51b440000, 0x4b66a5c01231b440001, 0x4ab5a5c01431b440000, 0x6425a81a2231b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 266], checked_leaf (checkRow_sound (codes := [0x4b66ae200a31b440001, 0x6a358e2a0a31b440000, 0x6425a84a0a31b440000, 0x5784b0540a31b440000, 0x6584b13a0a31b440000, 0x2c2dcab10a31b440000, 0x2d6c0ab10a31b440000, 0x695516308c31b440000, 0x4c2cb6340a31b440001, 0x2c2eb5380a31b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 268], checked_leaf (checkRow_sound (codes := [0x4cb5119a0c51b440000, 0x2d85119a0c51b440000, 0x59aa95900c51b440000, 0x2385383a0c51b440000, 0x59a854320c51b440000, 0x4a86ae1a0c51b440000, 0x4baaae100c51b440000, 0x6782129a0c51b440000, 0x1785431a0c51b440000, 0x69a842b20c51b440000, 0x1994b4b00c51b440000, 0x1946d8ba0c51b440000, 0x43b046ba0c51b440000, 0x195400ba0c51b440000, 0x6982b5820c51b440000, 0x199595900c51b440000, 0x19b5419a0c51b440000, 0x422e58ea0c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 289], checked_leaf (checkRow_sound (codes := [0x1b51b8c01c51b440006, 0x1c25a1ca1231b440000, 0x1d41aa981c51b440000, 0x4b66a6201a31b440001, 0x4ab5a6201c31b440000, 0x6584b11a1a31b440000, 0x1c0ab8d11d51b440000, 0x2d6c06b11231b440000, 0x698856821c51b440000, 0x1c0e521a1d51b440000, 0x4b6908421c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 290], checked_leaf (checkRow_sound (codes := [0x1b4d78c01451b440006, 0x597195901451b440000, 0x59a834321451b440000, 0x456e2ec01231b440001, 0x6425a0ca1231b440000, 0x6341b4b81451b440000, 0x1c0dccd11551b440000, 0x656c14b11231b440000, 0x6988b5821451b440000, 0x1c0e919a1551b440000, 0x45ac00ca1231b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 292], checked_leaf (checkRow_sound (codes := [0x1c2d11aa1431b440000, 0x69ad35a01431b440000, 0x2d852a3a1431b440000, 0x1b85a8381431b440000, 0x4a2e2e2a1431b440000, 0x662d10aa1431b440000, 0x45ae40ca1431b440000, 0x554540b81431b440000, 0x4d6836309431b440000, 0x6968b0b09431b440000, 0x15a841ca1431b440000, 0x27a818aa1431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 322], checked_leaf (checkRow_sound (codes := [0x4b752e202231b440001, 0x44b52e501431b440000, 0x642540ca2a31b440000, 0x5784a0d42231b440000, 0x6584a8ba2231b440000, 0x4c2d36342231b440001, 0x6572398a2231b440000, 0x55aa35c02231b440000, 0x4b6901c21451b440000, 0x57a91a521451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 515], checked_leaf (checkRow_sound (codes := [0xf1951ce102c51b4400e6, 0x1a2c218c5a0d51b4400c0, 0x17597152b00c51b440040, 0xf456ac5d02231b440041, 0xf4ab5a5c01431b440040, 0x19e425a81a2231b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 522], checked_leaf (checkRow_sound (codes := [0xf4b66ae200a31b440041, 0x136a358e2a0a31b440020, 0x19e425a84a0a31b440020, 0x1a5784b0540a31b440000, 0x1a6584b13a0a31b440020, 0x1a2c2dcab10a31b440160, 0x1aad6c0ab10a31b4400c0, 0x1ae95516308c31b440020, 0x74c2cb6340a31b440101, 0x1a2c2eb5380a31b440160]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 545], checked_leaf (checkRow_sound (codes := [0xf1b51b8c01c51b4400e6, 0x51c35a1ca1431b4400e0, 0x1a9d41aa981c51b4400c0, 0xf4b66a6201a31b440041, 0xf4ab5a6201c31b440040, 0x1a6584b11a1a31b440020, 0xe1c0ab8d11d51b440160, 0x15557407312a31b4400c0, 0x13698856821c51b440000, 0xe1c0e521a1d51b440160, 0x174b6908421c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580, 546], checked_leaf (checkRow_sound (codes := [0xf1b4d78c01451b4400e6, 0x17597195901451b440040, 0x171b70a8381431b440000, 0xae5a82f4a1431b440020, 0x19e20da0ca1451b440020, 0x1ae341b4b81451b440020, 0xb457536301431b440020, 0x1a5381b0ba1451b440000, 0x176b7029881431b440000, 0x74b70b9c21451b4400c0, 0x1a57a902521451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580], checked_children (n := 0) [row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 259], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 290], checked_leaf (checkRow_sound (codes := [0x44b536301531b440000, 0x533110ba1551b440000, 0x598c02b21551b440000, 0x198ca99015b1b440000, 0x57a902421551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 292], checked_leaf (checkRow_sound (codes := [0x4d2836309531b440000, 0x6928b0b09531b440000, 0x1b06c9c15531b440000, 0x442658c15531b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 304], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 322], checked_leaf (checkRow_sound (codes := [0x190c00ba1551b440000, 0x690d013215b1b440000, 0x1b8d91901551b440000, 0x4b2901c21551b440000, 0x6591164215b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 324], checked_leaf (checkRow_sound (codes := [0x44163a3a1531b440000, 0x2d602ab11531b440000, 0x656054b11531b440000, 0x54263a315531b440000, 0x282639315531b440000, 0x45b231d01531b440000, 0x1626d1615531b440000, 0x4426c8c15531b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 515], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 546], checked_leaf (checkRow_sound (codes := [0x1344b536301531b440020, 0x1a533110ba1551b440000, 0x13598c02b21551b440020, 0xb198ca99015b1b440020, 0x1ad7a902421551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 548], checked_leaf (checkRow_sound (codes := [0x1acd2836309531b4400c0, 0x1ae928b0b09531b440020, 0xb1b06c9c15531b440000, 0x15c42658c15531b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584, 560], checked_leaf (checkRow_sound (codes := []) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584], checked_children (n := 0) [row7, row8, row9, row10, row11, row12, row13, row14, row15, row16] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029], checked_children (n := 1) [row6, row17, row29, row39] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 2) [row5, row40, row132, row267, row277] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 3) [row4, row279, row651, row652, row653, row654, row655, row656, row657, row658, row659] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 4) [row3, row660] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 6 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row663, row717, row755] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row758, row794] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
