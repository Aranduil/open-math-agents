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
  decide ((583357320076083732 < prefixKey xs ∧ prefixKey xs ≤ 583357320076083780) ∧ xs[1]?.getD 0 = 2054)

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
private def row557 : Checked 5 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 4) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row556 : Checked 6 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 5) [row557] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row555 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row554 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row553 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 4) [row554, row555] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row552 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row551 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 3) [row552] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row550 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row549 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row548 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row547 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 3) [row548, row549, row550] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row546 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row545 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 3) [row546] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row544 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 4) [row545, row547, row551] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row543 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row542 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268, 138], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row541 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 3) [row542, row543] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row540 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 4) [row541] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row539 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262, 133], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row538 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 3) [row539] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row537 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row536 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row535 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 146], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row534 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 148], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row533 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row532 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 3) [row533, row534, row535, row536, row537] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row531 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 134], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row530 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 140], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row529 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 164], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row528 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304, 168], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row527 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 3) [row528, row529, row530, row531] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row526 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 131], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row525 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 162], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row524 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 176], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row523 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324, 194], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row522 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 3) [row523, row524, row525, row526] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row521 : Checked 5 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 4) [row522, row527, row532, row538] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row520 : Checked 6 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 5) [row521, row540, row544, row553] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row519 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 3) [row519] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 4) [row518] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 3) [row514, row515] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 3) [row511, row512] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 3) [row508, row509] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 3) [row503, row504, row505, row506] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 3) [row498, row499, row500, row501] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 273], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 289], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578, 321], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 3) [row490, row491, row492, row493, row494, row495, row496] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 3) [row486, row487, row488] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 3) [row481, row482, row483, row484] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 4) [row480, row485, row489, row497, row502, row507, row510, row513, row516] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518, 261], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 3) [row478] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 3) [row470, row471, row472, row473, row474, row475, row476] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 3) [row468] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 274], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 290], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 296], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 322], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 3) [row454, row455, row456, row457, row458, row459, row460, row461, row462, row463, row464, row465, row466] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 3) [row448, row449, row450, row451, row452] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 3) [row440, row441, row442, row443, row444, row445, row446] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 522], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 524], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 560], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 3) [row431, row432, row433, row434, row435, row436, row437, row438] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 3) [row427, row428, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 4) [row426, row430, row439, row447, row453, row467, row469, row477] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 3) [row423, row424] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 261, 131], checked_leaf (checkRow_sound (codes := [0x1752e812149b440000, 0xeea4512149b440000, 0x12d34312149b440000, 0x12ea4072149b440000, 0x1ae8c5a2149b440000, 0x134b4b02149b440000, 0x13594862149b440000, 0x104b4d62149b440000, 0x12c00ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 261], checked_children (n := 0) [row411] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 265, 131], checked_leaf (checkRow_sound (codes := [0x18eb4480b49b440000, 0x10e12ca0b49b440000, 0x14d02580b49b440000, 0x17682880b49b440000, 0x16822c80b49b440000, 0x12e36400b49b440000, 0x1a4360a0b49b440000, 0x2532d80b49b440000, 0x16102d80b49b440000, 0x17436400b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 265, 133], checked_leaf (checkRow_sound (codes := [0x12c3a500b49b440000, 0x1acb8880b49b440000, 0x2d36080b49b440000, 0x1a586c00b49b440000, 0x1ac80ca0b49b440000, 0x17598580b49b440000, 0x134b4c00b49b440000, 0x1ad10d80b49b440000, 0x1a416880b49b440000, 0x16500d80b49b440000, 0x1b416d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 265], checked_children (n := 0) [row408, row409] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266, 131], checked_leaf (checkRow_sound (codes := [0x125d5902149b440000, 0x148d5d12149b440000, 0x136a2962149b440000, 0x11ea0522149b440000, 0x26b4862149b440000, 0x130b5822149b440000, 0x1a4b5902149b440000, 0x19c235a2149b440000, 0x120ba822149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266, 133], checked_leaf (checkRow_sound (codes := [0x12cd1d00949b440000, 0xf4d6880949b440000, 0x34d6060949b440000, 0x1a5823a0949b440000, 0x13595c00949b440000, 0x104b6c60949b440000, 0x16096c0c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266, 137], checked_leaf (checkRow_sound (codes := [0x16498d01949b440000, 0x14cd6881949b440000, 0x12e94c01949b440000, 0x2cd6021949b440000, 0x1ac821a1949b440000, 0x24b6c21949b440000, 0x14496c21949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266, 261], checked_leaf (checkRow_sound (codes := [0x2dada5882149b440000, 0x230dd18a2149b440000, 0x2a2eb0862149b440000, 0x2ba5b0b02149b440000, 0x23a195d02149b440000, 0x2301b6872149b440000, 0x236036c0e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266], checked_children (n := 0) [row403, row404, row405, row406] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268, 131], checked_leaf (checkRow_sound (codes := [0x1b5a1c80949b440000, 0x135b1c00949b440000, 0x26b2860949b440000, 0x34b23a0949b440000, 0x25b2060949b440000, 0x1a8b1880949b440000, 0x17415d80949b440000, 0x1a0b23a0949b440000, 0x144c250c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268, 133], checked_leaf (checkRow_sound (codes := [0x16815982149b440000, 0x145c5d12149b440000, 0x1a8b2962149b440000, 0x12d14b12149b440000, 0x1ad10322149b440000, 0x12816912149b440000, 0x128b5912149b440000, 0x145c5d82149b440000, 0x11ea21a2149b440000, 0x12501836149b440000, 0x16502522149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268, 137], checked_leaf (checkRow_sound (codes := [0x16816181949b440000, 0x17496901949b440000, 0x2d94881949b440000, 0x1ad84581949b440000, 0x1ad10421949b440000, 0x2596981949b440000, 0x17416981949b440000, 0x174b2101949b440000, 0x17592021949b440000, 0x144b0d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268, 138], checked_leaf (checkRow_sound (codes := [0x25b0162149b440000, 0x2cb19a2149b440000, 0x104a310e149b440000, 0x104b402e149b440000, 0x10594ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268, 259], checked_leaf (checkRow_sound (codes := [0x1d2c668a2149b440000, 0x2334a5d02149b440000, 0x222ca6862149b440000, 0x23a4a5d02149b440000, 0x1a25d4862149b440000, 0x2330d58a2149b440000, 0x233405da2149b440000, 0x2320a73a2149b440000, 0x232cd480e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268], checked_children (n := 0) [row397, row398, row399, row400, row401] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 131], checked_leaf (checkRow_sound (codes := [0x12539d02149b440000, 0x106b9d12149b440000, 0x12ea0872149b440000, 0x12c2e8a2149b440000, 0x2c3a862149b440000, 0x11c1a8a2149b440000, 0x26b4862149b440000, 0x1a4b4b02149b440000, 0x1a09aba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 133], checked_leaf (checkRow_sound (codes := [0x12c39d02149b440000, 0x1ae01d82149b440000, 0x2eb0862149b440000, 0x1a5b0b02149b440000, 0x11d980a2149b440000, 0x282e8b2149b440000, 0x1283a872149b440000, 0x12d06b12149b440000, 0x106b4872149b440000, 0x128a6b12149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 137], checked_leaf (checkRow_sound (codes := [0x12c3a501949b440000, 0x2dd6081949b440000, 0x1a5b0c01949b440000, 0x16822581949b440000, 0x2d86881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 138], checked_leaf (checkRow_sound (codes := [0x12cce500949b440000, 0x2eb2060949b440000, 0x1a5b1c00949b440000, 0x26b4460949b440000, 0x1a4b5c00949b440000, 0x1b316c80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 140], checked_leaf (checkRow_sound (codes := [0x16570580949b440000, 0x2cd4460949b440000, 0x2d95880949b440000, 0x25d4460949b440000, 0x2cb5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 266], checked_leaf (checkRow_sound (codes := [0x63adae602149b440006, 0x220e96860c49b440000, 0x1974b9d02149b440000, 0x182538562149b440000, 0x175cba502149b440000, 0x1703835a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273, 268], checked_leaf (checkRow_sound (codes := [0x196ecc582149b440000, 0x182ed0562149b440000, 0x1835d18a2149b440000, 0x283584562149b440000, 0x175e12516149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273], checked_children (n := 0) [row389, row390, row391, row392, row393, row394, row395] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 131], checked_leaf (checkRow_sound (codes := [0xeea2912149b440000, 0x12da1912149b440000, 0x12ea0172149b440000, 0x136a1912149b440000, 0x134b5902149b440000, 0x13594162149b440000, 0x1a4b5902149b440000, 0x1a595822149b440000, 0x12c019a2149b440000, 0x1189a822149b440000, 0x120d59a2149b440000, 0x16095822149b440000, 0x12c3a80e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 133], checked_leaf (checkRow_sound (codes := [0xedd2880949b440000, 0x2db1880949b440000, 0x2dd2060949b440000, 0x12eb2b00949b440000, 0x12da1880949b440000, 0x134b5c00949b440000, 0x13594460949b440000, 0x1ad12b80949b440000, 0x16501d80949b440000, 0x15ca0580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 137], checked_leaf (checkRow_sound (codes := [0xedd0882949b440000, 0x2db0881949b440000, 0x19db2102949b440000, 0x36b1880949b440000, 0x134b4c01949b440000, 0x15d98182949b440000, 0x1a4b5c00949b440000, 0x16500d81949b440000, 0x120d5ca0949b440000, 0x17316c80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 138], checked_leaf (checkRow_sound (codes := [0xedd4882149b440000, 0x2dd0862149b440000, 0x19db2902149b440000, 0x1dd08a2149b440000, 0x1c1a832149b440000, 0x43a8ae149b440000, 0x10586ba2149b440000, 0x14382c22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 140], checked_leaf (checkRow_sound (codes := [0x134aec00949b440000, 0x2cb4460949b440000, 0x2d95880949b440000, 0x1a4aec00949b440000, 0x1750e580949b440000, 0x15e82d80949b440000, 0x120b9ca0949b440000, 0x12cd440c949b440000, 0x144b2b80949b440000, 0x10594380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 145], checked_leaf (checkRow_sound (codes := [0x2dac882149b440000, 0x2eb0862149b440000, 0x158d4d12149b440000, 0x2db1912149b440000, 0x3514872149b440000, 0x15d1a912149b440000, 0x18515832149b440000, 0x14415832149b440000, 0x14382c22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 261], checked_leaf (checkRow_sound (codes := [0x26ee948c2149b440000, 0x2dae60d82149b440000, 0x232e10562149b440000, 0x271dd01a2149b440000, 0x23a5818a2149b440000, 0x237531d02149b440000, 0x232836872149b440000, 0x232d06b12149b440000, 0x277500d82149b440000, 0x231ea04a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274, 265], checked_leaf (checkRow_sound (codes := [0x2b6dd0881949b440000, 0x2c2db0881949b440000, 0x292eb2901949b440000, 0x223696881949b440000, 0x2b34b4c01949b440000, 0x222d86881949b440000, 0x23a4344a1949b440000, 0x296500d81949b440000, 0x233436c01949b440000, 0x2344a6581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274], checked_children (n := 0) [row380, row381, row382, row383, row384, row385, row386, row387] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 131], checked_leaf (checkRow_sound (codes := [0x1b5a1c80949b440000, 0x13095ca0949b440000, 0x16811d80949b440000, 0x130b0460949b440000, 0x1b5a1c80949b440000, 0x135b1c00949b440000, 0x2cb2860949b440000, 0x1ad95880949b440000, 0x25b2060949b440000, 0x1acb1c00949b440000, 0x16015d80949b440000, 0x1589a880949b440000, 0x12895880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 133], checked_leaf (checkRow_sound (codes := [0x16ec1982149b440000, 0x12e858a2149b440000, 0x1a815982149b440000, 0x130b0162149b440000, 0x1a586b02149b440000, 0x136b1902149b440000, 0x16511822149b440000, 0xf5c0d82149b440000, 0x135b1902149b440000, 0x17010176149b440000, 0x19e12916149b440000, 0x100b5912149b440000, 0x105a0172149b440000, 0x12d01832149b440000, 0x1a815982149b440000, 0x11d02c22149b440000, 0x170b5912149b440000, 0x160b610e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 137], checked_leaf (checkRow_sound (codes := [0x16ec2181949b440000, 0x130961a1949b440000, 0x16812981949b440000, 0x1a586c01949b440000, 0x136b1c00949b440000, 0x1b5a2181949b440000, 0x135b2101949b440000, 0x19e94580949b440000, 0x24b5880949b440000, 0x16016981949b440000, 0x166b5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 138], checked_leaf (checkRow_sound (codes := [0x16eae080949b440000, 0x12e8e0a0949b440000, 0x3596060949b440000, 0x1a595c00949b440000, 0x1a4aec00949b440000, 0x25b4460949b440000, 0x1a4aec00949b440000, 0x19d1a580949b440000, 0x160b640c949b440000, 0x1b316580949b440000, 0x17016380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 140], checked_leaf (checkRow_sound (codes := [0x16eac182149b440000, 0xeeb4182149b440000, 0x2cb0162149b440000, 0x1dd4882149b440000, 0x35ac882149b440000, 0x2cb0162149b440000, 0x2d8e022149b440000, 0x144ae912149b440000, 0x1d94032149b440000, 0x12e8c8a2149b440000, 0x105808ae149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 145], checked_leaf (checkRow_sound (codes := [0x1b5ac112149b440000, 0x1b574112149b440000, 0x34a0172149b440000, 0x1a4a5d02149b440000, 0x14581832149b440000, 0x1b5ac112149b440000, 0x17480176149b440000, 0x19e14d12149b440000, 0x1ad15912149b440000, 0x25b0162149b440000, 0x1acb1902149b440000, 0x2d91822149b440000, 0x2c15912149b440000, 0x1b3129a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 146], checked_leaf (checkRow_sound (codes := [0x1b50e912149b440000, 0x16c0e912149b440000, 0x168c2162149b440000, 0x1a535c02149b440000, 0x1650c422149b440000, 0x135ae102149b440000, 0x2cb4162149b440000, 0x19ea0ca2149b440000, 0x35ae982149b440000, 0x1280e1a2149b440000, 0x118d41a2149b440000, 0x11d02c22149b440000, 0x160ac1a2149b440000, 0x1b314d82149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 259], checked_leaf (checkRow_sound (codes := [0x1db574812149b440000, 0x2346a5d12149b440000, 0x1d3560d12149b440000, 0x233506872149b440000, 0x1db460da2149b440000, 0x16f4d4d02149b440000, 0x2334d4562149b440000, 0x2334b98a2149b440000, 0x2225a6862149b440000, 0x23a4a5d02149b440000, 0x17a018da2149b440000, 0x239c1a9a2149b440000, 0x2320d58a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276, 265], checked_leaf (checkRow_sound (codes := [0x2db5a2181949b440000, 0x2d30961a1949b440000, 0x2d6812981949b440000, 0x23a586c01949b440000, 0x23ae844a1949b440000, 0x2d6e16181949b440000, 0x2b35b2101949b440000, 0x23ae94581949b440000, 0x23a4d4581949b440000, 0x296016981949b440000, 0x23b4b6881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276], checked_children (n := 0) [row370, row371, row372, row373, row374, row375, row376, row377, row378] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289, 137], checked_leaf (checkRow_sound (codes := [0x18eb6080b49b440000, 0x3536080b49b440000, 0x36a6080b49b440000, 0x131d6400b49b440000, 0x1b1a2580b49b440000, 0x1a4b4c00b49b440000, 0x2436880b49b440000, 0x2dda580b49b440000, 0x126b4c00b49b440000, 0x16636880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289, 138], checked_leaf (checkRow_sound (codes := [0x164d0d00b49b440000, 0x2e96020b49b440000, 0x1acb2100b49b440000, 0x130b4420b49b440000, 0x1a4b4c00b49b440000, 0x17006c80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x1ad36080b49b440000, 0x36b6080b49b440000, 0x12eb8580b49b440000, 0x16530580b49b440000, 0x2eba580b49b440000, 0x1a4b4c00b49b440000, 0x2ca6880b49b440000, 0x1a8ba580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289, 146], checked_leaf (checkRow_sound (codes := [0x35a6080b49b440000, 0x36b0880b49b440000, 0x12da0180b49b440000, 0x24d4ca0b49b440000, 0x2596c20b49b440000, 0x120d4ca0b49b440000, 0x16094420b49b440000, 0x10586880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289, 148], checked_leaf (checkRow_sound (codes := [0x1b5a6080b49b440000, 0x168d6180b49b440000, 0x136b0c00b49b440000, 0x16510420b49b440000, 0x16cc4580b49b440000, 0x24b4880b49b440000, 0x1ad94180b49b440000, 0x1acb2100b49b440000, 0x2d92020b49b440000, 0x166b4880b49b440000, 0x12894180b49b440000, 0x17016180b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289], checked_children (n := 0) [row364, row365, row366, row367, row368] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 259], checked_leaf (checkRow_sound (codes := [0x5525d5902149b440006, 0x2348d5d12149b440000, 0x2d36a2962149b440000, 0x271ea0522149b440000, 0x2a26b4862149b440000, 0x2b30b5822149b440000, 0x2ba4b5902149b440000, 0x239c235a2149b440000, 0x2720ba822149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 261], checked_leaf (checkRow_sound (codes := [0x452cd1d00949b440006, 0x26f4d6880949b440000, 0x2a34d6060949b440000, 0x2da5823a0949b440000, 0x2b3595c00949b440000, 0x2d04b6c60949b440000, 0x296096c0c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 265], checked_leaf (checkRow_sound (codes := [0x556498d01949b440006, 0x234cd6881949b440000, 0x2b2e94c01949b440000, 0x2a2cd6021949b440000, 0x2dac821a1949b440000, 0x2c24b6c21949b440000, 0x294496c21949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 268], checked_leaf (checkRow_sound (codes := [0x2d4590d62149b440000, 0x275890522149b440000, 0x272898522149b440000, 0x2728d31a2149b440000, 0x292e12b22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 273], checked_leaf (checkRow_sound (codes := [0x152cce500949b440006, 0x2a2eb2060949b440000, 0x2ba5b1c00949b440000, 0x2a26b4460949b440000, 0x2ba4b5c00949b440000, 0x27b316c80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 274], checked_leaf (checkRow_sound (codes := [0x2968ccd12149b440000, 0x2a2ea6062149b440000, 0x2970a5d12149b440000, 0x2826ae822149b440000, 0x239d23582149b440000, 0x2820ba82e149b440000, 0x296616b22149b440000, 0x2743829a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 276], checked_leaf (checkRow_sound (codes := [0x236eae080949b440000, 0x232e8e0a0949b440000, 0x223596060949b440000, 0x23a595c00949b440000, 0x23a4aec00949b440000, 0x2225b4460949b440000, 0x23a4aec00949b440000, 0x239d1a580949b440000, 0x2360b640c949b440000, 0x23b316580949b440000, 0x237016380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522, 289], checked_leaf (checkRow_sound (codes := [0x5564d0d01949b440006, 0x2a2e96021949b440000, 0x2bacb2101949b440000, 0x2b30b4421949b440000, 0x2ba4b4c01949b440000, 0x237006c81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522], checked_children (n := 0) [row355, row356, row357, row358, row359, row360, row361, row362] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 259], checked_leaf (checkRow_sound (codes := [0x2db5a1c80949b440000, 0x2b35b1c00949b440000, 0x2826b2860949b440000, 0x2c34b23a0949b440000, 0x2a25b2060949b440000, 0x2ba8b1880949b440000, 0x297415d80949b440000, 0x2da0b23a0949b440000, 0x2944c250c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 261], checked_leaf (checkRow_sound (codes := [0x2d6815982149b440000, 0x2345c5d12149b440000, 0x2da8b2962149b440000, 0x1b2d14b12149b440000, 0x2bad10322149b440000, 0x272816912149b440000, 0x1b28b5912149b440000, 0x2345c5d82149b440000, 0x231ea21a2149b440000, 0x2b2501836149b440000, 0x276502522149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 265], checked_leaf (checkRow_sound (codes := [0x2d6816181949b440000, 0x297496901949b440000, 0x1a2d94881949b440000, 0x23ad84581949b440000, 0x2bad10421949b440000, 0x2c2596981949b440000, 0x297416981949b440000, 0x2b74b2101949b440000, 0x2b7592021949b440000, 0x2344b0d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 266], checked_leaf (checkRow_sound (codes := [0x2a25b0162149b440000, 0x2c2cb19a2149b440000, 0x2904a310e149b440000, 0x2904b402e149b440000, 0x230594ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 273], checked_leaf (checkRow_sound (codes := [0x1d6570580949b440000, 0x1a2cd4460949b440000, 0x1a2d95880949b440000, 0x1a25d4460949b440000, 0x1a2cb5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 274], checked_leaf (checkRow_sound (codes := [0x2334aec00949b440000, 0x222cb4460949b440000, 0x222d95880949b440000, 0x23a4aec00949b440000, 0x23750e580949b440000, 0x235e82d80949b440000, 0x2320b9ca0949b440000, 0x232cd440c949b440000, 0x2344b2b80949b440000, 0x230594380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 276], checked_leaf (checkRow_sound (codes := [0x2d6cac112149b440000, 0x2946ae912149b440000, 0x1a2ea4462149b440000, 0x1a2da5882149b440000, 0x2a2d8e022149b440000, 0x282cb4162149b440000, 0x1da8acd82149b440000, 0x2946ae982149b440000, 0x235e14d82149b440000, 0x2a2511836149b440000, 0x28251282e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524, 289], checked_leaf (checkRow_sound (codes := [0x2d66b0181949b440000, 0x2c2c9a1a1949b440000, 0x2a2d92021949b440000, 0x2ba8b0181949b440000, 0x1a2cb4881949b440000, 0x2d289a1a1949b440000, 0x2d6892521949b440000, 0x230594181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524], checked_children (n := 0) [row346, row347, row348, row349, row350, row351, row352, row353] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 259], checked_leaf (checkRow_sound (codes := [0x26eea2912149b440000, 0x2d2da1912149b440000, 0x2b2ea0172149b440000, 0x2b36a1912149b440000, 0x2b34b5902149b440000, 0x2b3594162149b440000, 0x2ba4b5902149b440000, 0x2ba595822149b440000, 0x2b2c019a2149b440000, 0x27189a822149b440000, 0x2d20d59a2149b440000, 0x2b6095822149b440000, 0x232c3a80e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 261], checked_leaf (checkRow_sound (codes := [0x26edd2880949b440000, 0x2c2db1880949b440000, 0x2a2dd2060949b440000, 0x292eb2b00949b440000, 0x2b2da1880949b440000, 0x2b34b5c00949b440000, 0x2b3594460949b440000, 0x2dad12b80949b440000, 0x296501d80949b440000, 0x275ca0580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 265], checked_leaf (checkRow_sound (codes := [0x26edd0882949b440000, 0x2c2db0881949b440000, 0x279db2102949b440000, 0x2a36b1880949b440000, 0x2b34b4c01949b440000, 0x275d98182949b440000, 0x2ba4b5c00949b440000, 0x296500d81949b440000, 0x2d20d5ca0949b440000, 0x277316c80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 266], checked_leaf (checkRow_sound (codes := [0x26edd4882149b440000, 0x2a2dd0862149b440000, 0x279db2902149b440000, 0x261dd08a2149b440000, 0x261c1a832149b440000, 0x22043a8ae149b440000, 0x230586ba2149b440000, 0x274382c22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 268], checked_leaf (checkRow_sound (codes := [0x2334aec00949b440000, 0x222cb4460949b440000, 0x222d95880949b440000, 0x23a4aec00949b440000, 0x23750e580949b440000, 0x235e82d80949b440000, 0x2320b9ca0949b440000, 0x232cd440c949b440000, 0x2344b2b80949b440000, 0x230594380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 273], checked_leaf (checkRow_sound (codes := [0x2c2dac882149b440000, 0x2a2eb0862149b440000, 0x2758d4d12149b440000, 0x2a2db1912149b440000, 0x2a3514872149b440000, 0x275d1a912149b440000, 0x2b8515832149b440000, 0x2b4415832149b440000, 0x274382c22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 276], checked_leaf (checkRow_sound (codes := [0x26f4b08a2149b440000, 0x282eac882149b440000, 0x2b70a0c62149b440000, 0x2b76a1982149b440000, 0x2b750c182149b440000, 0x2b2eacc02149b440000, 0x234102c76149b440000, 0x275dc2982149b440000, 0x2b600c436149b440000, 0x29a80cd82149b440000, 0x2718d4422149b440000, 0x279d02982149b440000, 0x2b60ac422149b440000, 0x276314032149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530, 289], checked_leaf (checkRow_sound (codes := [0x2c35a6081949b440000, 0x2a36b0881949b440000, 0x2b2da0181949b440000, 0x2c24d4ca1949b440000, 0x2c2596c21949b440000, 0x2d20d4ca1949b440000, 0x2b6094421949b440000, 0x230586881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530], checked_children (n := 0) [row337, row338, row339, row340, row341, row342, row343, row344] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 259], checked_leaf (checkRow_sound (codes := [0x2db5a1c80949b440000, 0x2d3095ca0949b440000, 0x2d6811d80949b440000, 0x2b30b0460949b440000, 0x2db5a1c80949b440000, 0x2b35b1c00949b440000, 0x282cb2860949b440000, 0x2bad95880949b440000, 0x2a25b2060949b440000, 0x2bacb1c00949b440000, 0x296015d80949b440000, 0x27589a880949b440000, 0x2b2895880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 261], checked_leaf (checkRow_sound (codes := [0x2b6ec1982149b440000, 0x232e858a2149b440000, 0x2da815982149b440000, 0x2b30b0162149b440000, 0x23a586b02149b440000, 0x1b36b1902149b440000, 0x2b6511822149b440000, 0x16f5c0d82149b440000, 0x2b35b1902149b440000, 0x2b7010176149b440000, 0x179e12916149b440000, 0x1b00b5912149b440000, 0x2b05a0172149b440000, 0x2b2d01832149b440000, 0x2ba815982149b440000, 0x271d02c22149b440000, 0x1b70b5912149b440000, 0x2360b610e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 265], checked_leaf (checkRow_sound (codes := [0x2b6ec2181949b440000, 0x2d30961a1949b440000, 0x2d6812981949b440000, 0x23a586c01949b440000, 0x1b36b1c00949b440000, 0x2db5a2181949b440000, 0x2b35b2101949b440000, 0x179e94580949b440000, 0x1a24b5880949b440000, 0x296016981949b440000, 0x1b66b5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 266], checked_leaf (checkRow_sound (codes := [0x236eae080949b440000, 0x232e8e0a0949b440000, 0x223596060949b440000, 0x23a595c00949b440000, 0x23a4aec00949b440000, 0x2225b4460949b440000, 0x23a4aec00949b440000, 0x239d1a580949b440000, 0x2360b640c949b440000, 0x23b316580949b440000, 0x237016380949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 268], checked_leaf (checkRow_sound (codes := [0x296eac182149b440000, 0x26eeb4182149b440000, 0x2a2cb0162149b440000, 0x161dd4882149b440000, 0x1a35ac882149b440000, 0x2a2cb0162149b440000, 0x2a2d8e022149b440000, 0x2d44ae912149b440000, 0x261d94032149b440000, 0x192e8c8a2149b440000, 0x2305808ae149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 273], checked_leaf (checkRow_sound (codes := [0x2db5ac112149b440000, 0x2db574112149b440000, 0x2a34a0172149b440000, 0x23a4a5d02149b440000, 0x2b4581832149b440000, 0x2db5ac112149b440000, 0x2b7480176149b440000, 0x179e14d12149b440000, 0x2bad15912149b440000, 0x2a25b0162149b440000, 0x2bacb1902149b440000, 0x2a2d91822149b440000, 0x2a2c15912149b440000, 0x23b3129a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 274], checked_leaf (checkRow_sound (codes := [0x29b50e912149b440000, 0x2d6c0e912149b440000, 0x2b68c2162149b440000, 0x23a535c02149b440000, 0x2b650c422149b440000, 0x2b35ae102149b440000, 0x282cb4162149b440000, 0x179ea0ca2149b440000, 0x2c35ae982149b440000, 0x2b280e1a2149b440000, 0x2718d41a2149b440000, 0x271d02c22149b440000, 0x2960ac1a2149b440000, 0x23b314d82149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532, 289], checked_leaf (checkRow_sound (codes := [0x1db5a6081949b440000, 0x5568d6181949b440006, 0x1b36b0c01949b440000, 0x2b6510421949b440000, 0x196cc4581949b440000, 0x1a24b4881949b440000, 0x2bad94181949b440000, 0x2bacb2101949b440000, 0x2a2d92021949b440000, 0x1b66b4881949b440000, 0x2b2894181949b440000, 0x237016181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532], checked_children (n := 0) [row328, row329, row330, row331, row332, row333, row334, row335] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577], checked_children (n := 1) [row327, row336, row345, row354, row363, row369, row379, row388, row396, row402, row407, row410, row412] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 261, 131], checked_leaf (checkRow_sound (codes := [0x171ce812149b440000, 0x1ad22b12149b440000, 0x129d4312149b440000, 0x1a0a6862149b440000, 0x134a5d02149b440000, 0xe880da2149b440000, 0x12885da2149b440000, 0x12c04562149b440000, 0x1a506ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 261], checked_children (n := 0) [row324] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 265, 131], checked_leaf (checkRow_sound (codes := [0x14eb8480b49b440000, 0x14eb2c00b49b440000, 0x14eb8480b49b440000, 0x17416880b49b440000, 0x1a536c00b49b440000, 0x14534480b49b440000, 0x31b6c80b49b440000, 0x1a514580b49b440000, 0x181b6c80b49b440000, 0x17432c00b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 265, 133], checked_leaf (checkRow_sound (codes := [0x1719a880b49b440000, 0x164c6500b49b440000, 0x29d6080b49b440000, 0x1a436500b49b440000, 0x1ac860a0b49b440000, 0x1ac06580b49b440000, 0x1b510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 265], checked_children (n := 0) [row321, row322] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266, 131], checked_leaf (checkRow_sound (codes := [0x16dc5812149b440000, 0x126b5902149b440000, 0x13502972149b440000, 0x130a2b32149b440000, 0x134ae902149b440000, 0xf4b81a2149b440000, 0x1a4b4322149b440000, 0x1a4b4b02149b440000, 0x141983a2149b440000, 0x12d94162149b440000, 0x26b4862149b440000, 0x130b5822149b440000, 0x1a4b5902149b440000, 0x1183aea2149b440000, 0x12c1402e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266, 133], checked_leaf (checkRow_sound (codes := [0x174d5880949b440000, 0x12e91d00949b440000, 0x3592860949b440000, 0x1a5903a0949b440000, 0x1a4b1d00949b440000, 0x134aec00949b440000, 0xf598580949b440000, 0x19e94580949b440000, 0x16414380949b440000, 0x12c02c60949b440000, 0x1758240c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266, 137], checked_leaf (checkRow_sound (codes := [0x1acb8881949b440000, 0x12e90d01949b440000, 0x1a4b0d01949b440000, 0x34b2821949b440000, 0x1ac901a1949b440000, 0x1a4b4c01949b440000, 0x14198581949b440000, 0x16094181949b440000, 0x1b434581949b440000, 0x16402c21949b440000, 0x174a2421949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266, 261], checked_leaf (checkRow_sound (codes := [0x556dc5882149b440000, 0x530d95e02149b440001, 0x642d94862149b440000, 0x55a594b02149b440000, 0x43a1b5e02149b440000, 0x65b0acd82149b440000, 0x52f1b06a2149b440000, 0x659e161a2149b440000, 0x43a6143a2149b440000, 0x5506b4872149b440000, 0x53603650e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266], checked_children (n := 0) [row316, row317, row318, row319] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268, 131], checked_leaf (checkRow_sound (codes := [0x1a8aec80949b440000, 0xe016580949b440000, 0x1a0ae580949b440000, 0x1ad16380949b440000, 0x1a5b6300949b440000, 0x145a2380949b440000, 0x1b50e580949b440000, 0x1a582c60949b440000, 0x2596060949b440000, 0x130b5880949b440000, 0x144b1d80949b440000, 0x17495c00949b440000, 0x1051640c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268, 133], checked_leaf (checkRow_sound (codes := [0x1a8ae982149b440000, 0xe8129a2149b440000, 0x168ccd82149b440000, 0x11ea21a2149b440000, 0x12d02322149b440000, 0x12802972149b440000, 0x128b5912149b440000, 0x105959a2149b440000, 0x118b0ea2149b440000, 0x12502b22149b440000, 0x1651002e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268, 137], checked_leaf (checkRow_sound (codes := [0x1ac92901949b440000, 0x145a2181949b440000, 0x16690d01949b440000, 0x2594181949b440000, 0x1b582421949b440000, 0x1a5a2981949b440000, 0x144b2981949b440000, 0x17496101949b440000, 0x16696021949b440000, 0x16606d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268, 138], checked_leaf (checkRow_sound (codes := [0x16e76102149b440000, 0xe016982149b440000, 0x11ea0ca2149b440000, 0x1ad15982149b440000, 0x12d01c22149b440000, 0x175b1902149b440000, 0x1ad05d82149b440000, 0x10614172149b440000, 0x10514b12149b440000, 0x12b02832149b440000, 0x25b0162149b440000, 0x1a8ac182149b440000, 0x1051610e149b440000, 0x1458202e149b440000, 0x1b506b82149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268, 259], checked_leaf (checkRow_sound (codes := [0x1534acd02149b440000, 0x62e006ea2149b440000, 0x15b40cda2149b440000, 0x63a406ba2149b440000, 0x15a4b4b02149b440000, 0x63a406ba2149b440000, 0x15a4b4b02149b440000, 0x1424d4162149b440000, 0x1425b4862149b440000, 0x6330b98a2149b440000, 0x630439da2149b440000, 0x533437302149b440000, 0x630406d0e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268], checked_children (n := 0) [row310, row311, row312, row313, row314] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 131], checked_leaf (checkRow_sound (codes := [0x169b9812149b440000, 0x10519d12149b440000, 0x12d06872149b440000, 0x12635d02149b440000, 0x1b421da2149b440000, 0x164c6b02149b440000, 0x1a435d02149b440000, 0x12d94162149b440000, 0x2536862149b440000, 0x1a4a6b02149b440000, 0x134143a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 133], checked_leaf (checkRow_sound (codes := [0x169b9882149b440000, 0x35b9882149b440000, 0x2d86862149b440000, 0x1a586b02149b440000, 0x19d830a2149b440000, 0x16e31d02149b440000, 0x1b521d82149b440000, 0x11dc44a2149b440000, 0x10536872149b440000, 0x128a6b12149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 137], checked_leaf (checkRow_sound (codes := [0x169ba081949b440000, 0x35d6081949b440000, 0x1a586c01949b440000, 0x164c6c01949b440000, 0x1a436c01949b440000, 0x16094181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 138], checked_leaf (checkRow_sound (codes := [0x16dce080949b440000, 0x2d96060949b440000, 0x1a595c00949b440000, 0x1b08eca0949b440000, 0x19e12d80949b440000, 0x1a4b5c00949b440000, 0x12d94460949b440000, 0x16094380949b440000, 0x26b4460949b440000, 0x1a4b5c00949b440000, 0x1b316580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 140], checked_leaf (checkRow_sound (codes := [0x134aec00949b440000, 0x1b50e580949b440000, 0x15e82d80949b440000, 0x1a4b5c00949b440000, 0x1a4aec00949b440000, 0x24d4460949b440000, 0x2594380949b440000, 0x128b4380949b440000, 0x25b4460949b440000, 0x2cb5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 266], checked_leaf (checkRow_sound (codes := [0x15a68e8a2149b440000, 0x1426b2862149b440000, 0x15acb1d02149b440000, 0x15752e502149b440000, 0x151ea44a2149b440000, 0x15ac31d02149b440000, 0x14043a876149b440000, 0x150506b12149b440000, 0x142c30562149b440000, 0x15ad91d02149b440000, 0x15b312ca2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273, 268], checked_leaf (checkRow_sound (codes := [0x65b02eca2149b440000, 0x1530ceca2149b440000, 0x659e14d82149b440000, 0x654539d82149b440000, 0x15ad91d02149b440000, 0x652da0c62149b440000, 0x4528a0ba2149b440000, 0x15b0b03a2149b440000, 0x443530562149b440000, 0x157611d12149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273], checked_children (n := 0) [row302, row303, row304, row305, row306, row307, row308] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 131], checked_leaf (checkRow_sound (codes := [0x1ad15912149b440000, 0x12dc1912149b440000, 0x160b4162149b440000, 0x13515912149b440000, 0xe8829a2149b440000, 0x1288e9a2149b440000, 0x1a422ba2149b440000, 0x1a422ba2149b440000, 0x1a4ae902149b440000, 0x2434562149b440000, 0x1a5159a2149b440000, 0x11894522149b440000, 0x134b5902149b440000, 0x16095822149b440000, 0x10422d0e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 133], checked_leaf (checkRow_sound (codes := [0x16691d00949b440000, 0x2eb1880949b440000, 0x2592860949b440000, 0x1a4b2b00949b440000, 0x12d15880949b440000, 0xe0a2580949b440000, 0x160ae580949b440000, 0x19d12d80949b440000, 0x1ac11d80949b440000, 0x1e96d80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 137], checked_leaf (checkRow_sound (codes := [0x16690d01949b440000, 0x2dd0881949b440000, 0x1a4b2901949b440000, 0x3595880949b440000, 0x1ad22581949b440000, 0x1a4aec00949b440000, 0x2394580949b440000, 0x1ac10d81949b440000, 0x134b5c00949b440000, 0x16606d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 138], checked_leaf (checkRow_sound (codes := [0x1adac882149b440000, 0x2db0862149b440000, 0x1adb1902149b440000, 0x35ac882149b440000, 0xe0a0d82149b440000, 0x19c161a2149b440000, 0x1ad21d82149b440000, 0x18035896149b440000, 0x10036872149b440000, 0x10316912149b440000, 0x1c16832149b440000, 0x303688e149b440000, 0x17316982149b440000, 0x14382c22149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 140], checked_leaf (checkRow_sound (codes := [0xe013580949b440000, 0x1687a580949b440000, 0x15c17580949b440000, 0x1ad11d80949b440000, 0x1ad11d80949b440000, 0x126d5c00949b440000, 0x24a2c60949b440000, 0x2582b80949b440000, 0x1a895d80949b440000, 0x145ce580949b440000, 0x15897580949b440000, 0x134b9c00949b440000, 0x10416c0c949b440000, 0x16616b80949b440000, 0x10582b80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 145], checked_leaf (checkRow_sound (codes := [0x2dcc882149b440000, 0x2d94862149b440000, 0x170b5912149b440000, 0x2d95912149b440000, 0x160acd82149b440000, 0x19c161a2149b440000, 0x1ad8cd02149b440000, 0x2530562149b440000, 0x2bb01a2149b440000, 0x1a0a63a2149b440000, 0x14415832149b440000, 0x14382522149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 261], checked_leaf (checkRow_sound (codes := [0x14ed94e02149b440001, 0x542d78882149b440000, 0x622d97062149b440000, 0x551d97102149b440000, 0x43a5198a2149b440000, 0x52e8226a2149b440000, 0x63682f582149b440000, 0x631d066a2149b440000, 0x6545d8d82149b440000, 0x6318a66a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274, 265], checked_leaf (checkRow_sound (codes := [0x556690d01949b440001, 0x542eb0881949b440000, 0x45a4b2901949b440000, 0x522cd7081949b440000, 0x63ad22581949b440000, 0x53263ac01949b440000, 0x522584581949b440000, 0x65ac10d81949b440000, 0x532c3ac01949b440000, 0x436606d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274], checked_children (n := 0) [row293, row294, row295, row296, row297, row298, row299, row300] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 131], checked_leaf (checkRow_sound (codes := [0x175c1c80949b440000, 0x17595c00949b440000, 0x175c1c80949b440000, 0x10594460949b440000, 0x1b58ec00949b440000, 0xf4c2d80949b440000, 0x1b50ec80949b440000, 0x1859a3a0949b440000, 0x185a2380949b440000, 0x35b6380949b440000, 0x17482c60949b440000, 0x2596060949b440000, 0x1ac95c00949b440000, 0x185b5c80949b440000, 0x198b0580949b440000, 0x1ae81d80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 133], checked_leaf (checkRow_sound (codes := [0x175c1982149b440000, 0x17595902149b440000, 0x175c1982149b440000, 0x10594162149b440000, 0x15cb7102149b440000, 0x13595902149b440000, 0x16095822149b440000, 0x1b58e902149b440000, 0xf5c21a2149b440000, 0x1b50e982149b440000, 0x11ea0ea2149b440000, 0x1a6a0ba2149b440000, 0x10514172149b440000, 0x100b5832149b440000, 0x185b5982149b440000, 0x118b6522149b440000, 0x170b5912149b440000, 0x160b0d0e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 137], checked_leaf (checkRow_sound (codes := [0x175c2181949b440000, 0x17596101949b440000, 0x175c2181949b440000, 0x15cb7400949b440000, 0x13595c00949b440000, 0x19d9a500949b440000, 0x185a2181949b440000, 0x35b6181949b440000, 0x1b082d80949b440000, 0x34b4380949b440000, 0x185b6181949b440000, 0x174b5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 138], checked_leaf (checkRow_sound (codes := [0x12cae600949b440000, 0x2cba060949b440000, 0x164b9c00949b440000, 0x1a5af400949b440000, 0x1747ac00949b440000, 0xecc3580949b440000, 0x15e83580949b440000, 0x1ae81d80949b440000, 0x1a5d5c00949b440000, 0x144c1d80949b440000, 0x12ca2c60949b440000, 0x1a882b80949b440000, 0x1b4a2b80949b440000, 0x25d4460949b440000, 0x164cec00949b440000, 0x158d3580949b440000, 0x160b2c0c949b440000, 0x1ab13580949b440000, 0x17012b80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 140], checked_leaf (checkRow_sound (codes := [0x1b572902149b440000, 0xf616982149b440000, 0x1b0729a2149b440000, 0x15e07582149b440000, 0x1ae05d82149b440000, 0x17078d82149b440000, 0x175c1982149b440000, 0x12e74c02149b440000, 0x2ca2162149b440000, 0x1a806b82149b440000, 0x2ea1982149b440000, 0x16881c22149b440000, 0x2d94162149b440000, 0x2d8e822149b440000, 0x145ce912149b440000, 0x1d82036149b440000, 0x168ccd82149b440000, 0x105060ae149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 145], checked_leaf (checkRow_sound (codes := [0x175cc112149b440000, 0x175cc112149b440000, 0x2514172149b440000, 0x19d98d02149b440000, 0x14415832149b440000, 0x1b4ae902149b440000, 0x1b40e9a2149b440000, 0x19d80ea2149b440000, 0x19d98d02149b440000, 0x35b5982149b440000, 0x17482962149b440000, 0x1b0a21a2149b440000, 0x16890322149b440000, 0x2594162149b440000, 0x1ac95902149b440000, 0x24b5822149b440000, 0x17415912149b440000, 0x1a314ea2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 146], checked_leaf (checkRow_sound (codes := [0x1a8ce912149b440000, 0x145a2162149b440000, 0x19dd4c02149b440000, 0x160ac422149b440000, 0xc6a2912149b440000, 0x14662912149b440000, 0x19d06e12149b440000, 0x1a5a1912149b440000, 0x17560d12149b440000, 0x17014172149b440000, 0x1b316912149b440000, 0x16c01832149b440000, 0x130ae1a2149b440000, 0x198a2982149b440000, 0x118b6c22149b440000, 0x170ac182149b440000, 0x1ab07582149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 259], checked_leaf (checkRow_sound (codes := [0x15ae74812149b440000, 0x433539d02149b440001, 0x152e60d12149b440000, 0x63283a872149b440000, 0x53742f502149b440000, 0x52ecc0ea2149b440000, 0x63340f5a2149b440000, 0x159cba902149b440000, 0x5344c0ba2149b440000, 0x15340e9a2149b440000, 0x632ca0d62149b440000, 0x52253a862149b440000, 0x536439d02149b440000, 0x1506d8da2149b440000, 0x4318d46a2149b440001, 0x6320b98a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276, 265], checked_leaf (checkRow_sound (codes := [0x5575c2181949b440000, 0x557596101949b440001, 0x5575c2181949b440000, 0x536437401949b440000, 0x5374344c1949b440000, 0x43a536601949b440000, 0x6585a2181949b440000, 0x6435b6181949b440000, 0x53a880d81949b440000, 0x53b4a0d81949b440000, 0x6585b6181949b440000, 0x53acda881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276], checked_children (n := 0) [row283, row284, row285, row286, row287, row288, row289, row290, row291] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 131], checked_leaf (checkRow_sound (codes := [0x18cc2ca0b49b440000, 0x18dc2c80b49b440000, 0x170d3580b49b440000, 0x1a836c80b49b440000, 0x1b1a2c80b49b440000, 0x1ad22c80b49b440000, 0x17622c80b49b440000, 0x1a9d2c00b49b440000, 0x13036880b49b440000, 0x1ac32c00b49b440000, 0x1ac304a0b49b440000, 0x1ae10580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 133], checked_leaf (checkRow_sound (codes := [0x169ba080b49b440000, 0x29d2880b49b440000, 0x1ac86c00b49b440000, 0x12d06880b49b440000, 0x134a6c00b49b440000, 0x160a6580b49b440000, 0x16414180b49b440000, 0x1ad80580b49b440000, 0x17510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 137], checked_leaf (checkRow_sound (codes := [0x18dba080b49b440000, 0x31d6080b49b440000, 0x3532880b49b440000, 0x131b2c00b49b440000, 0x1a1a2cc0b49b440000, 0x1a4a6c00b49b440000, 0x3436880b49b440000, 0x1ad10580b49b440000, 0x134a6c00b49b440000, 0x17436880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 138], checked_leaf (checkRow_sound (codes := [0x16dd0880b49b440000, 0x2cb6020b49b440000, 0x1ac96100b49b440000, 0x134b4c00b49b440000, 0x1a4b4420b49b440000, 0x16414180b49b440000, 0x18686ca0b49b440000, 0x1b032d80b49b440000, 0x130b4420b49b440000, 0x1a4b4c00b49b440000, 0x17006580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 140], checked_leaf (checkRow_sound (codes := [0x1a8b6180b49b440000, 0x1a0b2980b49b440000, 0x1ad16180b49b440000, 0x12d02420b49b440000, 0x17506580b49b440000, 0x1ad86500b49b440000, 0x2e90420b49b440000, 0x128b4180b49b440000, 0x130b4180b49b440000, 0x2cb4880b49b440000, 0x1ac821a0b49b440000, 0x12c02520b49b440000, 0x10580d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 145], checked_leaf (checkRow_sound (codes := [0x1a9d6080b49b440000, 0x35d6080b49b440000, 0x1ac17580b49b440000, 0x12636c00b49b440000, 0x1b522580b49b440000, 0x13422ca0b49b440000, 0x1a436c00b49b440000, 0x128a6880b49b440000, 0x1a4a6c00b49b440000, 0x2ca6880b49b440000, 0x17510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 146], checked_leaf (checkRow_sound (codes := [0x36a6080b49b440000, 0x3594880b49b440000, 0x12d14180b49b440000, 0x160b0d80b49b440000, 0x1ad22580b49b440000, 0x1a4b4c00b49b440000, 0x1a886d80b49b440000, 0x134b4c00b49b440000, 0x16094420b49b440000, 0x10584580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 148], checked_leaf (checkRow_sound (codes := [0x1adc6080b49b440000, 0x2dc6080b49b440000, 0x13594c00b49b440000, 0x16094420b49b440000, 0x1b596100b49b440000, 0x1b516180b49b440000, 0x1ae80d80b49b440000, 0x1a510ea0b49b440000, 0x1b4b2900b49b440000, 0x34b4180b49b440000, 0x16890420b49b440000, 0x1ac96100b49b440000, 0x24b6020b49b440000, 0x174b4880b49b440000, 0x1ae82980b49b440000, 0x17010d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 266], checked_leaf (checkRow_sound (codes := [0x556dd0880b49b440000, 0x642cb6020b49b440000, 0x55ac96100b49b440000, 0x5534b4c00b49b440000, 0x65a4b4420b49b440000, 0x556414180b49b440000, 0x658686ca0b49b440000, 0x63b032d80b49b440000, 0x5530b4420b49b440000, 0x55a4b4c00b49b440000, 0x537006580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 268], checked_leaf (checkRow_sound (codes := [0x65a8b6180b49b440000, 0x65a0b2980b49b440000, 0x65ad16180b49b440000, 0x552d02420b49b440000, 0x157506580b49b440000, 0x15ad86500b49b440000, 0x542e90420b49b440000, 0x1528b4180b49b440000, 0x4530b4180b49b440000, 0x142cb4880b49b440000, 0x55ac821a0b49b440000, 0x452c02520b49b440000, 0x530580d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 274], checked_leaf (checkRow_sound (codes := [0x5436a6080b49b440000, 0x643594880b49b440000, 0x552d14180b49b440000, 0x6560b0d80b49b440000, 0x63ad22580b49b440000, 0x55a4b4c00b49b440000, 0x63a886d80b49b440000, 0x5534b4c00b49b440000, 0x556094420b49b440000, 0x530584580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289, 276], checked_leaf (checkRow_sound (codes := [0x15adc6080b49b440000, 0x142dc6080b49b440000, 0x153594c00b49b440000, 0x556094420b49b440000, 0x55b596100b49b440000, 0x55b516180b49b440000, 0x53ae80d80b49b440000, 0x15a510ea0b49b440000, 0x45b4b2900b49b440000, 0x1434b4180b49b440000, 0x556890420b49b440000, 0x55ac96100b49b440000, 0x4424b6020b49b440000, 0x1574b4880b49b440000, 0x55ae82980b49b440000, 0x537010d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289], checked_children (n := 0) [row270, row271, row272, row273, row274, row275, row276, row277, row278, row279, row280, row281] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296, 137], checked_leaf (checkRow_sound (codes := [0x10e06ca1c49b440000, 0x16996600b49b440000, 0x14cb7400b49b440000, 0x21b7080b49b440000, 0x14cb7400b49b440000, 0x18cbac00b49b440000, 0x1b506580b49b440000, 0x24a4580b49b440000, 0x1b182d80b49b440000, 0x1a883580b49b440000, 0x170a6580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296, 138], checked_leaf (checkRow_sound (codes := [0x16cb0e00b49b440000, 0x1a5a6600b49b440000, 0x25ba020b49b440000, 0x164ba100b49b440000, 0x1a5b8c00b49b440000, 0x1acc0d80b49b440000, 0x1b4a2980b49b440000, 0x12c16c20b49b440000, 0x1a882980b49b440000, 0x1acc6c00b49b440000, 0x14cc3580b49b440000, 0x1b580d80b49b440000, 0x17183580b49b440000, 0x105d4420b49b440000, 0x165d4c00b49b440000, 0x141d3580b49b440000, 0x144b2c20b49b440000, 0x1b0b2980b49b440000, 0x1a833580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296, 145], checked_leaf (checkRow_sound (codes := [0x10e0eca0c49b440000, 0x1ac3ac00b49b440000, 0x1a518580b49b440000, 0x1a1bac00b49b440000, 0x16622d80b49b440000, 0x1ac3ac00b49b440000, 0x2434580b49b440000, 0x1ac22d80b49b440000, 0x1653ac00b49b440000, 0x253a880b49b440000, 0x1b0b0d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296, 146], checked_leaf (checkRow_sound (codes := [0x13498d00b49b440000, 0x1a497100b49b440000, 0x25b8880b49b440000, 0x128b8180b49b440000, 0x10510d80b49b440000, 0x1a896980b49b440000, 0x16913580b49b440000, 0x1b510d80b49b440000, 0x24a2980b49b440000, 0x12e23580b49b440000, 0x104a2c20b49b440000, 0x34b6980b49b440000, 0x170b2980b49b440000, 0x14412c20b49b440000, 0x10423580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296, 148], checked_leaf (checkRow_sound (codes := [0x1acba100b49b440000, 0x165b8c00b49b440000, 0x165b8c00b49b440000, 0x105b8420b49b440000, 0x1acd6100b49b440000, 0x1a616980b49b440000, 0x17407580b49b440000, 0x17407580b49b440000, 0x1acb0e00b49b440000, 0x1a6a2980b49b440000, 0x1b416980b49b440000, 0x1b416980b49b440000, 0x2c96c20b49b440000, 0x164d6100b49b440000, 0x25d6020b49b440000, 0x18582980b49b440000, 0x105b2c20b49b440000, 0x1a887580b49b440000, 0x1a887580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296], checked_children (n := 0) [row264, row265, row266, row267, row268] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 131], checked_leaf (checkRow_sound (codes := [0x14ec1d80c49b440000, 0x14eb1d00c49b440000, 0x14ec1d80c49b440000, 0x108b0560c49b440000, 0x135103a0c49b440000, 0x2c32860c49b440000, 0x3536b10c49b440000, 0x1ad31d00c49b440000, 0x14435d80c49b440000, 0x198360a0c49b440000, 0x18535d10c49b440000, 0x1b521d10c49b440000, 0x10522c0cc49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 133], checked_leaf (checkRow_sound (codes := [0x171d5880c49b440000, 0x164c5d00c49b440000, 0x21d5880c49b440000, 0x2532860c49b440000, 0x1a436b00c49b440000, 0x1a4a5d00c49b440000, 0x164058a0c49b440000, 0x2886870c49b440000, 0x1ad11d10c49b440000, 0x1ac05d80c49b440000, 0x1eb21a0c49b440000, 0x17581d10c49b440000, 0x1758210cc49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 137], checked_leaf (checkRow_sound (codes := [0x171d4881c49b440000, 0x14eb2901c49b440000, 0x21d4881c49b440000, 0x1a436901c49b440000, 0x34a6821c49b440000, 0x1ac841a1c49b440000, 0x140998b0c49b440000, 0x14436981c49b440000, 0x28c58b0c49b440000, 0x16839d10c49b440000, 0x174a2121c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 138], checked_leaf (checkRow_sound (codes := [0x176ac880c49b440000, 0x14eae902449b440000, 0x2534862449b440000, 0x1a435902c49b440000, 0x34b5820c49b440000, 0x1a4ae900c49b440000, 0x14598d10c49b440000, 0x14095830c49b440000, 0x1708f522449b440000, 0x15898d22449b440000, 0x16890520c49b440000, 0x128d31a0c49b440000, 0x174a2320c49b440000, 0x103a0d22449b440000, 0x12816b22449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 140], checked_leaf (checkRow_sound (codes := [0x1449a960c49b440000, 0x1708c1a0c49b440000, 0x1608cd14c49b440000, 0x144ae980c49b440000, 0x15836522449b440000, 0x128d99a0c49b440000, 0x16899d20c49b440000, 0x128a21a0c49b440000, 0x1a896520c49b440000, 0x105b4b22449b440000, 0x2c14b14c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 145], checked_leaf (checkRow_sound (codes := [0x171ce880c49b440000, 0x25ce880c49b440000, 0x24a6860c49b440000, 0x1a4a5d00c49b440000, 0x15c806a0c49b440000, 0x14432874c49b440000, 0x1a585d00c49b440000, 0x16085d14c49b440000, 0x17581d10c49b440000, 0x1b3129a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 146], checked_leaf (checkRow_sound (codes := [0x10eae902449b440000, 0x26ac880c49b440000, 0x2594860c49b440000, 0x1a4b5900c49b440000, 0x252e822449b440000, 0x1610c522449b440000, 0x1ac0cd80c49b440000, 0x15890520c49b440000, 0x15832d22449b440000, 0x16899d22449b440000, 0x1688c520c49b440000, 0x16898d22449b440000, 0x174a0b22449b440000, 0x103a2520c49b440000, 0x2b12506c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 148], checked_leaf (checkRow_sound (codes := [0x10bd48a2449b440000, 0x1758e900c49b440000, 0xeac882449b440000, 0x2994862449b440000, 0x1a1b5902449b440000, 0x1742e902449b440000, 0x1608c520c49b440000, 0x14438d12c49b440000, 0x1708f522449b440000, 0x15897112c49b440000, 0x141ae982449b440000, 0x15884522449b440000, 0x15896520c49b440000, 0x16839d22449b440000, 0x1682c522449b440000, 0x1a836522449b440000, 0x1ab06522449b440000, 0x1a816322449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 161], checked_leaf (checkRow_sound (codes := [0x1a9d4881c49b440000, 0x21d4881c49b440000, 0x2586821c49b440000, 0x1a4a6901c49b440000, 0x16110521c49b440000, 0x17084521c49b440000, 0x140da831c49b440000, 0x16084d15c49b440000, 0x12884ea1c49b440000, 0x12830ea1c49b440000, 0x16884521c49b440000, 0x2e12505c49b440000, 0x12816c21c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 168], checked_leaf (checkRow_sound (codes := [0x18eac882c49b440000, 0x74ae902449b440000, 0x1a1b5902449b440000, 0x3435822449b440000, 0x1a52e902449b440000, 0x1488c522449b440000, 0x14438521c49b440000, 0x146da831c49b440000, 0x14597111c49b440000, 0x14484521c49b440000, 0x14196521c49b440000, 0x17510b22449b440000, 0x10506521c49b440000, 0x2892d05c49b440000, 0x128ba521c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 266], checked_leaf (checkRow_sound (codes := [0x5576ac880c49b440000, 0x452e8cd00c49b440001, 0x643594860c49b440000, 0x45a4a5d00c49b440000, 0x6434b5820c49b440000, 0x45a4ae900c49b440000, 0x542894870c49b440000, 0x554095830c49b440000, 0x45a58cd00c49b440000, 0x4398366a0c49b440001, 0x64289602cc49b440000, 0x55758210cc49b440000, 0x5574a2320c49b440000, 0x45b3129a0c49b440000, 0x5370063a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 268], checked_leaf (checkRow_sound (codes := [0x542c94160c49b440000, 0x6435b5910c49b440000, 0x15608cd14c49b440000, 0x6544ae980c49b440000, 0x639890ea0c49b440000, 0x5545ce910c49b440000, 0x540595830c49b440000, 0x65051610cc49b440000, 0x55458202cc49b440000, 0x532e063a0c49b440000, 0x4344a0ba0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 274], checked_leaf (checkRow_sound (codes := [0x55668cd00c49b440001, 0x5426ac880c49b440000, 0x642594860c49b440000, 0x45a4b5900c49b440000, 0x64358c8a0c49b440000, 0x45640c1a0c49b440000, 0x65ac0cd80c49b440000, 0x655890520c49b440000, 0x641eb21a0c49b440000, 0x45358cd00c49b440000, 0x54288e830c49b440000, 0x63052250cc49b440000, 0x532e063a0c49b440000, 0x5503a2520c49b440000, 0x4344a43a0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321, 276], checked_leaf (checkRow_sound (codes := [0x55760e980c49b440000, 0x45758e900c49b440001, 0x55760e980c49b440000, 0x650582960c49b440000, 0x155cb8d00c49b440000, 0x15358cd00c49b440000, 0x55608c520c49b440000, 0x442cb4160c49b440000, 0x55ad8e900c49b440000, 0x442d8e820c49b440000, 0x65848e9a0c49b440000, 0x6598b01a0c49b440000, 0x655896520c49b440000, 0x15308cd14c49b440000, 0x55b50e910c49b440000, 0x536890d0cc49b440000, 0x537310ea0c49b440000, 0x537010ba0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321], checked_children (n := 0) [row249, row250, row251, row252, row253, row254, row255, row256, row257, row258, row259, row260, row261, row262] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 259], checked_leaf (checkRow_sound (codes := [0x5571ce812149b440000, 0x65ad22b12149b440000, 0x5529d4312149b440000, 0x65a0a6862149b440000, 0x5534a5d02149b440000, 0x64e880da2149b440000, 0x652885da2149b440000, 0x552c04562149b440000, 0x65a506ba2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 265], checked_leaf (checkRow_sound (codes := [0x55719a881949b440000, 0x5564c6501949b440001, 0x5429d6081949b440000, 0x45a436501949b440000, 0x65ac860a1949b440000, 0x65ac06581949b440000, 0x15b510581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 266], checked_leaf (checkRow_sound (codes := [0x5574d5880949b440000, 0x452e91d00949b440001, 0x643592860949b440000, 0x65a5903a0949b440000, 0x45a4b1d00949b440000, 0x5534aec00949b440000, 0x44f598580949b440000, 0x559e94580949b440000, 0x556414380949b440000, 0x552c02c60949b440000, 0x55758240c949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 268], checked_leaf (checkRow_sound (codes := [0x65682f582149b440000, 0x44e818d82149b440000, 0x65282eca2149b440000, 0x659d06d82149b440000, 0x557500b82149b440000, 0x542832872149b440000, 0x157611d12149b440000, 0x454631e16149b440000, 0x555e10c16149b440000, 0x1528d33a2149b440000, 0x450500cae149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 273], checked_leaf (checkRow_sound (codes := [0x4569cc512149b440000, 0x5429b9882149b440000, 0x642d32862149b440000, 0x457036b12149b440000, 0x542d86b12149b440000, 0x457585d02149b440000, 0x6560a5d82149b440000, 0x641cd4ca2149b440000, 0x456504562149b440000, 0x15a4a03a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 274], checked_leaf (checkRow_sound (codes := [0x556691d00949b440001, 0x542eb1880949b440000, 0x642592860949b440000, 0x45a4b2b00949b440000, 0x552d15880949b440000, 0x64e0a2580949b440000, 0x6560ae580949b440000, 0x659d12d80949b440000, 0x65ac11d80949b440000, 0x641e96d80949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 276], checked_leaf (checkRow_sound (codes := [0x650e62ca2149b440000, 0x552e35c02149b440001, 0x540cd5882149b440000, 0x6541b4462149b440000, 0x557634382149b440000, 0x557435c02149b440000, 0x55a835882149b440000, 0x55352ec02149b440000, 0x64c584512149b440000, 0x45452c512149b440000, 0x5558c4096149b440000, 0x5540b0b12149b440000, 0x552822c62149b440000, 0x15ad01d82149b440000, 0x65a831d82149b440000, 0x6598b4d82149b440000, 0x157511d12149b440000, 0x557510c0e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 289], checked_leaf (checkRow_sound (codes := [0x5569ba081949b440000, 0x5429d2881949b440000, 0x55ac86c01949b440000, 0x552d06881949b440000, 0x5534a6c01949b440000, 0x6560a6581949b440000, 0x556414181949b440000, 0x15ad80581949b440000, 0x157510581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 296], checked_leaf (checkRow_sound (codes := [0x650e62ca2149b440000, 0x456c36601949b440001, 0x4561b7401949b440000, 0x556437401949b440000, 0x552837081949b440000, 0x55a53ac01949b440000, 0x650506581949b440000, 0x642e86d81949b440000, 0x55a880d81949b440000, 0x15ac03581949b440000, 0x6434b4d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517, 321], checked_leaf (checkRow_sound (codes := [0x5571d5882149b440000, 0x5564c5d02149b440001, 0x5421d5882149b440000, 0x642532862149b440000, 0x45a436b02149b440000, 0x45a4a5d02149b440000, 0x4564058a2149b440000, 0x542886872149b440000, 0x15ad11d12149b440000, 0x65ac05d82149b440000, 0x641eb21a2149b440000, 0x157581d12149b440000, 0x55758210e149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517], checked_children (n := 0) [row238, row239, row240, row241, row242, row243, row244, row245, row246, row247] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 259], checked_leaf (checkRow_sound (codes := [0x554eb8480b49b440000, 0x554eb2c00b49b440001, 0x554eb8480b49b440000, 0x657416880b49b440000, 0x45a536c00b49b440000, 0x654534480b49b440000, 0x6431b6c80b49b440000, 0x45a514580b49b440000, 0x6581b6c80b49b440000, 0x557432c00b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 261], checked_leaf (checkRow_sound (codes := [0x55719a880b49b440000, 0x5564c6500b49b440001, 0x5429d6080b49b440000, 0x45a436500b49b440000, 0x65ac860a0b49b440000, 0x65ac06580b49b440000, 0x15b510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 266], checked_leaf (checkRow_sound (codes := [0x55acb8880b49b440000, 0x452e90d00b49b440001, 0x45a4b0d00b49b440000, 0x6434b2820b49b440000, 0x65ac901a0b49b440000, 0x55a4b4c00b49b440000, 0x434198580b49b440000, 0x556094180b49b440000, 0x53b434580b49b440000, 0x556402c20b49b440000, 0x5574a2420b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 268], checked_leaf (checkRow_sound (codes := [0x55ac92900b49b440000, 0x6545a2180b49b440000, 0x156690d00b49b440000, 0x142594180b49b440000, 0x55b582420b49b440000, 0x45a5a2980b49b440000, 0x6544b2980b49b440000, 0x557496100b49b440000, 0x456696020b49b440000, 0x436606d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 273], checked_leaf (checkRow_sound (codes := [0x5569ba080b49b440000, 0x1435d6080b49b440000, 0x55a586c00b49b440000, 0x5564c6c00b49b440000, 0x15a436c00b49b440000, 0x556094180b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 274], checked_leaf (checkRow_sound (codes := [0x556690d00b49b440001, 0x542dd0880b49b440000, 0x45a4b2900b49b440000, 0x643595880949b440000, 0x63ad22580b49b440000, 0x55a4aec00949b440000, 0x542394580949b440000, 0x65ac10d80b49b440000, 0x5534b5c00949b440000, 0x436606d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 276], checked_leaf (checkRow_sound (codes := [0x5575c2180b49b440000, 0x557596100b49b440001, 0x5575c2180b49b440000, 0x155cb7400949b440000, 0x153595c00949b440000, 0x159d9a500949b440000, 0x6585a2180b49b440000, 0x6435b6180b49b440000, 0x15b082d80949b440000, 0x1434b4380949b440000, 0x6585b6180b49b440000, 0x1574b5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 289], checked_leaf (checkRow_sound (codes := [0x158dba081949b440000, 0x5431d6081949b440000, 0x643532881949b440000, 0x1531b2c01949b440000, 0x15a1a2cc1949b440000, 0x55a4a6c01949b440000, 0x143436881949b440000, 0x15ad10581949b440000, 0x5534a6c01949b440000, 0x157436881949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 296], checked_leaf (checkRow_sound (codes := [0x650e06ca2349b440000, 0x156996601949b440001, 0x154cb7401949b440000, 0x6421b7081949b440000, 0x154cb7401949b440000, 0x158cbac01949b440000, 0x65b506581949b440000, 0x5424a4581949b440000, 0x15b182d81949b440000, 0x15a883581949b440000, 0x5570a6581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521, 321], checked_leaf (checkRow_sound (codes := [0x5571d4882349b440000, 0x454eb2902349b440001, 0x5421d4882349b440000, 0x45a436902349b440000, 0x6434a6822349b440000, 0x65ac841a2349b440000, 0x1540998b2149b440000, 0x654436982349b440000, 0x5428c58b2149b440000, 0x156839d12149b440000, 0x5574a2122349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521], checked_children (n := 0) [row227, row228, row229, row230, row231, row232, row233, row234, row235, row236] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524, 273], checked_leaf (checkRow_sound (codes := [0x1534aec00949b440000, 0x15b50e580949b440000, 0x155e82d80949b440000, 0x15a4b5c00949b440000, 0x15a4aec00949b440000, 0x1424d4460949b440000, 0x142594380949b440000, 0x1528b4380949b440000, 0x1425b4460949b440000, 0x142cb5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524, 289], checked_leaf (checkRow_sound (codes := [0x65a8b6181949b440000, 0x65a0b2981949b440000, 0x65ad16181949b440000, 0x552d02421949b440000, 0x157506581949b440000, 0x15ad86501949b440000, 0x542e90421949b440000, 0x1528b4181949b440000, 0x4530b4181949b440000, 0x142cb4881949b440000, 0x55ac821a1949b440000, 0x452c02521949b440000, 0x530580d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524, 296], checked_leaf (checkRow_sound (codes := [0x55acba101949b440000, 0x6500b2981949b440000, 0x157414d81949b440000, 0x642eb2981949b440001, 0x552812c21949b440000, 0x45a5ba101949b440000, 0x65ad12981949b440000, 0x1424a0d81949b440000, 0x542c82c21949b440000, 0x15ac16981949b440000, 0x4505d4181949b440000, 0x1425d4881949b440000, 0x6344a7581949b440000, 0x534533581949b440000, 0x530407581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524, 321], checked_leaf (checkRow_sound (codes := [0x55449a962149b440000, 0x55708c1a2149b440000, 0x15608cd16149b440000, 0x6544ae982149b440000, 0x655836522449b440000, 0x4528d99a2149b440000, 0x456899d22149b440000, 0x6528a21a2149b440000, 0x65a896522149b440000, 0x4505b4b22449b440000, 0x422c14b16149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524], checked_children (n := 0) [row222, row223, row224, row225] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 259], checked_leaf (checkRow_sound (codes := [0x5569b9812149b440000, 0x150519d12149b440000, 0x652d06872149b440000, 0x152635d02149b440000, 0x15b421da2149b440000, 0x5564c6b02149b440000, 0x15a435d02149b440000, 0x652d94162149b440000, 0x142536862149b440000, 0x55a4a6b02149b440000, 0x1534143a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 261], checked_leaf (checkRow_sound (codes := [0x5569b9882149b440000, 0x1435b9882149b440000, 0x642d86862149b440000, 0x55a586b02149b440000, 0x159d830a2149b440000, 0x156e31d02149b440000, 0x15b521d82149b440000, 0x151dc44a2149b440000, 0x150536872149b440000, 0x1528a6b12149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 265], checked_leaf (checkRow_sound (codes := [0x5569ba081949b440000, 0x1435d6081949b440000, 0x55a586c01949b440000, 0x5564c6c01949b440000, 0x15a436c01949b440000, 0x556094181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 266], checked_leaf (checkRow_sound (codes := [0x556dce080949b440000, 0x642d96060949b440000, 0x55a595c00949b440000, 0x65b08eca0949b440000, 0x659e12d80949b440000, 0x55a4b5c00949b440000, 0x652d94460949b440000, 0x556094380949b440000, 0x5426b4460949b440000, 0x55a4b5c00949b440000, 0x55b316580949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 268], checked_leaf (checkRow_sound (codes := [0x1534aec00949b440000, 0x15b50e580949b440000, 0x155e82d80949b440000, 0x15a4b5c00949b440000, 0x15a4aec00949b440000, 0x1424d4460949b440000, 0x142594380949b440000, 0x1528b4380949b440000, 0x1425b4460949b440000, 0x142cb5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 274], checked_leaf (checkRow_sound (codes := [0x1540ce516149b440000, 0x642d36062149b440000, 0x557039d12149b440000, 0x1435b5e12149b440000, 0x15b52c512149b440000, 0x155e06d12149b440000, 0x156839d12149b440000, 0x642d14872149b440000, 0x554414b12149b440000, 0x142ca6b12149b440000, 0x157501d82149b440000, 0x5543c0d82149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 276], checked_leaf (checkRow_sound (codes := [0x450cce8a2149b440000, 0x142cce882149b440000, 0x642532862149b440000, 0x45a531d02149b440000, 0x159d18582149b440000, 0x1531aec02149b440000, 0x1569cc512149b440000, 0x4585c08b2149b440000, 0x556635c02149b440000, 0x15a1aec02149b440000, 0x65a5a0c62149b440000, 0x5560a0b82149b440000, 0x15a834382149b440000, 0x1431b4462149b440000, 0x45a531d02149b440000, 0x142e35882149b440000, 0x157511d12149b440000, 0x45b3a0c16149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 289], checked_leaf (checkRow_sound (codes := [0x55a9d6081949b440000, 0x1435d6081949b440000, 0x15ac17581949b440000, 0x152636c01949b440000, 0x15b522581949b440000, 0x153422ca1949b440000, 0x15a436c01949b440000, 0x1528a6881949b440000, 0x55a4a6c01949b440000, 0x142ca6881949b440000, 0x157510581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 296], checked_leaf (checkRow_sound (codes := [0x650e0eca2149b440000, 0x55ac3ac01949b440000, 0x15a518581949b440000, 0x15a1bac01949b440000, 0x156622d81949b440000, 0x55ac3ac01949b440000, 0x142434581949b440000, 0x15ac22d81949b440000, 0x55653ac01949b440000, 0x14253a881949b440000, 0x55b0b0d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529, 321], checked_leaf (checkRow_sound (codes := [0x5571ce882149b440000, 0x1425ce882149b440000, 0x6424a6862149b440000, 0x45a4a5d02149b440000, 0x155c806a2149b440000, 0x154432876149b440000, 0x45a585d02149b440000, 0x156085d16149b440000, 0x157581d12149b440000, 0x45b3129a2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529], checked_children (n := 0) [row211, row212, row213, row214, row215, row216, row217, row218, row219, row220] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532, 265], checked_leaf (checkRow_sound (codes := [0x5575c2181949b440000, 0x557596101949b440001, 0x5575c2181949b440000, 0x155cb7400949b440000, 0x153595c00949b440000, 0x159d9a500949b440000, 0x6585a2181949b440000, 0x6435b6181949b440000, 0x15b082d80949b440000, 0x1434b4380949b440000, 0x6585b6181949b440000, 0x1574b5880949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532, 273], checked_leaf (checkRow_sound (codes := [0x4575cc112149b440000, 0x4575cc112149b440000, 0x642514172149b440000, 0x159d98d02149b440000, 0x554415832149b440000, 0x45b4ae902149b440000, 0x45b40e9a2149b440000, 0x439d80ea2149b440000, 0x159d98d02149b440000, 0x6435b5982149b440000, 0x657482962149b440000, 0x15b0a21a2149b440000, 0x556890322149b440000, 0x542594162149b440000, 0x55ac95902149b440000, 0x4424b5822149b440000, 0x557415912149b440000, 0x43a314ea2149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532, 289], checked_leaf (checkRow_sound (codes := [0x15adc6081949b440000, 0x142dc6081949b440000, 0x153594c01949b440000, 0x556094421949b440000, 0x55b596101949b440000, 0x55b516181949b440000, 0x53ae80d81949b440000, 0x15a510ea1949b440000, 0x45b4b2901949b440000, 0x1434b4181949b440000, 0x556890421949b440000, 0x55ac96101949b440000, 0x4424b6021949b440000, 0x1574b4881949b440000, 0x55ae82981949b440000, 0x537010d81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532, 296], checked_leaf (checkRow_sound (codes := [0x55acba101949b440001, 0x1565b8c01949b440000, 0x1565b8c01949b440000, 0x4505b8421949b440000, 0x55acd6101949b440000, 0x45a616981949b440000, 0x537407581949b440000, 0x537407581949b440000, 0x15acb0e01949b440000, 0x45a6a2981949b440000, 0x15b416981949b440000, 0x15b416981949b440000, 0x642c96c21949b440000, 0x5564d6101949b440000, 0x4425d6021949b440000, 0x658582981949b440000, 0x6505b2c21949b440000, 0x53a887581949b440000, 0x53a887581949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532, 321], checked_leaf (checkRow_sound (codes := [0x450bd48a2449b440000, 0x45758e902149b440001, 0x540eac882449b440000, 0x642994862449b440000, 0x45a1b5902449b440000, 0x55742e902449b440000, 0x55608c522149b440000, 0x654438d12549b440000, 0x15708f522449b440000, 0x155897112549b440000, 0x6541ae982449b440000, 0x655884522449b440000, 0x655896522149b440000, 0x456839d22449b440000, 0x45682c522449b440000, 0x65a836522449b440000, 0x55ab06522449b440000, 0x15a816322449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532], checked_children (n := 0) [row205, row206, row207, row208, row209] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 259], checked_leaf (checkRow_sound (codes := [0x658cc2ca0b49b440000, 0x658dc2c80b49b440000, 0x5570d3580b49b440000, 0x65a836c80b49b440000, 0x55b1a2c80b49b440000, 0x65ad22c80b49b440000, 0x557622c80b49b440000, 0x55a9d2c00b49b440000, 0x453036880b49b440000, 0x55ac32c00b49b440000, 0x55ac304a0b49b440000, 0x55ae10580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 261], checked_leaf (checkRow_sound (codes := [0x5569ba080b49b440000, 0x5429d2880b49b440000, 0x55ac86c00b49b440000, 0x552d06880b49b440000, 0x5534a6c00b49b440000, 0x6560a6580b49b440000, 0x556414180b49b440000, 0x15ad80580b49b440000, 0x157510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 265], checked_leaf (checkRow_sound (codes := [0x158dba080b49b440000, 0x5431d6080b49b440000, 0x643532880b49b440000, 0x1531b2c00b49b440000, 0x15a1a2cc0b49b440000, 0x55a4a6c00b49b440000, 0x143436880b49b440000, 0x15ad10580b49b440000, 0x5534a6c00b49b440000, 0x157436880b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 266], checked_leaf (checkRow_sound (codes := [0x556dd0880b49b440000, 0x642cb6020b49b440000, 0x55ac96100b49b440000, 0x5534b4c00b49b440000, 0x65a4b4420b49b440000, 0x556414180b49b440000, 0x658686ca0b49b440000, 0x63b032d80b49b440000, 0x5530b4420b49b440000, 0x55a4b4c00b49b440000, 0x537006580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 268], checked_leaf (checkRow_sound (codes := [0x65a8b6180b49b440000, 0x65a0b2980b49b440000, 0x65ad16180b49b440000, 0x552d02420b49b440000, 0x157506580b49b440000, 0x15ad86500b49b440000, 0x542e90420b49b440000, 0x1528b4180b49b440000, 0x4530b4180b49b440000, 0x142cb4880b49b440000, 0x55ac821a0b49b440000, 0x452c02520b49b440000, 0x530580d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 273], checked_leaf (checkRow_sound (codes := [0x55a9d6080b49b440000, 0x1435d6080b49b440000, 0x15ac17580b49b440000, 0x152636c00b49b440000, 0x15b522580b49b440000, 0x153422ca0b49b440000, 0x15a436c00b49b440000, 0x1528a6880b49b440000, 0x55a4a6c00b49b440000, 0x142ca6880b49b440000, 0x157510580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 274], checked_leaf (checkRow_sound (codes := [0x5436a6080b49b440000, 0x643594880b49b440000, 0x552d14180b49b440000, 0x6560b0d80b49b440000, 0x63ad22580b49b440000, 0x55a4b4c00b49b440000, 0x63a886d80b49b440000, 0x5534b4c00b49b440000, 0x556094420b49b440000, 0x530584580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 276], checked_leaf (checkRow_sound (codes := [0x15adc6080b49b440000, 0x142dc6080b49b440000, 0x153594c00b49b440000, 0x556094420b49b440000, 0x55b596100b49b440000, 0x55b516180b49b440000, 0x53ae80d80b49b440000, 0x15a510ea0b49b440000, 0x45b4b2900b49b440000, 0x1434b4180b49b440000, 0x556890420b49b440000, 0x55ac96100b49b440000, 0x4424b6020b49b440000, 0x1574b4880b49b440000, 0x55ae82980b49b440000, 0x537010d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 296], checked_leaf (checkRow_sound (codes := [0x450cd48a2349b440000, 0x6581b8ca2349b440000, 0x1548b8d82349b440000, 0x554894422349b440000, 0x453530d02349b440000, 0x65a5a0c22349b440000, 0x5560a0982349b440000, 0x45b524512349b440000, 0x457022832349b440000, 0x556902032349b440000, 0x558534422349b440000, 0x457430d02349b440000, 0x4421b6022349b440000, 0x5544a2522349b440000, 0x457582c06349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545, 321], checked_leaf (checkRow_sound (codes := [0x55a9d4882349b440000, 0x5421d4882349b440000, 0x642586822349b440000, 0x45a4a6902349b440000, 0x556110522349b440000, 0x457084522349b440000, 0x1540da832349b440000, 0x156084d16349b440000, 0x452884ea2349b440000, 0x152830ea2349b440000, 0x456884522349b440000, 0x142e12506349b440000, 0x152816c22349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545], checked_children (n := 0) [row194, row195, row196, row197, row198, row199, row200, row201, row202, row203] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552, 273], checked_leaf (checkRow_sound (codes := [0x650e0eca0c49b440000, 0x55ac3ac00b49b440000, 0x15a518580b49b440000, 0x15a1bac00b49b440000, 0x156622d80b49b440000, 0x55ac3ac00b49b440000, 0x142434580b49b440000, 0x15ac22d80b49b440000, 0x55653ac00b49b440000, 0x14253a880b49b440000, 0x55b0b0d80b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552, 274], checked_leaf (checkRow_sound (codes := [0x553498d00b49b440001, 0x55a497100b49b440000, 0x6425b8880b49b440000, 0x5528b8180b49b440000, 0x650510d80b49b440000, 0x65a896980b49b440000, 0x636913580b49b440000, 0x65b510d80b49b440000, 0x5424a2980b49b440000, 0x532e23580b49b440000, 0x6504a2c20b49b440000, 0x6434b6980b49b440000, 0x5570b2980b49b440000, 0x554412c20b49b440000, 0x530423580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552, 276], checked_leaf (checkRow_sound (codes := [0x55acba100b49b440001, 0x1565b8c00b49b440000, 0x1565b8c00b49b440000, 0x4505b8420b49b440000, 0x55acd6100b49b440000, 0x45a616980b49b440000, 0x537407580b49b440000, 0x537407580b49b440000, 0x15acb0e00b49b440000, 0x45a6a2980b49b440000, 0x15b416980b49b440000, 0x15b416980b49b440000, 0x642c96c20b49b440000, 0x5564d6100b49b440000, 0x4425d6020b49b440000, 0x658582980b49b440000, 0x6505b2c20b49b440000, 0x53a887580b49b440000, 0x53a887580b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552, 321], checked_leaf (checkRow_sound (codes := [0x558eac882549b440000, 0x4474ae902449b440001, 0x45a1b5902449b440000, 0x543435822449b440000, 0x45a52e902449b440000, 0x55488c522449b440000, 0x454438522349b440000, 0x1546da832349b440000, 0x154597112349b440000, 0x654484522349b440000, 0x654196522349b440000, 0x557510b22449b440000, 0x550506522349b440000, 0x142892d06349b440000, 0x1528ba522349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552], checked_children (n := 0) [row189, row190, row191, row192] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578], checked_children (n := 1) [row188, row193, row204, row210, row221, row226, row237, row248, row263, row269, row282, row292, row301, row309, row315, row320, row323, row325] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 261, 131], checked_leaf (checkRow_sound (codes := [0x185c2b81189b440000, 0x185a6b81189b440000, 0x14586c61189b440000, 0x185a5d81189b440000, 0xc5a0c81189b440000, 0x145a5c81189b440000, 0x16844462989b440000, 0x16805382989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 261], checked_children (n := 0) [row185] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x18d4e880c89b440000, 0x17195500b89b440000, 0x1a995300c89b440000, 0x29b14a0b89b440000, 0x35c6981389b440000, 0x181a10b0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 265, 133], checked_leaf (checkRow_sound (codes := [0x105a22a0b89b440000, 0x105c72a0b89b440000, 0x1a0a54a0b89b440000, 0x1a0b5080b89b440000, 0x16506c08b89b440000, 0x16516108b89b440000, 0x2d06c80b89b440000, 0x16805580b89b440000, 0x1ad19510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 265], checked_children (n := 0) [row182, row183] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266, 131], checked_leaf (checkRow_sound (codes := [0x185ae981189b440000, 0xc5c2981189b440000, 0x1a554322189b440000, 0xdaa862189b440000, 0x25aab22189b440000, 0x2dd5c21489b440000, 0x18c0d31489b440000, 0x105b822e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0x185aea80989b440000, 0xc5c2a80989b440000, 0x198a8ca0c89b440000, 0x160a8380989b440000, 0x17517380989b440000, 0x17517380989b440000, 0x2d13460989b440000, 0x16842560989b440000, 0x1ad1a20c989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x2d30809c89b440000, 0x2d20889c89b440000, 0x18520c09c89b440000, 0x25aac21989b440000, 0x144b6221989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266, 261], checked_leaf (checkRow_sound (codes := [0x1b85ce2a0c89b440000, 0x66c5a0a80c89b440000, 0x6598a8ca0c89b440000, 0x1598a84a0c89b440000, 0x1d7516308c89b440000, 0x6b7500b88c89b440000, 0x592d00868c89b440000, 0x156842560c89b440000, 0x15350ad0cc89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266], checked_children (n := 0) [row177, row178, row179, row180] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0x16d66081189b440000, 0x1ad35881189b440000, 0x2d94861189b440000, 0x17429c02989b440000, 0x186acd81189b440000, 0xc216580989b440000, 0x1452e581189b440000, 0x12d063a1189b440000, 0x2dc8862189b440000, 0x1ad09c10989b440000, 0x16e29812989b440000, 0x1a8aab10989b440000, 0x128ba20c989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268, 133], checked_leaf (checkRow_sound (codes := [0x14219982989b440000, 0x146a9982989b440000, 0x184aa162989b440000, 0x1a8a8b82989b440000, 0x1a888322989b440000, 0x186aca82989b440000, 0xc216182989b440000, 0x1452e282989b440000, 0x15e42982989b440000, 0x12842322989b440000, 0x14090ba2989b440000, 0x140a6382989b440000, 0x168d8b82989b440000, 0x1a8a6462989b440000, 0x140d8a12989b440000, 0x1a8a9912989b440000, 0x142a1912989b440000, 0x158d4a12989b440000, 0x16842322989b440000, 0x1685002e989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268, 137], checked_leaf (checkRow_sound (codes := [0x16d64282189b440000, 0x1ad34281989b440000, 0x2dc8881989b440000, 0x17429d02189b440000, 0x2d89822189b440000, 0x2d90809989b440000, 0x145a2089989b440000, 0x1050c8aa189b440000, 0x18506409989b440000, 0x1ad09912189b440000, 0x16e28511989b440000, 0x1a8aa911989b440000, 0x2d0a831989b440000, 0x17006a11989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268, 138], checked_leaf (checkRow_sound (codes := [0x182729a2189b440000, 0xc216982189b440000, 0x11d40ea2189b440000, 0x19aa21a2189b440000, 0x12841d22189b440000, 0x2d8580a189b440000, 0x145a188a189b440000, 0x105a086a189b440000, 0x1460630a189b440000, 0x2ea4262189b440000, 0x19d501a2189b440000, 0x1061510e189b440000, 0x105a102e189b440000, 0x105a53a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268, 259], checked_leaf (checkRow_sound (codes := [0x1d6d66081189b440000, 0x43ad35881189b440000, 0x182d94861189b440000, 0x23a529d02189b440000, 0x1945ccd81189b440000, 0x62c506581189b440000, 0x63452e581189b440000, 0x632d063a1189b440000, 0x1a2dc8862189b440000, 0x6380b5c11189b440000, 0x43a8358b1189b440000, 0x23352ab02189b440000, 0x232ea420e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268], checked_children (n := 0) [row171, row172, row173, row174, row175] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x169ae081189b440000, 0xd95060c89b440000, 0x15886821489b440000, 0x105c59a1489b440000, 0x145a5981489b440000, 0x29b1060c89b440000, 0x2dd2b21489b440000, 0x146c2831489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 133], checked_leaf (checkRow_sound (codes := [0x105a1aa0c89b440000, 0x14586a60c89b440000, 0x1a0a53a0c89b440000, 0x105c5aa0c89b440000, 0x145a5a80c89b440000, 0x198a8ca0c89b440000, 0x16506b08c89b440000, 0x2d06b80c89b440000, 0x2d14c60c89b440000, 0x16844560c89b440000, 0x1a5083a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x169ac282189b440000, 0x1a835581989b440000, 0x2d32009989b440000, 0x526889c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 138], checked_leaf (checkRow_sound (codes := [0x105ccaa0c89b440000, 0x15e28582989b440000, 0x2d3180a189b440000, 0x1053406a189b440000, 0x14600b2a489b440000, 0xda8460d89b440000, 0x2dd5a22489b440000, 0x14314a22489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 140], checked_leaf (checkRow_sound (codes := [0x16d70280989b440000, 0x2d94260989b440000, 0x1a8a9d80989b440000, 0x186aea80989b440000, 0x186aea80989b440000, 0x15e42d80989b440000, 0x2d91808989b440000, 0x1050e0a8989b440000, 0x105a2068989b440000, 0x2dc8460989b440000, 0x2da9880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 266], checked_leaf (checkRow_sound (codes := [0x4b05ccaa0c89b440000, 0x155e28582989b440000, 0x1a2d3180a189b440000, 0x19053406a189b440000, 0x1783b002ac89b440000, 0x220da8660c89b440000, 0x1c25d5a22c89b440000, 0x454308d22c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273, 268], checked_leaf (checkRow_sound (codes := [0x2d020e9a0c89b440000, 0x522c34260c89b440000, 0x2225298a0c89b440000, 0x65828e9a0c89b440000, 0x63452ea80c89b440000, 0x6398466a0c89b440000, 0x4225b5808c89b440000, 0x520535888c89b440000, 0x522d84068c89b440000, 0x2a2d88160c89b440000, 0x2225c98a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273], checked_children (n := 0) [row163, row164, row165, row166, row167, row168, row169] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 131], checked_leaf (checkRow_sound (codes := [0xf58a102989b440000, 0x298a062989b440000, 0x1a989c02989b440000, 0x1a5a9822189b440000, 0xc5a2181189b440000, 0x145ae181189b440000, 0x165a0b21489b440000, 0x35d5981189b440000, 0x18a3236189b440000, 0x145d5911189b440000, 0x185d5831189b440000, 0x101a320e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x185b5a80989b440000, 0x14596260989b440000, 0x170ab380989b440000, 0xc5a2280989b440000, 0x145ae280989b440000, 0x198ab580989b440000, 0x17516308989b440000, 0x2d16380989b440000, 0x2d16460989b440000, 0x16809d80989b440000, 0x15d02a80989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 137], checked_leaf (checkRow_sound (codes := [0xf588d02189b440000, 0x1adc8181989b440000, 0x1a989d02189b440000, 0x2d22089989b440000, 0x536089989b440000, 0x18522409989b440000, 0x2ed4a81989b440000, 0x145d5a10989b440000, 0x105362a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 138], checked_leaf (checkRow_sound (codes := [0xc5a0a82189b440000, 0x198ca982989b440000, 0x165a1a20c89b440000, 0x2d2188a189b440000, 0x53606a189b440000, 0x1852230a189b440000, 0x14601c2a189b440000, 0x18b9032189b440000, 0x1b90ae189b440000, 0x105353a2189b440000, 0x14315422189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 140], checked_leaf (checkRow_sound (codes := [0x1adac280989b440000, 0x2cb0260989b440000, 0x2e55880989b440000, 0x1744e500989b440000, 0xc512a80989b440000, 0x14572a80989b440000, 0x19858d80d89b440000, 0x12d11aa0989b440000, 0x2d11888989b440000, 0x5b1888989b440000, 0x2d82068989b440000, 0x18512308989b440000, 0x16e4c510989b440000, 0x1dc10b0989b440000, 0x1a855e10989b440000, 0x128b160c989b440000, 0x17015310989b440000, 0x105a1380989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 145], checked_leaf (checkRow_sound (codes := [0x2988562189b440000, 0x1a8c9982989b440000, 0x15894222189b440000, 0x145aca82189b440000, 0x198ca982989b440000, 0x53588a189b440000, 0x53606a189b440000, 0x1460232a189b440000, 0x140a9832189b440000, 0x14316222189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 261], checked_leaf (checkRow_sound (codes := [0x1935b5a00c89b440000, 0x19aeb4260c89b440000, 0x19a5c83a0c89b440000, 0x66c5a0aa0c89b440000, 0x1986ceaa0c89b440000, 0x641dc8ea0c89b440000, 0x696514b08c89b440000, 0x1db0b2b08c89b440000, 0x59ad00868c89b440000, 0x19a815aa0c89b440000, 0x179d032a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274, 265], checked_leaf (checkRow_sound (codes := [0x26f588d02189b440000, 0x222e2a881989b440000, 0x23a989d02189b440000, 0x522d22089989b440000, 0x6b40a2189989b440000, 0x538522409989b440000, 0x582ed4a81989b440000, 0x6381baa11989b440000, 0x2305362a1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274], checked_children (n := 0) [row154, row155, row156, row157, row158, row159, row160, row161] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 131], checked_leaf (checkRow_sound (codes := [0x1ae74881189b440000, 0xeeab080989b440000, 0x2caa060989b440000, 0x1a5898a0989b440000, 0x1352e501189b440000, 0xf2a2580989b440000, 0x1720e580989b440000, 0x2d8a060989b440000, 0x158cb510989b440000, 0x2d09894989b440000, 0x158d6210989b440000, 0x28a9c10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 133], checked_leaf (checkRow_sound (codes := [0x10070a16989b440000, 0xc68a116989b440000, 0x14088176989b440000, 0x158ca116989b440000, 0x17089916989b440000, 0x1352e202989b440000, 0xf2a2182989b440000, 0x1720e182989b440000, 0x15e40e82989b440000, 0x16640b82989b440000, 0x1708e1a2989b440000, 0x158d6182989b440000, 0x28ae182989b440000, 0x2894c62989b440000, 0x140c8172989b440000, 0x17009832989b440000, 0x140a9982989b440000, 0x15816222989b440000, 0x168c9912989b440000, 0x168d0a0e989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 137], checked_leaf (checkRow_sound (codes := [0x1ae74280989b440000, 0xeeb4280989b440000, 0x1dca880989b440000, 0x25a9880989b440000, 0x1d96008989b440000, 0x1da2088989b440000, 0x1450e088989b440000, 0x2d08195989b440000, 0x5c98b0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 138], checked_leaf (checkRow_sound (codes := [0x13572a00989b440000, 0xf5c2a80989b440000, 0x15e43580989b440000, 0x16641d80989b440000, 0x25b1808989b440000, 0x3515888989b440000, 0x14582068989b440000, 0x1aca1c08989b440000, 0x2eb0260989b440000, 0x1704f510989b440000, 0x158d5112189b440000, 0x145a108c989b440000, 0x2b19510989b440000, 0x2c15310989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 140], checked_leaf (checkRow_sound (codes := [0xf558182989b440000, 0x2550162989b440000, 0x1e54882989b440000, 0x254c882989b440000, 0x12973202989b440000, 0xd513182989b440000, 0x15073182989b440000, 0x19a06e82989b440000, 0x16205e82989b440000, 0x1cb080a989b440000, 0x1d1088a989b440000, 0x1407088a989b440000, 0x1440606a989b440000, 0x2c50162989b440000, 0x254e022989b440000, 0x284c196989b440000, 0x1dc1032989b440000, 0x64c8b2989b440000, 0x1450508e989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 145], checked_leaf (checkRow_sound (codes := [0x12d642a2189b440000, 0x2ca8162189b440000, 0x1dc88a2189b440000, 0x19ca81a2189b440000, 0x1352ea02189b440000, 0x1720e982189b440000, 0x19d40ea2189b440000, 0x1d9480a189b440000, 0x1450c88a189b440000, 0x1458086a189b440000, 0x1aca0b0a189b440000, 0x2d88162189b440000, 0x15e8a902189b440000, 0x25a9822189b440000, 0x28a9912189b440000, 0x183d4aa2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 146], checked_leaf (checkRow_sound (codes := [0x1354e902189b440000, 0x2d54162189b440000, 0x1d588a2189b440000, 0x1a54c1a2189b440000, 0xea1b1a2189b440000, 0x327a9a2189b440000, 0x1e47582989b440000, 0x160a5d0a189b440000, 0x1b57480a189b440000, 0x5a686a189b440000, 0x2ca5d0a189b440000, 0x1804e9a2189b440000, 0x19dc11a2189b440000, 0x15815522189b440000, 0x1754c1a2189b440000, 0x143a56a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 259], checked_leaf (checkRow_sound (codes := [0x19ae74881189b440000, 0x16eeb4881189b440000, 0x622cb6061189b440000, 0x2335c98a2189b440000, 0x43352e501189b440000, 0x42f5c0d81189b440000, 0x63750e581189b440000, 0x422e36061189b440000, 0x236029e16189b440000, 0x162d18895189b440000, 0x235ea0a1a189b440000, 0x236e09c12989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276, 265], checked_leaf (checkRow_sound (codes := [0x2b2ad01a1989b440000, 0x292e881a1989b440000, 0x2225ca0a1989b440000, 0x2225ca881989b440000, 0x422536009989b440000, 0x5225108a9989b440000, 0x6205b6089989b440000, 0x282d08195989b440000, 0x2205cb0b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276], checked_children (n := 0) [row144, row145, row146, row147, row148, row149, row150, row151, row152] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 131], checked_leaf (checkRow_sound (codes := [0x169a6081389b440000, 0x29994a0b89b440000, 0x26a5522389b440000, 0x185a6981389b440000, 0x145a6181389b440000, 0x1a554122389b440000, 0x29b13a0c89b440000, 0x26b9522389b440000, 0x145c6911389b440000, 0x185c6831389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 133], checked_leaf (checkRow_sound (codes := [0x185d6280b89b440000, 0x1a0b5680b89b440000, 0x185a6a80b89b440000, 0x145a6280b89b440000, 0x160a8180b89b440000, 0x17507480b89b440000, 0x2d06380d89b440000, 0x17508680b89b440000, 0x1ad19610b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 137], checked_leaf (checkRow_sound (codes := [0x169a4282389b440000, 0x29991a2389b440000, 0x2d31022389b440000, 0x2d30809c89b440000, 0x141a2088b89b440000, 0x18520c09c89b440000, 0x25a5421d89b440000, 0x145c6a10b89b440000, 0x1b90b0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 138], checked_leaf (checkRow_sound (codes := [0x185b4a80b89b440000, 0x1a554420b89b440000, 0x160a8180b89b440000, 0x2d2580a489b440000, 0x18520b0a489b440000, 0x14600c2a389b440000, 0x25a9c20d89b440000, 0x2dd6222389b440000, 0x183aad22489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 140], checked_leaf (checkRow_sound (codes := [0x16d30280b89b440000, 0x1742a500b89b440000, 0x2d8a020b89b440000, 0x186a6a80b89b440000, 0x14532a80b89b440000, 0x12d062a0b89b440000, 0x12842520b89b440000, 0x2d85808c89b440000, 0x105060a8b89b440000, 0x18506308c89b440000, 0x1ad0a110b89b440000, 0x2da8880b89b440000, 0x1a8a9910d89b440000, 0x2d09830d89b440000, 0x105a0a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 145], checked_leaf (checkRow_sound (codes := [0x169b0280b89b440000, 0x2d86a22389b440000, 0x105c4aa2389b440000, 0x145a4a82389b440000, 0x2d31808c89b440000, 0x141a088a389b440000, 0x18500c2a389b440000, 0x2dd2a22389b440000, 0x21b5022389b440000, 0x140a5032389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 146], checked_leaf (checkRow_sound (codes := [0x298a6a0b89b440000, 0x26aac20b89b440000, 0x145b0a80b89b440000, 0x165a0a22389b440000, 0x6b0888b89b440000, 0x18522308c89b440000, 0x14602428b89b440000, 0x145d4a10b89b440000, 0x140aa030b89b440000, 0x10534280b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 148], checked_leaf (checkRow_sound (codes := [0x1aea4280b89b440000, 0x25a8880b89b440000, 0x1a5881a0b89b440000, 0x13532a00b89b440000, 0x17212980b89b440000, 0x16640d80b89b440000, 0x3590808b89b440000, 0x14510888b89b440000, 0x1aca0c08b89b440000, 0x1702ae10b89b440000, 0x25aa020b89b440000, 0x5c88b0b89b440000, 0x28aa110b89b440000, 0x2c14a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 266], checked_leaf (checkRow_sound (codes := [0x6985b4a80b89b440000, 0x65a554420b89b440000, 0x5560a8180b89b440000, 0x18352680a389b440000, 0x530620d0a389b440000, 0x5905a082a389b440000, 0x2c25a9c20d89b440000, 0x1c2dd6222389b440000, 0x190518236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 268], checked_leaf (checkRow_sound (codes := [0x1d6d30280b89b440000, 0x23742a500b89b440000, 0x2a2d8a020b89b440000, 0x1986a6a80b89b440000, 0x634532a80b89b440000, 0x632d062a0b89b440000, 0x552842520b89b440000, 0x1a2d85808c89b440000, 0x1b05060a8b89b440000, 0x538506308c89b440000, 0x2bad0a110b89b440000, 0x1a2da8880b89b440000, 0x29a8a9910d89b440000, 0x282d09830d89b440000, 0x2305a0a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 274], checked_leaf (checkRow_sound (codes := [0x22298a6a0b89b440000, 0x2c26aac20b89b440000, 0x6b45b0a80b89b440000, 0x6965a0a22389b440000, 0x6a06b0888b89b440000, 0x538522308c89b440000, 0x6b4602428b89b440000, 0x5945d4a10b89b440000, 0x2b40aa030b89b440000, 0x230534280b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289, 276], checked_leaf (checkRow_sound (codes := [0x19aea4280b89b440000, 0x1a25a8880b89b440000, 0x29a5881a0b89b440000, 0x433532a00b89b440000, 0x557212980b89b440000, 0x536640d80b89b440000, 0x1a3590808b89b440000, 0x1b4510888b89b440000, 0x43aca0c08b89b440000, 0x23702ae10b89b440000, 0x2a25aa020b89b440000, 0x1805c88b0b89b440000, 0x2a28aa110b89b440000, 0x222c14a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289], checked_children (n := 0) [row131, row132, row133, row134, row135, row136, row137, row138, row139, row140, row141, row142] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x2e16181389b440000, 0x18caa500b89b440000, 0x18caac00b89b440000, 0x10528522389b440000, 0x2d3a981389b440000, 0x2d06181389b440000, 0x16d10c21389b440000, 0xd8a3a0d89b440000, 0x35c9d22489b440000, 0x507236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 133], checked_leaf (checkRow_sound (codes := [0x2e16280b89b440000, 0x2c3a2a0b89b440000, 0x1052b4a0b89b440000, 0x185884a0b89b440000, 0x2d3aa80b89b440000, 0x2d06280b89b440000, 0x18547580b89b440000, 0x18540d80b89b440000, 0x16834488b89b440000, 0x168b0c08b89b440000, 0x16842e80b89b440000, 0x16814a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 137], checked_leaf (checkRow_sound (codes := [0x2e14a82389b440000, 0x18caa902389b440000, 0x352a880b89b440000, 0x18caa902389b440000, 0x298a822389b440000, 0x299080ab89b440000, 0x29a208ab89b440000, 0x1410640ab89b440000, 0x2d2ac21c89b440000, 0x145b0a22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x2dd4a80b89b440000, 0x2e14a80b89b440000, 0x18554e80b89b440000, 0x16d12220b89b440000, 0x18542980b89b440000, 0x298680a389b440000, 0x29a288a389b440000, 0x1410650a389b440000, 0x1460602a389b440000, 0x2d56030b89b440000, 0x2dd6222389b440000, 0x5c5032389b440000, 0x145b1420b89b440000, 0x140a5422389b440000, 0x18556c22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x169d4280b89b440000, 0x3546880b89b440000, 0x1665a100b89b440000, 0x2c56020b89b440000, 0x2e66a80d89b440000, 0x10b2980b89b440000, 0x17214d80b89b440000, 0x19035ca0c89b440000, 0x14215d20c89b440000, 0x2c86808b89b440000, 0x2d12888b89b440000, 0x14032508b89b440000, 0x1a856110b89b440000, 0x2d54880b89b440000, 0x2e050b0b89b440000, 0x17521510b89b440000, 0x10505580b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 145], checked_leaf (checkRow_sound (codes := [0x14dd0280b89b440000, 0x31aa880b89b440000, 0x14434222389b440000, 0x2e38aa2389b440000, 0x17142d80b89b440000, 0x2992808b89b440000, 0x185a202a389b440000, 0x2e95a22589b440000, 0xdaa822389b440000, 0x140a6222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x1ac50d00b89b440000, 0x3554880b89b440000, 0x16c58d00b89b440000, 0x10542c20b89b440000, 0x2d10a80b89b440000, 0x18656980b89b440000, 0x16d06222389b440000, 0x2912888b89b440000, 0x14112508b89b440000, 0x14612028b89b440000, 0x5d1030b89b440000, 0x5a1194b89b440000, 0x101b13a0d89b440000, 0x140b1420b89b440000, 0x101a1580b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x175a4280b89b440000, 0x2e54880b89b440000, 0x2e54880b89b440000, 0x1ac501a0b89b440000, 0x1a972a00c89b440000, 0x19512980b89b440000, 0x17207580b89b440000, 0x17205d80c89b440000, 0x2cb0808b89b440000, 0x2d10888b89b440000, 0x2ca6c08b89b440000, 0x1465a910b89b440000, 0x2d56020b89b440000, 0x146b1110b89b440000, 0x2dc1030b89b440000, 0x28c5510b89b440000, 0x28c5510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 161], checked_leaf (checkRow_sound (codes := [0x6ad0182b89b440000, 0x18caa102b89b440000, 0x298a022b89b440000, 0x352ac21c89b440000, 0x2e38aa2389b440000, 0x16d10a22389b440000, 0x185409a2389b440000, 0x298680a389b440000, 0x1410650a389b440000, 0x1850602a389b440000, 0x2d29c22c89b440000, 0x2d8a621d89b440000, 0xdaa822389b440000, 0x145a2222389b440000, 0x146ba222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 259], checked_leaf (checkRow_sound (codes := [0x162e16181389b440000, 0x278caa500b89b440000, 0x278caac00b89b440000, 0x270528522389b440000, 0x662d3a981389b440000, 0x662d06181389b440000, 0x676d10c21389b440000, 0x2c0d8a3a0d89b440000, 0x1635cb522389b440000, 0x260507236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 261], checked_leaf (checkRow_sound (codes := [0x162e16280b89b440000, 0x562c3a2a0b89b440000, 0x27052b4a0b89b440000, 0x1785884a0b89b440000, 0x662d3aa80b89b440000, 0x662d06280b89b440000, 0x558547580b89b440000, 0x558540d80b89b440000, 0x576834488b89b440000, 0x6768b0c08b89b440000, 0x156842e80b89b440000, 0x276814a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 273], checked_leaf (checkRow_sound (codes := [0x174dd0280b89b440000, 0x1631aa880b89b440000, 0x574434222389b440000, 0x462e38aa2389b440000, 0x157142d80b89b440000, 0x162992808b89b440000, 0x67408682a389b440000, 0x162d9aa22389b440000, 0x260daa822389b440000, 0x2740a6222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 274], checked_leaf (checkRow_sound (codes := [0x27ac50d00b89b440000, 0x263554880b89b440000, 0x276c58d00b89b440000, 0x270542c20b89b440000, 0x662d10a80b89b440000, 0x658656980b89b440000, 0x676d06222389b440000, 0x522912888b89b440000, 0x534112508b89b440000, 0x574612028b89b440000, 0x2605d1030b89b440000, 0x2605a1194b89b440000, 0x2301b13a0d89b440000, 0x2740b1420b89b440000, 0x2301a1580b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296, 276], checked_leaf (checkRow_sound (codes := [0x1775a4280b89b440000, 0x162e54880b89b440000, 0x162e54880b89b440000, 0x27ac501a0b89b440000, 0x43a972a00c89b440000, 0x659512980b89b440000, 0x537207580b89b440000, 0x537205d80c89b440000, 0x162cb0808b89b440000, 0x162d10888b89b440000, 0x622ca6c08b89b440000, 0x27465a910b89b440000, 0x262d56020b89b440000, 0x2746b1110b89b440000, 0x262dc1030b89b440000, 0x2228c5510b89b440000, 0x2228c5510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296], checked_children (n := 0) [row116, row117, row118, row119, row120, row121, row122, row123, row124, row125, row126, row127, row128, row129] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304, 137], checked_leaf (checkRow_sound (codes := [0xf5281a2489b440000, 0xf5284a0c89b440000, 0xc1a8522489b440000, 0x171b4809c89b440000, 0x290730a489b440000, 0x14ac19a2489b440000, 0x14141d22489b440000, 0x1d54d22489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304, 138], checked_leaf (checkRow_sound (codes := [0xee431a0c89b440000, 0xea16c20c89b440000, 0x14141d22489b440000, 0x1680416a489b440000, 0x2905e0a489b440000, 0x2d0582a489b440000, 0xe06a0e489b440000, 0x29a102e489b440000, 0x1d56c20c89b440000, 0x18a5522489b440000, 0x15dc1506489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304, 145], checked_leaf (checkRow_sound (codes := [0x18eb4260c89b440000, 0xe9ca0a0c89b440000, 0xc6a84a0c89b440000, 0x18a0eca0c89b440000, 0xe9426a0c89b440000, 0x141ae508c89b440000, 0x29a2068c89b440000, 0x175a0b08c89b440000, 0x182a1ca0c89b440000, 0x18d4aa0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304, 146], checked_leaf (checkRow_sound (codes := [0x1ada0a60c89b440000, 0xf5421a0c89b440000, 0xf540ca0c89b440000, 0xc542c20c89b440000, 0x3274ca0c89b440000, 0xc5531a0c89b440000, 0x14d11aa0c89b440000, 0x17176008c89b440000, 0x16810168c89b440000, 0x2e11908c89b440000, 0x2d11828c89b440000, 0x1720cca0c89b440000, 0x1420ec20c89b440000, 0x14ea140cc89b440000, 0x29b13a0c89b440000, 0x18b1520c89b440000, 0x29a1380c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304, 148], checked_leaf (checkRow_sound (codes := [0x1b542960c89b440000, 0xee40ea0c89b440000, 0x1764c8a0c89b440000, 0x1ae4c1a0c89b440000, 0x1907a9a0c89b440000, 0xf2071a2c89b440000, 0x1aa05ea0c89b440000, 0x17560d08c89b440000, 0x2d06868c89b440000, 0x17505d08c89b440000, 0x1764c8a0c89b440000, 0x1ae4c1a0c89b440000, 0x146a550cc89b440000, 0x1ea56a0c89b440000, 0x36a53a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304], checked_children (n := 0) [row110, row111, row112, row113, row114] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 131], checked_leaf (checkRow_sound (codes := [0x18d76080a89b440000, 0x17195d00a89b440000, 0xd96060a89b440000, 0x1a995c00a89b440000, 0x1a5a5822289b440000, 0x16804172a89b440000, 0x15804432a89b440000, 0x17505912a89b440000, 0x14815d80a89b440000, 0x15917410a89b440000, 0x1a916b10a89b440000, 0x2915c10a89b440000, 0x281a92e289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 133], checked_leaf (checkRow_sound (codes := [0x18519d80a89b440000, 0xc5c7580a89b440000, 0x105a6c60a89b440000, 0x170a7380a89b440000, 0x1a0b4380a89b440000, 0x16804570a89b440000, 0x17601894a89b440000, 0x16805d80a89b440000, 0x15d02980a89b440000, 0x2e033b0a89b440000, 0x2d0298ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x18d74182289b440000, 0x17196901a89b440000, 0x1adc4181a89b440000, 0x1a995902289b440000, 0x2d31822289b440000, 0x15804532289b440000, 0x16807580a89b440000, 0x16e05d10a89b440000, 0x29c18b0a89b440000, 0x2e02931a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x16800d70a89b440000, 0x15802530a89b440000, 0x1750cd10a89b440000, 0x1591acc0a89b440000, 0x281ac2ca89b440000, 0x2d0298ca89b440000, 0x2e02b30a89b440000, 0x2bc2910a89b440000, 0x2c22b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 140], checked_leaf (checkRow_sound (codes := [0x173b0180a89b440000, 0x16e2c580a89b440000, 0x2e84560a89b440000, 0x2dc5880a89b440000, 0x1742e500a89b440000, 0x2d8e020a89b440000, 0x2d90160a89b440000, 0x1ad0e110a89b440000, 0x2dac880a89b440000, 0x16e2c510a89b440000, 0x1dc08b0a89b440000, 0x1a8b5910a89b440000, 0x2d15830a89b440000, 0x128ba10ca89b440000, 0x2d1602ca89b440000, 0x17006b10a89b440000, 0x105a0b80a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x16970580a89b440000, 0xd94162289b440000, 0x1a835d80a89b440000, 0x15884522289b440000, 0x16e04570a89b440000, 0x17505d10a89b440000, 0x141c1832a89b440000, 0x2915912289b440000, 0x2bc2910a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0xf590d00a89b440000, 0x2990560a89b440000, 0x1adc1980a89b440000, 0x1a98e500a89b440000, 0x1a5ac420a89b440000, 0x1680cd80a89b440000, 0x15d16610a89b440000, 0x15902d22289b440000, 0x16e0cd10a89b440000, 0x2d0e510a89b440000, 0x2818d2e289b440000, 0x2e00b32a89b440000, 0x2bc0912a89b440000, 0x2c02b36289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0x1abb0180a89b440000, 0xeeb8180a89b440000, 0x2cb0160a89b440000, 0x1dd4880a89b440000, 0x25ac880a89b440000, 0x1a58c1a0a89b440000, 0x2d90160a89b440000, 0x158da910a89b440000, 0x25ae020a89b440000, 0x2d0c194a89b440000, 0x158d6110a89b440000, 0x1db8030a89b440000, 0x5cc8b0a89b440000, 0x28ae110a89b440000, 0x145a088ca89b440000, 0x2b18d10a89b440000, 0x2c14b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 161], checked_leaf (checkRow_sound (codes := [0x171b0181a89b440000, 0x299a1a1a89b440000, 0x2d32021a89b440000, 0x26a6c21a89b440000, 0x17006531a89b440000, 0x17504d11a89b440000, 0x17100531a89b440000, 0x29181b1a89b440000, 0x16820531a89b440000, 0x2916111a89b440000, 0x2c02c35a89b440000, 0x2c22911a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 168], checked_leaf (checkRow_sound (codes := [0x6eb0181a89b440000, 0x18cb2901a89b440000, 0x3534881a89b440000, 0x18cb6101a89b440000, 0x2996021a89b440000, 0x10522c21a89b440000, 0x14022531a89b440000, 0x16838d11a89b440000, 0x14818531a89b440000, 0x148ba111a89b440000, 0x14816521a89b440000, 0x2e14831a89b440000, 0x2e14911a89b440000, 0x2816435a89b440000, 0x2d16405a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 176], checked_leaf (checkRow_sound (codes := [0x17520c62289b440000, 0xf5221a2289b440000, 0xf520ca2289b440000, 0xc1a2522289b440000, 0xc522c22289b440000, 0x18d35c02289b440000, 0x1a9b5822289b440000, 0x1ad2c422289b440000, 0xd0740e289b440000, 0x29a202e289b440000, 0x29a63a2289b440000, 0x18a6522289b440000, 0x29a0b82289b440000, 0x30a23a6289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 266], checked_leaf (checkRow_sound (codes := [0x296800d70a89b440000, 0x275802530a89b440000, 0x29750cd10a89b440000, 0x23591acc0a89b440000, 0x2a281ac2ca89b440000, 0x2a2d0298ca89b440000, 0x2a2e02b30a89b440000, 0x262bc2910a89b440000, 0x222c22b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 268], checked_leaf (checkRow_sound (codes := [0x2d73b0180a89b440000, 0x236e2c580a89b440000, 0x182e84560a89b440000, 0x1a2dc5880a89b440000, 0x23742e500a89b440000, 0x2a2d8e020a89b440000, 0x2a2d90160a89b440000, 0x2bad0e110a89b440000, 0x1a2dac880a89b440000, 0x236e2c510a89b440000, 0x221dc08b0a89b440000, 0x29a8b5910a89b440000, 0x282d15830a89b440000, 0x2928ba10ca89b440000, 0x282d1602ca89b440000, 0x237006b10a89b440000, 0x2305a0b80a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 274], checked_leaf (checkRow_sound (codes := [0x26f590d00a89b440000, 0x222990560a89b440000, 0x2badc1980a89b440000, 0x23a98e500a89b440000, 0x2ba5ac420a89b440000, 0x29680cd80a89b440000, 0x235d16610a89b440000, 0x275902d22289b440000, 0x296e0cd10a89b440000, 0x222d0e510a89b440000, 0x282818d2e289b440000, 0x2a2e00b32a89b440000, 0x262bc0912a89b440000, 0x282c02b36289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 276], checked_leaf (checkRow_sound (codes := [0x2dabb0180a89b440000, 0x26eeb8180a89b440000, 0x2a2cb0160a89b440000, 0x161dd4880a89b440000, 0x1a25ac880a89b440000, 0x29a58c1a0a89b440000, 0x2a2d90160a89b440000, 0x2758da910a89b440000, 0x2a25ae020a89b440000, 0x282d0c194a89b440000, 0x2758d6110a89b440000, 0x261db8030a89b440000, 0x1805cc8b0a89b440000, 0x2a28ae110a89b440000, 0x2345a088ca89b440000, 0x222b18d10a89b440000, 0x222c14b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321, 296], checked_leaf (checkRow_sound (codes := [0x266eb0181a89b440000, 0x278cb2901a89b440000, 0x263534881a89b440000, 0x278cb6101a89b440000, 0x262996021a89b440000, 0x270522c21a89b440000, 0x274022531a89b440000, 0x276838d11a89b440000, 0x274818531a89b440000, 0x2748ba111a89b440000, 0x274816521a89b440000, 0x262e14831a89b440000, 0x262e14911a89b440000, 0x262816435a89b440000, 0x262d16405a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321], checked_children (n := 0) [row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 131], checked_leaf (checkRow_sound (codes := [0x1052f1a2289b440000, 0xc116580a89b440000, 0x181ae580a89b440000, 0x1a5a0b22289b440000, 0x16822162a89b440000, 0x16022b22289b440000, 0x166c1d22289b440000, 0x141a1d10a89b440000, 0x158c4036289b440000, 0x129c1ca0a89b440000, 0x12821d22289b440000, 0x128a082e289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0x1852f580a89b440000, 0xc506580a89b440000, 0x1452e580a89b440000, 0x198a7580a89b440000, 0x160a0b80a89b440000, 0x16822560a89b440000, 0x17601d80a89b440000, 0x17001e94a89b440000, 0x15e00894a89b440000, 0x2e033b0a89b440000, 0x2d1488ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x16022c21a89b440000, 0x141a2911a89b440000, 0x129c19a2289b440000, 0x16822521a89b440000, 0x2bc40b0a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 138], checked_leaf (checkRow_sound (codes := [0x18578d80a89b440000, 0xc116982289b440000, 0x198b4e80a89b440000, 0x1a5a1c20a89b440000, 0x160a1980a89b440000, 0x17014c60a89b440000, 0x16015c20a89b440000, 0x1750e522289b440000, 0x15804532289b440000, 0x128a042ca89b440000, 0x2d1418ca89b440000, 0x2e14330a89b440000, 0x2ba4436289b440000, 0x1ab00436289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x1857a980a89b440000, 0xc0b2980a89b440000, 0x18572980a89b440000, 0x15e14d80a89b440000, 0x135119a0a89b440000, 0x12811d20a89b440000, 0x2cb0160a89b440000, 0x35ae110a89b440000, 0x2dac880a89b440000, 0x28ac1b0a89b440000, 0x1d068d0a89b440000, 0x146b9910a89b440000, 0x5b9830a89b440000, 0x100b290ca89b440000, 0x1051282ca89b440000, 0x14636b10a89b440000, 0x10506b80a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 145], checked_leaf (checkRow_sound (codes := [0x1052cea2289b440000, 0x181ae982289b440000, 0x15e22d80a89b440000, 0x16820d62289b440000, 0x17581d22289b440000, 0x16101d22289b440000, 0x16821d22289b440000, 0x2ba4036289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 146], checked_leaf (checkRow_sound (codes := [0xc510d80a89b440000, 0x14570d80a89b440000, 0x198d6980a89b440000, 0x16505d22289b440000, 0x1410e912a89b440000, 0x15810530a89b440000, 0x15900532a89b440000, 0x12919ca0a89b440000, 0x1280ec20a89b440000, 0x1680452e289b440000, 0x2e203b0a89b440000, 0x1ab00530a89b440000, 0x12b00586a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 148], checked_leaf (checkRow_sound (codes := [0x17472900a89b440000, 0xf512980a89b440000, 0x17072980a89b440000, 0x15e07580a89b440000, 0x16605d80a89b440000, 0x2cb0160a89b440000, 0x1acae100a89b440000, 0x25ae020a89b440000, 0x1adac110a89b440000, 0x19d12910a89b440000, 0x1da2830a89b440000, 0x175ac880a89b440000, 0x170ae110a89b440000, 0x1450688ca89b440000, 0x17306e10a89b440000, 0x17406b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x18538d81a89b440000, 0x181b2981a89b440000, 0x1a5a0c21a89b440000, 0x160a0981a89b440000, 0x16021c22a89b440000, 0x166c2c21a89b440000, 0x16102521a89b440000, 0x129c21a1a89b440000, 0x12822521a89b440000, 0x12822c21a89b440000, 0x12b02886a89b440000, 0x2cb4031a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 168], checked_leaf (checkRow_sound (codes := [0x2978ca2289b440000, 0x8b2981a89b440000, 0x1853a981a89b440000, 0x128a6c21a89b440000, 0x18506981a89b440000, 0x1411a521a89b440000, 0x1761ac21a89b440000, 0x1481a521a89b440000, 0x14030531a89b440000, 0x148a0531a89b440000, 0x2e201b1a89b440000, 0x1a820531a89b440000, 0x12814585a89b440000, 0x2dc0531a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 176], checked_leaf (checkRow_sound (codes := [0x18866ca2289b440000, 0xee071a2289b440000, 0xe8a6c22289b440000, 0x14111d22289b440000, 0x14e0e1a2289b440000, 0x1410e522289b440000, 0x1410ec22289b440000, 0x1450442e289b440000, 0x141a052e289b440000, 0x1da6c22289b440000, 0x1832e22289b440000, 0x15814586289b440000, 0x17010336289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x2990162a89b440000, 0x31ae112a89b440000, 0x308e036a89b440000, 0x21ae022a89b440000, 0x2e2cca2a89b440000, 0x1dc6c22a89b440000, 0x1eb4982a89b440000, 0x141d9912a89b440000, 0x146b9912a89b440000, 0x1402e032a89b440000, 0x1011610ea89b440000, 0x1052202ea89b440000, 0x144b0b22a89b440000, 0x14306422a89b440000, 0x144a2322a89b440000, 0x106b6322a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 261], checked_leaf (checkRow_sound (codes := [0x65852f580a89b440000, 0x64c506580a89b440000, 0x65452e580a89b440000, 0x5598a7580a89b440000, 0x5560a0b80a89b440000, 0x456822560a89b440000, 0x157601d80a89b440000, 0x157001e94a89b440000, 0x555e00894a89b440000, 0x142e033b0a89b440000, 0x642d1488ca89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 265], checked_leaf (checkRow_sound (codes := [0x556022c21a89b440000, 0x4541a2911a89b440000, 0x4529c19a2289b440000, 0x456822521a89b440000, 0x542bc40b0a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 268], checked_leaf (checkRow_sound (codes := [0x65857a980a89b440000, 0x64c0b2980a89b440000, 0x658572980a89b440000, 0x155e14d80a89b440000, 0x6535119a0a89b440000, 0x552811d20a89b440000, 0x542cb0160a89b440000, 0x6435ae110a89b440000, 0x142dac880a89b440000, 0x4428ac1b0a89b440000, 0x421d068d0a89b440000, 0x5546b9910a89b440000, 0x5405b9830a89b440000, 0x6500b290ca89b440000, 0x55051282ca89b440000, 0x634636b10a89b440000, 0x530506b80a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 273], checked_leaf (checkRow_sound (codes := [0x45052cea2289b440000, 0x6581ae982289b440000, 0x155e22d80a89b440000, 0x456820d62289b440000, 0x157581d22289b440000, 0x456101d22289b440000, 0x456821d22289b440000, 0x442ba4036289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 276], checked_leaf (checkRow_sound (codes := [0x557472900a89b440000, 0x64f512980a89b440000, 0x557072980a89b440000, 0x535e07580a89b440000, 0x536605d80a89b440000, 0x542cb0160a89b440000, 0x55acae100a89b440000, 0x4425ae020a89b440000, 0x45adac110a89b440000, 0x659d12910a89b440000, 0x441da2830a89b440000, 0x1575ac880a89b440000, 0x5570ae110a89b440000, 0x53450688ca89b440000, 0x537306e10a89b440000, 0x537406b10a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322, 289], checked_leaf (checkRow_sound (codes := [0x658538d81a89b440000, 0x6581b2981a89b440000, 0x65a5a0c21a89b440000, 0x5560a0981a89b440000, 0x556021c22a89b440000, 0x1566c2c21a89b440000, 0x456102521a89b440000, 0x4529c21a1a89b440000, 0x452822521a89b440000, 0x552822c21a89b440000, 0x152b02886a89b440000, 0x142cb4031a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322], checked_children (n := 0) [row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86, row87, row88, row89, row90, row91] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 261], checked_leaf (checkRow_sound (codes := [0x1d05a23a0a89b440000, 0x4d85a6b80a89b440000, 0x5d4586c60a89b440000, 0x6985a5d80a89b440000, 0x66c5a0c80a89b440000, 0x6b45a5c80a89b440000, 0x4ba8a4460a89b440000, 0x4b85a4310a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 265], checked_leaf (checkRow_sound (codes := [0x2d8d4e882189b440000, 0x26cdd5083189b440000, 0x29a1b1302989b440000, 0x2c29b14a1989b440000, 0x5835c6981a89b440000, 0x2981a10b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 266], checked_leaf (checkRow_sound (codes := [0x6985ae980a89b440000, 0x66c5a0982289b440000, 0x679db0520a89b440000, 0x2a29aa062189b440000, 0x2c29aa3a2189b440000, 0x1c2dd5c22289b440000, 0x5618c0d32289b440000, 0x2901b82ae189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 268], checked_leaf (checkRow_sound (codes := [0x1d6d66080a89b440000, 0x43ad35880a89b440000, 0x182d94860a89b440000, 0x29a589d00989b440000, 0x65828e5a0989b440000, 0x64c216580989b440000, 0x6582ae580989b440000, 0x6532a23a0989b440000, 0x182e94860a89b440000, 0x2bad09c10989b440000, 0x236e29810d89b440000, 0x2b758a300989b440000, 0x294612a0c989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 273], checked_leaf (checkRow_sound (codes := [0x1d69ae080a89b440000, 0x2a0d95062189b440000, 0x575886822289b440000, 0x6985a5982a89b440000, 0x6b45a5982289b440000, 0x2a29b1062189b440000, 0x1c2dd2b22289b440000, 0x1746c2832289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 274], checked_leaf (checkRow_sound (codes := [0x2931a9d02189b440000, 0x280daa862189b440000, 0x2c31aa3a2189b440000, 0x6935b5820a89b440000, 0x66c5a2180a89b440000, 0x6b45ae180a89b440000, 0x6965a0b22289b440000, 0x5835d5980a89b440000, 0x5618c2530a89b440000, 0x5945d5910a89b440000, 0x5985d5830a89b440000, 0x2941a320e189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 276], checked_leaf (checkRow_sound (codes := [0x19ae74880a89b440000, 0x26eeab080989b440000, 0x2a2caa060989b440000, 0x29a5898a0989b440000, 0x43352e500a89b440000, 0x64f2a2580989b440000, 0x55720e580989b440000, 0x2a2d8a060989b440000, 0x2b7089c14989b440000, 0x282d09894989b440000, 0x2758d6210989b440000, 0x2a28a9c10989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 289], checked_leaf (checkRow_sound (codes := [0x1d69a6081a89b440000, 0x29a1b1501989b440000, 0x6935a6821a89b440000, 0x6985a6981a89b440000, 0x6b45a6181a89b440000, 0x679db0122a89b440000, 0x2c29b13a2189b440000, 0x1c2dd2c21a89b440000, 0x5945c6911a89b440000, 0x5985c6831a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 296], checked_leaf (checkRow_sound (codes := [0x162e16181a89b440000, 0x278eaa881989b440000, 0x278d8a501989b440000, 0x592e35822a89b440000, 0x662d3a981a89b440000, 0x662d06181a89b440000, 0x676d10c21a89b440000, 0x2c0d8a3a2989b440000, 0x1c2e95c22a89b440000, 0x560606531a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 304], checked_leaf (checkRow_sound (codes := [0x69ad34162289b440000, 0x69ad35902289b440000, 0x69ad35822289b440000, 0x44720f5a2189b440000, 0x46ee14d22289b440000, 0x454ac1ca2189b440000, 0x456a39822589b440000, 0x6385060ae289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 321], checked_leaf (checkRow_sound (codes := [0x2d8d76081189b440000, 0x26cdd7081189b440000, 0x2a0d96061189b440000, 0x29a1b1d01189b440000, 0x29a1b18a1189b440000, 0x2a29b2061189b440000, 0x2ba9a1c11189b440000, 0x2b7111c15189b440000, 0x2b71d5811189b440000, 0x27591ac11189b440000, 0x2b71b2301189b440000, 0x2a2915c11189b440000, 0x2941c250d189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515, 322], checked_leaf (checkRow_sound (codes := [0x65818e5a1189b440000, 0x64c116581189b440000, 0x6581ae581189b440000, 0x6531a23a1189b440000, 0x542996061189b440000, 0x6431b5c11189b440000, 0x55a995c01189b440000, 0x4429158b1189b440000, 0x6599a2511189b440000, 0x5541d7311189b440000, 0x557115c11189b440000, 0x65011650d189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515], checked_children (n := 0) [row61, row62, row63, row64, row65, row66, row67, row68, row69, row70, row71, row72] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 259], checked_leaf (checkRow_sound (codes := [0x294143580b89b440000, 0x297195500b89b440000, 0x29a995300e89b440000, 0x2c29b14a0b89b440000, 0x5835c6981389b440000, 0x2981a10b0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 261], checked_leaf (checkRow_sound (codes := [0x1d05a22a0b89b440000, 0x5905c72a0b89b440000, 0x2da0a54a0b89b440000, 0x1ba0b5080b89b440000, 0x4d6506c08b89b440000, 0x696516108b89b440000, 0x542d06c80b89b440000, 0x296805580b89b440000, 0x19ad19510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 266], checked_leaf (checkRow_sound (codes := [0x1a2d3080a389b440000, 0x522d2088a389b440000, 0x538520c0a389b440000, 0x2c25aac20b89b440000, 0x2944b6220b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 268], checked_leaf (checkRow_sound (codes := [0x194606a80b89b440000, 0x43ad34280b89b440000, 0x1a2dc8880b89b440000, 0x29a5881a0b89b440000, 0x2a35aa020b89b440000, 0x1a2d90808b89b440000, 0x6345a2088b89b440000, 0x1a05908a8b89b440000, 0x534606408b89b440000, 0x2980aa910b89b440000, 0x236e28510b89b440000, 0x2b6e8a100b89b440000, 0x440556034b89b440000, 0x237006a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 273], checked_leaf (checkRow_sound (codes := [0x1941c2a80b89b440000, 0x1da835580b89b440000, 0x1a2d32008b89b440000, 0x52052688a389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 274], checked_leaf (checkRow_sound (codes := [0x29b588d00b89b440000, 0x2badc8180b89b440000, 0x297589d00989b440000, 0x522d22088b89b440000, 0x520536088b89b440000, 0x538522408b89b440000, 0x582ed4a80b89b440000, 0x5945d5a10989b440000, 0x2305362a0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 276], checked_leaf (checkRow_sound (codes := [0x19ae74280989b440000, 0x16eeb4280989b440000, 0x161dca880989b440000, 0x1a25a9880989b440000, 0x161d96008989b440000, 0x161da2088989b440000, 0x1b450e088989b440000, 0x282d08194b89b440000, 0x1805c98b0989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 289], checked_leaf (checkRow_sound (codes := [0x194ed4281989b440000, 0x29ae85501989b440000, 0x1829d10a1989b440000, 0x1a2d3080a389b440000, 0x1b41a2089989b440000, 0x538520c0a389b440000, 0x2c25a5422b89b440000, 0x5945c6a11989b440000, 0x1801b90b1989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 296], checked_leaf (checkRow_sound (codes := [0x180e06a82b89b440000, 0x166ccb501989b440000, 0x26352a881989b440000, 0x276c2b501989b440000, 0x160d8b0a1989b440000, 0x1829b480a389b440000, 0x4231068aa389b440000, 0x438106d0a389b440000, 0x2c2d2ac22389b440000, 0x2945b0a22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 304], checked_leaf (checkRow_sound (codes := [0x29b5281a2389b440000, 0x26f5284a2189b440000, 0x26e9ab022589b440000, 0x1971b480a389b440000, 0x59a8063aa189b440000, 0x454ac31a2389b440000, 0x454143522389b440000, 0x45a854d22389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 321], checked_leaf (checkRow_sound (codes := [0x29411a981389b440000, 0x297196901389b440000, 0x2badc4181389b440000, 0x29a995901689b440000, 0x29a830521389b440000, 0x194611e15189b440000, 0x276807581189b440000, 0x296e05d11189b440000, 0x1829c18b1189b440000, 0x2728c0c15189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521, 322], checked_leaf (checkRow_sound (codes := [0x1560c1ca1189b440000, 0x454622e11189b440000, 0x552e21ca1189b440000, 0x1568c1d81189b440000, 0x542bc40b1189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521], checked_children (n := 0) [row48, row49, row50, row51, row52, row53, row54, row55, row56, row57, row58, row59] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 259], checked_leaf (checkRow_sound (codes := [0x1d69ae081189b440000, 0x1829b2861189b440000, 0x1718d50a2189b440000, 0x1941b9d81189b440000, 0x1941b9d81189b440000, 0x1a29b9062189b440000, 0x297505312989b440000, 0x19adc1312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 261], checked_leaf (checkRow_sound (codes := [0x1d0141ca2989b440000, 0x1d01d5462989b440000, 0x1da835382989b440000, 0x1981d5a82989b440000, 0x1981d5a82989b440000, 0x155e28582989b440000, 0x1540323a2989b440000, 0x15683b382989b440000, 0x15283ac62989b440000, 0x17411b212989b440000, 0x19a835312989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 265], checked_leaf (checkRow_sound (codes := [0x1d69ac282189b440000, 0x1da835581989b440000, 0x1a2d32009989b440000, 0x1b05218aa189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 266], checked_leaf (checkRow_sound (codes := [0x16c1d2aa2189b440000, 0x155e28582989b440000, 0x1a2d3180a189b440000, 0x19053406a189b440000, 0x692eb4308989b440000, 0x1829d4262189b440000, 0x297509d10989b440000, 0x262ba2214989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 268], checked_leaf (checkRow_sound (codes := [0x1d6d70280989b440000, 0x182d94260989b440000, 0x1da8a9d80989b440000, 0x1986aea80989b440000, 0x1986aea80989b440000, 0x155e42d80989b440000, 0x1a2d91808989b440000, 0x1b050e0a8989b440000, 0x1905a2068989b440000, 0x1a2dc8460989b440000, 0x1a2da9880989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 274], checked_leaf (checkRow_sound (codes := [0x1829b4262189b440000, 0x1825298a2189b440000, 0x1798b82a2189b440000, 0x1981ceaa2189b440000, 0x6598a8ea2189b440000, 0x1d6831d0a189b440000, 0x182d3406a189b440000, 0x682cb4b0a189b440000, 0x1970a1aa2189b440000, 0x274314aa2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 276], checked_leaf (checkRow_sound (codes := [0x1d4d70282989b440000, 0x180d94262989b440000, 0x1821898a2989b440000, 0x171e0ac16989b440000, 0x16ce90216989b440000, 0x198e8c216989b440000, 0x558640896989b440000, 0x1a299180a989b440000, 0x1b010e0aa989b440000, 0x1901a206a989b440000, 0x692ea0b0a989b440000, 0x1a0dc8462989b440000, 0x297029d12989b440000, 0x1a29a9882989b440000, 0x19ae09d12989b440000, 0x262b10a16989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 289], checked_leaf (checkRow_sound (codes := [0x1d69b0281989b440000, 0x1c26d54a1989b440000, 0x1981d6a81989b440000, 0x1981d6a81989b440000, 0x1a2d3180a189b440000, 0x1b05220a9989b440000, 0x692eb4109989b440000, 0x297505511989b440000, 0x1a2d35081989b440000, 0x19adc1511989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 296], checked_leaf (checkRow_sound (codes := [0x174dd0281989b440000, 0x1781ab581989b440000, 0x1706a84a1989b440000, 0x180dcea82989b440000, 0x157142d81989b440000, 0x162992809989b440000, 0x662db0c09989b440000, 0x27682b511989b440000, 0x1629aa881989b440000, 0x262d10a15989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 304], checked_leaf (checkRow_sound (codes := [0x198eb4262189b440000, 0x16e9ca0a2189b440000, 0x16c6a84a2189b440000, 0x158a0eca2189b440000, 0x14e9426a2189b440000, 0x1d41ae50a189b440000, 0x1829a206a189b440000, 0x6975a0b0a189b440000, 0x1582a1ca2189b440000, 0x2618d4aa2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 321], checked_leaf (checkRow_sound (codes := [0x1d6970581189b440000, 0x1d01d6c61189b440000, 0x1da835d81189b440000, 0x1718d44a1189b440000, 0x1a29b8461189b440000, 0x297505d11189b440000, 0x1a2d35881189b440000, 0x19adc1d11189b440000, 0x262ba2115189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529, 322], checked_leaf (checkRow_sound (codes := [0x1531aec01189b440000, 0x15310eca1189b440000, 0x155e22d81189b440000, 0x1429b4461189b440000, 0x55a535c01189b440000, 0x142d35881189b440000, 0x15b515e11189b440000, 0x55b3a0d11189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529], checked_children (n := 0) [row35, row36, row37, row38, row39, row40, row41, row42, row43, row44, row45, row46] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 259], checked_leaf (checkRow_sound (codes := [0x1d69a6081389b440000, 0x2c29994a0b89b440000, 0x2c26a5522389b440000, 0x4b05c61a1389b440000, 0x6b45a6181389b440000, 0x6965a2121389b440000, 0x2829b16a0b89b440000, 0x1c26b9522389b440000, 0x5945c6911389b440000, 0x5985c6831389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 261], checked_leaf (checkRow_sound (codes := [0x6385d6280b89b440006, 0x1c36b14a0b89b440000, 0x4b05c62a0b89b440000, 0x6b45a6280b89b440000, 0x5560a8180b89b440000, 0x4b7507408b89b440000, 0x542d06680b89b440000, 0x157508680b89b440000, 0x19ad19610b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 265], checked_leaf (checkRow_sound (codes := [0x1d69a4282389b440000, 0x2c29991a2389b440000, 0x2a2d31022389b440000, 0x1a353480a389b440000, 0x1b41a2088b89b440000, 0x430620d0a389b440000, 0x2c26a5422b89b440000, 0x5945c6a10b89b440000, 0x1801b90b0b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 266], checked_leaf (checkRow_sound (codes := [0x4b05d0aa0b89b440000, 0x6965a2220b89b440000, 0x5560a8180b89b440000, 0x18352680a389b440000, 0x530620d0a389b440000, 0x5905a082a389b440000, 0x2a35aa620b89b440000, 0x1c2dd6222389b440000, 0x190518236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 268], checked_leaf (checkRow_sound (codes := [0x1d6d30280b89b440000, 0x53ac36200b89b440000, 0x2a2d8a020b89b440000, 0x1986a6a80b89b440000, 0x634532a80b89b440000, 0x632d062a0b89b440000, 0x552842520b89b440000, 0x1a35a6008b89b440000, 0x1bad86008b89b440000, 0x53b584408b89b440000, 0x2bad0a110b89b440000, 0x1a2da8880b89b440000, 0x2b6e8a100b89b440000, 0x2b2dca020b89b440000, 0x2305a0a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 273], checked_leaf (checkRow_sound (codes := [0x1d69b0280b89b440000, 0x5c2d86a22389b440000, 0x4b05c4aa2389b440000, 0x6b45a4a82389b440000, 0x1a3536008b89b440000, 0x1b41a088a389b440000, 0x6b8500c2a389b440000, 0x1c2dd2a22389b440000, 0x2a21b5022389b440000, 0x2b40a5032389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 274], checked_leaf (checkRow_sound (codes := [0x22298a6a0b89b440000, 0x2c26aac20b89b440000, 0x6b45b0a80b89b440000, 0x6965a0a22389b440000, 0x6a06b0888b89b440000, 0x430622c08b89b440000, 0x5905a2028b89b440000, 0x5945d4a10b89b440000, 0x2b40aa030b89b440000, 0x230534280b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 276], checked_leaf (checkRow_sound (codes := [0x1d2d842a0b89b440000, 0x1a25a8880b89b440000, 0x29a5881a0b89b440000, 0x433532a00b89b440000, 0x557212980b89b440000, 0x536640d80b89b440000, 0x1a25d0808b89b440000, 0x1b4510888b89b440000, 0x43aca0c08b89b440000, 0x2b60ca114b89b440000, 0x2a25aa020b89b440000, 0x1805c88b0b89b440000, 0x2a28aa110b89b440000, 0x222c14a10b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 296], checked_leaf (checkRow_sound (codes := [0x1c6d842a2389b440000, 0x1c35cac22389b440000, 0x2829aa822389b440000, 0x4c2d36222389b440000, 0x4bad30a02389b440000, 0x696d10a22389b440000, 0x554540982389b440000, 0x4bb53010a389b440000, 0x69460690a389b440000, 0x596e1090a389b440000, 0x2bad28422389b440000, 0x2b6e28c02389b440000, 0x2a0daa022389b440000, 0x2945a2222389b440000, 0x457642d06389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 304], checked_leaf (checkRow_sound (codes := [0x438d36202389b440000, 0x2ba9aa022389b440000, 0x69ad34222389b440000, 0x158a06ca2389b440000, 0x634d062a2389b440000, 0x554142522389b440000, 0x1b69c600a389b440000, 0x42290740a389b440000, 0x582d0602a389b440000, 0x454ac21a2389b440000, 0x454142522389b440000, 0x554222c22389b440000, 0x2229a0a82389b440000, 0x1828c2236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 321], checked_leaf (checkRow_sound (codes := [0x2d71b0181389b440000, 0x2c299a1a1389b440000, 0x2a2d32021389b440000, 0x2c26a6c21389b440000, 0x2d7006531389b440000, 0x297504d11389b440000, 0x297100531389b440000, 0x2829181b1389b440000, 0x296820531389b440000, 0x2a2916111389b440000, 0x282c02c35389b440000, 0x222c22911389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545, 322], checked_leaf (checkRow_sound (codes := [0x650538ca1389b440000, 0x6581b2981389b440000, 0x65a5a0c21389b440000, 0x5560a0981389b440000, 0x457022521389b440000, 0x1566c2c21389b440000, 0x456102521389b440000, 0x55a9821a1389b440000, 0x452822521389b440000, 0x552822c21389b440000, 0x152e02885389b440000, 0x142cb4031389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545], checked_children (n := 0) [row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 259], checked_leaf (checkRow_sound (codes := [0x162e16181389b440000, 0x278caa500b89b440000, 0x278caac00b89b440000, 0x270528522389b440000, 0x662d3a981389b440000, 0x662d06181389b440000, 0x676d10c21389b440000, 0x260d8a6a0b89b440000, 0x1635cb522389b440000, 0x260507236389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 261], checked_leaf (checkRow_sound (codes := [0x162e16280b89b440000, 0x562c3a2a0b89b440000, 0x2735284a0b89b440000, 0x1785884a0b89b440000, 0x662d3aa80b89b440000, 0x662d06280b89b440000, 0x558547580b89b440000, 0x558540d80b89b440000, 0x576834488b89b440000, 0x6768b0c08b89b440000, 0x156842e80b89b440000, 0x276814a80b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 273], checked_leaf (checkRow_sound (codes := [0x174dd0280b89b440000, 0x1631aa880b89b440000, 0x574434222389b440000, 0x462e38aa2389b440000, 0x157142d80b89b440000, 0x1629b6008b89b440000, 0x67408682a389b440000, 0x162d9aa22389b440000, 0x260daa822389b440000, 0x2740a6222389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 274], checked_leaf (checkRow_sound (codes := [0x27ac50d00b89b440000, 0x263554880b89b440000, 0x276c58d00b89b440000, 0x270542c20b89b440000, 0x662d10a80b89b440000, 0x658656980b89b440000, 0x676d06222389b440000, 0x522912888b89b440000, 0x430116c08b89b440000, 0x574612028b89b440000, 0x2605d1030b89b440000, 0x2605a1194b89b440000, 0x2706b11a0b89b440000, 0x2740b1420b89b440000, 0x2301a1580b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 276], checked_leaf (checkRow_sound (codes := [0x1775a4280b89b440000, 0x162e54880b89b440000, 0x162e54880b89b440000, 0x27ac501a0b89b440000, 0x5594d2900b89b440000, 0x659512980b89b440000, 0x537207580b89b440000, 0x537207580b89b440000, 0x162cb0808b89b440000, 0x162d10888b89b440000, 0x622ca6c08b89b440000, 0x27465a910b89b440000, 0x262d56020b89b440000, 0x2746b1110b89b440000, 0x262dc1030b89b440000, 0x2228c5510b89b440000, 0x2228c5510b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552, 321], checked_leaf (checkRow_sound (codes := [0x266eb0181389b440000, 0x278cb2901389b440000, 0x263534881389b440000, 0x278cb6101389b440000, 0x262996021389b440000, 0x270522c21389b440000, 0x274022531389b440000, 0x276838d11389b440000, 0x274818531389b440000, 0x2748ba111389b440000, 0x274816521389b440000, 0x262e14831389b440000, 0x262e14911389b440000, 0x262816435389b440000, 0x262d16405389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552], checked_children (n := 0) [row15, row16, row17, row18, row19, row20] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 265], checked_leaf (checkRow_sound (codes := [0x29b4281a1ca9b440000, 0x438d39a024a9b440000, 0x26c1a8422ca9b440000, 0x1d01b4c09ca9b440000, 0x582e06308ca9b440000, 0x1532a2c21ca9b440000, 0x450142c21ca9b440000, 0x282c94a21ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 266], checked_leaf (checkRow_sound (codes := [0x14f140ca24a9b440000, 0x696415a20ca9b440000, 0x554141c224a9b440000, 0x520106c6a4a9b440000, 0x6381a5d0a4a9b440000, 0x692e15908ca9b440000, 0x220e0550e4a9b440000, 0x55814042e4a9b440000, 0x282c95320ca9b440000, 0x5418465224a9b440000, 0x261881586ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 273], checked_leaf (checkRow_sound (codes := [0x1a08a2270ca9b440000, 0x1b41a9c10ca9b440000, 0x16c6b8280ca9b440000, 0x1a0cce2a0ca9b440000, 0x44c658ca0ca9b440000, 0x1d01b5c08ca9b440000, 0x1a0116468ca9b440000, 0x4a2814b88ca9b440000, 0x1b84a1a80ca9b440000, 0x261894a80ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 274], checked_leaf (checkRow_sound (codes := [0x4c2594a60ca9b440000, 0x234155c10ca9b440000, 0x438dce200ca9b440000, 0x46c582a20ca9b440000, 0x682474aa0ca9b440000, 0x44c656910ca9b440000, 0x4208d5a10ca9b440000, 0x4d0674c08ca9b440000, 0x6381b2c08ca9b440000, 0x582e11908ca9b440000, 0x4718a0528ca9b440000, 0x230e55c00ca9b440000, 0x55020ec20ca9b440000, 0x2308d540cca9b440000, 0x279c81114ca9b440000, 0x261895520ca9b440000, 0x238115380ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 276], checked_leaf (checkRow_sound (codes := [0x2bb542160ca9b440000, 0x16f640ca0ca9b440000, 0x16f640ca0ca9b440000, 0x2b754c180ca9b440000, 0x4590761a0ca9b440000, 0x42f2074a0ca9b440000, 0x437205ca0ca9b440000, 0x1b3560c08ca9b440000, 0x422506868ca9b440000, 0x433505d08ca9b440000, 0x19a44c8a0ca9b440000, 0x45960e980ca9b440000, 0x2384a540cca9b440000, 0x221cc5580ca9b440000, 0x2384a5380ca9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560, 321], checked_leaf (checkRow_sound (codes := [0x2c2534c614a9b440000, 0x29b4219a14a9b440000, 0x2ba52cc014a9b440000, 0x26c1a2c214a9b440000, 0x26c522c214a9b440000, 0x298cb59014a9b440000, 0x2d8195c214a9b440000, 0x29b42c5214a9b440000, 0x2308c6c0d4a9b440000, 0x2a0182c2d4a9b440000, 0x282c94b214a9b440000, 0x261886d214a9b440000, 0x238114b814a9b440000, 0x261882d854a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560], checked_children (n := 0) [row8, row9, row10, row11, row12, row13] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580], checked_children (n := 1) [row7, row14, row21, row34, row47, row60, row73, row92, row109, row115, row130, row143, row153, row162, row170, row176, row181, row184, row186] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 2) [row6, row187, row326] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 3) [row4, row5, row413, row414, row415, row416, row417, row418, row419, row420, row421] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 5 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 4) [row3, row422] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 6 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 5) [row2, row425, row479, row517] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 7 := by
  refine ⟨[3968, 2144], checked_children (n := 6) [row1, row520, row556] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthNine

open OMA.Erdos19Branch2144LengthNine

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand ((root ++ tail).drop 2) = true := by
    change inBand tail = true
    exact decide_eq_true ⟨hp.2, hp.1.2.2⟩
  exact route (m := 7) (pre := root) hs hm rfl (by decide) hp.1.2.1 hsorted hp.1.1 hband row0.property
