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

private def inBand (k : Nat) : Bool := decide (142405282185776 < k ∧ k ≤ 142405282202184)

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
private def row427 : Checked 4 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 5 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 4) [row427] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 3) [row424, row425] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 3) [row420, row421, row422] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 3) [row418] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 3) [row413, row414, row415, row416] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 5 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 4) [row412, row417, row419, row423] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 3) [row410] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 3) [row400, row401, row402, row403, row404, row405, row406, row407, row408] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265, 131], checked_leaf (checkRow_sound (codes := [0xf5330b03293440000, 0xe6b0ca03293440000, 0x166330b03293440000, 0x118930a43293440000, 0x1ac05c045693440000, 0x13574d803293440000, 0x101cc5901693440000, 0x1a5665803293440000, 0x23b05843293440000, 0x120343ac4293440000, 0x164058a44693440000, 0x25931045693440000, 0x14474cb03293440000, 0x158904a43293440000, 0x158d4cb03293440000, 0x2c03565c293440000, 0x16c018c65693440000, 0x2c8e8a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265, 133], checked_leaf (checkRow_sound (codes := [0x14bb35103293440000, 0x12e8cca03293440000, 0x21b350c3293440000, 0x12e2e4a03293440000, 0x23b35043293440000, 0x13570ca03293440000, 0x19d831a43893440000, 0x14590cac3293440000, 0x158904a43293440000, 0x170accb03293440000, 0x2c03585b293440000, 0x2ca08b1b293440000, 0x2e818a63293440000, 0x2b988a23293440000, 0x2c858a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 265], checked_children (n := 0) [row390, row391] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 131], checked_leaf (checkRow_sound (codes := [0xcd985701c93440000, 0x10dd25601693440000, 0x108ae0ac1893440000, 0x160985701693440000, 0x11d120a43293440000, 0xe1d75604293440000, 0xe0c0d303893440000, 0x134ae9604293440000, 0x34760843293440000, 0x104af1744293440000, 0x1816c5b01893440000, 0x1a4b432c4293440000, 0x1a0761b03293440000, 0x26ae90c4293440000, 0x12872c043293440000, 0x1609752c4293440000, 0x170921645693440000, 0x160b8c845693440000, 0x12c00635c293440000, 0x12c14305c293440000, 0x128943a44693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 133], checked_leaf (checkRow_sound (codes := [0x1739ab101293440000, 0xf6b25601293440000, 0x252e50c1893440000, 0x1a42e5601a93440000, 0x239ab101293440000, 0x1a4765601293440000, 0x125cdca01293440000, 0xe0c0d701893440000, 0x2cac88c1893440000, 0x17471ca01293440000, 0x164143701293440000, 0x12c0c58c1293440000, 0x170921a43693440000, 0x12c006959293440000, 0x2ca2b119293440000, 0x1288c5819293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 134], checked_leaf (checkRow_sound (codes := [0x10dd2b204693440000, 0x253290c3893440000, 0x1a590d601693440000, 0x23b2b044293440000, 0x1a4b1d203293440000, 0x120b8b941693440000, 0xe0a09b03893440000, 0x1a4161741693440000, 0x1a4b43843293440000, 0x1a4145701693440000, 0x106b8bb03293440000, 0x101ac3b04293440000, 0x1a4b418c3293440000, 0x160941703293440000, 0x1a036bd03293440000, 0x26b488c3293440000, 0x130b58843293440000, 0x1709a1ac1893440000, 0x160b8ca44693440000, 0x12c14085b293440000, 0x2ca2831b293440000, 0x2e828663293440000, 0x1a8808a65693440000, 0x16c800665693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 137], checked_leaf (checkRow_sound (codes := [0x14d9ab101693440000, 0xe6a65601893440000, 0x12e325601693440000, 0x239ab041a93440000, 0x23b25043293440000, 0x135665601893440000, 0x11d0650c1893440000, 0x106af1b03293440000, 0x1816c5305893440000, 0x160943303293440000, 0x160ae1b03293440000, 0x1a035eb03293440000, 0x1640c5843293440000, 0x19d8052c4293440000, 0x170923a41693440000, 0x170d21941693440000, 0x2e806363293440000, 0x2c82306b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266, 261], checked_leaf (checkRow_sound (codes := [0x15ab973101a93440000, 0x34e6365601893440001, 0x64252e50c1893440000, 0x55ac2e5601893440000, 0x14258f5101693440000, 0x15a5725601a93440000, 0x1565cdca01893440000, 0x64e0c0d701893440000, 0x542cac88c1893440000, 0x1574b1ca01693440000, 0x1424d68701693440000, 0x45350c1ac4293440000, 0x5570921c45693440000, 0x352cd4181d293440000, 0x536c20311d293440000, 0x352898182b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 266], checked_children (n := 0) [row384, row385, row386, row387, row388] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 131], checked_leaf (checkRow_sound (codes := [0x166765601293440000, 0xe6d60701293440000, 0x1a09656c1293440000, 0x174721605293440000, 0x34b08843693440000, 0x134ae5601293440000, 0x141635701893440000, 0x1668e1605293440000, 0x269438c1293440000, 0x25625701293440000, 0x258ec0c1293440000, 0x12832c043693440000, 0x1458616c5893440000, 0x160a21a43693440000, 0x12c174619293440000, 0x1ac8c4741293440000, 0x1acb04a19293440000, 0x2cba0159293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 137], checked_leaf (checkRow_sound (codes := [0x134ae5203293440000, 0x141635303893440000, 0x1668e1a03293440000, 0x25943303293440000, 0x25625303293440000, 0x25ac4843293440000, 0x1ad303a44693440000, 0x19d9452c4293440000, 0x144a65701693440000, 0x160a25641693440000, 0x1608c8941693440000, 0x16c1a5223293440000, 0x1ac8c4343293440000, 0x16c0c4a43293440000, 0x16c104343293440000, 0x168981a23293440000, 0x2e843163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 138], checked_leaf (checkRow_sound (codes := [0x166b2b203293440000, 0xe6d43304293440000, 0x2cb81703293440000, 0x17470ba04293440000, 0x34b04641693440000, 0x2cac4644293440000, 0x19cb442c4293440000, 0x105cf5303293440000, 0x18162d304693440000, 0x1a581c2c5293440000, 0x160829b03293440000, 0x160cf5303293440000, 0x120b63a43293440000, 0x257602c4293440000, 0x128960641693440000, 0x1589290c4293440000, 0x170b0d644693440000, 0x1708cc344693440000, 0x1aca2b223293440000, 0x2cb00363293440000, 0x2cb40663293440000, 0x16c020363293440000, 0x12880c62b293440000, 0x1a8840d63293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268, 259], checked_leaf (checkRow_sound (codes := [0x1526769604293440000, 0x62e6a60b03293440000, 0x1426a296c4293440000, 0x15a4769604293440000, 0x3424d48644693440000, 0x1534ae9604293440000, 0x4541635701893440000, 0x15a4ae9604293440000, 0x1424d432c4293440000, 0x1423a21b03293440000, 0x1425ae90c4293440000, 0x352836b044693440000, 0x65458616c5893440000, 0x4560621c45693440000, 0x152c18c61d293440000, 0x432c386943293440000, 0x152cb81a1c293440000, 0x422ca70163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 268], checked_children (n := 0) [row379, row380, row381, row382] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 131], checked_leaf (checkRow_sound (codes := [0x10e785941693440000, 0x18d785901693440000, 0x1a8784b01693440000, 0x1660eeb01693440000, 0x16e31d801693440000, 0x1a9c1d901693440000, 0x13535d801693440000, 0x2d32b101693440000, 0x1353458c1693440000, 0x1462ed901693440000, 0x1a972d801693440000, 0x1a835d901693440000, 0x1283458c1693440000, 0x1282ed101693440000, 0x243a50c1693440000, 0x1a42ed801693440000, 0x168384b01693440000, 0x1ac318941693440000, 0x1ae118b01693440000, 0x130b58b01693440000, 0x10582d8c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 133], checked_leaf (checkRow_sound (codes := [0x169774101693440000, 0x297a5101693440000, 0x353ac101693440000, 0x1ac85d801693440000, 0x12d05d101693440000, 0x12cc5d801693440000, 0x25644b01693440000, 0x1a474d801693440000, 0x164141701693440000, 0x1a59458c1693440000, 0x1289a88c1693440000, 0x1ad818b01693440000, 0x168784b01693440000, 0x1660e8b01693440000, 0x1288e8b01693440000, 0x1859658c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 134], checked_leaf (checkRow_sound (codes := [0x1a99a9103693440000, 0x31d4c103693440000, 0x25865043693440000, 0x1a4a65203693440000, 0x161120a43693440000, 0x120a71943693440000, 0x1b1a2c303693440000, 0x1a4b41843693440000, 0x164141303693440000, 0x12cce9801693440000, 0x1a4a69803693440000, 0x1a5b83301693440000, 0x160360843693440000, 0x25cf1b01693440000, 0x25975843693440000, 0x2436c043693440000, 0x126769801693440000, 0x166369103693440000, 0x160868843693440000, 0x1289a810b693440000, 0x2c968063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 137], checked_leaf (checkRow_sound (codes := [0x14bb74101693440000, 0x317ac101693440000, 0x2c774041693440000, 0x3531d101693440000, 0x1a98ed801693440000, 0x12d05d101693440000, 0x1a4acd801693440000, 0x1a4a5d801693440000, 0x13581d841693440000, 0x16c383b01693440000, 0x1203458c1693440000, 0x12d0c8b01693440000, 0x243a88c1693440000, 0x12d218b01693440000, 0x12c7a8841693440000, 0x13474d801693440000, 0x1742ed101693440000, 0x120acd101693440000, 0x14480d8c1693440000, 0x1600658c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 138], checked_leaf (checkRow_sound (codes := [0x1ab9a9101693440000, 0x259a9101693440000, 0x258e5041693440000, 0x1a4ae5201693440000, 0x166120a43693440000, 0x126ae9801693440000, 0x1a4769801693440000, 0x1a4b43841693440000, 0x164143301693440000, 0x1acba0843693440000, 0x101bb1b03693440000, 0x120b69843693440000, 0x160d71303693440000, 0x26a69d03693440000, 0x24d75843693440000, 0x2636e303693440000, 0x128945843693440000, 0x2c968063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 140], checked_leaf (checkRow_sound (codes := [0x126369803693440000, 0x1a91ac303693440000, 0x1a4a69803693440000, 0x24d48843693440000, 0x24b48303693440000, 0x1ac02c843693440000, 0x134a69803693440000, 0x1a4369803693440000, 0x26a29843693440000, 0x26b41303693440000, 0x1a0344843693440000, 0x24a71943693440000, 0x2436c043693440000, 0x25375303693440000, 0x125d48843693440000, 0x126a69803693440000, 0x166369103693440000, 0x120a68303693440000, 0x128941b01693440000, 0x128948129693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 145], checked_leaf (checkRow_sound (codes := [0x1a97ac101693440000, 0x353ac101693440000, 0x353a5101693440000, 0x1ac14eb01693440000, 0x1a5a0eb01693440000, 0x120ccd941693440000, 0x1b560cb01693440000, 0x1a474d801693440000, 0x12c02d841693440000, 0x12d0c5301693440000, 0x104ccd941693440000, 0x1a474d801693440000, 0x1b560cb01693440000, 0x120b45841693440000, 0x128ae8301693440000, 0x24ba8841693440000, 0x1a4acd801693440000, 0x2cacd101693440000, 0x128acd101693440000, 0x16e330b01693440000, 0x175108b01693440000, 0x125068b01693440000, 0x170b08b01693440000, 0x128868b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 262], checked_leaf (checkRow_sound (codes := [0x556bb8c101693440000, 0x342598d101693440000, 0x642cae9101693440000, 0x4535ae9801693440000, 0x33ac170b01693440000, 0x352674d801693440000, 0x35b560cb01693440000, 0x6376b03b01693440000, 0x33640c5b01693440000, 0x55a4ae9801693440000, 0x35a474d801693440000, 0x342cae8301693440000, 0x3528ae8301693440000, 0x452d0c1b01693440000, 0x55a4ae9801693440000, 0x342cae9101693440000, 0x3534769801693440000, 0x356c0c1b01693440000, 0x3575101b01693440000, 0x33058c5b01693440000, 0x433016bb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 266], checked_leaf (checkRow_sound (codes := [0x556bba1101693440000, 0x34259a9101693440000, 0x642caec041693440000, 0x55ac8ec201693440000, 0x33a1170b01693440000, 0x552cce9801693440000, 0x35a474d801693440000, 0x65a4b43841693440000, 0x5564143301693440000, 0x352d0c5301693440000, 0x353474d801693440000, 0x35b560cb01693440000, 0x33662c5b01693440000, 0x3528768841693440000, 0x55a4ae9801693440000, 0x3528ae9101693440000, 0x3570b01b01693440000, 0x5370063b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289, 268], checked_leaf (checkRow_sound (codes := [0x65a8aec301693440000, 0x65a0ae5301693440000, 0x4535aec201693440000, 0x642d958301693440000, 0x552d023841693440000, 0x152d02b301693440000, 0x654676c301693440000, 0x15ad8cca01693440000, 0x65a8aec301693440000, 0x6528b5c841693440000, 0x1528b43301693440000, 0x4528768301693440000, 0x142cae9101693440000, 0x1528ae9101693440000, 0x3568c25301693440000, 0x55ac8c4341693440000, 0x452c0c4a41693440000, 0x1525141b01693440000, 0x1528941b01693440000, 0x530580bb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 289], checked_children (n := 0) [row368, row369, row370, row371, row372, row373, row374, row375, row376, row377] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 131], checked_leaf (checkRow_sound (codes := [0x18e965601693440000, 0x14eb28701693440000, 0x165983b01693440000, 0x1a8968701693440000, 0x166360701693440000, 0x1a436c601693440000, 0x35360b01693440000, 0x1ad225701693440000, 0x131b44701693440000, 0x29705b01693440000, 0x25225701693440000, 0x1a822c701693440000, 0x1a822c701693440000, 0x1a5325601693440000, 0x253288c1693440000, 0x16636c601693440000, 0x170225b01693440000, 0x128225701693440000, 0x1449688c1693440000, 0x130b65701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 133], checked_leaf (checkRow_sound (codes := [0x18e965203693440000, 0x21d6e101693440000, 0x1a582e303693440000, 0x174960a43693440000, 0x1a1965043693440000, 0x166360303693440000, 0x2d3a5303693440000, 0x2d860843693440000, 0x2cb21a43693440000, 0x1a0225303693440000, 0x1a5325203693440000, 0x2d320843693440000, 0x1a83a5303693440000, 0x168865843693440000, 0x168821a43693440000, 0x105b20a43693440000, 0x174b20a0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 134], checked_leaf (checkRow_sound (codes := [0x16690ba01693440000, 0x2cb4b101693440000, 0x2d971101693440000, 0x1a4b29601693440000, 0x12d141701693440000, 0x1a6a23b01693440000, 0x2d7a6b01693440000, 0x36b2d701693440000, 0x145621b01693440000, 0x2d701b01693440000, 0x2cac5301693440000, 0x128ac5301693440000, 0x1289458c1693440000, 0x3696d701693440000, 0x168626b01693440000, 0x1b0b2d701693440000, 0x1288eeb01693440000, 0x16012d8c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 137], checked_leaf (checkRow_sound (codes := [0x10eb25203693440000, 0x1a582e303693440000, 0x25325043693440000, 0x166b20a43693440000, 0x1a5965043693440000, 0x131b44303693440000, 0x25225303693440000, 0x25a44843693440000, 0x26325343693440000, 0x160225303693440000, 0x1a8365303693440000, 0x1a8b20843693440000, 0x174b20a0b693440000, 0x1351a0b0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 138], checked_leaf (checkRow_sound (codes := [0x12e919a01693440000, 0x3594b101693440000, 0x2592b041693440000, 0x1a4b2b201693440000, 0x12d141701693440000, 0x16e621b01693440000, 0x1a4b4b801693440000, 0x24745841693440000, 0x24ac5301693440000, 0x1a50ed301693440000, 0x101a23b01693440000, 0x1ad621b01693440000, 0x160b0bb01693440000, 0x1a832d701693440000, 0x1a5119b01693440000, 0x243458c1693440000, 0x1a036d701693440000, 0x126b4b801693440000, 0x12062d841693440000, 0x160ced301693440000, 0x120ac5301693440000, 0x1449418c1693440000, 0x1600658c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 140], checked_leaf (checkRow_sound (codes := [0x166b03301693440000, 0x2dd2b301693440000, 0x2c844a43693440000, 0x2d904641693440000, 0x2d9a4a43693440000, 0x105163301693440000, 0x2e82d301693440000, 0x2512b301693440000, 0x25a24641693440000, 0x2532ca43693440000, 0x1a012b301693440000, 0x2d304644693440000, 0x1a8b04644693440000, 0x1a8d2b301693440000, 0x128064a43693440000, 0x16892c641693440000, 0x1a8824a43693440000, 0x105b05644693440000, 0x144b0414b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 145], checked_leaf (checkRow_sound (codes := [0x3532b101693440000, 0x31d63101693440000, 0x12d068701693440000, 0x12d068701693440000, 0x24c6b941693440000, 0x2596b841693440000, 0x1a50e9b01693440000, 0x2d701b01693440000, 0x25223b01693440000, 0x120a2b841693440000, 0x128ac1b01693440000, 0x120c6b941693440000, 0x16082b841693440000, 0x120ac1b01693440000, 0x1448688c1693440000, 0x105868701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 146], checked_leaf (checkRow_sound (codes := [0x12e90ba01693440000, 0x2d971101693440000, 0x2cb71101693440000, 0x12eb70301693440000, 0x166b70301693440000, 0x165701b01693440000, 0x2d306b01693440000, 0x2eba1b01693440000, 0x25c6eb01693440000, 0x12d621b01693440000, 0x2d226b01693440000, 0x35ba1b01693440000, 0x3586eb01693440000, 0x1a4b4b801693440000, 0x24b45841693440000, 0x2cac5301693440000, 0x128ac5301693440000, 0x165386b01693440000, 0x1a8ba1b01693440000, 0x12506eb01693440000, 0x185ba1b01693440000, 0x12886eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 161], checked_leaf (checkRow_sound (codes := [0x185173224693440000, 0x144203a64693440000, 0x170145664693440000, 0x29805664693440000, 0x180945664693440000, 0x2d3ab304693440000, 0x2c708a44693440000, 0x2d860644693440000, 0x2cb0ba44693440000, 0x2d8f4a44693440000, 0x2522b304693440000, 0x25a44644693440000, 0x2632b344693440000, 0x252e5a44693440000, 0x25a052e4693440000, 0x25a05664693440000, 0x25b03a0c693440000, 0x160ae014c693440000, 0x170a0570c693440000, 0x1688250cc693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 261], checked_leaf (checkRow_sound (codes := [0x352e323a01693440001, 0x4421d6e101693440000, 0x5429d2b101693440000, 0x45a4365601693440000, 0x652e36e101693440000, 0x6565660b01693440000, 0x552c675801693440000, 0x5424ac8b01693440000, 0x642ea74b01693440000, 0x15a0a23b01693440000, 0x55a4a6b801693440000, 0x542cac8b01693440000, 0x552c675801693440000, 0x6560ccdb01693440000, 0x15a8a34b01693440000, 0x15058f0b01693440000, 0x1528165701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 265], checked_leaf (checkRow_sound (codes := [0x5566863a01693440001, 0x44259ab041693440000, 0x4426a6e101693440000, 0x45a4a65601693440000, 0x656636e101693440000, 0x6545621b01693440000, 0x542c635841693440000, 0x542cac1b01693440000, 0x1568234b01693440000, 0x5530a2b841693440000, 0x55a4a6b801693440000, 0x5528ac8b01693440000, 0x6585a74b01693440000, 0x157006c701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 268], checked_leaf (checkRow_sound (codes := [0x6566b03301693440000, 0x642c933341693440000, 0x6435b05301693440000, 0x542d904641693440000, 0x15a6a2d301693440000, 0x6505163301693440000, 0x642e82d301693440000, 0x542512b301693440000, 0x5425a24641693440000, 0x15a882d301693440000, 0x55a8163301693440000, 0x522ca45701693440000, 0x5328a45701693440000, 0x6528933341693440000, 0x657012d301693440000, 0x656892c641693440000, 0x1520a2d301693440000, 0x1505941701693440000, 0x632886eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290, 273], checked_leaf (checkRow_sound (codes := [0x643532b101693440000, 0x5431d63101693440000, 0x552d068701693440000, 0x552d068701693440000, 0x6424c6b941693440000, 0x642596b841693440000, 0x65a50e9b01693440000, 0x642d701b01693440000, 0x1425223b01693440000, 0x5520a2b841693440000, 0x5528ac1b01693440000, 0x6520c6b941693440000, 0x556082b841693440000, 0x5520ac1b01693440000, 0x55448688c1693440000, 0x1505868701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 290], checked_children (n := 0) [row354, row355, row356, row357, row358, row359, row360, row361, row362, row363, row364, row365, row366] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 131], checked_leaf (checkRow_sound (codes := [0x1a9981b03693440000, 0x135861a03693440000, 0x104981a43693440000, 0x128320a43693440000, 0x1a5861605693440000, 0x14606c303693440000, 0x1a1b21a03693440000, 0x17410d843693440000, 0x160121a43693440000, 0x1a5865203693440000, 0x1b5161303693440000, 0x2ca25243693440000, 0x2ea65303693440000, 0x10532c043693440000, 0x25d0d043693440000, 0x1a586c203693440000, 0x144821a43693440000, 0x146a61b03693440000, 0x2c868843693440000, 0x105b20a43693440000, 0x105a20b0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 133], checked_leaf (checkRow_sound (codes := [0x1a99a9103693440000, 0x135861605693440000, 0x131b25203693440000, 0x259a9043693440000, 0x1a4a65203693440000, 0x108b25043693440000, 0x1a5861a03693440000, 0x14606c701693440000, 0x34b48303693440000, 0x175061b03693440000, 0x2c360843693440000, 0x160121a43693440000, 0x104d08a43693440000, 0x129104a43693440000, 0x144821a43693440000, 0x1ac861a03693440000, 0x29960843693440000, 0x135125243693440000, 0x105065303693440000, 0x105960a43693440000, 0x105160b0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 134], checked_leaf (checkRow_sound (codes := [0x13590d601693440000, 0x131b29604693440000, 0x128305644693440000, 0x1a4b29601693440000, 0x108b28644693440000, 0x1a590ba01693440000, 0x18106d704693440000, 0x1b5829701693440000, 0x1b5a0c644693440000, 0x16822c644693440000, 0x1a5929601693440000, 0x1b5161701693440000, 0x24a45303693440000, 0x24344a43693440000, 0x29964a43693440000, 0x105360644693440000, 0x1a5961601693440000, 0x129025644693440000, 0x145a44644693440000, 0x1a91ac644693440000, 0x14590ca43693440000, 0x105064a43693440000, 0x14590414b693440000, 0x17090414b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 137], checked_leaf (checkRow_sound (codes := [0x1a99ab101693440000, 0x135865601693440000, 0x131b25601693440000, 0x259ab041693440000, 0x160a68701693440000, 0x1a4a65601693440000, 0x1283250c1693440000, 0x1b586c601693440000, 0x1b5161701693440000, 0x24a43b01693440000, 0x2c82c641693440000, 0x1b182bb01693440000, 0x1ad06c701693440000, 0x128a45701693440000, 0x299a8701693440000, 0x1611058c1693440000, 0x144825641693440000, 0x146a65701693440000, 0x1459088c1693440000, 0x144b2c641693440000, 0x170a63b01693440000, 0x170c6c701693440000, 0x105065701693440000, 0x1b036c701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 138], checked_leaf (checkRow_sound (codes := [0x1b5961601693440000, 0x13594c601693440000, 0x128944641693440000, 0x164774201693440000, 0x1641418c1693440000, 0x1a5731a01693440000, 0x185161701693440000, 0x34b41701693440000, 0x35b29701693440000, 0x17412c641693440000, 0x1a881d301693440000, 0x1688242c1693440000, 0x1b594c601693440000, 0x18cc2d701693440000, 0x1b5819b01693440000, 0x1b514c701693440000, 0x17181eb01693440000, 0x105960641693440000, 0x1a6b61601693440000, 0x104b610c1693440000, 0x185b61701693440000, 0x181d2d701693440000, 0x21b658c1693440000, 0x170b4c701693440000, 0x144b1d841693440000, 0x1b0b1d301693440000, 0x1b5829701693440000, 0x1a831eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 140], checked_leaf (checkRow_sound (codes := [0x1a4b2b201693440000, 0x136b03301693440000, 0x2c345701693440000, 0x2eb2b301693440000, 0x2c345701693440000, 0x2cb04641693440000, 0x1aca242c1693440000, 0x170b4c701693440000, 0x12d225701693440000, 0x24a19b01693440000, 0x1b0b4c701693440000, 0x2c81d841693440000, 0x1ac15d301693440000, 0x1057a8301693440000, 0x174a29701693440000, 0x104b610c1693440000, 0x185163301693440000, 0x25a45701693440000, 0x2586d8c1693440000, 0x170b4c701693440000, 0x14531eb01693440000, 0x104b41701693440000, 0x10405eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 145], checked_leaf (checkRow_sound (codes := [0x169ba3101693440000, 0x13532c601693440000, 0x29d2b101693440000, 0x12d068701693440000, 0x1640688c1693440000, 0x1a5863a01693440000, 0x34b48701693440000, 0x1a1b25601693440000, 0x160125641693440000, 0x1688218c1693440000, 0x17116c701693440000, 0x24343b01693440000, 0x1ae06c701693440000, 0x12e16c641693440000, 0x1ac22bb01693440000, 0x25d28641693440000, 0x1a586c601693440000, 0x165045701693440000, 0x104a6c0c1693440000, 0x170a6c701693440000, 0x14412c641693440000, 0x1b0b0bb01693440000, 0x1b5845701693440000, 0x104368701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 146], checked_leaf (checkRow_sound (codes := [0x134b29601693440000, 0x1a4b29601693440000, 0x174b41701693440000, 0x128770301693440000, 0x1289282c1693440000, 0x135b01701693440000, 0x2c345701693440000, 0x29945701693440000, 0x1a8161701693440000, 0x2532d8c1693440000, 0x129a25701693440000, 0x24a1d301693440000, 0x1ad161701693440000, 0x12e21eb01693440000, 0x35b29701693440000, 0x2c944641693440000, 0x25345701693440000, 0x1459042c1693440000, 0x170b1d301693440000, 0x1b0b61701693440000, 0x14411d841693440000, 0x105129701693440000, 0x10421eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 148], checked_leaf (checkRow_sound (codes := [0x1ac735201693440000, 0x1a6b29601693440000, 0x1a6b29601693440000, 0x105928641693440000, 0x1059282c1693440000, 0x175963201693440000, 0x12eb03301693440000, 0x1b406d701693440000, 0x1b406d701693440000, 0x1a8b63301693440000, 0x2c94d8c1693440000, 0x135961601693440000, 0x12ea21701693440000, 0x1b415d301693440000, 0x1b415d301693440000, 0x1a8b61701693440000, 0x2c95d841693440000, 0x1647ac201693440000, 0x12882c641693440000, 0x16082c2c1693440000, 0x2eb2b301693440000, 0x18581d301693440000, 0x2cb04641693440000, 0x144b042c1693440000, 0x1b0b61701693440000, 0x1a885eb01693440000, 0x1b0b61701693440000, 0x1a885eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 161], checked_leaf (checkRow_sound (codes := [0x18dc68624693440000, 0x1ae14e624693440000, 0x2c205664693440000, 0x146145664693440000, 0xd805664693440000, 0xd8052e4693440000, 0x1a584ba04693440000, 0x1a1b0d604693440000, 0x17410d644693440000, 0x2c360644693440000, 0x16010d644693440000, 0x1688212c4693440000, 0x1a5869604693440000, 0x2ca29644693440000, 0x24343a44693440000, 0x2ea69704693440000, 0x29963a44693440000, 0x105328644693440000, 0x25c68644693440000, 0x1a5869604693440000, 0x129105644693440000, 0x104a690c4693440000, 0x25a05664693440000, 0x25145664693440000, 0x25b0560c693440000, 0x16502314c693440000, 0x2594560c693440000, 0x1b414314c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 162], checked_leaf (checkRow_sound (codes := [0x13530d604693440000, 0x141b44644693440000, 0x166b44644693440000, 0x148b44644693440000, 0x1603418c4693440000, 0x166341624693440000, 0x16e20ba24693440000, 0x170068664693440000, 0x16c340664693440000, 0x14400d664693440000, 0x16c0082e4693440000, 0x1b5a09624693440000, 0x14620d624693440000, 0x170218a64693440000, 0x14600d664693440000, 0x176008364693440000, 0x10514c644693440000, 0x1ac30ba04693440000, 0x2c344644693440000, 0x29944644693440000, 0x1458442c4693440000, 0x146341704693440000, 0x144b44644693440000, 0x14414474c693440000, 0x14581c14c693440000, 0x17590560c693440000, 0x14615d10c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 259], checked_leaf (checkRow_sound (codes := [0x3475b84701693440000, 0x4474aecc01693440001, 0x3545b84701693440000, 0x65a88f0b01693440000, 0x35a9b2c601693440000, 0x350dd60701693440000, 0x3421d2c741693440000, 0x3429d60b01693440000, 0x35a816c701693440000, 0x45a1af5801693440000, 0x4531d43b01693440000, 0x3429a35901693440000, 0x35711b4b01693440000, 0x4501af5101693440000, 0x35419a8701693440000, 0x55618f5801693440000, 0x3581a2c701693440000, 0x3421d2c741693440000, 0x6581b03b01693440000, 0x3585970b01693440000, 0x3585174b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 261], checked_leaf (checkRow_sound (codes := [0x658db84701693440000, 0x356e32c601693440001, 0x4561aee801693440000, 0x5541b84701693440000, 0x55642ee801693440000, 0x55282ee101693440000, 0x45ac2ecc01693440000, 0x658514c701693440000, 0x342e868b01693440000, 0x643486c741693440000, 0x55a880bb01693440000, 0x55a806c701693440000, 0x1545d60701693440000, 0x15ac0c6b01693440000, 0x1585a2c701693440000, 0x643486c741693440000, 0x3434b48b01693440000, 0x35a8c75901693440000, 0x3545074b01693440000, 0x1504b70b01693440000, 0x1545db4b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 262], checked_leaf (checkRow_sound (codes := [0x353590d601693440001, 0x35a590d601693440000, 0x6560b41701693440000, 0x35a4b29601693440000, 0x352d141701693440000, 0x35a590ba01693440000, 0x43841ad701693440000, 0x35b5829701693440000, 0x63b5165701693440000, 0x33a882d701693440000, 0x55a5929601693440000, 0x656ea21701693440000, 0x35a4c2d301693440000, 0x35b582d301693440000, 0x35b4a2d301693440000, 0x4528a29701693440000, 0x55a5961601693440000, 0x3565029701693440000, 0x6385b05701693440000, 0x3384bad701693440000, 0x35b0b65301693440000, 0x35b0b2d301693440000, 0x3304a2eb01693440000, 0x3305daeb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 273], checked_leaf (checkRow_sound (codes := [0x3569ba3101693440000, 0x353532c601693440000, 0x3429d2b101693440000, 0x352d068701693440000, 0x55640688c1693440000, 0x35a5863a01693440000, 0x3434b48701693440000, 0x15a1b25601693440000, 0x5560125641693440000, 0x55688218c1693440000, 0x157116c701693440000, 0x1424343b01693440000, 0x55ae06c701693440000, 0x452e16c641693440000, 0x15ac22bb01693440000, 0x4425d28641693440000, 0x55a586c601693440000, 0x3565045701693440000, 0x4504a6c0c1693440000, 0x3570a6c701693440000, 0x354412c641693440000, 0x55b0b0bb01693440000, 0x55b5845701693440000, 0x1504368701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 274], checked_leaf (checkRow_sound (codes := [0x3534b29601693440001, 0x35a4b29601693440000, 0x1574b41701693440001, 0x5528770301693440000, 0x55289282c1693440000, 0x6535b01701693440000, 0x322c345701693440000, 0x6229945701693440000, 0x55a8161701693440000, 0x622532d8c1693440000, 0x6329a25701693440000, 0x5424a1d301693440000, 0x55ad161701693440000, 0x532e21eb01693440000, 0x6435b29701693440000, 0x642c944641693440000, 0x3225345701693440000, 0x55459042c1693440000, 0x5570b1d301693440000, 0x35b0b61701693440000, 0x554411d841693440000, 0x5505129701693440000, 0x530421eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296, 276], checked_leaf (checkRow_sound (codes := [0x45ac735201693440001, 0x15a6b29601693440000, 0x15a6b29601693440000, 0x3505928641693440000, 0x15059282c1693440000, 0x3575963201693440000, 0x352eb03301693440000, 0x33b406d701693440000, 0x33b406d701693440000, 0x35a8b63301693440000, 0x622c94d8c1693440000, 0x1535961601693440000, 0x152ea21701693440000, 0x15b415d301693440000, 0x15b415d301693440000, 0x15a8b61701693440000, 0x642c95d841693440000, 0x55647ac201693440000, 0x352882c641693440000, 0x156082c2c1693440000, 0x342eb2b301693440000, 0x658581d301693440000, 0x342cb04641693440000, 0x1544b042c1693440000, 0x15b0b61701693440000, 0x53a885eb01693440000, 0x15b0b61701693440000, 0x53a885eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 296], checked_children (n := 0) [row336, row337, row338, row339, row340, row341, row342, row343, row344, row345, row346, row347, row348, row349, row350, row351, row352] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 131], checked_leaf (checkRow_sound (codes := [0x141c0d6c4893440000, 0x458e0ac1893440000, 0x143cc1a44893440000, 0xe8320a43893440000, 0x1ac0696c4893440000, 0x1a3a59a04893440000, 0x16c14b644893440000, 0x160159a44893440000, 0x16c069cc4893440000, 0x16ca0b2c4893440000, 0x1ac0dd244893440000, 0x105a19a44893440000, 0x103cc1a44893440000, 0x1a336b204893440000, 0x1052eb044893440000, 0x1ac661605893440000, 0x143a0c843893440000, 0x145621645893440000, 0x2c6682c4893440000, 0x2d0632c5893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 137], checked_leaf (checkRow_sound (codes := [0x141c0bac4893440000, 0x14e725601893440000, 0x143cc5841893440000, 0x158320a43893440000, 0x18b965601893440000, 0xc8b250c1893440000, 0x16e069cc4893440000, 0x14560c2c4893440000, 0x1ac0dd841893440000, 0x14535c644893440000, 0x105a19845893440000, 0x103cc5841893440000, 0x1a336b801893440000, 0x1602c3a44893440000, 0x10566b101893440000, 0x1708e5641893440000, 0x2d94b843893440000, 0x1d161645893440000, 0x2d063ac1893440000, 0x140363ac1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 138], checked_leaf (checkRow_sound (codes := [0x141701ac4893440000, 0x14e929603893440000, 0x158903a41893440000, 0x18bb29604893440000, 0xc8b282c4893440000, 0x16e7418c1893440000, 0x1a3acd801893440000, 0x16c15b841893440000, 0x17022b843893440000, 0x16862b301893440000, 0x16ca198c1893440000, 0x1456218c1893440000, 0x1ac0e9843893440000, 0x145363843893440000, 0x1ac70ba01893440000, 0x143a24641893440000, 0x145364643893440000, 0x1459442c1893440000, 0x170929643893440000, 0x2d95c641893440000, 0x2d1642c1893440000, 0x2c7418c1893440000, 0x140b64643893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 140], checked_leaf (checkRow_sound (codes := [0x1a834b8c4893440000, 0x168b098c3893440000, 0x1a52cd803893440000, 0x168a5b844893440000, 0x16811b841893440000, 0x16815b301893440000, 0x128d4e8c1893440000, 0x16d0598c4893440000, 0x1450618c3893440000, 0x1a86e9844893440000, 0x145ae3841893440000, 0x145a1b301893440000, 0x1a1b59803893440000, 0x16061ca41893440000, 0x105358303893440000, 0x1ae70ba01893440000, 0x145064643893440000, 0x145ae4641893440000, 0x145a242c1893440000, 0x2d729644893440000, 0x2da5c644893440000, 0x2c741701893440000, 0x2d164643893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 161], checked_leaf (checkRow_sound (codes := [0x18bd48823893440000, 0x143a0c443913440000, 0x1452ec443913440000, 0x170cd4a43913440000, 0x148ae8843893440000, 0x1682e8303893440000, 0xbb05223893440000, 0x17312c443953440000, 0x16c14b843893440000, 0x168223843893440000, 0x16014d843893440000, 0x168629303893440000, 0x1a92c5c23893440000, 0x2b101a63893440000, 0x12821c06b893440000, 0x2d041ae3893440000, 0x1a902b063893440000, 0x183a0c443913440000, 0x163371803893440000, 0x1602c4a43893440000, 0x1052e8843893440000, 0x105668303893440000, 0x12e0d580b953440000, 0x2c62e10b893440000, 0x2c0698c3893440000, 0x2d82b843893440000, 0x128a288cb893440000, 0x1aca23a0b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 162], checked_leaf (checkRow_sound (codes := [0x1a914b823893440000, 0x141903a43893440000, 0x174b43843893440000, 0x148a85643913440000, 0x168341703893440000, 0x169c2b223893440000, 0x168060a63893440000, 0x168220663893440000, 0x169c2b223893440000, 0x168780a63893440000, 0x14b12d223893440000, 0x2982b223893440000, 0x2d300663893440000, 0x2d00ba63893440000, 0x29628a63893440000, 0x16638b803893440000, 0x143064a43893440000, 0x14632c643893440000, 0x10514b843893440000, 0x10560d303893440000, 0x2c3418c3893440000, 0x2d905643893440000, 0x12eb4380b893440000, 0x2c74510b893440000, 0x1acb4460b893440000, 0x128a250cb893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 168], checked_leaf (checkRow_sound (codes := [0x2e38d623893440000, 0x141944643893440000, 0x16e944643893440000, 0x68905643893440000, 0x1683418c3893440000, 0x185a61623893440000, 0x1ad229623893440000, 0x145060663893440000, 0x141a20663893440000, 0x175229623893440000, 0x185b80a63893440000, 0x531d223893440000, 0xd835223893440000, 0x29b00a63893440000, 0x175229623893440000, 0x148a18a63893440000, 0x2caa9643913440000, 0x25a5d843893440000, 0x20b4c643893440000, 0x30b8d303893440000, 0x35341703893440000, 0x2cb05643893440000, 0x2d10570b893440000, 0x25a1d10b893440000, 0x1a5b4460b893440000, 0x185a1d10b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304, 259], checked_leaf (checkRow_sound (codes := [0x346c946629893440000, 0x64458e88c1893440000, 0x45abc2c629893440000, 0x4545cee621893440000, 0x340db28621893440000, 0x45a9add801893440000, 0x656915c621893440000, 0x45a9768621893440000, 0x458dae8621893440000, 0x65481630e1893440000, 0x4571add021893440000, 0x4571768621893440000, 0x4421c2c619893440000, 0x45a1aeb801893440000, 0x4581aeb101893440000, 0x45a9ae5601893440000, 0x6429163819893440000, 0x3541160b19893440000, 0x542d720ac1893440000, 0x442c16b8c1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 304], checked_children (n := 0) [row327, row328, row329, row330, row331, row332, row333, row334] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 131], checked_leaf (checkRow_sound (codes := [0xceb85701893440000, 0x10eae5601893440000, 0x10d9856c1893440000, 0x108b18ac1893440000, 0x160785701893440000, 0x11d060a43893440000, 0x1458c9625893440000, 0x160665043893440000, 0x1602f0ac1893440000, 0x158c2d063893440000, 0x1459096c5893440000, 0x158901a43893440000, 0x158d49b03893440000, 0x158b48843893440000, 0x168383b01893440000, 0x1a862d063893440000, 0x128a65043893440000, 0x1a8749b03893440000, 0x128741843893440000, 0x168901a43893440000, 0x1ab140a63893440000, 0x12b02d10b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 138], checked_leaf (checkRow_sound (codes := [0x14dd4b103893440000, 0x10dd2b203893440000, 0x252e90c4893440000, 0x1a584d603893440000, 0x23d4b045893440000, 0x23b2b041893440000, 0x1a4add201893440000, 0x1ac605644893440000, 0x146769621893440000, 0x160728641893440000, 0x140d5d063893440000, 0x158b290c1893440000, 0x17090ba43893440000, 0x160b8ca43893440000, 0x170d21343893440000, 0x168ccbb01893440000, 0x128744641893440000, 0x128a6c643893440000, 0x128b282c1893440000, 0x2c0e8319893440000, 0x16c0c4059893440000, 0x1ac10da43893440000, 0x2c15d063893440000, 0x12816c643893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 140], checked_leaf (checkRow_sound (codes := [0x14564ba24893440000, 0x160328643893440000, 0x158ba9621893440000, 0x1589290c1893440000, 0x14584bac4893440000, 0x160a0d643893440000, 0x1602eca43893440000, 0x1608c8343893440000, 0x168c1d301893440000, 0x1a8168663893440000, 0x28b28659893440000, 0x289690e1893440000, 0x16878bb01893440000, 0x128a0c643893440000, 0x128b5c641893440000, 0x128b442c1893440000, 0x2c0c8729893440000, 0x16c00c05b893440000, 0x2c0e9621893440000, 0x2c17460b893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 162], checked_leaf (checkRow_sound (codes := [0x18e96b203893440000, 0x21ae90c4893440000, 0x1a5173303893440000, 0x2532b043893440000, 0x174945643893440000, 0x1a1968643893440000, 0x1a5968643893440000, 0x15880d644893440000, 0x17084eac4893440000, 0x158845644893440000, 0x170325643893440000, 0x158b082c4893440000, 0x168c4bb03893440000, 0x16860d644893440000, 0x128a5c645893440000, 0x16880d644893440000, 0x1a8b012c4893440000, 0x16c030a63893440000, 0x2c069623893440000, 0x16e018acc893440000, 0x2c1a360d893440000, 0x168133a43893440000, 0x16811d644893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 168], checked_leaf (checkRow_sound (codes := [0x1a9d4b103893440000, 0x13584d603893440000, 0x131b29603893440000, 0x25d4b043893440000, 0x1d32b044893440000, 0x1a4a69603893440000, 0x108b28643893440000, 0x1283282c3893440000, 0x144368643893440000, 0x144a46643893440000, 0x146168663893440000, 0x145869623893440000, 0x1458690c3893440000, 0x14480d643893440000, 0x146a4d703893440000, 0x145a44643893440000, 0x1419a5643893440000, 0x1459082c3893440000, 0x128d29643893440000, 0x128da1343893440000, 0x128c69703893440000, 0x1a8863a43893440000, 0x1a8a05663893440000, 0x2832962b893440000, 0x12816870b893440000, 0x2892ba0b893440000, 0x128c3066b893440000, 0x128ba3a43893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321, 176], checked_leaf (checkRow_sound (codes := [0x18cd4b0c4893440000, 0x1418c1ac4893440000, 0x14e729604893440000, 0x15cd4b044893440000, 0x158303a44893440000, 0x18b969604893440000, 0xc8b28644893440000, 0xc8b282c4893440000, 0x143c0d644893440000, 0x144cf3a44893440000, 0x1462f3a44893440000, 0x145328644893440000, 0x1458682c4893440000, 0x143b2e644893440000, 0x143a0c644893440000, 0x14535c644893440000, 0x14560ba44893440000, 0x1459412c4893440000, 0x1708e9644893440000, 0x15880b06c893440000, 0x170371ac4893440000, 0x170a4405c893440000, 0x14072e0cc893440000, 0x15897560c893440000, 0x170198acc893440000, 0x1706eca0c893440000, 0x140359ac4893440000, 0x140b63644893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 321], checked_children (n := 0) [row320, row321, row322, row323, row324, row325] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 259], checked_leaf (checkRow_sound (codes := [0x64f5330b03293440000, 0x34e6b0ca03293440001, 0x5566330b03293440000, 0x5518930a43293440000, 0x65ac05c045693440000, 0x453574d803293440000, 0x6501cc5901693440000, 0x55a5665803293440000, 0x5423b05843293440000, 0x1520343ac4293440000, 0x5564058a44693440000, 0x3425931045693440000, 0x654474cb03293440000, 0x5558904a43293440000, 0x6558d4cb03293440000, 0x542c03565c293440000, 0x156c018c65693440000, 0x142c8e8a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 261], checked_leaf (checkRow_sound (codes := [0x154bb35103293440000, 0x452e8cca03293440001, 0x4421b350c3293440000, 0x552e2e4a03293440000, 0x4423b35043293440000, 0x553570ca03293440000, 0x359d831a43893440000, 0x654590cac3293440000, 0x3558904a43293440000, 0x6570accb03293440000, 0x542c03585b293440000, 0x542ca08b1b293440000, 0x542e818a63293440000, 0x342b988a23293440000, 0x142c858a23293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 262], checked_leaf (checkRow_sound (codes := [0x154b9ab105293440000, 0x34e6b25601293440001, 0x44219ab0c5293440000, 0x552e2e5604293440000, 0x6423a65044693440000, 0x5535725601293440000, 0x453576c601293440000, 0x6501cc5304693440000, 0x55a566c604293440000, 0x5425ac88c4293440000, 0x55a5b83701293440000, 0x5564045843693440000, 0x6545923ac1293440000, 0x156c006a63693440000, 0x356c0c3b01293440000, 0x642c82106b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 266], checked_leaf (checkRow_sound (codes := [0x154d9ab103293440000, 0x34e6a65604293440001, 0x552e325603293440000, 0x44239ab045293440000, 0x6423b25041693440000, 0x5535665604293440000, 0x551d0650c4293440000, 0x1501b9eb03293440000, 0x6541cc5304693440000, 0x55a0941b03293440000, 0x6520b5d843293440000, 0x5560d71703293440000, 0x55640c5841693440000, 0x459d8052c1893440000, 0x6570923a43293440000, 0x6570d21943293440000, 0x442c80466b293440000, 0x642c823069693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 268], checked_leaf (checkRow_sound (codes := [0x4535a6c603293440000, 0x4541635304693440000, 0x356631ca03293440000, 0x5425a448c3293440000, 0x65a096c643293440000, 0x3426b41703293440000, 0x45ad2c4a44693440000, 0x159d9452c1893440000, 0x6544a65703293440000, 0x4560a25643293440000, 0x45608c8943293440000, 0x356c1a5221693440000, 0x55ac8c4341693440000, 0x456c0c4a41693440000, 0x156c104341693440000, 0x1568981a21693440000, 0x522e843161693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 273], checked_leaf (checkRow_sound (codes := [0x5569774101693440000, 0x34353ac101693440000, 0x35a594d801693440000, 0x542b3a5101693440000, 0x552d60d101693440000, 0x5564c5d801693440000, 0x35a4b4d801693440000, 0x5560941701693440000, 0x14252c4b01693440000, 0x5520ac5841693440000, 0x3424ba8841693440000, 0x3566a08b01693440000, 0x15653a0b01693440000, 0x1525068b01693440000, 0x157406cb01693440000, 0x35b4165841693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 274], checked_leaf (checkRow_sound (codes := [0x14f6b25601293440001, 0x65a5946701293440000, 0x6566b20ac1293440000, 0x64358eb101293440000, 0x551d1250c1293440000, 0x6535744701293440000, 0x542d7ac701293440000, 0x542cac48c1293440000, 0x6425b1cac1293440000, 0x5434625701293440000, 0x555e925601293440000, 0x5558b208c1293440000, 0x55857a5621293440000, 0x4528b250c1293440000, 0x6544aec819293440000, 0x456cd20a19293440000, 0x4544a23ac1293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 276], checked_leaf (checkRow_sound (codes := [0x155d9ab101293440000, 0x5535723201a93440001, 0x14259ab0c1293440000, 0x15a4765601293440000, 0x1533965601293440000, 0x1518b250c1293440000, 0x15a571ca01293440000, 0x650662c301693440000, 0x15750dcb01293440000, 0x142c7448c1293440000, 0x1434b43701293440000, 0x156081cac1293440000, 0x1424ce0ac1293440000, 0x155c1058c1293440000, 0x142c823ac1293440000, 0x15a5723a01293440000, 0x15589608c1293440000, 0x1535125619293440000, 0x15289650c1293440000, 0x1528160b19293440000, 0x15280e5701293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 289], checked_leaf (checkRow_sound (codes := [0x154bb74103293440000, 0x54317ac103293440000, 0x542c774043293440000, 0x643531d103293440000, 0x15a98ed803293440000, 0x552d05d103293440000, 0x55a4acd803293440000, 0x55a4a5d803293440000, 0x553581d843293440000, 0x156c383b03293440000, 0x15203458c3293440000, 0x452d0c8b03293440000, 0x14243a88c3293440000, 0x152d218b03293440000, 0x352c7a8843293440000, 0x353474d803293440000, 0x15742ed103293440000, 0x3520acd103293440000, 0x554480d8c3293440000, 0x15600658c3293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 290], checked_leaf (checkRow_sound (codes := [0x350eb25203693440001, 0x65a582e303693440000, 0x6425325043693440000, 0x6566b20a43693440000, 0x65a5965043693440000, 0x6531b44303693440000, 0x5425225303693440000, 0x5425a44843693440000, 0x6426325343693440000, 0x5560225303693440000, 0x65a8365303693440000, 0x55a8b20843693440000, 0x1574b20a0b693440000, 0x55351a0b0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 296], checked_leaf (checkRow_sound (codes := [0x35a99ab103293440000, 0x3535865603293440001, 0x3531b25603293440000, 0x34259ab043293440000, 0x6560a68703293440000, 0x35a4a65603293440000, 0x55283250c3293440000, 0x55b586c603293440000, 0x65b5161703293440000, 0x5424a43b03293440000, 0x542c82c643293440000, 0x15b182bb03293440000, 0x55ad06c703293440000, 0x4528a45703293440000, 0x14299a8703293440000, 0x15611058c3293440000, 0x5544825643293440000, 0x6546a65703293440000, 0x55459088c3293440000, 0x3544b2c643293440000, 0x5570a63b03293440000, 0x3570c6c703293440000, 0x5505065703293440000, 0x15b036c703293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 304], checked_leaf (checkRow_sound (codes := [0x4541c0bac4893440000, 0x154e725604293440000, 0x5543cc5844293440000, 0x6558320a44693440000, 0x158b965604293440000, 0x14c8b250c4293440000, 0x456e069cc4893440000, 0x554560c2c4893440000, 0x55ac0dd844293440000, 0x654535c644893440000, 0x3505a19844a93440000, 0x3503cc5844293440000, 0x35a336b804293440000, 0x45602c3a44893440000, 0x350566b104293440000, 0x45708e5644293440000, 0x442d94b844693440000, 0x341d161644a93440000, 0x442d063ac4293440000, 0x1540363ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521, 321], checked_leaf (checkRow_sound (codes := [0x154bbab104293440000, 0x34e6b0d604293440001, 0x4421bab0c4293440000, 0x552e2e5604293440000, 0x4423bab044293440000, 0x6423a65044693440000, 0x553570d604293440000, 0x551d0650c4293440000, 0x5558d0e744293440000, 0x15402f50e4293440000, 0x15583050e4293440000, 0x654590bac4293440000, 0x5558905644293440000, 0x657090eac4293440000, 0x5558b210c4293440000, 0x3528983a44293440000, 0x5428c5b164293440000, 0x4528b0d61c293440000, 0x4528b0d0c4293440000, 0x452e11d644293440000, 0x552b18c744293440000, 0x156c066ac4293440000, 0x55a810b0ec293440000, 0x1568063ac4293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 521], checked_children (n := 0) [row306, row307, row308, row309, row310, row311, row312, row313, row314, row315, row316, row317, row318] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 259], checked_leaf (checkRow_sound (codes := [0x4566765601293440000, 0x34e6d60701293440000, 0x65a09656c1293440000, 0x1574721605293440000, 0x6434b08843693440000, 0x4534ae5601293440000, 0x4541635701893440000, 0x15668e1605293440000, 0x64269438c1293440000, 0x5425625701293440000, 0x54258ec0c1293440000, 0x552832c043693440000, 0x65458616c5893440000, 0x4560a21a43693440000, 0x452c174619293440000, 0x55ac8c4741293440000, 0x35acb04a19293440000, 0x342cba0159293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 265], checked_leaf (checkRow_sound (codes := [0x4534ae5203293440000, 0x4541635303893440000, 0x15668e1a03293440000, 0x1425943303293440000, 0x5425625303293440000, 0x5425ac4843293440000, 0x35ad303a44693440000, 0x159d9452c4293440000, 0x6544a65701693440000, 0x4560a25641693440000, 0x45608c8941693440000, 0x356c1a5223293440000, 0x55ac8c4343293440000, 0x456c0c4a43293440000, 0x156c104343293440000, 0x1568981a23293440000, 0x522e843163293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 266], checked_leaf (checkRow_sound (codes := [0x4566b2b203293440000, 0x34e6d43304293440000, 0x142cb81703293440000, 0x157470ba04293440000, 0x6434b04641693440000, 0x542cac4644293440000, 0x159cb442c4293440000, 0x5505cf5303293440000, 0x658162d304693440000, 0x65a581c2c5293440000, 0x1560829b03293440000, 0x5560cf5303293440000, 0x6520b63a43293440000, 0x54257602c4293440000, 0x5528960641693440000, 0x15589290c4293440000, 0x6570b0d644693440000, 0x65708cc344693440000, 0x45aca2b223293440000, 0x642cb00363293440000, 0x442cb40663293440000, 0x156c020363293440000, 0x152880c62b293440000, 0x53a8840d63293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 289], checked_leaf (checkRow_sound (codes := [0x3526369803693440000, 0x35a91ac303693440000, 0x35a4a69803693440000, 0x3424d48843693440000, 0x3424b48303693440000, 0x35ac02c843693440000, 0x3534a69803693440000, 0x35a4369803693440000, 0x3426a29843693440000, 0x3426b41303693440000, 0x35a0344843693440000, 0x3424a71943693440000, 0x342436c043693440000, 0x1425375303693440000, 0x3525d48843693440000, 0x3526a69803693440000, 0x1566369103693440000, 0x3520a68303693440000, 0x1528941b03293440000, 0x332894812b293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 290], checked_leaf (checkRow_sound (codes := [0x6566b03303293440000, 0x542dd2b303293440000, 0x642c844a43693440000, 0x542d904643293440000, 0x542d9a4a43693440000, 0x6505163303293440000, 0x642e82d303293440000, 0x542512b303293440000, 0x5425a24643293440000, 0x642532ca43693440000, 0x55a012b303293440000, 0x542d304643893440000, 0x55a8b04643893440000, 0x55a8d2b303293440000, 0x6528064a43693440000, 0x656892c643293440000, 0x55a8824a43693440000, 0x4505b05643893440000, 0x1544b0414b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 296], checked_leaf (checkRow_sound (codes := [0x35a4b2b203293440000, 0x3536b03303293440000, 0x322c345703293440000, 0x342eb2b303293440000, 0x622c345703293440000, 0x342cb04643293440000, 0x15aca242c3293440000, 0x1570b4c703293440000, 0x632d225703293440000, 0x1424a19b03293440000, 0x15b0b4c703293440000, 0x542c81d843293440000, 0x15ac15d303293440000, 0x45057a8303293440000, 0x1574a29703293440000, 0x1504b610c3293440000, 0x3585163303293440000, 0x3225a45703293440000, 0x622586d8c3293440000, 0x1570b4c703293440000, 0x534531eb03293440000, 0x1504b41703293440000, 0x530405eb03293440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 304], checked_leaf (checkRow_sound (codes := [0x55a834b8c4893440000, 0x6568b098c4693440000, 0x35a52cd804693440000, 0x6568a5b844893440000, 0x556811b844293440000, 0x156815b304293440000, 0x1528d4e8c4293440000, 0x656d0598c4893440000, 0x55450618c4693440000, 0x55a86e9844893440000, 0x6545ae3844293440000, 0x1545a1b304293440000, 0x35a1b59804693440000, 0x456061ca44293440000, 0x3505358304693440000, 0x15ae70ba04293440000, 0x6545064644693440000, 0x6545ae4644293440000, 0x1545a242c4293440000, 0x442d729644893440000, 0x442da5c644893440000, 0x142c741704293440000, 0x342d164644693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524, 321], checked_leaf (checkRow_sound (codes := [0x654564ba24893440000, 0x5560328644693440000, 0x1558ba9624293440000, 0x15589290c4293440000, 0x654584bac4893440000, 0x4560a0d644693440000, 0x65602eca44693440000, 0x45608c8344693440000, 0x3568c1d304293440000, 0x15a8168664693440000, 0x5428b2865c293440000, 0x14289690e4293440000, 0x156878bb04293440000, 0x6528a0c644693440000, 0x6528b5c644293440000, 0x1528b442c4293440000, 0x142c0c872c293440000, 0x556c00c05c693440000, 0x142c0e9624293440000, 0x142c17460c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 524], checked_children (n := 0) [row297, row298, row299, row300, row301, row302, row303, row304] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 259], checked_leaf (checkRow_sound (codes := [0x450e785941693440000, 0x658d785901693440000, 0x55a8784b01693440000, 0x45660eeb01693440000, 0x556e31d801693440000, 0x55a9c1d901693440000, 0x453535d801693440000, 0x642d32b101693440000, 0x45353458c1693440000, 0x65462ed901693440000, 0x35a972d801693440000, 0x65a835d901693440000, 0x45283458c1693440000, 0x45282ed101693440000, 0x44243a50c1693440000, 0x45a42ed801693440000, 0x3568384b01693440000, 0x55ac318941693440000, 0x55ae118b01693440000, 0x4530b58b01693440000, 0x450582d8c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 261], checked_leaf (checkRow_sound (codes := [0x5569774101693440000, 0x54297a5101693440000, 0x34353ac101693440000, 0x55ac85d801693440000, 0x552d05d101693440000, 0x552cc5d801693440000, 0x3425644b01693440000, 0x35a474d801693440000, 0x5564141701693440000, 0x15a59458c1693440000, 0x15289a88c1693440000, 0x15ad818b01693440000, 0x1568784b01693440000, 0x15660e8b01693440000, 0x15288e8b01693440000, 0x15859658c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 262], checked_leaf (checkRow_sound (codes := [0x55a99a9103693440000, 0x5431d4c103693440000, 0x6425865043693440000, 0x45a4a65203693440000, 0x5561120a43693440000, 0x6520a71943693440000, 0x55b1a2c303693440000, 0x65a4b41843693440000, 0x5564141303693440000, 0x552cce9801693440000, 0x55a4a69803693440000, 0x55a5b83301693440000, 0x5560360843693440000, 0x4425cf1b01693440000, 0x1425975843693440000, 0x442436c043693440000, 0x3526769801693440000, 0x1566369103693440000, 0x5560868843693440000, 0x15289a810b693440000, 0x142c968063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 265], checked_leaf (checkRow_sound (codes := [0x154bb74101693440000, 0x54317ac101693440000, 0x542c774041693440000, 0x643531d101693440000, 0x15a98ed801693440000, 0x552d05d101693440000, 0x55a4acd801693440000, 0x55a4a5d801693440000, 0x553581d841693440000, 0x156c383b01693440000, 0x15203458c1693440000, 0x452d0c8b01693440000, 0x14243a88c1693440000, 0x152d218b01693440000, 0x352c7a8841693440000, 0x353474d801693440000, 0x15742ed101693440000, 0x3520acd101693440000, 0x554480d8c1693440000, 0x15600658c1693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 266], checked_leaf (checkRow_sound (codes := [0x55ab9a9101693440000, 0x34259a9101693440000, 0x64258e5041693440000, 0x45a4ae5201693440000, 0x5566120a43693440000, 0x5526ae9801693440000, 0x35a4769801693440000, 0x65a4b43841693440000, 0x5564143301693440000, 0x55acba0843693440000, 0x1501bb1b03693440000, 0x6520b69843693440000, 0x5560d71303693440000, 0x4426a69d03693440000, 0x1424d75843693440000, 0x142636e303693440000, 0x1528945843693440000, 0x142c968063693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 268], checked_leaf (checkRow_sound (codes := [0x3526369803693440000, 0x35a91ac303693440000, 0x35a4a69803693440000, 0x3424d48843693440000, 0x3424b48303693440000, 0x35ac02c843693440000, 0x3534a69803693440000, 0x35a4369803693440000, 0x3426a29843693440000, 0x3426b41303693440000, 0x35a0344843693440000, 0x3424a71943693440000, 0x342436c043693440000, 0x1425375303693440000, 0x3525d48843693440000, 0x3526a69803693440000, 0x1566369103693440000, 0x3520a68303693440000, 0x1528941b01693440000, 0x3328948129693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 273], checked_leaf (checkRow_sound (codes := [0x55a97ac101693440000, 0x34353ac101693440000, 0x34353a5101693440000, 0x35ac14eb01693440000, 0x35a5a0eb01693440000, 0x6520ccd941693440000, 0x35b560cb01693440000, 0x35a474d801693440000, 0x352c02d841693440000, 0x352d0c5301693440000, 0x6504ccd941693440000, 0x35a474d801693440000, 0x35b560cb01693440000, 0x3520b45841693440000, 0x3528ae8301693440000, 0x3424ba8841693440000, 0x55a4acd801693440000, 0x342cacd101693440000, 0x3528acd101693440000, 0x156e330b01693440000, 0x3575108b01693440000, 0x1525068b01693440000, 0x3570b08b01693440000, 0x1528868b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 274], checked_leaf (checkRow_sound (codes := [0x5433d4c101693440000, 0x64358e9101693440000, 0x552d0e8301693440000, 0x552d0e8301693440000, 0x3425621b01693440000, 0x622d318b01693440000, 0x552c0298c1693440000, 0x532d043b01693440000, 0x6424ce9941693440000, 0x642c9698c1693440000, 0x63a886bb01693440000, 0x3534769801693440000, 0x55608e8841693440000, 0x3520ae8301693440000, 0x55448298c1693440000, 0x5305843b01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 276], checked_leaf (checkRow_sound (codes := [0x155db8c101693440000, 0x142bb8c101693440000, 0x15358e9801693440000, 0x55608e8841693440000, 0x1528ae8301693440000, 0x35aba2c301693440000, 0x55ae0ec301693440000, 0x3224748b01693440000, 0x4535a2c2c1693440000, 0x33a5741b01693440000, 0x15a5721a01693440000, 0x35a3b25201693440000, 0x1434b43301693440000, 0x55608252c1693440000, 0x5568903841693440000, 0x4424d282c1693440000, 0x45a476c201693440000, 0x4424aec041693440000, 0x152d0c5301693440000, 0x1574769101693440000, 0x55ae8c5301693440000, 0x1520768301693440000, 0x15601298c1693440000, 0x537010bb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 290], checked_leaf (checkRow_sound (codes := [0x5543135224693440000, 0x1546aee224693440001, 0x55462ee224693440000, 0x55410ec064693440000, 0x55462ec224693440000, 0x15452cea24693440000, 0x4345273a24693440001, 0x554094b224693440000, 0x6540841ae4693440000, 0x634084b164693440000, 0x356864ea24693440000, 0x156839d224693440000, 0x55602252c4693440000, 0x5568303844693440000, 0x55708c4344693440000, 0x35688c4a44693440000, 0x1568804acc693440000, 0x5560b83064693440000, 0x1568061ac4693440000, 0x156811d844693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 296], checked_leaf (checkRow_sound (codes := [0x145cd0d144693440000, 0x442bb8c044693440000, 0x442e669104693440000, 0x45ad669804693440000, 0x55488e8844693440000, 0x55702e8304693440000, 0x452e2e1a04693440000, 0x43650e6a44693440000, 0x656510ba44693440000, 0x456822b844693440000, 0x356810ca44693440000, 0x3560621344693440000, 0x440e775224693440000, 0x354314186c693440000, 0x456821d064693440000, 0x55440418ec693440000, 0x5569023064693440000, 0x442e671b04693440000, 0x1421d488c4693440000, 0x142caf5844693440000, 0x4421aec044693440000, 0x1429775304693440000, 0x436c0f4a0c693440000, 0x334562614c693440000, 0x55440698c4693440000, 0x5545c23844693440000, 0x4568820acc693440000, 0x457582b80c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 304], checked_leaf (checkRow_sound (codes := [0x558bd48824693440000, 0x5d43a0c444713440000, 0x4d452ec444713440001, 0x2d70cd4a44713440000, 0x4548ae8844693440000, 0x55682e8304693440000, 0x340bb05224693440000, 0x337312c444753440000, 0x656c14b844693440000, 0x5568223844693440000, 0x356014d844693440000, 0x3568629304693440000, 0x43a92c5c24693440000, 0x342b101a64693440000, 0x552821c06c693440000, 0x442d041ae4693440000, 0x45a902b064693440000, 0x3d83a0c444713440000, 0x3563371804693440000, 0x45602c4a44693440000, 0x55052e8844693440000, 0x3505668304693440000, 0x232e0d580c753440000, 0x322c62e10c693440000, 0x542c0698c4693440000, 0x442d82b844693440000, 0x4528a288cc693440000, 0x55aca23a0c693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545, 321], checked_leaf (checkRow_sound (codes := [0x55a97a9104693440000, 0x54217a9104693440000, 0x34253a9104693440000, 0x642585d044693440000, 0x45a4a5d204693440000, 0x5561118a44693440000, 0x5566118a44693440000, 0x3560660a44693440000, 0x1560981ac4693440000, 0x1540d9d064693440000, 0x35608c9a2c693440000, 0x35708e5044693440000, 0x352860ea44693440000, 0x4528859d44693440000, 0x35a88c9d44693440000, 0x4568858a44693440000, 0x35688c8344693440000, 0x142c15d064693440000, 0x322c0eea0c693440000, 0x156c020acc693440000, 0x142c1ac60c693440000, 0x15ac1002ec693440000, 0x152816b844693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 545], checked_children (n := 0) [row283, row284, row285, row286, row287, row288, row289, row290, row291, row292, row293, row294, row295] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 261], checked_leaf (checkRow_sound (codes := [0x35a99a9103693440000, 0x3535861605693440001, 0x3531b25203693440000, 0x34259a9043693440000, 0x35a4a65203693440000, 0x3508b25043693440000, 0x35a5861a03693440000, 0x654606c701693440000, 0x3434b48303693440000, 0x3575061b03693440000, 0x342c360843693440000, 0x3560121a43693440000, 0x3504d08a43693440000, 0x3529104a43693440000, 0x3544821a43693440000, 0x35ac861a03693440000, 0x3429960843693440000, 0x3535125243693440000, 0x3505065303693440000, 0x3505960a43693440000, 0x3505160b0b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 262], checked_leaf (checkRow_sound (codes := [0x353590d601693440001, 0x3531b29604693440000, 0x6528305644693440000, 0x35a4b29601693440000, 0x3508b28644693440000, 0x35a590ba01693440000, 0x638106d704693440000, 0x35b5829701693440000, 0x65b5a0c644693440000, 0x356822c644693440000, 0x55a5929601693440000, 0x65b5161701693440000, 0x5424a45303693440000, 0x4424344a43693440000, 0x6429964a43693440000, 0x5505360644693440000, 0x55a5961601693440000, 0x3529025644693440000, 0x6545a44644693440000, 0x35a91ac644693440000, 0x554590ca43693440000, 0x5505064a43693440000, 0x154590414b693440000, 0x557090414b693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 273], checked_leaf (checkRow_sound (codes := [0x3569ba3101693440000, 0x353532c601693440000, 0x3429d2b101693440000, 0x352d068701693440000, 0x55640688c1693440000, 0x35a5863a01693440000, 0x3434b48701693440000, 0x15a1b25601693440000, 0x5560125641693440000, 0x55688218c1693440000, 0x157116c701693440000, 0x1424343b01693440000, 0x55ae06c701693440000, 0x452e16c641693440000, 0x15ac22bb01693440000, 0x4425d28641693440000, 0x55a586c601693440000, 0x3565045701693440000, 0x4504a6c0c1693440000, 0x3570a6c701693440000, 0x354412c641693440000, 0x55b0b0bb01693440000, 0x55b5845701693440000, 0x1504368701693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 274], checked_leaf (checkRow_sound (codes := [0x3534b29601693440001, 0x35a4b29601693440000, 0x1574b41701693440001, 0x5528770301693440000, 0x55289282c1693440000, 0x6535b01701693440000, 0x322c345701693440000, 0x6229945701693440000, 0x55a8161701693440000, 0x622532d8c1693440000, 0x6329a25701693440000, 0x5424a1d301693440000, 0x55ad161701693440000, 0x532e21eb01693440000, 0x6435b29701693440000, 0x642c944641693440000, 0x3225345701693440000, 0x55459042c1693440000, 0x5570b1d301693440000, 0x35b0b61701693440000, 0x554411d841693440000, 0x5505129701693440000, 0x530421eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 276], checked_leaf (checkRow_sound (codes := [0x45ac735201693440001, 0x15a6b29601693440000, 0x15a6b29601693440000, 0x3505928641693440000, 0x15059282c1693440000, 0x3575963201693440000, 0x352eb03301693440000, 0x33b406d701693440000, 0x33b406d701693440000, 0x35a8b63301693440000, 0x622c94d8c1693440000, 0x1535961601693440000, 0x152ea21701693440000, 0x15b415d301693440000, 0x15b415d301693440000, 0x15a8b61701693440000, 0x642c95d841693440000, 0x55647ac201693440000, 0x352882c641693440000, 0x156082c2c1693440000, 0x342eb2b301693440000, 0x658581d301693440000, 0x342cb04641693440000, 0x1544b042c1693440000, 0x15b0b61701693440000, 0x53a885eb01693440000, 0x15b0b61701693440000, 0x53a885eb01693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552, 321], checked_leaf (checkRow_sound (codes := [0x35a9d4b104693440000, 0x353584d604693440001, 0x3531b29604693440000, 0x3425d4b044693440000, 0x641d32b044893440000, 0x35a4a69604693440000, 0x3508b28644693440000, 0x55283282c4693440000, 0x4544368644693440000, 0x4544a46644693440000, 0x1546168664693440000, 0x3545869624693440000, 0x45458690c4693440000, 0x554480d644693440000, 0x6546a4d704693440000, 0x6545a44644693440000, 0x35419a5644693440000, 0x55459082c4693440000, 0x3528d29644693440000, 0x3528da1344693440000, 0x3528c69704693440000, 0x55a8863a44693440000, 0x15a8a05664693440000, 0x142832962c693440000, 0x152816870c693440000, 0x142892ba0c693440000, 0x3328c3066c693440000, 0x1528ba3a44693440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 552], checked_children (n := 0) [row276, row277, row278, row279, row280, row281] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 265], checked_leaf (checkRow_sound (codes := [0x4541c0bac4893440000, 0x154e725601893440000, 0x5543cc5841893440000, 0x6558320a43893440000, 0x158b965601893440000, 0x14c8b250c1893440000, 0x456e069cc4893440000, 0x554560c2c4893440000, 0x55ac0dd841893440000, 0x654535c644893440000, 0x3505a19845893440000, 0x3503cc5841893440000, 0x35a336b801893440000, 0x45602c3a44893440000, 0x350566b101893440000, 0x45708e5641893440000, 0x442d94b843893440000, 0x341d161645893440000, 0x442d063ac1893440000, 0x1540363ac1893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 268], checked_leaf (checkRow_sound (codes := [0x55a834b8c4893440000, 0x6568b098c3893440000, 0x35a52cd803893440000, 0x6568a5b844893440000, 0x556811b841893440000, 0x156815b301893440000, 0x1528d4e8c1893440000, 0x656d0598c4893440000, 0x55450618c3893440000, 0x55a86e9844893440000, 0x6545ae3841893440000, 0x1545a1b301893440000, 0x35a1b59803893440000, 0x456061ca41893440000, 0x3505358303893440000, 0x15ae70ba01893440000, 0x6545064643893440000, 0x6545ae4641893440000, 0x1545a242c1893440000, 0x442d729644893440000, 0x442da5c644893440000, 0x142c741701893440000, 0x342d164643893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560, 321], checked_leaf (checkRow_sound (codes := [0x558cd4b0c4893440000, 0x65418c1ac4893440000, 0x154e729604893440000, 0x555cd4b044893440000, 0x6558303a44893440000, 0x158b969604893440000, 0x34c8b28644893440000, 0x14c8b282c4893440000, 0x4543c0d644893440000, 0x1544cf3a44893440000, 0x45462f3a44893440000, 0x5545328644893440000, 0x45458682c4893440000, 0x6343b2e644893440000, 0x6543a0c644893440000, 0x654535c644893440000, 0x454560ba44893440000, 0x45459412c4893440000, 0x45708e9644893440000, 0x455880b06c893440000, 0x1570371ac4893440000, 0x5570a4405c893440000, 0x534072e0cc893440000, 0x335897560c893440000, 0x1570198acc893440000, 0x15706eca0c893440000, 0x1540359ac4893440000, 0x1540b63644893440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578, 560], checked_children (n := 0) [row272, row273, row274] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 578], checked_children (n := 1) [row271, row275, row282, row296, row305, row319, row326, row335, row353, row367, row378, row383, row389, row392] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262, 131], checked_leaf (checkRow_sound (codes := [0xe6565203313440000, 0xe4c5701913440000, 0x133559a04313440000, 0x315288c1713440000, 0x25a552c4713440000, 0xc5a55044713440000, 0x184a53344713440000, 0x2ba55223913440000, 0xc6ba0543313440000, 0x106a53344713440000, 0x144a53044713440000, 0x3b3052b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262, 133], checked_leaf (checkRow_sound (codes := [0xc6a61013913440000, 0xc4b28213313440000, 0x105c58214713440000, 0x105343213913440000, 0x25a558c1713440000, 0x181b53a44713440000, 0x2ba55621913440000, 0x186b5c42b313440000, 0x105355644713440000, 0x184d6342b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 262], checked_children (n := 0) [row267, row268] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 131], checked_leaf (checkRow_sound (codes := [0xe4c5901713440000, 0x1abb15203313440000, 0x1abb11803313440000, 0x1db14043313440000, 0x1017550c4313440000, 0x254f1744313440000, 0xd4c4705313440000, 0x1a55432c4313440000, 0x183561b03313440000, 0x2bb14343313440000, 0x143b14043313440000, 0xc6b14343313440000, 0xc5a1032b313440000, 0x1b84563313440000, 0x183a1032b313440000, 0x103b84443313440000, 0x158a14163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 133], checked_leaf (checkRow_sound (codes := [0xe4c5304713440000, 0x1abb15601313440000, 0x1abb11604313440000, 0x2d7110c4313440000, 0x1adcd0701313440000, 0x14571c011313440000, 0x1456c4111313440000, 0x1856c4811313440000, 0x286e5111313440000, 0x25ad58c1313440000, 0xc6b95701313440000, 0x6ad112b313440000, 0x144b63419313440000, 0x158d51b03313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 134], checked_leaf (checkRow_sound (codes := [0x3558bb03313440000, 0xd4c3b04313440000, 0x1a55418c3313440000, 0x144a81703313440000, 0x181aabd03313440000, 0x1456e0214313440000, 0x1456c0314313440000, 0x1856c4214313440000, 0x12862b054313440000, 0x1702c08d4313440000, 0x25aa98c3313440000, 0xc5aa8843313440000, 0x184a99943313440000, 0x1ba21ab313440000, 0x105b82843313440000, 0x146b72303313440000, 0x170b62643313440000, 0x158d62343313440000, 0x140362743313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 137], checked_leaf (checkRow_sound (codes := [0xd4c4b01713440000, 0xd796b03313440000, 0x184b50303313440000, 0x105755843313440000, 0x146ad6303313440000, 0x354f1b03313440000, 0xd4c4b03313440000, 0x144a83303313440000, 0x1454e1b03313440000, 0x181a9eb03313440000, 0x1ae8913313440000, 0x6b43313313440000, 0x140ae0313313440000, 0x140ac4853313440000, 0x5ad5063313440000, 0x186b55303313440000, 0x5ad112b313440000, 0x1b5852b313440000, 0x170b56303313440000, 0x140b43463313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266, 261], checked_leaf (checkRow_sound (codes := [0x2c0e4c5304713440000, 0x238bb15604313440000, 0x2babb11604313440000, 0x2a2d7110c4313440000, 0x2231ad5103313440000, 0x334175d014313440000, 0x63816e5a14313440000, 0x43016c5a14313440000, 0x3b58a21113313440000, 0x2c26ad18c5313440000, 0x2205ad612b313440000, 0x2806ad112b313440000, 0x2341b6341c313440000, 0x2958d51b03313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 266], checked_children (n := 0) [row261, row262, row263, row264, row265] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 131], checked_leaf (checkRow_sound (codes := [0xd541903713440000, 0x176ad0701313440000, 0x2cb086c2313440000, 0x1742d4605313440000, 0x2cad3101313440000, 0x252d52c4b13440000, 0x145314043713440000, 0x105541843713440000, 0x185314343713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 134], checked_leaf (checkRow_sound (codes := [0x1a2b2b203313440000, 0x14ad41704713440000, 0x17290ba03313440000, 0x2d8444c3313440000, 0x2c541703313440000, 0x2d4c4644313440000, 0x1855442c4313440000, 0xc4b08a13313440000, 0x144843a13313440000, 0x144303a13313440000, 0x144829a13313440000, 0x1a8840713313440000, 0x252a98c3b13440000, 0x1452a0644713440000, 0x141a9ca44713440000, 0x2d2a9624713440000, 0xc6b0a82b313440000, 0x1052b3943313440000, 0x105aab843313440000, 0x598231b313440000, 0x5b0285b313440000, 0x28a42763313440000, 0x28b0a623313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 138], checked_leaf (checkRow_sound (codes := [0x176a83303313440000, 0x1742a3a03313440000, 0x2ca88703313440000, 0x2ca98303313440000, 0x2d898843313440000, 0x2acf5303313440000, 0xaa25701713440000, 0x1aa81c2c5313440000, 0x144429b03313440000, 0x142cf5303313440000, 0x105563a43313440000, 0x146ac8813313440000, 0x145060713313440000, 0x105a21613313440000, 0x1a8108713313440000, 0x2886b113313440000, 0x2d8a1741713440000, 0x1458a0641713440000, 0x145a99101713440000, 0x145cb1701713440000, 0x181ac2129713440000, 0x145c8d701713440000, 0x105c22641713440000, 0x105ae2229713440000, 0x105ac2301713440000, 0x170ab5301713440000, 0x128a22059713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268, 259], checked_leaf (checkRow_sound (codes := [0x2d8d4e8901713440000, 0x23a52d5604313440000, 0x1c2cb086c2313440000, 0x23a52d5604313440000, 0x221c355103313440000, 0x2c252d52c4b13440000, 0x2b45393044713440000, 0x2d054c1a44713440000, 0x2385314d43313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 268], checked_children (n := 0) [row256, row257, row258, row259] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 131], checked_leaf (checkRow_sound (codes := [0x1a5ad1604313440000, 0x315286c1913440000, 0x1a5ad5204313440000, 0x19955103313440000, 0x105ad3044313440000, 0xe9b83b02313440000, 0x2b534343313440000, 0x295038c5313440000, 0x3455d2c4313440000, 0x2bb15223313440000, 0x184a102ec313440000, 0xc5b84443313440000, 0x183b14343313440000, 0x105b15043313440000, 0x1b845ab313440000, 0x105a102ec313440000, 0x128a130ec313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 133], checked_leaf (checkRow_sound (codes := [0x1a5ad1803313440000, 0x315282c3913440000, 0x1a5ad5801313440000, 0x144ad0303313440000, 0x1add108c1313440000, 0x184b03611313440000, 0x144758a11313440000, 0x144b030d1313440000, 0x2891d0d1313440000, 0x2bb15621313440000, 0x6b110ec313440000, 0x14575c421313440000, 0x106b958c1313440000, 0x128d552c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 134], checked_leaf (checkRow_sound (codes := [0xe9b85503313440000, 0x2e4e1d43313440000, 0x29504ac3313440000, 0x35284743313440000, 0x352accc4313440000, 0x184b03213313440000, 0x144b03213313440000, 0x144b002d3313440000, 0x1a8300713313440000, 0x14092b053313440000, 0x25a9982b313440000, 0xc4b82843313440000, 0xc4b6222b313440000, 0x106a99943313440000, 0x144a98843313440000, 0x1b8295b313440000, 0x28342763313440000, 0x158942063313440000, 0x28362623313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 137], checked_leaf (checkRow_sound (codes := [0x25cd3941313440000, 0x1a55438c1313440000, 0x144ad0701313440000, 0x183955701313440000, 0x169b83503313440000, 0x2e534ac1313440000, 0x2d6848c1313440000, 0x3455d8c1313440000, 0x184b03213313440000, 0x144cd8a11313440000, 0x1a8303113313440000, 0x128a188d1313440000, 0x2bb11625313440000, 0x6b140e9313440000, 0xc4b604c1313440000, 0x183b95701313440000, 0x144b540c1313440000, 0x1a8373503313440000, 0x128d558c1313440000, 0x140b130e1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 138], checked_leaf (checkRow_sound (codes := [0x1a5a8b803313440000, 0x1a5aa9803313440000, 0x144a81703313440000, 0x29898b03313440000, 0x105a98843313440000, 0x1a9a25503313440000, 0x18da1d4c1913440000, 0x184cad303313440000, 0x185365613313440000, 0x185364613313440000, 0x2832b113313440000, 0x128a23053313440000, 0x5ba2063313440000, 0x18634212b313440000, 0x1ba21ab313440000, 0x10534212b313440000, 0x128d62343313440000, 0x1a8b62843313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 140], checked_leaf (checkRow_sound (codes := [0x1a56ab801313440000, 0x1a56ab801313440000, 0x2c6a8701313440000, 0x1caa8701313440000, 0x1858a88c1313440000, 0x16d623501313440000, 0x2a9a1743313440000, 0x2d81c4c1313440000, 0x35424ac1313440000, 0x1855358c1313440000, 0x14481ba11313440000, 0x144ac5213313440000, 0x144818ad1313440000, 0x1a8818711313440000, 0x2d8a9623313440000, 0x145ae2621313440000, 0xc4b02ac1313440000, 0x185ca9703313440000, 0x144aa0ac1313440000, 0x599a119313440000, 0x5b028e9313440000, 0x1a8b9a701313440000, 0x28b1a621313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 145], checked_leaf (checkRow_sound (codes := [0x29503ac1913440000, 0x29996ac4313440000, 0x357502c4313440000, 0x1d955644313440000, 0x2dd162c4313440000, 0x2e531ac4313440000, 0x29503ac4313440000, 0x2d6842c4313440000, 0x2d519ac4313440000, 0x352a6ac4313440000, 0x53286d4313440000, 0x5d032d4313440000, 0x28b182d4313440000, 0x28b03654313440000, 0x5b1505c313440000, 0x185d552c4313440000, 0x5b110ec313440000, 0x53604ec313440000, 0x1a8b562c4313440000, 0x28b4445c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 261], checked_leaf (checkRow_sound (codes := [0x2ba5ad1803313440000, 0x2c315282c3913440000, 0x23a1ad5803313440000, 0x2b44ad0303313440000, 0x23853150c4313440000, 0x32c4305a13313440000, 0x3344360a13313440000, 0x638431da13313440000, 0x4b28a182d4313440000, 0x2c33b11625313440000, 0x2606b110ec313440000, 0x234535c423313440000, 0x2205b160ec313440000, 0x2728d552c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 265], checked_leaf (checkRow_sound (codes := [0x23a1755803313440000, 0x1d4db034c1913440000, 0x2344350b03313440000, 0x2331750943313440000, 0x6369ac4503313440000, 0x53314f5803313440000, 0x522c283b03313440000, 0x63064f5943313440000, 0x5345303813313440000, 0x4b44ae0213313440000, 0x43a82c5113313440000, 0x4b408e0353313440000, 0x2c25ad182b313440000, 0x2605b910e5313440000, 0x2345358503313440000, 0x2301ad6943313440000, 0x2305355103313440000, 0x2228343563313440000, 0x27409502e5313440000, 0x2340b130e5313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274, 268], checked_leaf (checkRow_sound (codes := [0x2c36a8d703313440000, 0x2b74aa1603313440000, 0x2b05a818c3313440000, 0x2d84aa9703313440000, 0x2944898343313440000, 0x676d621503313440000, 0x35aa8e1a03313440000, 0x182ea194c1913440000, 0x542d4242c3313440000, 0x3376423943313440000, 0x5785625213313440000, 0x3b06ac1813313440000, 0x6785764213313440000, 0x3a2882b313313440000, 0x2c2d8a9623313440000, 0x2745ae2223313440000, 0x2745ac2303313440000, 0x2d858a1743313440000, 0x2b05a98303313440000, 0x22057a21ab313440000, 0x2305ac212b313440000, 0x2828a2235b313440000, 0x2228ae282b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 274], checked_children (n := 0) [row245, row246, row247, row248, row249, row250, row251, row252, row253, row254] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x2bac1902313440000, 0x173853805313440000, 0xd5486c4913440000, 0x1769508c1313440000, 0x103a550c4313440000, 0x2d2d52c4913440000, 0xc5508a43913440000, 0xc5394343913440000, 0x1452d3044913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 134], checked_leaf (checkRow_sound (codes := [0x1726e1a04313440000, 0x2d60b504313440000, 0x19aae5204313440000, 0xad418c3913440000, 0x2b5442c4313440000, 0x35543303313440000, 0x145503843313440000, 0x1432e0a14313440000, 0x143741a14313440000, 0x103ac1a14313440000, 0x14360ca14313440000, 0x1706088d4313440000, 0x2d2a98c3913440000, 0x185299943913440000, 0x185a9d843313440000, 0x1d2a9624b13440000, 0xc5d02343313440000, 0xc5ba2843313440000, 0x141aa3a43913440000, 0x145298843913440000, 0x145b0a81b313440000, 0x158b8a943313440000, 0x140b0a743313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x17389ca01313440000, 0x16e884ac1313440000, 0x2b8a88c1313440000, 0x356a8701313440000, 0x103aa88c1313440000, 0x1728e1a03313440000, 0x2d623501313440000, 0x16d81c4c1313440000, 0x143424ac1313440000, 0x1ae42b303313440000, 0x143ae8811313440000, 0x18372d811313440000, 0x10362d811313440000, 0x1706208d1313440000, 0x2d6a98c1913440000, 0x185ca98c1913440000, 0xc5aac0c1313440000, 0x57a20e1313440000, 0xc5b820e1313440000, 0x145b1a819313440000, 0x145b028c1313440000, 0x170ba28c1313440000, 0x140ae28c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0x165c8c603313440000, 0x19caac203313440000, 0x144a818c3313440000, 0x35298b03313440000, 0x185898843313440000, 0x141ae8813313440000, 0x144ac1813313440000, 0x296a98c5913440000, 0x14589ca43313440000, 0x14529d103313440000, 0x1456a3a41913440000, 0x1452a0ac1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 146], checked_leaf (checkRow_sound (codes := [0x17329ca04313440000, 0x176a842c4313440000, 0x143a818c4313440000, 0x143aa02c4313440000, 0x1456a0644313440000, 0x1aa623305313440000, 0x2ad2e2c4313440000, 0xaa1d8c1913440000, 0x2b42d2c4313440000, 0x2acee2c4313440000, 0x3555ba44313440000, 0xc5a19814313440000, 0x1456c1814313440000, 0x1450588d4313440000, 0x1700c18d4313440000, 0x14066c0d4313440000, 0x2d699829913440000, 0x145c8d8c1913440000, 0xc5c1a841913440000, 0xc5b1a229913440000, 0xc5b022c1913440000, 0x145698841913440000, 0x145aa02c1913440000, 0x145cb18c1913440000, 0x181b020e9913440000, 0x1a8aae2c1913440000, 0x158a1a061913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 259], checked_leaf (checkRow_sound (codes := [0x1c2bac1902313440000, 0x239d855803313440000, 0x2d8d5056c1913440000, 0x239d855803313440000, 0x2303a550c4313440000, 0x222d2d5cc4313440000, 0x2cc5508a43913440000, 0x2cc5394343913440000, 0x2b45394043913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276, 266], checked_leaf (checkRow_sound (codes := [0x2a2eab3303313440000, 0x2bacaa3203313440000, 0x1b85a81703313440000, 0x1b85a99d03313440000, 0x2985898343313440000, 0x15aa8e1a03313440000, 0x162ea21503313440000, 0x696d8194c1913440000, 0x1585424343313440000, 0x1535423343313440000, 0x1a05901753313440000, 0x1a05a21713313440000, 0x6305a25613313440000, 0x6380a23953313440000, 0x2c2d6a98c1913440000, 0x2d85699941913440000, 0x2ac5aa10c1913440000, 0x220599a1a9913440000, 0x22c5b020e9913440000, 0x2945b1a219913440000, 0x2945b022c1913440000, 0x2740a1a361913440000, 0x2340b1a741913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 276], checked_children (n := 0) [row237, row238, row239, row240, row241, row242, row243] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 131], checked_leaf (checkRow_sound (codes := [0x166a53204713440000, 0x1a5a51604713440000, 0x12ea50644713440000, 0x101a550c4713440000, 0x18d544701713440000, 0xd5438c1913440000, 0x29425701713440000, 0x105429644713440000, 0x141a13b01713440000, 0x184a1066c713440000, 0x141b844c1713440000, 0x181a10729713440000, 0x101a34541713440000, 0x144a11644713440000, 0x28a14ae1713440000, 0x128a1066c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 133], checked_leaf (checkRow_sound (codes := [0x166a53801713440000, 0x1a5a51803713440000, 0x1adc50701713440000, 0x141b14043713440000, 0x6a0c711713440000, 0x18560c811713440000, 0x140760255713440000, 0x28961053713440000, 0x143a11845713440000, 0x6b1606b713440000, 0x14574c421713440000, 0x145a51d03713440000, 0x18574e501713440000, 0x144a11843713440000, 0x28d54a0b713440000, 0x100b55644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 134], checked_leaf (checkRow_sound (codes := [0x18d543304713440000, 0xd5442c3913440000, 0x2d284644713440000, 0x181685844713440000, 0x6a0b314713440000, 0x18560c214713440000, 0x140a0c654713440000, 0x14030c0d5713440000, 0x144b828c1713440000, 0x186b62629713440000, 0x3b82971713440000, 0x5d42729713440000, 0x28762829713440000, 0x1a8b420e1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 137], checked_leaf (checkRow_sound (codes := [0xdc56b03713440000, 0x105a55843713440000, 0x146a56303713440000, 0x18d544303713440000, 0x29425303713440000, 0x2d284843713440000, 0x105429843713440000, 0x6a0c313713440000, 0x140760a51713440000, 0x140a0c853713440000, 0x180b28853713440000, 0x143a15841713440000, 0x6b1406b713440000, 0x185760445713440000, 0x30b95063713440000, 0x100b55843713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 138], checked_leaf (checkRow_sound (codes := [0x166a99801713440000, 0x1a5a8b801713440000, 0x12ea83841713440000, 0x1adc83301713440000, 0x101aa88c1713440000, 0xda23501713440000, 0x165a194c1913440000, 0x14550bb01713440000, 0x181cad701713440000, 0x145620311713440000, 0x185624211713440000, 0x28728311713440000, 0x1a8624051713440000, 0x1702208d1713440000, 0x5a99129713440000, 0x1ba20e1713440000, 0x1b42729713440000, 0x6a8b129713440000, 0x3ba2069713440000, 0x105762229713440000, 0x105742301713440000, 0x140aa10e1713440000, 0x1403628c1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 140], checked_leaf (checkRow_sound (codes := [0x1a52a9803713440000, 0x1a528d803713440000, 0x352a8843713440000, 0x352a8303713440000, 0x101aa8843713440000, 0x2a163301713440000, 0x2d21c4c1913440000, 0x2a12b301713440000, 0x2d424641713440000, 0x181425843713440000, 0x5065313713440000, 0x185064213713440000, 0x140b01a53713440000, 0x140064a53713440000, 0x14508d843713440000, 0x145a62621713440000, 0x185b02a43713440000, 0x14528bd05713440000, 0x105072843713440000, 0x185a72303713440000, 0x105a0a303713440000, 0x28aa6a0b713440000, 0x28a62829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 145], checked_leaf (checkRow_sound (codes := [0x1a5a53801713440000, 0x34a558c1713440000, 0x31b55644713440000, 0xd5432c4913440000, 0x29423b01713440000, 0x10542b841713440000, 0x181684a44713440000, 0x18560c214713440000, 0x140c65711713440000, 0x28960651713440000, 0x1408298d1713440000, 0x145a53d01713440000, 0x144a13841713440000, 0x105741501713440000, 0x128a108cd713440000, 0x28d5460d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 146], checked_leaf (checkRow_sound (codes := [0x18d29ca04713440000, 0x1ab28ca04713440000, 0x2b2a0a44713440000, 0x1412a0ac4713440000, 0x141aa0644713440000, 0x16ba21501713440000, 0x29a1c4c1913440000, 0x2d50ba44713440000, 0x296aca44713440000, 0x5d63311713440000, 0x18166d814713440000, 0x14066ca54713440000, 0x28b08654713440000, 0x140d64051713440000, 0x6ab306c713440000, 0x5ba2061713440000, 0x145762221713440000, 0x145742301713440000, 0x1ba21a9713440000, 0x5a8b06c713440000, 0x105342129713440000, 0x28aa306c713440000, 0x28362829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 148], checked_leaf (checkRow_sound (codes := [0x17529d801713440000, 0x1ad28b804713440000, 0x352a8701713440000, 0x1052a88c1713440000, 0x1458a0641713440000, 0x2d063501713440000, 0x2aa1c2c1913440000, 0x2942c644713440000, 0x18214b844713440000, 0x183425841713440000, 0x51a1711713440000, 0x145064611713440000, 0x28b08654713440000, 0x14086c0d1713440000, 0x18508386c713440000, 0x145c0a8c4713440000, 0x143a62225713440000, 0x183b02a45713440000, 0x145a72701713440000, 0x14508b844713440000, 0x103a0ab01713440000, 0x140aa5644713440000, 0x1a8a0a0e5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 161], checked_leaf (checkRow_sound (codes := [0x2b850a44713440000, 0x144353a44713440000, 0x1419502c4713440000, 0x141b10644713440000, 0x2942b304713440000, 0x2d284644713440000, 0x14440ba44713440000, 0x296a5a44713440000, 0x140741a54713440000, 0x140a0c654713440000, 0x28b08654713440000, 0x14030d0d4713440000, 0x180b950cc713440000, 0x30b5560c713440000, 0x28b1306c713440000, 0x2877440c713440000, 0x140955644713440000, 0x14034c4c4713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 261], checked_leaf (checkRow_sound (codes := [0x2b66a53801713440000, 0x27a3a51805713440000, 0x2635655101713440000, 0x2701755044713440000, 0x560560cb11713440000, 0x578560c811713440000, 0x6b40a60711713440000, 0x5380b28654713440000, 0x2743a11845713440000, 0x2206b1306c713440000, 0x274574c421713440000, 0x2783a55d01713440000, 0x278574e501713440000, 0x2605b1106c713440000, 0x2228754c0d713440000, 0x2300b55644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 265], checked_leaf (checkRow_sound (codes := [0x27a3355801713440000, 0x2733350941713440000, 0x1771750b01713440000, 0x676ba44501713440000, 0x6503575841713440000, 0x65856a9b01713440000, 0x1501435941713440000, 0x5745701811713440000, 0x4728605851713440000, 0x47a8645111713440000, 0x4b40860751713440000, 0x2743a15841713440000, 0x2205b93065713440000, 0x2745748501713440000, 0x2340b96065713440000, 0x2340954645713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 268], checked_leaf (checkRow_sound (codes := [0x2a2ea9e301713440000, 0x23a1aab801713440000, 0x2b46ab3301713440000, 0x2d05aab841713440000, 0x23442a0741713440000, 0x636d223501713440000, 0x622d21c4c1913440000, 0x542a12b301713440000, 0x542d424641713440000, 0x1585424341713440000, 0x5385225611713440000, 0x1905161611713440000, 0x1a30b08711713440000, 0x43a8228711713440000, 0x294509d301713440000, 0x2345a62621713440000, 0x2345a42701713440000, 0x2985083329713440000, 0x27051a2341713440000, 0x2805a22669713440000, 0x2305a42129713440000, 0x1a28aa1621713440000, 0x2228a62829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 273], checked_leaf (checkRow_sound (codes := [0x2ba5a53801713440000, 0x2c34a558c1713440000, 0x2c31b55644713440000, 0x6965a0b4c1913440000, 0x1429423b01713440000, 0x550542b841713440000, 0x5581684a44713440000, 0x578560c214713440000, 0x5d40c65711713440000, 0x4a28960651713440000, 0x4b408298d1713440000, 0x2945a53d01713440000, 0x2b44a13841713440000, 0x2705741501713440000, 0x2328a108cd713440000, 0x2228d5460d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290, 276], checked_leaf (checkRow_sound (codes := [0x237529d801713440000, 0x2bad28b804713440000, 0x22352a8701713440000, 0x23052a88c1713440000, 0x2b458a0641713440000, 0x622d063501713440000, 0x642aa1c2c1913440000, 0x442942c644713440000, 0x558214b844713440000, 0x5583425841713440000, 0x1a051a1711713440000, 0x5345064611713440000, 0x4a28b08654713440000, 0x634086c0d1713440000, 0x238508386c713440000, 0x2345c0a8c4713440000, 0x2743a62225713440000, 0x2783b02a45713440000, 0x2345a72701713440000, 0x2b4508b844713440000, 0x2303a0ab01713440000, 0x2340aa5644713440000, 0x23a8a0a0e5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 290], checked_children (n := 0) [row221, row222, row223, row224, row225, row226, row227, row228, row229, row230, row231, row232, row233, row234, row235] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 131], checked_leaf (checkRow_sound (codes := [0x75429903713440000, 0x1aea50303713440000, 0x2d854043713440000, 0x1ac368842713440000, 0x2d314043713440000, 0x26b08642713440000, 0x2d195063713440000, 0x14216c063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 134], checked_leaf (checkRow_sound (codes := [0x6d1a9503713440000, 0x1aea41503713440000, 0x25445303713440000, 0x35585301713440000, 0xd52d843713440000, 0x29b48813713440000, 0x31c28b13713440000, 0x186d113713440000, 0x146840853713440000, 0x2d2a8843713440000, 0x2d0a8c63713440000, 0xdab5843713440000, 0x25842c43713440000, 0x25b0a22b713440000, 0x146b0aa43713440000, 0x144a42063713440000, 0x1b0aa23713440000, 0x146b82063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 138], checked_leaf (checkRow_sound (codes := [0x6eb43501713440000, 0x25a88701713440000, 0x2d960441713440000, 0xdca8701713440000, 0x2d951611723440000, 0x1ad748811723440000, 0x6d500751723440000, 0x185119151723440000, 0x1ad548611723440000, 0xda85111723440000, 0x25728211713440000, 0xda20711713440000, 0x5b28311713440000, 0x14511c051713440000, 0x1aca1c211713440000, 0x2d8a0641713440000, 0x148cae621713440000, 0x25aa10c1713440000, 0x2d081729713440000, 0x148d62621713440000, 0xdb820e1713440000, 0x5c88729713440000, 0x145a1a061713440000, 0x2c15a221713440000, 0x28aa1621713440000, 0x1115d421723440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 140], checked_leaf (checkRow_sound (codes := [0x191b4270172b440000, 0x2cb48681723440000, 0x21aa8701713440000, 0x22aa064172b440000, 0x2d951611723440000, 0x2d908611713440000, 0x1acb48611713440000, 0x1575030172b440000, 0x2d6a9821713440000, 0x2ab510c1723440000, 0x10b4871172b440000, 0x2b61621713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 146], checked_leaf (checkRow_sound (codes := [0x6e284744713440000, 0x21aa8701713440000, 0x2d2a0644713440000, 0x1acb44441713440000, 0xdaa5644713440000, 0x14aa25701713440000, 0x2541d301713440000, 0x2ab0d644713440000, 0xd55ca44713440000, 0x29160711713440000, 0x195d111713440000, 0x5b08654713440000, 0x146818851713440000, 0x2eaac644713440000, 0x25832641713440000, 0x25b1a229713440000, 0x25b022c1713440000, 0x6a1a361713440000, 0x5c8866c713440000, 0x144a1a061713440000, 0x1850a066c713440000, 0x1b1aa21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 148], checked_leaf (checkRow_sound (codes := [0x175286701713440000, 0x2d288704713440000, 0x2e2a8701713440000, 0x161b70444713440000, 0x2d8a5641713440000, 0xd708a14713440000, 0x185108654713440000, 0x2e7a5444713440000, 0x2d8ac641713440000, 0x2d2ac0c1713440000, 0x145088664713440000, 0x186aa5644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 162], checked_leaf (checkRow_sound (codes := [0x131b4b404713440000, 0x171b41504713440000, 0x21aa8644713440000, 0x1a9b44444713440000, 0xdaac644713440000, 0x12d219544713440000, 0x2d161444713440000, 0x2141dc44713440000, 0x18a161744713440000, 0xd55d844713440000, 0x25a09614713440000, 0x169c0d614713440000, 0x168058a54713440000, 0x16e221614713440000, 0x168218854713440000, 0x2d08c644713440000, 0x17628c604713440000, 0x166342644713440000, 0x14815a844713440000, 0x25a422c4713440000, 0x16ea84644713440000, 0x16ec84644713440000, 0x175c8560c713440000, 0x168c1a14c713440000, 0x174a8560c713440000, 0x144a1a14c713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 259], checked_leaf (checkRow_sound (codes := [0x1875c29702713440000, 0x272ea56204713440000, 0x262ea55044713440000, 0x67ac368842713440000, 0x260d0d0d61713440000, 0x3c26b08642713440000, 0x1625cd6a44713440000, 0x1786a2c062713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 262], checked_leaf (checkRow_sound (codes := [0x472e131541713440000, 0x65aaa41704713440000, 0x3425585301713440000, 0x3425584341713440000, 0x358d42d844713440000, 0x1a29b08614713440000, 0x3229a45614713440000, 0x338106c154713440000, 0x670506d054713440000, 0x2835081761713440000, 0x1c2eaac644713440000, 0x2835aa9621713440000, 0x642aa45644713440000, 0x2235ba2629713440000, 0x2606b82361713440000, 0x358546d844713440000, 0x2206ba2829713440000, 0x15055aea44713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 274], checked_leaf (checkRow_sound (codes := [0x226e284744713440000, 0x2221aa8701713440000, 0x2a2d2a0644713440000, 0x67acb44441713440000, 0x2c0daa5644713440000, 0x634aa25701713440000, 0x542541d301713440000, 0x642ab0d644713440000, 0x640d55ca44713440000, 0x3229160711713440000, 0x620195d111713440000, 0x3a05b08654713440000, 0x5746818851713440000, 0x222eaac644713440000, 0x2825832641713440000, 0x2625b1a229713440000, 0x2825b022c1713440000, 0x2606a1a361713440000, 0x2805c8866c713440000, 0x2744a1a061713440000, 0x23850a066c713440000, 0x2201b1aa21713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296, 276], checked_leaf (checkRow_sound (codes := [0x2375286701713440000, 0x2a2d288704713440000, 0x222e2a8701713440000, 0x6761b70444713440000, 0x2c2d8a5641713440000, 0x160d708a14713440000, 0x3b85108654713440000, 0x162e7a5444713440000, 0x2c2d8ac641713440000, 0x222d2ac0c1713440000, 0x2b45088664713440000, 0x2386aa5644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 296], checked_children (n := 0) [row209, row210, row211, row212, row213, row214, row215, row216, row217, row218, row219] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 131], checked_leaf (checkRow_sound (codes := [0x1a94296c4913440000, 0x1763502c4913440000, 0x1aba68642913440000, 0x2d2d3044913440000, 0x1eac1842913440000, 0x2d19505c913440000, 0x2d315043913440000, 0x1856150cc913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 134], checked_leaf (checkRow_sound (codes := [0x14d18d4c4913440000, 0x172a098c3913440000, 0xb42d2c4913440000, 0x1a942d643913440000, 0x2e5852c1913440000, 0xdac1813913440000, 0xd1488d3913440000, 0x146608654913440000, 0x174d0d4913440000, 0x2d0a8c5c913440000, 0x29aab843913440000, 0x2d298843913440000, 0x1d60ac44913440000, 0x2baca22c913440000, 0x143a0a05c913440000, 0xc6a72a43913440000, 0x146b820cc913440000, 0x1acaac4913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 138], checked_leaf (checkRow_sound (codes := [0x14e283943913440000, 0xba858c1913440000, 0x1abb43441913440000, 0x29a9d843913440000, 0x2d298843913440000, 0x6aa1d8c1913440000, 0x2b421ac1913440000, 0x2aae9843913440000, 0x29563a43913440000, 0xd1588d1913440000, 0x5ac1853913440000, 0x146620651913440000, 0x17650d1913440000, 0x2eaab843913440000, 0x1d632841913440000, 0x2bae2229913440000, 0x2bac2301913440000, 0x5c8166b913440000, 0x143a22059913440000, 0x6a22359913440000, 0x18509894b913440000, 0x1ae2ac1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 140], checked_leaf (checkRow_sound (codes := [0x171a868c1913440000, 0xd2858c3913440000, 0x15d370443913440000, 0x1abaa8641913440000, 0x2e2a88c1913440000, 0xd8c1a13913440000, 0x1850c1853913440000, 0x2e99d443913440000, 0x2d8b5641913440000, 0x2d2b0ac1913440000, 0x14508185b913440000, 0x186a9d80b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 146], checked_leaf (checkRow_sound (codes := [0x14eb444c1913440000, 0x2ba818c1913440000, 0xf6a81741913440000, 0x2d758441913440000, 0x29ca88c1913440000, 0x19d8e9401913440000, 0x18dc1d4c1913440000, 0x1734252c1913440000, 0x1750e94c1913440000, 0x171426ac1913440000, 0x2b8c5211913440000, 0x29a188d1913440000, 0x1aba23211913440000, 0x5ac52d1913440000, 0x185a1b051913440000, 0x148cae819913440000, 0x2d698841913440000, 0x2eaa82c1913440000, 0x148d5a819913440000, 0x2d0818e9913440000, 0x29b82119913440000, 0x2b162219913440000, 0x5c818e9913440000, 0x145a22059913440000, 0x28a998c1913440000, 0x291a2ac1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 148], checked_leaf (checkRow_sound (codes := [0x19d283941913440000, 0x1d2858c1913440000, 0x1ab283941913440000, 0x1d2a88c1913440000, 0x2baa8641913440000, 0x2d6c1811913440000, 0x1abb41611913440000, 0x2d8a9619913440000, 0x159702c1913440000, 0x1ab58301913440000, 0x172b41819913440000, 0x2b598c1913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 162], checked_leaf (checkRow_sound (codes := [0x19d34c403913440000, 0x1ad343443913440000, 0x29aab843913440000, 0x1753414c3913440000, 0xdaa8643913440000, 0x15d061543913440000, 0x18a14b943913440000, 0x29565643913440000, 0x2d14b443913440000, 0xb425c43913440000, 0x2e061613913440000, 0x143029853913440000, 0x168060653913440000, 0x169c29613913440000, 0x168220a53913440000, 0x17628b803913440000, 0x15ea42843913440000, 0x141162643913440000, 0x2d08b843913440000, 0x2ba0a303913440000, 0x175c85843913440000, 0x173a85843913440000, 0x172b4380b913440000, 0x143a2206b913440000, 0x175a8380b913440000, 0x145a220cb913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x176288743913440000, 0x1ae285643913440000, 0x14dcb0643913440000, 0x16e281783913440000, 0x6dcb0643913440000, 0x17520d613913440000, 0x175229613913440000, 0x146aa9643913440000, 0x146a8d643913440000, 0x175281783913440000, 0x176a85643913440000, 0x176a8560b913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304, 259], checked_leaf (checkRow_sound (codes := [0x59a9c296c2913440000, 0x295e356203913440000, 0x69aba68642913440000, 0x282e355043913440000, 0x3c1eac1842913440000, 0x181dd16a43913440000, 0x260d110d59913440000, 0x434662e0ca913440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 304], checked_children (n := 0) [row199, row200, row201, row202, row203, row204, row205, row206, row207] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 131], checked_leaf (checkRow_sound (codes := [0xe6a65203513440000, 0xe62c701513440000, 0x133a71a03513440000, 0x319438c1513440000, 0x1d82c243513440000, 0x105629644513440000, 0x1602c52c4513440000, 0x1682c4645513440000, 0xec18d644513440000, 0xe810686b513440000, 0x143305223513440000, 0x2ba45223513440000, 0x1680462e5513440000, 0xe8a44063513440000, 0x12b1a9843513440000, 0x1280c666c513440000, 0x1682c3845513440000, 0x16804631d513440000, 0x128a0b05c513440000, 0x2ca4521c513440000, 0x1458c3845513440000, 0x2d70460d513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 133], checked_leaf (checkRow_sound (codes := [0x1602c58c1513440000, 0xec135629513440000, 0x1ae1058c1513440000, 0x143305621513440000, 0x2ba45621513440000, 0x168046ae1513440000, 0x286cc161513440000, 0x1ab12e629513440000, 0x1a8cc5701513440000, 0x168046b19513440000, 0x2c10b159513440000, 0x2ca45819513440000, 0x145644a19513440000, 0x2d845621513440000, 0x145703941513440000, 0x185143ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 134], checked_leaf (checkRow_sound (codes := [0xe6b29601513440000, 0xe62b304513440000, 0x133acd801513440000, 0x319442c3513440000, 0x2d6442c4513440000, 0x2d2c4644513440000, 0x141b03843513440000, 0x1602298c3513440000, 0x1a822b843513440000, 0x1aca1d843513440000, 0x1ae0298c1513440000, 0x143229624513440000, 0xe8c40a63513440000, 0x286c8364513440000, 0x12803386b513440000, 0x2e029719513440000, 0x12821d843513440000, 0x128a0885b513440000, 0x2c10835b513440000, 0x2d148663513440000, 0x1d840a63513440000, 0x15d02094b513440000, 0x175028663513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 137], checked_leaf (checkRow_sound (codes := [0x1aba6c601513440000, 0xe62c303513440000, 0x1ab32c601513440000, 0x2d6448c1513440000, 0x1d82c641513440000, 0x1adc19701513440000, 0x101a1d8c1513440000, 0x1682c4a43513440000, 0xe91ac621513440000, 0xe91458c1513440000, 0x143301625513440000, 0x2ba41625513440000, 0x1a8041ce5513440000, 0x1a86e8065513440000, 0x281ab859513440000, 0x1280c686b513440000, 0x2e045719513440000, 0x2c044ae9513440000, 0x2d0c5661513440000, 0x2d14b063513440000, 0x1d845621513440000, 0x2d704a0b513440000, 0x352c5621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 138], checked_leaf (checkRow_sound (codes := [0x3578bb01513440000, 0xd623b01513440000, 0x1a5a198c1513440000, 0x144a19701513440000, 0x183b0d701513440000, 0x181af5701513440000, 0x1606298c1513440000, 0x168623a41513440000, 0x16cc1d843513440000, 0xec021ac1513440000, 0x2ba29621513440000, 0x168060a63513440000, 0x28da8a63513440000, 0x168031b19513440000, 0x128a18859513440000, 0x2e158319513440000, 0x129140b19513440000, 0x145625219513440000, 0x2d158661513440000, 0x2d840a63513440000, 0x105a1d843513440000, 0x35d40663513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 140], checked_leaf (checkRow_sound (codes := [0x1a572b201513440000, 0x14ea21703513440000, 0x17470ba01513440000, 0x34a1c2c1513440000, 0x2ca19701513440000, 0x2b12b301513440000, 0x2d624641513440000, 0x185a242c1513440000, 0x14062c2e1513440000, 0x1ad62b301513440000, 0x2e0298e1513440000, 0xe8021ae9513440000, 0x14582b221513440000, 0x2d62b221513440000, 0xe8060761513440000, 0xe8a40ae1513440000, 0x1ad62b301513440000, 0x168825641513440000, 0x168821ac1513440000, 0x1aca2c219513440000, 0x2cd40319513440000, 0x168818859513440000, 0x128d40319513440000, 0x14560d621513440000, 0x145380b19513440000, 0x1858298c1513440000, 0x185840ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 145], checked_leaf (checkRow_sound (codes := [0x1a52eb801513440000, 0x1a5a6b801513440000, 0x319432c4513440000, 0x144a0b701513440000, 0x19a25701513440000, 0x10562b841513440000, 0x1adc218c1513440000, 0x1602c18c5513440000, 0xec1ab841513440000, 0xe810666c513440000, 0x28c458e1513440000, 0xec044ac1513440000, 0x1291ab819513440000, 0x1682c3a44513440000, 0x168304ac1513440000, 0x1a8041d1d513440000, 0x2ca4181d513440000, 0x1ac10505d513440000, 0x1452c5621513440000, 0x1d945621513440000, 0x14506c05c513440000, 0x1458c3a44513440000, 0x1853058c1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 146], checked_leaf (checkRow_sound (codes := [0x1aba21701513440000, 0x2e9a1ac1513440000, 0x2981cac1513440000, 0x2d6242c1513440000, 0x34ae98c1513440000, 0x1853358c1513440000, 0x143829621513440000, 0x168031ae1513440000, 0xe8a20661513440000, 0x28d602e1513440000, 0xe8340ae1513440000, 0x16bc25644513440000, 0x16861ca41513440000, 0x168234ac1513440000, 0x168058a5c513440000, 0x2ca29819513440000, 0x2e1a8a5c513440000, 0x145640a5c513440000, 0x2d82e219513440000, 0x145160859513440000, 0x1da2560c513440000, 0x185d408cc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 148], checked_leaf (checkRow_sound (codes := [0x1738e1a01513440000, 0x33163301513440000, 0x19d8e5201513440000, 0xea198c4513440000, 0x2ba242c1513440000, 0x35a1b301513440000, 0x1050e98c1513440000, 0x14581b841513440000, 0x14562c2c1513440000, 0x1ad82c2c1513440000, 0xe882c641513440000, 0xe8a2c2c1513440000, 0x14082b2e1513440000, 0x1aba2b221513440000, 0x2bd402e1513440000, 0x168620661513440000, 0xe8c282e1513440000, 0x2e029719513440000, 0x1ad82c2c1513440000, 0x288252e9513440000, 0x128058959513440000, 0x2d82c219513440000, 0x128a08b19513440000, 0x1dc29621513440000, 0x2dc40ae1513440000, 0x35629621513440000, 0x185640ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 161], checked_leaf (checkRow_sound (codes := [0x166669803513440000, 0x1a52e9803513440000, 0x12e0e9843513440000, 0x1adc19303513440000, 0x101a298c3513440000, 0x141b03843513440000, 0x1682c3a44513440000, 0x1ac1a98c3513440000, 0x1a80c4c6b513440000, 0x1690c5843513440000, 0x1a8604a6b513440000, 0x12b18ca43513440000, 0x1a80c3c6c513440000, 0x168cc5303513440000, 0x1682c4a43513440000, 0x1a8744a43513440000, 0x1458c4a43513440000, 0x105745843513440000, 0x2d703a0c513440000, 0x1ad02c0cc513440000, 0x1851452e3513440000, 0x17502b063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 162], checked_leaf (checkRow_sound (codes := [0x18da23303513440000, 0xda1c2c4513440000, 0x2912b303513440000, 0x2d224643513440000, 0x10514b843513440000, 0x181625843513440000, 0x29c2b223513440000, 0x1a9a2b223513440000, 0x168220a63513440000, 0x169020663513440000, 0x1a8740a63513440000, 0x1a9a2c21c513440000, 0x168058a5c513440000, 0x16821885c513440000, 0x29c2c21c513440000, 0x1ac028a5c513440000, 0x14561ca44513440000, 0x105635843513440000, 0x2d823a0b513440000, 0x351a08cd513440000, 0x2d82660b513440000, 0x185198665513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 168], checked_leaf (checkRow_sound (codes := [0x1a83a9703513440000, 0x1ad221703513440000, 0x2521d303513440000, 0x2c161643513440000, 0x35c0d303513440000, 0x2d88d643523440000, 0xd95d843513440000, 0x141825643513440000, 0x17582c643513440000, 0x14882c643513440000, 0x148a2c2c3513440000, 0x175229623513440000, 0x175229623513440000, 0x145220663513440000, 0x148a20663513440000, 0x146d40a63513440000, 0x169c0d623513440000, 0x168058a63513440000, 0x2c235223513440000, 0x2c340a63513440000, 0x1aca2c643513440000, 0x28a25663513440000, 0x2d82560b513440000, 0x16811894b513440000, 0x29c29623513440000, 0x1a8158a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 176], checked_leaf (checkRow_sound (codes := [0x17038d8c4513440000, 0x1750598c4513440000, 0xb1652c4513440000, 0x1706e9844513440000, 0x29765644513440000, 0x2b14b844513440000, 0x2ec0d2c4513440000, 0x17562b844513440000, 0x141835644513440000, 0x14161d844513440000, 0x141a31ac4513440000, 0x17522981c513440000, 0x14505885c513440000, 0x141a1885c513440000, 0x17522981c513440000, 0x170c28a5c513440000, 0x2b23521c513440000, 0x2ba40a5c513440000, 0x169c2981c513440000, 0x168220a5c513440000, 0x2d61d844513440000, 0x29c298c4513440000, 0x1aba2b80c513440000, 0x1a8160acc513440000, 0x28a1d8cc513440000, 0x28760acc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 193], checked_leaf (checkRow_sound (codes := [0x2ba4c625513440000, 0x143350645523440000, 0xc5c44645513440000, 0xc6170665513440000, 0xc1b34645513440000, 0xc4a610c5513440000, 0x25a4b8c5513440000, 0xc5a0a645523440000, 0x185a4a8c5523440000, 0xc5a44645513440000, 0xc1b63845513440000, 0xc4b082c5513440000, 0x103c0c645513440000, 0x14615085d523440000, 0x1052f3845513440000, 0x146350645523440000, 0x144a602c5513440000, 0x183a4e705513440000, 0x103a0c645513440000, 0x10535c645513440000, 0x185a0a645523440000, 0x144b012c5513440000, 0x170ae1645513440000, 0x12860c05d513440000, 0x158c61745513440000, 0x128a4405d513440000, 0x158160665513440000, 0x18b3460d513440000, 0x1281588cd513440000, 0x18b6380d513440000, 0x1403198c5513440000, 0x100b5c645513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 261], checked_leaf (checkRow_sound (codes := [0x55602c58c1513440000, 0x14ec135629513440000, 0x15ae1058c1513440000, 0x5543305621513440000, 0x442ba45621513440000, 0x4568046ae1513440000, 0x64286cc161513440000, 0x15ab12e629513440000, 0x15a8cc5701513440000, 0x3568046b19513440000, 0x642c10b159513440000, 0x342ca45819513440000, 0x4545644a19513440000, 0x342d845621513440000, 0x1545703941513440000, 0x1585143ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 265], checked_leaf (checkRow_sound (codes := [0x45aba6c601513440000, 0x640e62c303513440000, 0x55ab32c601513440000, 0x542d6448c1513440000, 0x541d82c641513440000, 0x55adc19701513440000, 0x1501a1d8c1513440000, 0x45682c4a43513440000, 0x14e91ac621513440000, 0x14e91458c1513440000, 0x5543301625513440000, 0x442ba41625513440000, 0x45a8041ce5513440000, 0x45a86e8065513440000, 0x54281ab859513440000, 0x15280c686b513440000, 0x542e045719513440000, 0x442c044ae9513440000, 0x542d0c5661513440000, 0x642d14b063513440000, 0x341d845621513440000, 0x142d704a0b513440000, 0x14352c5621513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 268], checked_leaf (checkRow_sound (codes := [0x45a572b201513440000, 0x154ea21703513440000, 0x157470ba01513440000, 0x6434a1c2c1513440000, 0x142ca19701513440000, 0x542b12b301513440000, 0x542d624641513440000, 0x1585a242c1513440000, 0x554062c2e1513440000, 0x45ad62b301513440000, 0x142e0298e1513440000, 0x14e8021ae9513440000, 0x354582b221513440000, 0x442d62b221513440000, 0x32e8060761513440000, 0x42e8a40ae1513440000, 0x45ad62b301513440000, 0x3568825641513440000, 0x1568821ac1513440000, 0x35aca2c219513440000, 0x342cd40319513440000, 0x5568818859513440000, 0x1528d40319513440000, 0x154560d621513440000, 0x4345380b19513440000, 0x15858298c1513440000, 0x5385840ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 273], checked_leaf (checkRow_sound (codes := [0x55a52eb801513440000, 0x35a5a6b801513440000, 0x64319432c4513440000, 0x5544a0b701513440000, 0x1419a25701513440000, 0x550562b841513440000, 0x55adc218c1513440000, 0x55602c18c5513440000, 0x34ec1ab841513440000, 0x14e810666c513440000, 0x5428c458e1513440000, 0x44ec044ac1513440000, 0x15291ab819513440000, 0x45682c3a44513440000, 0x1568304ac1513440000, 0x35a8041d1d513440000, 0x342ca4181d513440000, 0x35ac10505d513440000, 0x15452c5621513440000, 0x141d945621513440000, 0x654506c05c513440000, 0x15458c3a44513440000, 0x15853058c1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 276], checked_leaf (checkRow_sound (codes := [0x15738e1a01513440000, 0x6433163301513440000, 0x359d8e5201513440000, 0x140ea198c4513440000, 0x142ba242c1513440000, 0x1435a1b301513440000, 0x15050e98c1513440000, 0x554581b841513440000, 0x454562c2c1513440000, 0x35ad82c2c1513440000, 0x34e882c641513440000, 0x14e8a2c2c1513440000, 0x554082b2e1513440000, 0x45aba2b221513440000, 0x442bd402e1513440000, 0x5568620661513440000, 0x14e8c282e1513440000, 0x142e029719513440000, 0x35ad82c2c1513440000, 0x14288252e9513440000, 0x4328058959513440000, 0x342d82c219513440000, 0x3328a08b19513440000, 0x141dc29621513440000, 0x322dc40ae1513440000, 0x1435629621513440000, 0x5385640ae1513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 289], checked_leaf (checkRow_sound (codes := [0x5566669803513440000, 0x55a52e9803513440000, 0x552e0e9843513440000, 0x55adc19303513440000, 0x1501a298c3513440000, 0x5541b03843513440000, 0x45682c3a44513440000, 0x15ac1a98c3513440000, 0x15a80c4c6b513440000, 0x45690c5843513440000, 0x35a8604a6b513440000, 0x352b18ca43513440000, 0x15a80c3c6c513440000, 0x1568cc5303513440000, 0x45682c4a43513440000, 0x35a8744a43513440000, 0x15458c4a43513440000, 0x3505745843513440000, 0x142d703a0c513440000, 0x15ad02c0cc513440000, 0x15851452e3513440000, 0x157502b063513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 296], checked_leaf (checkRow_sound (codes := [0x55a83a9703513440000, 0x65ad221703513440000, 0x542521d303513440000, 0x542c161643513440000, 0x3435c0d303513440000, 0x682d88d643523440000, 0x640d95d843513440000, 0x5541825643513440000, 0x157582c643513440000, 0x354882c643513440000, 0x1548a2c2c3513440000, 0x4575229623513440000, 0x4575229623513440000, 0x6545220663513440000, 0x3548a20663513440000, 0x3546d40a63513440000, 0x1569c0d623513440000, 0x5568058a63513440000, 0x342c235223513440000, 0x342c340a63513440000, 0x15aca2c643513440000, 0x3428a25663513440000, 0x142d82560b513440000, 0x156811894b513440000, 0x1429c29623513440000, 0x15a8158a63513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322, 304], checked_leaf (checkRow_sound (codes := [0x557038d8c4513440000, 0x65750598c4513440000, 0x140b1652c4513440000, 0x55706e9844513440000, 0x6429765644513440000, 0x542b14b844513440000, 0x442ec0d2c4513440000, 0x157562b844513440000, 0x3541835644513440000, 0x554161d844513440000, 0x1541a31ac4513440000, 0x357522981c513440000, 0x654505885c513440000, 0x4541a1885c513440000, 0x357522981c513440000, 0x3570c28a5c513440000, 0x442b23521c513440000, 0x442ba40a5c513440000, 0x1569c2981c513440000, 0x5568220a5c513440000, 0x142d61d844513440000, 0x1429c298c4513440000, 0x15aba2b80c513440000, 0x15a8160acc513440000, 0x4428a1d8cc513440000, 0x6428760acc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 322], checked_children (n := 0) [row176, row177, row178, row179, row180, row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192, row193, row194, row195, row196, row197] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x1452c42c2523440000, 0x1852c5642523440000, 0xed08d644523440000, 0x1b5642344523440000, 0x15d0e1a42523440000, 0x1758c3a42523440000, 0x145843342523440000, 0x1456422c4523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x56a3341523440000, 0x551b341523440000, 0x18555c2c1523440000, 0x185aa1643523440000, 0x185b1a641523440000, 0x2972aac1523440000, 0x1456214c1523440000, 0x18562b441523440000, 0x18d61c541523440000, 0xe8a11ac1523440000, 0x14054b843523440000, 0xe845d845523440000, 0x1a80a5645523440000, 0x17540d819523440000, 0x145118459523440000, 0x35a80319523440000, 0x28aa02e9523440000, 0x145a23211523440000, 0x145b00651523440000, 0x2db002d1523440000, 0x1456118c1523440000, 0x141ac04e1523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0x3c8d741523440000, 0x144a8d6c1523440000, 0x143aa1a43523440000, 0x1a96214c5523440000, 0x1a9613845523440000, 0xcd614c45523440000, 0xcd214cc5523440000, 0x16e613845523440000, 0x145613a41523440000, 0x145c14a43523440000, 0x14560d611523440000, 0x145614a43523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x585b342523440000, 0x185a5c2c2523440000, 0x30aa1643523440000, 0x2886a643523440000, 0x29ae1ac2523440000, 0x2986aac3523440000, 0x180b4b443523440000, 0x1b0359942523440000, 0xe835d842523440000, 0xc812d642523440000, 0x1a812d642523440000, 0x1ad22981a523440000, 0x14505885a523440000, 0x141a18a5a523440000, 0xdc2521a523440000, 0x185b00a5a523440000, 0x14561e842523440000, 0x143a1ca42523440000, 0x1d83560a523440000, 0x185b00aca523440000, 0x1da3560a523440000, 0x185b80aca523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 168], checked_leaf (checkRow_sound (codes := [0x1816a5343523440000, 0x2b61643523440000, 0x2d88d643523440000, 0x29615843523440000, 0x1a9611943523440000, 0x45614a43523440000, 0x145211ac3523440000, 0x175225213523440000, 0x2d221613523440000, 0x16e211743523440000, 0x1ad42c643523440000, 0x2dc1560b523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x181aa16c5523440000, 0x183aa1645523440000, 0x388d645523440000, 0x1ac61d445523440000, 0xd613a45523440000, 0x2c2314c5523440000, 0x2dc14645523440000, 0xd60d615523440000, 0x580d655523440000, 0x2b2118c5523440000, 0x2d614645523440000, 0x5c16acd523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x1416214c5523440000, 0x18162b445523440000, 0x1b3211945523440000, 0xc8614a45523440000, 0x1a8614a45523440000, 0x2961942d523440000, 0x2b21942d523440000, 0x1b221982d523440000, 0xc221886d523440000, 0xd50066d523440000, 0x18550066d523440000, 0x17461d445523440000, 0x141613a45523440000, 0x1442314c5523440000, 0x145c14645523440000, 0x1aa22981d523440000, 0x14085845d523440000, 0x141418a5d523440000, 0xac2521d523440000, 0x185500a5d523440000, 0x14160d615523440000, 0x145840655523440000, 0x2d223215523440000, 0x2d2c0855523440000, 0x1432118c5523440000, 0x145614645523440000, 0x3382b40d523440000, 0x185500acd523440000, 0x3561560d523440000, 0x185580acd523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 324], checked_children (n := 0) [row168, row169, row170, row171, row172, row173, row174] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 262], checked_leaf (checkRow_sound (codes := [0x45a956c603313440000, 0x640e4c5704313440000, 0x458d56c603313440000, 0x640d5288c3313440000, 0x2a29a108e3313440000, 0x2941a10763313440000, 0x2981a13163313440000, 0x2c0db1382b313440000, 0x26c1ba0543313440000, 0x2d81b14743313440000, 0x2941b13143313440000, 0x2801ba055b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 266], checked_leaf (checkRow_sound (codes := [0x2c0e4c5903313440000, 0x2b71d50703313440000, 0x2b8d954603313440000, 0x2a29953103313440000, 0x2981b13143313440000, 0x55a951ca03313440000, 0x640e4c4705313440000, 0x6965b032c1513440000, 0x658151cb43313440000, 0x2c29b14743313440000, 0x2941b13143313440000, 0x2d81b13943313440000, 0x2981a1072b313440000, 0x2601b84563313440000, 0x2981a1072b313440000, 0x2701b84543313440000, 0x2970a13163313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 268], checked_leaf (checkRow_sound (codes := [0x1c0d541903713440000, 0x2b76ad0701313440000, 0x1c2cb086c1513440000, 0x29a4ad0741313440000, 0x2a2cad3101313440000, 0x2c2d714741313440000, 0x2945713141313440000, 0x2d45505701313440000, 0x2d858d4741313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 274], checked_leaf (checkRow_sound (codes := [0x2ba9753804313440000, 0x2c0d5286c4313440000, 0x2b71d508c4313440000, 0x2831ad3144313440000, 0x2b417540c4313440000, 0x42e9b83b01513440000, 0x558d4e5604313440000, 0x640d543ac4313440000, 0x65814e5744313440000, 0x2c0dad382c313440000, 0x2781a108ec313440000, 0x26c1b83544313440000, 0x2d81ad4744313440000, 0x2941ad3144313440000, 0x2801b8355c313440000, 0x2781a108ec313440000, 0x29a8a130ec313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 276], checked_leaf (checkRow_sound (codes := [0x1c2bac1901513440000, 0x2b76ad0701313440000, 0x2c2d5606c1313440000, 0x2bacad4601313440000, 0x2b439540c1313440000, 0x2c0d714745313440000, 0x2d454e88c1313440000, 0x2d85713941313440000, 0x29458d3141313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 290], checked_leaf (checkRow_sound (codes := [0x29a1ad5604313440000, 0x2c31ad4744313440000, 0x2a29ad3104313440000, 0x2b419540c3313440000, 0x658d544703313440000, 0x640d5438c4313440000, 0x5429425703313440000, 0x554141cac4313440000, 0x2941a13b03313440000, 0x2781a108ec313440000, 0x2941b844c3313440000, 0x2981a1072b313440000, 0x2701a34543313440000, 0x2741a14ac4313440000, 0x2c28a14ae3313440000, 0x2d40a13ae4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 296], checked_leaf (checkRow_sound (codes := [0x1c75429903713440000, 0x2baea50303713440000, 0x2a2d854043713440000, 0x67ac368843513440000, 0x260d0d0d63313440000, 0x3c26b08643513440000, 0x1c2dd15843713440000, 0x154216c063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 304], checked_leaf (checkRow_sound (codes := [0x59a9c296c4513440000, 0x295e356204713440000, 0x69aba68644513440000, 0x282e355044713440000, 0x3c1eac1844513440000, 0x181dd16a44713440000, 0x260d110d5c313440000, 0x434662e0cc513440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 322], checked_leaf (checkRow_sound (codes := [0x45a9aec602313440000, 0x640e62c702313440000, 0x458daec602313440000, 0x640d9438c2313440000, 0x5429625702313440000, 0x554181cac2313440000, 0x4548ac58c2313440000, 0x54e8304a42713440000, 0x35691ab822313440000, 0x14eeb05842713440000, 0x5543305222713440000, 0x442ba45222713440000, 0x45680462e2b13440000, 0x64e8a44062713440000, 0x45691a561a313440000, 0x15abb04a42713440000, 0x55a8305842713440000, 0x35a994581a313440000, 0x34299a811a313440000, 0x3429b0581a313440000, 0x1585945842713440000, 0x141db04a0a713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515, 324], checked_leaf (checkRow_sound (codes := [0x4b452c42c2523440000, 0x69852c5642523440000, 0x38ed18d642523440000, 0x69b5643342523440000, 0x3d5d0e1a42523440000, 0x19758c3a42523440000, 0x3945843342523440000, 0x3945c43342523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 515], checked_children (n := 0) [row157, row158, row159, row160, row161, row162, row163, row164, row165, row166] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 259], checked_leaf (checkRow_sound (codes := [0x45ab56c203313440000, 0x458d570701713440000, 0x5573521a03313440000, 0x64315288c1713440000, 0x222ba10963313440000, 0x2943a10363313440000, 0x22c6a16163313440000, 0x2c33b1182b313440000, 0x22c6ba0543313440000, 0x2d83b14343313440000, 0x2346b14143313440000, 0x2203b3052b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 261], checked_leaf (checkRow_sound (codes := [0x3b85759014313440000, 0x57456e0214313440000, 0x3b85718214313440000, 0x47056c5214313440000, 0x2c26ad1943313440000, 0x2d86b552c4313440000, 0x2835b11c2b313440000, 0x2386b5c42b313440000, 0x2d85d55303313440000, 0x2384d6342b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 265], checked_leaf (checkRow_sound (codes := [0x45ab56c601313440000, 0x420d581b03713440000, 0x45a3425741313440000, 0x45856858c1313440000, 0x342d6b0701313440000, 0x3b45618911313440000, 0x57456e0811313440000, 0x3b85718811313440000, 0x6758d05111313440000, 0x2d46ad3941313440000, 0x2c33b14629313440000, 0x2d83b14741313440000, 0x2d85d55701313440000, 0x2b40746519313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 266], checked_leaf (checkRow_sound (codes := [0x55a54e9803313440000, 0x420d583b01713440000, 0x65a55418c1713440000, 0x5584a85303313440000, 0x6584aa3343313440000, 0x4a04b01753313440000, 0x5804b01753313440000, 0x5944b01613313440000, 0x6b40b03313313440000, 0x5940903353313440000, 0x2835a8bc23313440000, 0x2385a98d03313440000, 0x2d84a99943313440000, 0x2204b321ab313440000, 0x2345b02d03313440000, 0x2346b72703313440000, 0x2770b72303313440000, 0x2740942363313440000, 0x2340962743313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 268], checked_leaf (checkRow_sound (codes := [0x45aab61603313440000, 0x458ab83305713440000, 0x557290d603313440000, 0x622d8444c1713440000, 0x458542c2c3313440000, 0x342d583303313440000, 0x3544503343313440000, 0x3b85ac8813313440000, 0x5745701813313440000, 0x3b858c1813313440000, 0x4705629813313440000, 0x3a28943313313440000, 0x222d084763313440000, 0x2945081763313440000, 0x2b45a99823313440000, 0x2c3588c62b313440000, 0x2386ae282b313440000, 0x2d858a1743313440000, 0x2d46a99b03313440000, 0x220598272b313440000, 0x2205ac2d2b313440000, 0x2828b0235b313440000, 0x2228ae282b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 273], checked_leaf (checkRow_sound (codes := [0x45ab569604313440000, 0x5573525601313440000, 0x64315282c4713440000, 0x45856852c4313440000, 0x4544ab08c1313440000, 0x3b85758811313440000, 0x3d8571d811313440000, 0x47056c5811313440000, 0x6928ce80d1313440000, 0x2c26ad3941313440000, 0x2d84ad3941313440000, 0x2d86b558c1313440000, 0x2d46b14741313440000, 0x2a289704e1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 274], checked_leaf (checkRow_sound (codes := [0x42e9b85501713440000, 0x55ab50d604313440000, 0x6229504ac1713440000, 0x5435681ac4313440000, 0x658569c344313440000, 0x57456c1814313440000, 0x3a056c8954313440000, 0x56056c1954313440000, 0x56286c4354313440000, 0x6a28ac42d4313440000, 0x282ea8bcc4313440000, 0x2345ac2cc4313440000, 0x2345d728c4313440000, 0x2d83aa1744313440000, 0x2385aa0cc4313440000, 0x2203af21ac313440000, 0x282874235c313440000, 0x29a8b722c4313440000, 0x222875a82c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 276], checked_leaf (checkRow_sound (codes := [0x459ab29604313440000, 0x422ea0b501713440000, 0x35aab4b804313440000, 0x140ad418c4713440000, 0x3435541704313440000, 0x342b503344313440000, 0x45455842c4313440000, 0x4b85708614313440000, 0x38c5941614313440000, 0x3b85b01614313440000, 0x5945819614313440000, 0x4a287442d4313440000, 0x2c3568b944313440000, 0x2d85699944313440000, 0x2d46aa1ac4313440000, 0x222d0838ec313440000, 0x22056328ec313440000, 0x2205b02cec313440000, 0x2b45aa161c313440000, 0x274508195c313440000, 0x2386b1a62c313440000, 0x2740a1a364313440000, 0x2340b1a744313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 289], checked_leaf (checkRow_sound (codes := [0x35ab561c03313440000, 0x35a354d803313440000, 0x342d6b0303313440000, 0x4544ab02c4313440000, 0x3b85748813313440000, 0x3b85701813313440000, 0x6b40b03313313440000, 0x6a28ae02d4313440000, 0x2346ad0943313440000, 0x2d84ad1943313440000, 0x2b84b51cc4313440000, 0x2983b11d43313440000, 0x2b85751d03313440000, 0x2346b10744313440000, 0x2380b604e5313440000, 0x2340963543313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 290], checked_leaf (checkRow_sound (codes := [0x462bc29503313440000, 0x640d5442c4713440000, 0x542d686303313440000, 0x5544a862c4313440000, 0x5745701813313440000, 0x4705629813313440000, 0x4770628313313440000, 0x6928d402d3313440000, 0x2344b828c3313440000, 0x2386b6262b313440000, 0x2203b82973313440000, 0x2205d4272b313440000, 0x222876282b313440000, 0x23a8b420e3313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 296], checked_leaf (checkRow_sound (codes := [0x472e131543313440000, 0x47aea41503713440000, 0x5425445303713440000, 0x3425584343313440000, 0x640d52d843713440000, 0x1629b48813713440000, 0x5229845813713440000, 0x620186d113713440000, 0x5746840853713440000, 0x2835081763313440000, 0x162d0a8c63713440000, 0x2835aa9623313440000, 0x2625c42843713440000, 0x2235ba262b313440000, 0x2606b82363313440000, 0x2744a42063713440000, 0x2206ba282b313440000, 0x1746b82063713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 304], checked_leaf (checkRow_sound (codes := [0x395e0ce544313440000, 0x6572a098c4713440000, 0x45ab581ac4313440000, 0x45a942d644713440000, 0x342b583344313440000, 0x1a0dac1814713440000, 0x420da0d814713440000, 0x46c514d054713440000, 0x438114b154713440000, 0x1c2eaab844713440000, 0x2835aa961c313440000, 0x263508195c313440000, 0x642aa0d844713440000, 0x222eb9a62c313440000, 0x458554d644713440000, 0x2806a3235c313440000, 0x14c55aea0c713440000, 0x2206b9a744313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 321], checked_leaf (checkRow_sound (codes := [0x2b4314c622313440000, 0x282b169622313440000, 0x2968181ae2313440000, 0x2c28619962313440000, 0x2b6014b8c2313440000, 0x22ec13562a313440000, 0x23ae02c8c2313440000, 0x2768181b1a313440000, 0x2c2c02175a313440000, 0x262c16981a313440000, 0x23ab12e62a313440000, 0x23a8c2b702313440000, 0x294562521a313440000, 0x262d82b222313440000, 0x234561c942313440000, 0x238501dae2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 322], checked_leaf (checkRow_sound (codes := [0x45abb61602313440000, 0x458db83302713440000, 0x557390d602313440000, 0x64319442c2713440000, 0x458562c2c2313440000, 0x342d783302313440000, 0x4544b842c2313440000, 0x354600cae2313440000, 0x44e8a29702313440000, 0x35aca298c2313440000, 0x45ae0298c2313440000, 0x457000bae2313440000, 0x4368780ae2313440000, 0x43ae0c0762313440000, 0x45aba29702313440000, 0x542e02971a313440000, 0x3528a298c2313440000, 0x322e980b1a313440000, 0x33a8d0095a313440000, 0x442d74031a313440000, 0x342d9402e2313440000, 0x6235128ae2313440000, 0x63850e8ae2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518, 324], checked_leaf (checkRow_sound (codes := [0x2a056a1742323440000, 0x540550b342723440000, 0x2b85aa16c2323440000, 0x458554c2c2723440000, 0x2985b0a642723440000, 0x423154b942723440000, 0x694560b542323440000, 0x6945619542323440000, 0x27b5611942323440000, 0x2970a11ac2323440000, 0x594094b4c2323440000, 0x64e846d842723440000, 0x34c80a5642b23440000, 0x2605c1195a323440000, 0x2b45a11702323440000, 0x39458314c2323440000, 0x3235d0055a323440000, 0x3346a80b1a323440000, 0x662bb00352323440000, 0x382db002d2323440000, 0x23a8a204ea323440000, 0x222dac04e2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 518], checked_children (n := 0) [row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152, row153, row154, row155] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 259], checked_leaf (checkRow_sound (codes := [0x2ba5ad1604313440000, 0x2da55416c4313440000, 0x27a5ad5204313440000, 0x2219955103313440000, 0x2b05ad3044313440000, 0x42e9b83b02313440000, 0x662eb2c2c2313440000, 0x6229b038c2313440000, 0x6a2db1c2c2313440000, 0x2c2bb15223313440000, 0x2784a102ec313440000, 0x28c5b84443313440000, 0x2d83b95303313440000, 0x2905b15043313440000, 0x2201b0652b313440000, 0x5785d2c2c2313440000, 0x43a8c2b0e2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 261], checked_leaf (checkRow_sound (codes := [0x2ba5ad1803313440000, 0x2da55418c3313440000, 0x27a5ad5801313440000, 0x2b44ad0303313440000, 0x2badd108c1313440000, 0x5984b03611313440000, 0x3944758a11313440000, 0x5944b030d1313440000, 0x582891d0d1313440000, 0x2c2bb15621313440000, 0x2606b110ec313440000, 0x274575c421313440000, 0x5785d2c4c1313440000, 0x2728d552c4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 262], checked_leaf (checkRow_sound (codes := [0x42e9b85503313440000, 0x4a2ece1543313440000, 0x6229b044c3313440000, 0x4235284743313440000, 0x62352accc4313440000, 0x5984b03213313440000, 0x4b44b03213313440000, 0x5944b002d3313440000, 0x53a8300713313440000, 0x694092b053313440000, 0x2c25a9982b313440000, 0x26c4b82843313440000, 0x26c4b6222b313440000, 0x4d45d59503313440000, 0x2b44a98843313440000, 0x2201b3211b313440000, 0x43702ad703313440000, 0x2758942063313440000, 0x2228362623313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 265], checked_leaf (checkRow_sound (codes := [0x2c25cd3941313440000, 0x4d65b034c1313440000, 0x2b44ad0701313440000, 0x2d83955701313440000, 0x4369b83503313440000, 0x662eb2c4c1313440000, 0x542d6848c1313440000, 0x6a2db1c4c1313440000, 0x5984b03213313440000, 0x5944cd8a11313440000, 0x53a8303113313440000, 0x4b28a188d1313440000, 0x2c2bb11625313440000, 0x5745d2c4c1313440000, 0x28c4b604c1313440000, 0x2b45ad3d01313440000, 0x2b44b540c1313440000, 0x23a8373503313440000, 0x2700b908e9313440000, 0x2b40b130e1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 266], checked_leaf (checkRow_sound (codes := [0x4c35b4b503313440000, 0x67469a142b313440000, 0x2b44a81703313440000, 0x5d45959503313440000, 0x6905b58443313440000, 0x3229d65503313440001, 0x4371c84a13323440000, 0x5546aa4383313440000, 0x2228365703313440000, 0x637032c613313440000, 0x1b40b33313313440001, 0x6505163a43313440000, 0x6405565063313440000, 0x42352adc23313440000, 0x637112d503313440000, 0x2370222943313440000, 0x4580ab632b313440000, 0x2706a2206b313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 268], checked_leaf (checkRow_sound (codes := [0x23a56ab801313440000, 0x23a56ab801313440000, 0x222c6a8701313440000, 0x221caa8701313440000, 0x23858a88c1313440000, 0x636d623501313440000, 0x622d9a54c1313440000, 0x622d81c4c1313440000, 0x5235424ac1313440000, 0x53855358c1313440000, 0x534481ba11313440000, 0x3944ac5213313440000, 0x5344818ad1313440000, 0x53a8818711313440000, 0x2c2d8a9623313440000, 0x2345ae2621313440000, 0x22c4b02ac1313440000, 0x2b45699d05313440000, 0x2344aa0ac1313440000, 0x220599a119313440000, 0x2205b028e9313440000, 0x23a8b9a701313440000, 0x2228b1a621313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 273], checked_leaf (checkRow_sound (codes := [0x3d430e942c313440000, 0x2b4399162c313440000, 0x23702d562c313440000, 0x2b5881066c313440000, 0x2b7071322c313440000, 0x4d46cd942c313440000, 0x634112b42c313440000, 0x4558cab22c313440000, 0x55405190ec313440000, 0x53702a362c313440000, 0x5568d352c4313440000, 0x6568d2b2c4313440000, 0x554511d2c4313440000, 0x654512b644313440000, 0x45684c3a44313440000, 0x4568c862c4313440000, 0x2768111ac4313440000, 0x23682254c4313440000, 0x27751952c4313440000, 0x275d1ab444313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 276], checked_leaf (checkRow_sound (codes := [0x297468ba04313440000, 0x3974b414c4313440000, 0x2943a81ac4313440000, 0x5944758444313440000, 0x2b45ca02c4313440000, 0x66ed819544313440000, 0x4636b294c4313440000, 0x620d81d4c4313440000, 0x442b42d2c4313440000, 0x682d8e94c4313440000, 0x43a942cac4313440000, 0x598581b214313440000, 0x3943ac5214313440000, 0x59458182d4313440000, 0x59408c52d4313440000, 0x59458c3054313440000, 0x2bad08b8c4313440000, 0x27a8aa98c4313440000, 0x26e8d5a844313440000, 0x297012a2c4313440000, 0x28c5b022c4313440000, 0x2b45698844313440000, 0x2b45aa02c4313440000, 0x296e881a1c313440000, 0x2341d0215c313440000, 0x294608635c313440000, 0x454654505c313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 289], checked_leaf (checkRow_sound (codes := [0x4d65a0b4c4313440000, 0x52298e8503313440000, 0x2b05ad0843313440000, 0x2b84b502c4313440000, 0x4a2ece1543313440000, 0x6a2db214c3313440000, 0x43ac285ac4313440000, 0x3944745213313440000, 0x6a28d03313313440000, 0x58289282d3313440000, 0x694092b053313440000, 0x4d45ce9503313440000, 0x2905b10645313440000, 0x2b44b502c4313440000, 0x2b40b110e3313440000, 0x2228363423313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 290], checked_leaf (checkRow_sound (codes := [0x29a568ba04313440000, 0x23a96a3a04313440000, 0x2219aa8704313440000, 0x2944698a44313440000, 0x2badc842c4313440000, 0x676ba21503313440000, 0x6229a1c4c4313440000, 0x6a2dae14c4313440000, 0x62362ad8c4313440000, 0x5984a1b214313440000, 0x5944a182d4313440000, 0x53a8218714313440000, 0x58288e82d4313440000, 0x477082c053313440000, 0x5745d4c4c4313440000, 0x2605ba2063313440000, 0x2745762223313440000, 0x2745742303313440000, 0x2201b9a11c313440000, 0x5746d614c4313440000, 0x230534212b313440000, 0x2b40a990e4313440000, 0x222835a624313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 296], checked_leaf (checkRow_sound (codes := [0x35ad14b813323440000, 0x3585021753323440000, 0x6835011753323440000, 0x4a2d014653323440000, 0x3229b54613323440000, 0x672d819543313440000, 0x542541d303313440000, 0x4c2d561613323440000, 0x4229a9d813323440000, 0x3825831613313440000, 0x5745818313313440000, 0x47acb05213313440000, 0x5768818853313440000, 0x3562c0b82b313440000, 0x6542a20663313440000, 0x3229565623313440000, 0x2825b022c3313440000, 0x2605c1a32b313440000, 0x342c429623313440000, 0x554441d063313440000, 0x542a829623313440000, 0x2201b1aa23313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 304], checked_leaf (checkRow_sound (codes := [0x334eb444c4313440000, 0x2a2ba818c4313440000, 0x28f6a81744313440000, 0x682d758444313440000, 0x2229ca88c4313440000, 0x399d8e9404313440000, 0x438dc1d4c4313440000, 0x55734252c4313440000, 0x69750e94c4313440000, 0x5371426ac4313440000, 0x382b8c5214313440000, 0x4229a188d4313440000, 0x39aba23214313440000, 0x6805ac52d4313440000, 0x6985a1b054313440000, 0x2348cae81c313440000, 0x2a2d698844313440000, 0x282eaa82c4313440000, 0x2348d5a81c313440000, 0x262d0818ec313440000, 0x2229b8211c313440000, 0x282b16221c313440000, 0x2605c818ec313440000, 0x2945a2205c313440000, 0x2a28a998c4313440000, 0x22291a2ac4313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 321], checked_leaf (checkRow_sound (codes := [0x2b66ccb802313440000, 0x2da5a0b8c2313440000, 0x27a5ae9802313440000, 0x2b44ac1702313440000, 0x2219968702313440000, 0x6b854d8842323440000, 0x23853288c2313440000, 0x2341103ae2313440000, 0x27ac1698c2313440000, 0x26ec1ab842313440000, 0x2a28c2c2e2313440000, 0x28ec0252c2313440000, 0x276e121a1a313440000, 0x2768104a5a313440000, 0x2728c0531a313440000, 0x23291ab81a313440000, 0x27281698c2313440000, 0x23682258c2313440000, 0x234522b622313440000, 0x262d8290e2313440000, 0x221d82ba22313440000, 0x2b051598c2313440000, 0x238522c8c2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 322], checked_leaf (checkRow_sound (codes := [0x65aba21702313440000, 0x642e9a1ac2313440000, 0x6221a1d8c2313440000, 0x542d6242c2313440000, 0x6434ae98c2313440000, 0x53853358c2313440000, 0x5543829622313440000, 0x4568031ae2313440000, 0x64e8a20662313440000, 0x6428d602e2313440000, 0x42e8340ae2313440000, 0x45abc29702313440000, 0x456861ca42313440000, 0x4368234ac2313440000, 0x6229818b1a313440000, 0x342ca2981a313440000, 0x3328340b1a313440000, 0x454574031a313440000, 0x442d82e21a313440000, 0x654516085a313440000, 0x541d829622313440000, 0x5385300ae2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530, 324], checked_leaf (checkRow_sound (codes := [0x440655b342323440000, 0x2341aa56c2323440000, 0x442855c2c2323440000, 0x443055b342323440000, 0x45404e52c2323440000, 0x454055b842323440000, 0x6940759542323440000, 0x4768d714c2323440000, 0x64e855d842323440000, 0x45700ad2c2323440000, 0x44e80ad2c2323440000, 0x2770b5181a323440000, 0x4b4561c442323440000, 0x2b45a142c2323440000, 0x634855d81a323440000, 0x343542981a323440000, 0x4229a808ea323440000, 0x474615d212323440000, 0x3a2da23212323440000, 0x462dac0852323440000, 0x55405598c2323440000, 0x23a9c2d4c2323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 530], checked_children (n := 0) [row125, row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 259], checked_leaf (checkRow_sound (codes := [0x1c2bac1902313440000, 0x2373853805313440000, 0x2c2d5606c1313440000, 0x2b769508c1313440000, 0x2303a550c4313440000, 0x22352d6ac4313440000, 0x1c06ac18e2313440000, 0x2d45d14ac1313440000, 0x354296c0c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 266], checked_leaf (checkRow_sound (codes := [0x237389ca01313440000, 0x236e884ac1313440000, 0x222b8a88c1313440000, 0x22356a8701313440000, 0x2303aa88c1313440000, 0x1b758e1403313440000, 0x622d623501313440000, 0x636d81c4c1313440000, 0x5343424ac1313440000, 0x15ae42b303313440000, 0x3343ae8811313440000, 0x638372d811313440000, 0x430362d811313440000, 0x53706208d1313440000, 0x22356b58c1313440000, 0x23858accc1313440000, 0x22c5aac0c1313440000, 0x22057a20e1313440000, 0x22c5b820e1313440000, 0x2345b1a819313440000, 0x2345b028c1313440000, 0x2370ba28c1313440000, 0x2340ae28c1313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 290], checked_leaf (checkRow_sound (codes := [0x237429ca03313440000, 0x279caac203313440000, 0x22352a8703313440000, 0x23052a88c3313440000, 0x2b458a0643313440000, 0x622d063503313440000, 0x642aa1c2c4313440000, 0x143342d303313440000, 0x1b450e14c4313440000, 0x554541b844313440000, 0x1743829813313440000, 0x430306d813313440000, 0x1b80ac18d4313440000, 0x53700608d3313440000, 0x6582bac2c4313440000, 0x2a051a22e3313440000, 0x2a05a22663313440000, 0x2205a0a72b313440000, 0x2306a6262b313440000, 0x27450a52c4313440000, 0x2303a0ab03313440000, 0x1b40a998c4313440000, 0x2340a628c3313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 296], checked_leaf (checkRow_sound (codes := [0x3434b73213323440000, 0x1546b61613323440000, 0x1b40a11713323440000, 0x4770b54213323440000, 0x3b85014653323440000, 0x16856a990332b440000, 0x1c2d929613313440000, 0x4795754203323440000, 0x2685614a43323440000, 0x1542a2c2c3313440000, 0x1815829613323440000, 0x1415429623323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 322], checked_leaf (checkRow_sound (codes := [0x1b5eaa1602323440000, 0x6433163302313440000, 0x4770aa52c2323440000, 0x642ca1c2c2313440000, 0x142ba242c2313440000, 0x1435a1b302313440000, 0x15050e98c2313440000, 0x554581b842313440000, 0x454562c2c2313440000, 0x35ad82c2c2313440000, 0x34e882c642313440000, 0x14e8a2c2c2313440000, 0x554082b2e2313440000, 0x45aba2b222313440000, 0x442bd402e2313440000, 0x5568620662313440000, 0x14e8c282e2313440000, 0x142e02971a313440000, 0x35ad82c2c2313440000, 0x14288252ea313440000, 0x432805895a313440000, 0x342d82c21a313440000, 0x3328a08b1a313440000, 0x141dc29622313440000, 0x322dc40ae2313440000, 0x1435629622313440000, 0x5385640ae2313440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532, 324], checked_leaf (checkRow_sound (codes := [0x23816a3b42323440000, 0x1804aa96c2323440000, 0x142aae1ac2323440000, 0x42296254c2323440000, 0x43a961c542323440000, 0x26c5614a42323440000, 0x22c5214ac2323440000, 0x1775611b02323440000, 0x276e614342323440000, 0x19ad8152c2323440000, 0x181d829612323440000, 0x1a2d611622323440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 532], checked_children (n := 0) [row118, row119, row120, row121, row122, row123] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 261], checked_leaf (checkRow_sound (codes := [0x2b66a53801713440000, 0x2ba5a51803713440000, 0x2badc50701713440000, 0x2b41b14043713440000, 0x6a06a0c711713440000, 0x578560c811713440000, 0x4740760255713440000, 0x4a28961053713440000, 0x2743a11845713440000, 0x2206b1606b713440000, 0x274574c421713440000, 0x2733a55801713440000, 0x2371b48503713440000, 0x2b44a11843713440000, 0x2228d54a0b713440000, 0x2300b55644713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 262], checked_leaf (checkRow_sound (codes := [0x658d543304713440000, 0x662bb01541713440000, 0x542d284644713440000, 0x5581685844713440000, 0x6a06a0b314713440000, 0x578560c214713440000, 0x6b40a0c654713440000, 0x634030c0d5713440000, 0x2344b828c1713440000, 0x2386b62629713440000, 0x2703c0aa44713440000, 0x272860a344713440000, 0x2228762829713440000, 0x23a8b420e1713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 273], checked_leaf (checkRow_sound (codes := [0x2ba5a53801713440000, 0x2c34a558c1713440000, 0x2c31b55644713440000, 0x662bb01541713440000, 0x1a29a23501713440000, 0x4b44a23441713440000, 0x5581684a44713440000, 0x578560c214713440000, 0x5d40c65711713440000, 0x4a28960651713440000, 0x4b408298d1713440000, 0x2b35a53801713440000, 0x2b44a13841713440000, 0x2705741501713440000, 0x2328a108cd713440000, 0x2228d5460d713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 274], checked_leaf (checkRow_sound (codes := [0x238d29ca04713440000, 0x27ab28ca04713440000, 0x262b2a0a44713440000, 0x23412a0ac4713440000, 0x2b41aa0644713440000, 0x676ba21501713440000, 0x662ba09544713440000, 0x6a2db0b444713440000, 0x64296aca44713440000, 0x6a05d63311713440000, 0x6770669814713440000, 0x674066ca54713440000, 0x6a28b08654713440000, 0x6740d64051713440000, 0x5345d5c444713440000, 0x2605ba2061713440000, 0x2745762221713440000, 0x2745742301713440000, 0x276bc42a44713440000, 0x296808ba44713440000, 0x277060a344713440000, 0x2228aa306c713440000, 0x2228362829713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 276], checked_leaf (checkRow_sound (codes := [0x237529d801713440000, 0x2bad28b804713440000, 0x22352a8701713440000, 0x23052a88c1713440000, 0x2b458a0641713440000, 0x622d063501713440000, 0x641aa09944713440000, 0x442942c644713440000, 0x4b4510b444713440000, 0x5583425841713440000, 0x1a051a1711713440000, 0x5343064a11713440000, 0x4a28b08654713440000, 0x634086c0d1713440000, 0x6342b73844713440000, 0x2345c0a8c4713440000, 0x2743a62225713440000, 0x2783b02a45713440000, 0x2375a42701713440000, 0x2b4508b844713440000, 0x2303a0ab01713440000, 0x2340aa5644713440000, 0x23a8a0a0e5713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 289], checked_leaf (checkRow_sound (codes := [0x562b868444713440000, 0x2d44353a44713440000, 0x2b419502c4713440000, 0x2b41b10644713440000, 0x1a29a0b504713440000, 0x542d284644713440000, 0x4b44a0b444713440000, 0x64296a5a44713440000, 0x4740741a54713440000, 0x6b40a0c654713440000, 0x6a28b08654713440000, 0x634030d0d4713440000, 0x2380b950cc713440000, 0x2230b5560c713440000, 0x154052b14c713440000, 0x162877440c713440000, 0x2340955644713440000, 0x234034c4c4713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 304], checked_leaf (checkRow_sound (codes := [0x479d34c404713440000, 0x69ad343444713440000, 0x2c29aab844713440000, 0x69753414c4713440000, 0x280daa8644713440000, 0x675d061544713440000, 0x158a14b944713440000, 0x6429565644713440000, 0x682d14b444713440000, 0x540b425c44713440000, 0x582e061614713440000, 0x4743029854713440000, 0x5968060654713440000, 0x1969c29614713440000, 0x5768220a54713440000, 0x2b7628b804713440000, 0x275ea42844713440000, 0x2941162644713440000, 0x2a2d08b844713440000, 0x262ba0a304713440000, 0x1775c85844713440000, 0x2773a85844713440000, 0x1572b4380c713440000, 0x2743a2206c713440000, 0x2b75a8380c713440000, 0x2945a220cc713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 321], checked_leaf (checkRow_sound (codes := [0x2b66a59802713440000, 0x2ba5a4b802713440000, 0x2b2ea43842713440000, 0x2badc43302713440000, 0x2301a688c2713440000, 0x2b41b20642713440000, 0x262b14886a713440000, 0x23ac16b842713440000, 0x23ac1a98c2713440000, 0x296902c642713440000, 0x27a862506a713440000, 0x232e16b842713440000, 0x272b18ca42713440000, 0x2368c29702713440000, 0x2b2814b842713440000, 0x27a8625a42713440000, 0x23051688ca713440000, 0x2345c2074a713440000, 0x230516b842713440000, 0x270562ca42713440000, 0x2375005662713440000, 0x2385029ae2713440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546, 324], checked_leaf (checkRow_sound (codes := [0x540585b342523440000, 0x4585a5c2c2523440000, 0x2a30aa1642723440000, 0x282886a642723440000, 0x1429ae1ac2523440000, 0x222986aac2723440000, 0x6980b4b442723440000, 0x35b0359942523440000, 0x64e835d842523440000, 0x34c812d642523440000, 0x35a812d642523440000, 0x35ad22981a523440000, 0x654505885a523440000, 0x4541a18a5a523440000, 0x340dc2521a523440000, 0x3585b00a5a523440000, 0x154561e842523440000, 0x3543a1ca42523440000, 0x141d83560a523440000, 0x1585b00aca523440000, 0x341da3560a523440000, 0x3585b80aca523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584, 546], checked_children (n := 0) [row108, row109, row110, row111, row112, row113, row114, row115, row116] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060, 584], checked_children (n := 1) [row107, row117, row124, row140, row156, row167, row175, row198, row208, row220, row236, row244, row255, row260, row266, row269] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 2) [row106, row270] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518, 261, 131], checked_leaf (checkRow_sound (codes := [0x1817503446a3440000, 0xac6b4205663440000, 0x16559a204663440000, 0x1aa2b4205723440000, 0x1817503438a3440000, 0x156762203863440000, 0x15ab32203863440000, 0xacd5a204663440000, 0x181750343523440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518, 261], checked_children (n := 0) [row104] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 518], checked_children (n := 1) [row103] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262, 131], checked_leaf (checkRow_sound (codes := [0x5d98d6028a3440000, 0x21883b416a3440000, 0xf5a632028a3440000, 0x25ba52c22a3440000, 0x1dd656428a3440000, 0x2e7222c52a3440000, 0x6635d8026a3440000, 0xf58e98022a3440000, 0x318859416a3440000, 0x258b32c52a3440000, 0x2998d7026a3440000, 0x2e8e33422a3440000, 0x25ae52c22a3440000, 0x35a656426a3440000, 0x34ba52c22a3440000, 0x29ba19826a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262, 133], checked_leaf (checkRow_sound (codes := [0x5d98d4038a3440000, 0x218833456a3440000, 0xf5a634018a3440000, 0x2e361a838a3440000, 0x2e2e2a438a3440000, 0x6635d4046a3440000, 0xf58e94042a3440000, 0x318853446a3440000, 0x2e30da846a3440000, 0x2e3156446a3440000, 0x36ad1a232a3440000, 0x342d1a23aa3440000, 0x3428d6256a3440000, 0x358e1a832a3440000, 0xdce2a438a3440000, 0x2d7a2a438a3440000, 0x31b62a438a3440000, 0x31b568438a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 262], checked_children (n := 0) [row99, row100] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266, 133], checked_leaf (checkRow_sound (codes := [0x6635d4046a3440000, 0xf5851a046a3440000, 0x218853436a3440000, 0x259b54c12a3440000, 0x353088836a3440000, 0x1d9754446a3440000, 0x2e3106446a3440000, 0x36ad16252a3440000, 0x34351a236a3440000, 0x34a882236a3440000, 0x4d516e52a3440000, 0x6b552636a3440000, 0x2d8e56812a3440000, 0xdd22a436a3440000, 0x2596b4c12a3440000, 0x2bae55012a3440000, 0x4ba27592a3440000, 0x3b657112a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266, 134], checked_leaf (checkRow_sound (codes := [0x662ec4056a3440000, 0xf594c4016a3440000, 0x218833456a3440000, 0x258b1ac16a3440000, 0x3430d6856a3440000, 0x1998d5056a3440000, 0x343156456a3440000, 0x36a8ba232a3440000, 0x34a8b0232a3440000, 0x3428d6256a3440000, 0x4ca9ae16a3440000, 0x6aad6632a3440000, 0x68ab3632a3440000, 0x2d92b2832a3440000, 0xdd156446a3440000, 0x2a9191432a3440000, 0x25b294c16a3440000, 0x35b2b4432a3440000, 0x34b195432a3440000, 0x31aa4d432a3440000, 0x4b943596a3440000, 0x6b646532a3440000, 0x6364d532a3440000, 0x3d7454c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 266], checked_children (n := 0) [row96, row97] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268, 131], checked_leaf (checkRow_sound (codes := [0xec98d6022a3440000, 0x348857412a3440000, 0xf5323a022a3440000, 0x348ab0c12a3440000, 0x2dd21ac22a3440000, 0x3394b1022a3440000, 0x2eb23a426a3440000, 0x2d721ac22a3440000, 0x2d323a426a3440000, 0x4d6a7192a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268, 134], checked_leaf (checkRow_sound (codes := [0xf531d4042a3440000, 0x2dd0d4c42a3440000, 0x3590b0832a3440000, 0x2eb1d4446a3440000, 0x2e7130442a3440000, 0x131aec4032a3440000, 0xf474c4052a3440000, 0x3442c3432a3440000, 0x2dc5c4c42a3440000, 0x2e86d8832a3440000, 0x2cc6b5032a3440000, 0x2e8ab8432a3440000, 0x3568e621aa3440000, 0x2ca8b0232a3440000, 0x3446ba232a3440000, 0x4599ae52a3440000, 0x654d663aa3440000, 0x2c70e681aa3440000, 0x2e7156442a3440000, 0x2bd15644aa3440000, 0x2d70d4c42a3440000, 0x2d31d4446a3440000, 0x29b150446a3440000, 0x31ab4a446a3440000, 0x5a9ca5c2a3440000, 0x5c8cd5c2a3440000, 0x6b0c653aa3440000, 0x3ab4accaa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 268], checked_children (n := 0) [row93, row94] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 133], checked_leaf (checkRow_sound (codes := [0x6c98d4036a3440000, 0xf5323a014a3440000, 0x2998d5036a3440000, 0x2e322a436a3440000, 0x1a1adcc014a3440000, 0x2181d3434a3440000, 0x35994a436a3440000, 0x2e3186444a3440000, 0x2e85cac14a3440000, 0x35671a234a3440000, 0x34a582234a3440000, 0x6b952636a3440000, 0x5971a634a3440000, 0xd726a434a3440000, 0x2c98d0434a3440000, 0x2dd26a434a3440000, 0x33ba16454a3440000, 0x1eb266454a3440000, 0x31b608434a3440000, 0x5d66a634a3440000, 0x6963ccd4a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 134], checked_leaf (checkRow_sound (codes := [0xf5319a044a3440000, 0x25da98c14a3440000, 0x1db2bc444a3440000, 0x2e3130446a3440000, 0x2e911ac16a3440000, 0x1a1ae1c034a3440000, 0x3182c3434a3440000, 0x25999ac14a3440000, 0x2986bd034a3440000, 0x2e32b8434a3440000, 0x3578d6214a3440000, 0x3426ba234a3440000, 0x4d59ae14a3440000, 0x6b4d6634a3440000, 0x695b3614a3440000, 0xd7356444a3440000, 0x2c7191414a3440000, 0x2dd356444a3440000, 0x19b9c3444a3440000, 0x31b746444a3440000, 0x4b9c3594a3440000, 0x1bad85c4a3440000, 0x3b74acc4a3440000, 0x3d5cd4c4a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 145], checked_leaf (checkRow_sound (codes := [0x6c9ab4016a3440000, 0x35331ac44a3440000, 0x319585016a3440000, 0x2e862ac16a3440000, 0x35322ac1aa3440000, 0x1a1ad9c044a3440000, 0xd9582c44a3440000, 0x35993a446a3440000, 0x35859ac44a3440000, 0x3530dac44a3440000, 0x356756214a3440000, 0x4358ae14a3440000, 0x3c6b1614a3440000, 0x396b0614a3440000, 0x6948ae14a3440000, 0x2c9ab0414a3440000, 0x2cc650c14a3440000, 0x35866ac14a3440000, 0x35866ac14a3440000, 0x58e905c4a3440000, 0x5b250594a3440000, 0x1b28a5c4a3440000, 0x6a650e14a3440000, 0x33650e14a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290, 146], checked_leaf (checkRow_sound (codes := [0xf5919a014a3440000, 0x25da98c14a3440000, 0x3572bc444a3440000, 0x35311ac46a3440000, 0x35329cc44a3440000, 0x1a56e1c014a3440000, 0xe1942741563440000, 0x298c4ac14a3440000, 0x298c3b014a3440000, 0x2e8e1ac14a3440000, 0x3532d8c14a3440000, 0x356ab221ca3440000, 0x34ac16214a3440000, 0x4ac52e14a3440000, 0x3cc2361aa3440000, 0x58e90e14a3440000, 0x5942a616a3440000, 0x2b91d0414a3440000, 0x2d9352c14a3440000, 0x2dd352c14a3440000, 0x2cb29cc14a3440000, 0x1cb846414a3440000, 0x1cb442c14a3440000, 0x34b742c14a3440000, 0x5b0d05c4a3440000, 0x1b44a5c4a3440000, 0x6b190e94a3440000, 0x3344ce94a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 290], checked_children (n := 0) [row88, row89, row90, row91] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 131], checked_leaf (checkRow_sound (codes := [0x3140d744523440000, 0x1ad3232026a3440000, 0x2daa10436a3440000, 0xdd227416a3440000, 0x2d32a8436a3440000, 0xdd227416a3440000, 0x26a8b0446a3440000, 0x2eb2a8436a3440000, 0x6ae6a626a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 134], checked_leaf (checkRow_sound (codes := [0x1ad3194046a3440000, 0x2e90b0816a3440000, 0x359117416a3440000, 0x35b511016a3440000, 0x2d3546446a3440000, 0x1ac68ca016a3440000, 0x2d109543523440000, 0x359598816a3440000, 0x2e54d6446a3440000, 0x2e95a9816a3440000, 0x256a90216a3440000, 0x26559a216a3440000, 0x6b9a3616a3440000, 0x4d5a3616a3440000, 0x35711d416a3440000, 0x35d156446a3440000, 0x25b110c16a3440000, 0x2dc5c4446a3440000, 0x26ab4ac16a3440000, 0x6b1c3516a3440000, 0x6a5ca546a3440000, 0x59754e16a3440000, 0x6c9cc6c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 146], checked_leaf (checkRow_sound (codes := [0x1ad9194016a3440000, 0x2e30b0846a3440000, 0x359117416a3440000, 0x2d9546416a3440000, 0x35b953016a3440000, 0x32159941523440000, 0x2e8c42816a3440000, 0xcb827016a3440000, 0x2d54c6446a3440000, 0x2995a9816a3440000, 0x255832216a3440000, 0x6ac23616a3440000, 0x4ca91616a3440000, 0x4ac2a616a3440000, 0x35d1d4446a3440000, 0x25cc44416a3440000, 0x25a842c16a3440000, 0x2ea9ca446a3440000, 0x6ac43516a3440000, 0x5b0b0546a3440000, 0x58c58516a3440000, 0x6b1306c6a3440000, 0x19454e16a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292, 148], checked_leaf (checkRow_sound (codes := [0x169d194046a3440000, 0x2d30b0846a3440000, 0xd9130456a3440000, 0x31b156446a3440000, 0x359166456a3440000, 0x3528b0246a3440000, 0x2b4b0646a3440000, 0x26b956446a3440000, 0x2d9150416a3440000, 0x2dd156446a3440000, 0x4b4b0546a3440000, 0x4d9306c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 292], checked_children (n := 0) [row83, row84, row85, row86] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 133], checked_leaf (checkRow_sound (codes := [0x71adc4058a3440000, 0xf5651a048a3440000, 0x2141d3438a3440000, 0xed542c58a3440000, 0x1dc588818a3440000, 0x35794a438a3440000, 0x2e2986448a3440000, 0x2e45cac18a3440000, 0x2d66c2838a3440000, 0xeaea6448a3440000, 0x19aa11438a3440000, 0x33d6a8438a3440000, 0x31aa1d438a3440000, 0x31aeac448a3440000, 0x25a6b4c18a3440000, 0x35ae94438a3440000, 0x346695438a3440000, 0x31aa8a438a3440000, 0x536a65c8a3440000, 0x1b6ac5c8a3440000, 0x6aec2538a3440000, 0x63ac3538a3440000, 0x3b6accc8a3440000, 0x3daa74c8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 134], checked_leaf (checkRow_sound (codes := [0x71aec4038a3440000, 0xf574c4018a3440000, 0x3142c3438a3440000, 0x25d594c18a3440000, 0x2e26d8838a3440000, 0x29c6b5038a3440000, 0x2e2ab8438a3440000, 0x2d7616818a3440000, 0xeb538438a3440000, 0x11b5c0438a3440000, 0x33d546458a3440000, 0x357614c18a3440000, 0x1d3734468a3440000, 0x35b5c4438a3440000, 0x31b540438a3440000, 0x2cc6d4438a3440000, 0x31aad8438a3440000, 0x429dc5d8a3440000, 0x1cb585d8a3440000, 0x6b4d6538a3440000, 0x6a6d8538a3440000, 0x3cb5ccd8a3440000, 0x68f54cd8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 137], checked_leaf (checkRow_sound (codes := [0x2d66c6818a3440000, 0xeaea8438a3440000, 0x19aa31418a3440000, 0x3636a8c18a3440000, 0x3566c4c18a3440000, 0x2ba6b5018a3440000, 0x29ae04c18a3440000, 0x29d6a8c18a3440000, 0x2e36c4c18a3440000, 0x35aeb4418a3440000, 0x35a6c4c18a3440000, 0x2cc8dac18a3440000, 0x636a1198a3440000, 0x436a05b8a3440000, 0x54ec0598a3440000, 0x1a98b998a3440000, 0x646c1598a3440000, 0x3aec0518a3440000, 0x3a58b118a3440000, 0x536c0d18a3440000, 0x546b0e18a3440000, 0x68ea14b8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 140], checked_leaf (checkRow_sound (codes := [0x18d6e54018a3440000, 0xf3b4c4018a3440000, 0x220eb3418a3440000, 0x29b744c18a3440000, 0x2d2c44c18a3440000, 0x1d2c4c818a3440000, 0x2eaec4438a3440000, 0x352c35018a3440000, 0x2e4c38418a3440000, 0x3546d8c18a3440000, 0x2b3616858a3440000, 0x357538418a3440000, 0x1dd546458a3440000, 0x1dd546458a3440000, 0x333614c58a3440000, 0x19d734458a3440000, 0x31b540438a3440000, 0x1ed546458a3440000, 0x29b5c4c18a3440000, 0x2bb4c4438a3440000, 0x295458438a3440000, 0x1c5756458a3440000, 0x1b531198a3440000, 0x4b530598a3440000, 0x1b5405d8a3440000, 0x276105d8a3440000, 0x44c5c598a3440000, 0x154585d8a3440000, 0x5b610538a3440000, 0x3a456558a3440000, 0x3b540cd8a3440000, 0x3d454cd8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 161], checked_leaf (checkRow_sound (codes := [0x71ae54038a3440000, 0xf564ca028a3440000, 0xed652c28a3440000, 0x357a3a428a3440000, 0x31a585038a3440000, 0x2e2988438a3440000, 0x2e461ac38a3440000, 0x3528d8c58a3440000, 0xeaeb8428a3440000, 0x19b0b1428a3440000, 0x31aec0428a3440000, 0x33d6c6428a3440000, 0x33d6c6428a3440000, 0x3336e6428a3440000, 0x19b183428a3440000, 0x1ed6c6428a3440000, 0x31aec0428a3440000, 0x1dd6c6428a3440000, 0x5a6b05a8a3440000, 0x436b05a8a3440000, 0x536c05a8a3440000, 0x1b6c05a8a3440000, 0x576c0ca8a3440000, 0x3b6c0ca8a3440000, 0x67ab14a8a3440000, 0x3ba8aca8a3440000, 0x68eb14a8a3440000, 0x58e8aca8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 164], checked_leaf (checkRow_sound (codes := [0x1ab28ca038a3440000, 0x18869742523440000, 0x2e2c42838a3440000, 0x2dcac6438a3440000, 0xd3827038a3440000, 0x29ac28438a3440000, 0x32b4c6438a3440000, 0x3555d8438a3440000, 0x29d566438a3440000, 0x36b546438a3440000, 0xeb540438a3440000, 0x2eb546438a3440000, 0x2d74c4438a3440000, 0x36b5c4438a3440000, 0x252c54438a3440000, 0xd5458438a3440000, 0x265ad6438a3440000, 0x57610538a3440000, 0x5a456538a3440000, 0x4b4b0538a3440000, 0x52c58538a3440000, 0x675406b8a3440000, 0x5b540cb8a3440000, 0x5d530638a3440000, 0x1a454e38a3440000, 0x4d5314b8a3440000, 0x47454cd8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322, 193], checked_leaf (checkRow_sound (codes := [0x2d6616858a3440000, 0xead38458a3440000, 0x1950b1458a3440000, 0x31ad40458a3440000, 0x33d546458a3440000, 0x33d546458a3440000, 0x356614c58a3440000, 0x1d3b34458a3440000, 0x297084c58a3440000, 0x35adc4458a3440000, 0x31ad40458a3440000, 0x1dd546458a3440000, 0x29d5c2c58a3440000, 0x35acb4458a3440000, 0x35a4c4c58a3440000, 0x1ca584458a3440000, 0x31aa86458a3440000, 0x1ccb56458a3440000, 0x5a5305d8a3440000, 0x435305d8a3440000, 0x535405d8a3440000, 0x1b5405d8a3440000, 0x54e105d8a3440000, 0x4298c5d8a3440000, 0x646115d8a3440000, 0x1aa885d8a3440000, 0x3ae10558a3440000, 0x3b486558a3440000, 0x53610d58a3440000, 0x3a588558a3440000, 0x57540cd8a3440000, 0x3b540cd8a3440000, 0x679314d8a3440000, 0x3ba84cd8a3440000, 0x68d314d8a3440000, 0x58e84cd8a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 322], checked_children (n := 0) [row75, row76, row77, row78, row79, row80, row81] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 262], checked_leaf (checkRow_sound (codes := [0x44ec88ea016a3440006, 0x2c21883b432a3440000, 0x34f5463204aa3440000, 0x34255b52c18a3440000, 0x1c33ba2a446a3440000, 0x2c1eb223416a3440000, 0x44e23ac2056a3440001, 0x26f58d1801aa3440000, 0x64318859432a3440000, 0x440e8b38c52a3440001, 0x621988eb056a3440001, 0x142ace3b842a3440001, 0x6425af52c18a3440000, 0x2c31ba27432a3440000, 0x2c29ba2ac42a3440000, 0x6419ab39442a3440001]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 266], checked_leaf (checkRow_sound (codes := [0x44e23ac2056a3440001, 0x26f5851803aa3440000, 0x64218857432a3440000, 0x2625b952c18a3440000, 0x640d8a88c32a3440000, 0x62338ae8456a3440000, 0x6219888b056a3440000, 0x142a9a3d432a3440001, 0x6425a752c38a3440000, 0x2619b22d432a3440000, 0x2619b22d432a3440000, 0x6425d6b2c18a3440001, 0x6429aa57032a3440000, 0x6419aa09432a3440000, 0x2c05d6a6598a3440000, 0x2604bb23598a3440000, 0x6405ab525b8a3440000, 0x2603ba2d632a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 268], checked_leaf (checkRow_sound (codes := [0x33ac88ea016a3440006, 0x2c348857412a3440000, 0x34f2b23a012a3440000, 0x2c348ab0c12a3440000, 0x342a9a6ac12a3440000, 0x1c1d88d1016a3440000, 0x1c35d22a436a3440000, 0x642d726ac12a3440000, 0x2c35ce27412a3440000, 0x2c04d6a7192a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 290], checked_leaf (checkRow_sound (codes := [0x44e188ea056a3440006, 0x34f5323202aa3440000, 0x3425c752c28a3440000, 0x1c1988d1056a3440000, 0x1c33d22a456a3440000, 0x2c1e8623456a3440000, 0x44e1d6c2026a3440001, 0x642181d7422a3440000, 0x640d9588c22a3440000, 0x623396e8426a3440000, 0x6219868b026a3440000, 0x641e86c3426a3440000, 0x142c8b57832a3440006, 0x142e723b822a3440001, 0x6429ae57022a3440000, 0x6431b26ac22a3440000, 0x6419b189422a3440000, 0x6405af525a8a3440000, 0x3404bb1a5a8a3440000, 0x3405ba6ae22a3440000, 0x6406b23cea2a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 292], checked_leaf (checkRow_sound (codes := [0x3829a0e742523440000, 0x35aa323203aa3440000, 0x2c2daa10436a3440000, 0x2c0dd227432a3440000, 0x2c2d32a8436a3440000, 0x2c0dd227432a3440000, 0x2c26a8b0438a3440000, 0x1c2eb2a8436a3440000, 0x1406566a636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515, 322], checked_leaf (checkRow_sound (codes := [0x44d1d6c2046a3440001, 0x26f5651804aa3440000, 0x642141d7442a3440000, 0x260ed54ac42a3440000, 0x640d5588c42a3440000, 0x623356e8446a3440000, 0x6219468b046a3440000, 0x641e46c3446a3440000, 0x141eaa3d442a3440006, 0x1416aeb9842a3440001, 0x643176ccc42a3440000, 0x2c29aea7042a3440000, 0x2c19aa31442a3440000, 0x2c31d6a8c42a3440000, 0x6429d6b8c42a3440001, 0x34195ab9442a3440000, 0x34195ab9442a3440000, 0x34295a8ac42a3440000, 0x2c01d6a71c2a3440000, 0x2601d6a99c2a3440000, 0x64014ecd5c2a3440000, 0x34015acd5c2a3440000, 0x2c067aa8ec2a3440000, 0x2c067aa7642a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 515], checked_children (n := 0) [row68, row69, row70, row71, row72, row73] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 261], checked_leaf (checkRow_sound (codes := [0x326635d4046a3440001, 0x26f5851a046a3440000, 0x64218853436a3440000, 0x56259b54c12a3440000, 0x52353088836a3440000, 0x621d9754446a3440000, 0x542e3106446a3440000, 0x2c36ad16252a3440000, 0x1c34351a236a3440000, 0x5434a882236a3440000, 0x2c04d516e52a3440000, 0x2c06b552636a3440000, 0x4c2d8e56812a3440001, 0x2c0dd22a436a3440000, 0x682596b4c12a3440000, 0x662bae55012a3440000, 0x2c04ba27592a3440000, 0x3c03b657112a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 262], checked_leaf (checkRow_sound (codes := [0x32662ec4056a3440001, 0x56f594c4016a3440000, 0x64218833456a3440000, 0x64258b1ac16a3440001, 0x623430d6856a3440000, 0x621998d5056a3440001, 0x64343156456a3440000, 0x2c36a8ba232a3440000, 0x2a34a8b0232a3440000, 0x623428d6256a3440000, 0x6404ca9ae16a3440000, 0x6406aad6632a3440000, 0x64068ab3632a3440000, 0x4c2d92b2832a3440001, 0x2c0dd156446a3440000, 0x642a9191432a3440000, 0x4c25b294c16a3440000, 0x4c35b2b4432a3440000, 0x4c34b195432a3440000, 0x4231aa4d432a3440001, 0x4404b943596a3440000, 0x6a06b646532a3440000, 0x6206364d532a3440000, 0x2603d7454c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 289], checked_leaf (checkRow_sound (codes := [0x326636c4036a3440001, 0x26f584ca026a3440000, 0x2625ba98c22a3440000, 0x221d96cc426a3440000, 0x62319485036a3440000, 0x542e3108436a3440000, 0x221e3319426a3440000, 0x2c36acba222a3440000, 0x2a34acb0222a3440000, 0x2a04b4b0e22a3440000, 0x2603b690626a3440000, 0x3403aa86652a3440000, 0x2a058e82e22a3440000, 0x2c0dd256426a3440000, 0x642a8e11432a3440000, 0x2c35d21ac22a3440000, 0x3c2bb254432a3440000, 0x3c35b214c52a3440000, 0x2c2cd61ac22a3440000, 0x2a05b2305a2a3440000, 0x2201bab11a2a3440000, 0x2606b2115a2a3440000, 0x2a05ae10e22a3440000, 0x440695094b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 292], checked_leaf (checkRow_sound (codes := [0x27ac28ca036a3440000, 0x662d119542323440000, 0x562e8442836a3440000, 0x222caacc436a3440000, 0x220ca42d036a3440000, 0x26299428436a3440000, 0x262e9728436a3440000, 0x2a26a8b0232a3440000, 0x34255432232a3440000, 0x2605aa90636a3440000, 0x34055456632a3440000, 0x2604a42a636a3440000, 0x2c359156432a3440000, 0x1634b744436a3440000, 0x2626b16a436a3440000, 0x64355297032a3440000, 0x4625c444436a3440000, 0x642eaa4a436a3440000, 0x3a05b0b1132a3440000, 0x3a05b046532a3440000, 0x56058458536a3440000, 0x1606b150636a3440000, 0x1605d454636a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 321], checked_leaf (checkRow_sound (codes := [0x4c2d8eb2842a3440001, 0x2c0dd156446a3440000, 0x642a8d91442a3440000, 0x2c35d11ac42a3440000, 0x3c2eb0d4c42a3440000, 0x3c1db2b4442a3440000, 0x3c35b294c42a3440000, 0x2c2cd51ac42a3440000, 0x6a35b194c42a3440000, 0x662bae95042a3440000, 0x6229ae04c42a3440000, 0x6229d54ac42a3440000, 0x2a05b1305c2a3440000, 0x2201b5319c2a3440000, 0x2606b1115c2a3440000, 0x3406a8d11c2a3440000, 0x4404350a5c6a3440000, 0x3a03b4b1142a3440000, 0x3a03b606542a3440000, 0x3205360ad42a3440000, 0x2a05ad10e42a3440000, 0x440695074c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522, 322], checked_leaf (checkRow_sound (codes := [0x3271aec4046a3440001, 0x26f528ca046a3440000, 0x642142b3446a3440000, 0x6635b614c42a3440000, 0x6229a444c46a3440000, 0x52352446846a3440000, 0x621dbac4446a3440000, 0x6231a435046a3440000, 0x542e2838446a3440000, 0x221e38a9446a3440000, 0x4c2d3616846a3440001, 0x2c0e753844aa3440000, 0x6411b5c0446a3440000, 0x2c33d54644aa3440000, 0x5c353614c46a3440000, 0x381dd734442a3440000, 0x1c3575c444aa3440000, 0x2c1dd54644aa3440000, 0x6825b594c42a3440000, 0x661db4c4446a3440000, 0x661ca454446a3440000, 0x341ccb5644aa3440000, 0x2805b5305c2a3440000, 0x280435305caa3440000, 0x260535405caa3440000, 0x540556105c6a3440000, 0x5404285c5c6a3440000, 0x5603b610546a3440000, 0x3803b456542a3440000, 0x5603a458546a3440000, 0x22057540ccaa3440000, 0x28058c54ccaa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 522], checked_children (n := 0) [row61, row62, row63, row64, row65, row66] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 261], checked_leaf (checkRow_sound (codes := [0x44658ae2036a3440006, 0x57733254016a3440000, 0x442eca98436a3440006, 0x162e722d416a3440000, 0x19753294036a3440001, 0x62cdb08742523440000, 0x222ed558436a3440000, 0x262c7085416a3440000, 0x2a2cd518436a3440000, 0x2a2dc516266a3440000, 0x642c748a216a3440000, 0x2c05d552636a3440000, 0x2c05951a636a3440000, 0x2c0dd226456a3440000, 0x2c25a8b0446a3440000, 0x2c2eb2a8436a3440000, 0x662b9694446a3440000, 0x422cd654436a3440000, 0x6429728a446a3440000, 0x2205d3294b6a3440000, 0x22059a2c6b6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 262], checked_leaf (checkRow_sound (codes := [0x577394c4016a3440000, 0x1c31b0b5446a3440000, 0x262bd91b016a3440000, 0x262c7111416a3440000, 0x2c2cb518c16a3440000, 0x197534b4046a3440001, 0x6235a1a941523440000, 0x4633d295416a3440001, 0x662bd4e4446a3440001, 0x222cd2a7816a3440000, 0x2c36a8ba216a3440000, 0x342cda96216a3440002, 0x3404da97616a3440001, 0x26057723a16a3440000, 0x2a059aa2e16a3440000, 0x2c0dd13a446a3440000, 0x2a2e3110c46a3440000, 0x2c2eb546446a3440000, 0x422ed2c4c16a3440001, 0x222cd367416a3440000, 0x34063ac66c6a3440001, 0x640177686c6a3440001, 0x22057365616a3440000, 0x2205dad4e16a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 273], checked_leaf (checkRow_sound (codes := [0x45618b3a016a3440006, 0x1c31b235416a3440000, 0x262bc88a446a3440000, 0x262e332a446a3440000, 0x262e772a446a3440000, 0x197532b4016a3440001, 0x66239485416a3440000, 0x222ed538456a3440000, 0x2a2cd538416a3440000, 0x262e7a54456a3440000, 0x2a2dc53c216a3440000, 0x6404d487616a3440000, 0x26057510656a3440000, 0x2a059530616a3440000, 0x2a059484e16a3440000, 0x2c25a9c0416a3440000, 0x2a2e3220c16a3440000, 0x2c2eb2a6446a3440000, 0x2c2d9a26456a3440000, 0x6406a631296a3440000, 0x6406b230696a3440000, 0x6401728c6c6a3440000, 0x220596a0cc6a3440000, 0x220573214c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 274], checked_leaf (checkRow_sound (codes := [0x57739294016a3440000, 0x1c3190b5456a3440000, 0x1a2e913c456a3440000, 0x262e994a416a3440000, 0x262e794a456a3440000, 0x56ee34c4046a3440001, 0x64f5ac1941523440000, 0x66238415456a3440000, 0x262bc42a446a3440000, 0x2a2cc8b8456a3440000, 0x262e7aaa446a3440000, 0x261eaa9c216a3440000, 0x642cd432216a3440000, 0x6404c417656a3440000, 0x2605642a656a3440000, 0x2a0588b0656a3440000, 0x2605942a616a3440000, 0x2a29d110c46a3440000, 0x2c36b156446a3440000, 0x2c2dd156446a3440000, 0x422cd2b4456a3440000, 0x662c9454416a3440000, 0x64297058456a3440000, 0x442e7acc446a3440001, 0x6406b0b06c6a3440000, 0x640170686d6a3440000, 0x22059530656a3440000, 0x160578454c6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 276], checked_leaf (checkRow_sound (codes := [0x1b7590b4016a3440000, 0x4c3530b5446a3440000, 0x162b9111416a3440000, 0x2c2d9542c16a3440000, 0x162bd953016a3440000, 0x66ed8c2341523440000, 0x621ca445416a3440000, 0x222b8429416a3440000, 0x2a2ea8b8446a3440000, 0x222bb8ab016a3440000, 0x142b9818296a3440000, 0x6406a417646a3440000, 0x2a05a8b0646a3440000, 0x2205c42ae16a3440000, 0x422eb2b4446a3440000, 0x622d8444c16a3440000, 0x642b9458416a3440000, 0x222ed4d7016a3440000, 0x4401d4466c6a3440000, 0x4406b0b06c6a3440000, 0x64039468696a3440000, 0x2205d1306c6a3440000, 0x2205c454e16a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 321], checked_leaf (checkRow_sound (codes := [0x526ca734046a3440006, 0x57733294046a3440000, 0x1c31b0b5446a3440000, 0x262b588a446a3440000, 0x1c2ed13a446a3440000, 0x2a2e3130446a3440000, 0x262c396a446a3440000, 0x2c2cd956446a3440000, 0x2c0dd13a446a3440000, 0x2c2c46b0446a3440000, 0x2a2e3110c46a3440000, 0x2c2dd156446a3440000, 0x2c2d9956446a3440000, 0x662ba695046a3440000, 0x422cd6b4446a3440000, 0x6229b084c46a3440000, 0x6429d606446a3440000, 0x442e7a5c446a3440001, 0x6406a4b12c6a3440000, 0x44043a866c6a3440000, 0x6406b0b06c6a3440000, 0x6401760c6c6a3440000, 0x2a05a510e46a3440000, 0x26057550646a3440000, 0x22059530656a3440000, 0x16057a054c6a3440000, 0x220599306c6a3440000, 0x2a059704cc6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546, 322], checked_leaf (checkRow_sound (codes := [0x56ee34c4046a3440001, 0x62cd842745523440000, 0x440bd443446a3440001, 0x222bcb4a446a3440000, 0x262bc42a446a3440000, 0x282c3426446a3440000, 0x282ca8bc446a3440000, 0x262c7aaa446a3440000, 0x2c0eb538446a3440000, 0x260eb540446a3440000, 0x2c36b546446a3440000, 0x2c36b546446a3440000, 0x662bb4c4446a3440000, 0x422cd2b4456a3440000, 0x662c3454446a3440000, 0x64297458446a3440000, 0x342cdad6446a3440001, 0x640630b12d6a3440000, 0x440438466d6a3440000, 0x640690b06d6a3440000, 0x640174686c6a3440000, 0x2205b540cc6a3440000, 0x220579414c6a3440000, 0x2205b530646a3440000, 0x26057454646a3440000, 0x220599306c6a3440000, 0x28059454cc6a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580, 546], checked_children (n := 0) [row53, row54, row55, row56, row57, row58, row59] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 580], checked_children (n := 1) [row52, row60, row67, row74, row82, row87, row92, row95, row98, row101] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 262, 133], checked_leaf (checkRow_sound (codes := [0x18d2f4013963440000, 0x1565c011963440000, 0x156e0214363440000, 0x88ae1083963440000, 0x108ad3045563440000, 0x18c755203563440000, 0x129083842763440000, 0x12901c443563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 262], checked_children (n := 0) [row50] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x430b1a14763440000, 0x1352d1604563440000, 0xd8d3141563440000, 0x252e3a42563440000, 0x1c393045563440000, 0x2c548843563440000, 0x1a42d3205563440000, 0x20ad3a0c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 134], checked_leaf (checkRow_sound (codes := [0x19a348625563440000, 0x100559811763440000, 0x2b4442c4563440000, 0x2b543301563440000, 0xb4ed844563440000, 0x2b2e0214563440000, 0x2b701811563440000, 0x6b0b053563440000, 0x25b1b211563440000, 0x1a328644563440000, 0x1a4299a03563440000, 0x10841ca43563440000, 0x24a42642763440000, 0x1080e2645563440000, 0x354c05c563440000, 0x2110aa1d563440000, 0x194a623563440000, 0x3515a60c563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0x13568b801563440000, 0x2b2888c4563440000, 0xd798501563440000, 0x2571d441563440000, 0xba9d844563440000, 0x1004e9811763440000, 0x2b4242c1563440000, 0x2e74b444563440000, 0xb5aba44563440000, 0x2b609814563440000, 0x6a1b311563440000, 0x26ae1a11563440000, 0x35ae3811563440000, 0x1a468ba01563440000, 0x24a12641763440000, 0x1080ea644563440000, 0x238c2341563440000, 0x2306a05c563440000, 0x21421a1d563440000, 0x2106aa1c563440000, 0x4a990e1563440000, 0x195a621563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x1a968b804563440000, 0x1c2a88c1563440000, 0xd698a44563440000, 0x2971d444563440000, 0x1d89d841563440000, 0x198e0a11563440000, 0x58c8855563440000, 0x1a169ca01563440000, 0x10261ca41563440000, 0x1e29d101563440000, 0x22a21a19563440000, 0x4a98acc563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x13168b805563440000, 0x1c328443563440000, 0x2b2a8303563440000, 0x2c3294c3563440000, 0xeaac643563440000, 0x100ac9812763440000, 0x1c161443563440000, 0x29425643563440000, 0x24b4b443563440000, 0xb565843563440000, 0x2b809813563440000, 0x6348713563440000, 0x23845053563440000, 0x25363213563440000, 0x2686d213563440000, 0x1c08ca43563440000, 0x1a428ba03563440000, 0x2422a642763440000, 0x10812a643563440000, 0x23842343563440000, 0x23290e3563440000, 0x1529623563440000, 0x22a2b80b563440000, 0x39aaa0b563440000, 0x3542b80b563440000, 0x5424acb563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 259], checked_leaf (checkRow_sound (codes := [0x16430b1a14763440000, 0x2b352d1604563440000, 0x280d8d3141563440000, 0x2c252d3a44563440000, 0x2a1e353044563440000, 0x2c2c548843563440000, 0x29a42d3205563440000, 0x2830ad3a21563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292, 274], checked_leaf (checkRow_sound (codes := [0x2b3568b801563440000, 0x2a2b2888c4563440000, 0x420d798501563440000, 0x4c2571d441563440000, 0x2c0ba9d844563440000, 0x67004e9811763440000, 0x542b4242c1563440000, 0x582e74b444563440000, 0x340b5aba44563440000, 0x562b609814563440000, 0x4a06a1b311563440000, 0x3c26ae1a11563440000, 0x6235ae3811563440000, 0x29a468ba01563440000, 0x6824a12641763440000, 0x29080ea644563440000, 0x26238c2341563440000, 0x282306a05c563440000, 0x1421421a1d563440000, 0x222106aa1c563440000, 0x2a04a990e1563440000, 0x220195a621563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 292], checked_children (n := 0) [row42, row43, row44, row45, row46, row47, row48] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 304, 134], checked_leaf (checkRow_sound (codes := [0xf1844685b63440000, 0x1a18c2642b63440000, 0x8b583844b63440000, 0xa1c84643b63440000, 0x18b8c2842b63440000, 0x193424645b63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 304], checked_children (n := 0) [row40] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x1c948642563440000, 0x1446442c2563440000, 0x144643302563440000, 0xec14b842563440000, 0x1a4743a42563440000, 0x1c20332a563440000, 0x2c20585a563440000, 0x1744c3845563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 134], checked_leaf (checkRow_sound (codes := [0x195761601563440000, 0xc86a1b44563440000, 0xc8519945563440000, 0x2845c2c4563440000, 0x2855b301563440000, 0x1a845b844563440000, 0xe5021a81563440000, 0x65013843563440000, 0x12901c443563440000, 0x1a2a1e843563440000, 0x1446214c1563440000, 0x144619501563440000, 0x1a461d445563440000, 0x148815843563440000, 0xe8a5c444563440000, 0x1480ac644563440000, 0x20898359563440000, 0x14888085d563440000, 0x2b940311563440000, 0x1a8840853563440000, 0x288a8663563440000, 0x1448c04cd563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 138], checked_leaf (checkRow_sound (codes := [0x3468b941563440000, 0xc88a3b41563440000, 0xc852b941563440000, 0x2888b8c1563440000, 0x20559741563440000, 0x286ab301563440000, 0x30b1a641563440000, 0x297628c1563440000, 0xc4b28281563440000, 0xc3910341563440000, 0x1e911ac1563440000, 0xc3911141563440000, 0x10460b541563440000, 0xc4a2b441563440000, 0x18ca2c4c1563440000, 0xe0811741563440000, 0x1409194c1563440000, 0x140719501563440000, 0x1487644c1563440000, 0xc80a4741563440000, 0x18918469563440000, 0x186110359563440000, 0x28929419563440000, 0x18708529563440000, 0xec84159563440000, 0x2b128311563440000, 0x2b164051563440000, 0x3511c211563440000, 0x18b11621563440000, 0x290e4429563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 140], checked_leaf (checkRow_sound (codes := [0xa674b801563440000, 0x2668bb41563440000, 0x144c8b8c1563440000, 0x143c8bb01563440000, 0x2b908681563440000, 0x2b910641563440000, 0x199915601563440000, 0x14719141563440000, 0x1739084c1563440000, 0xf3910341563440000, 0xf4a118c1563440000, 0xe6711141563440000, 0x1b4710341563440000, 0x20710669563440000, 0x146911a19563440000, 0x140708711563440000, 0x146711621563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ab361602563440000, 0xc88e9942563440000, 0x282e42c2563440000, 0x30761642563440000, 0x28acb302563440000, 0x1a888b843563440000, 0x1a82e3842563440000, 0x60a13843563440000, 0x10861ca42563440000, 0x1a561ca42563440000, 0xe101c342563440000, 0x14070ba42563440000, 0x1a0b1d443563440000, 0xe82e4a42563440000, 0x148164642563440000, 0xe005c342563440000, 0x4621a5a563440000, 0x208c835a563440000, 0x2c221a1a563440000, 0x14882885a563440000, 0x17461ca42563440000, 0x1ab81d842563440000, 0x1c229622563440000, 0x143828662563440000, 0x1d82b80a563440000, 0x1448284cb563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x438a1b43563440000, 0x56a9843563440000, 0x2d88b843563440000, 0x23229503563440000, 0x1a3a2c443563440000, 0x44a15843563440000, 0x144c14643563440000, 0x4629853563440000, 0x34229813563440000, 0x5311623563440000, 0x4c1686b563440000, 0x2ca1380b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x18428b8c5563440000, 0x1826e1a45563440000, 0x18388b845563440000, 0x1a1619505563440000, 0x10cc13a45563440000, 0x1a161c445563440000, 0x18c214ac5563440000, 0xccc0b815563440000, 0xf4221a15563440000, 0xe6614a45563440000, 0xf4c16845563440000, 0x1a4613a0d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0xc8a29884563440000, 0x68613844563440000, 0x14861c444563440000, 0x19561ca44563440000, 0xd9014344563440000, 0x1432214c4563440000, 0x143219504563440000, 0x1a3a1d444563440000, 0x188a14644563440000, 0xc8614344563440000, 0x13160b42c563440000, 0xcac1c22c563440000, 0x1a320b42c563440000, 0x2322846c563440000, 0x18842866c563440000, 0xc658066c563440000, 0x1901952c563440000, 0x14101385c563440000, 0x2902c45c563440000, 0x18801466c563440000, 0x14062145c563440000, 0x204c835c563440000, 0x2d22141c563440000, 0x14842885c563440000, 0x28621654563440000, 0x2ba08314563440000, 0x29a21614563440000, 0x1a8218854563440000, 0x17261ca44563440000, 0x1ab615844563440000, 0x1d211624563440000, 0x143628464563440000, 0x1da1380c563440000, 0x1446284cc563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 259], checked_leaf (checkRow_sound (codes := [0x2c2c888a43563440000, 0x65446442c5563440000, 0x26c4642305563440000, 0x2cec08b845563440000, 0x16ec782845563440000, 0x2a1c20232b563440000, 0x2824202a6b563440000, 0x141c40586b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 266], checked_leaf (checkRow_sound (codes := [0x2a3468b941563440000, 0x22c88a3b41563440000, 0x32c852b941563440000, 0x2a2888b8c1563440000, 0x4420559741563440000, 0x28286ab301563440000, 0x2830b1a641563440000, 0x22297628c1563440000, 0x66c4b28281563440000, 0x26c3910341563440000, 0x2c1e911ac1563440000, 0x26c3911141563440000, 0x590460b541563440000, 0x38c4a2b441563440000, 0x338ca2c4c1563440000, 0x28e0811741563440000, 0x6b409194c1563440000, 0x6b40719501563440000, 0x63487644c1563440000, 0x32c80a4741563440000, 0x3a18918469563440000, 0x2786110359563440000, 0x5628929419563440000, 0x5618708529563440000, 0x320ec84159563440000, 0x562b128311563440000, 0x662b164051563440000, 0x563511c211563440000, 0x2a18b11621563440000, 0x22290e4429563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324, 290], checked_leaf (checkRow_sound (codes := [0x2a318a3343563440000, 0x238886b943563440000, 0x2208a64743563440000, 0x28282ab303563440000, 0x2828a62643563440000, 0x2ba888b843563440000, 0x2229a628c3563440000, 0x2a60a13843563440000, 0x6708a2c443563440000, 0x26f4311a03563440000, 0x2ba5014643563440000, 0x6b40319503563440000, 0x43a0b1d443563440000, 0x6348a644c3563440000, 0x6548164643563440000, 0x238810c743563440000, 0x6b7030b503563440000, 0x238e064743563440000, 0x6b7090b443563440000, 0x558bc24a43563440000, 0x178402c46b563440000, 0x2386d1560b563440000, 0x182cc13a0b563440000, 0x162bd6440b563440000, 0x2a2e81380b563440000, 0x29448284cb563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 324], checked_children (n := 0) [row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 261], checked_leaf (checkRow_sound (codes := [0x638d2d5023563440000, 0x3a1565c011963440000, 0x56156e0214363440000, 0x19088d1143563440000, 0x6908ad3045563440000, 0x198c755203563440000, 0x4b29083842763440000, 0x592901c443563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 289], checked_leaf (checkRow_sound (codes := [0x38c2c48a13963440000, 0x434bc68622563440000, 0x562e698302363440000, 0x662971d842563440000, 0x6908ad0a43563440000, 0x4716204a42763440000, 0x338ca55803563440000, 0x663511d062563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 292], checked_leaf (checkRow_sound (codes := [0x425e2a8625563440000, 0x6700559813363440000, 0x44335442c2363440000, 0x342b543302363440000, 0x640b4ed842963440000, 0x3a2b2e0212963440000, 0x562b701812363440000, 0x6806b0b052763440000, 0x6825b1b212363440000, 0x381c298a45563440000, 0x59a42a9603563440000, 0x450841ca42763440000, 0x6824a42643563440000, 0x6708162a43563440000, 0x2a0394231a363440000, 0x282513221a363440000, 0x220194a622763440000, 0x283515a60a963440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 304], checked_leaf (checkRow_sound (codes := [0x56e681e285363440000, 0x59a18c2645563440000, 0x348b583845963440000, 0x44a1c84645763440000, 0x578b8c2845563440000, 0x57330e6445563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 321], checked_leaf (checkRow_sound (codes := [0x4b18a602c2563440000, 0x3b18a58302563440000, 0x3d052dd842563440001, 0x3d18d5ca42563440000, 0x681c948642563440000, 0x522161912a563440000, 0x396103405a563440000, 0x382602c66a563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518, 324], checked_leaf (checkRow_sound (codes := [0x4595761602363440000, 0x16c86a1b42963440000, 0x54f0519942363440000, 0x443055c2c2363440000, 0x442855b302363440000, 0x55a845b842963440000, 0x66e5021a82363440000, 0x26e3011942363440000, 0x6b2901c442763440000, 0x65a2a298c2363440000, 0x6b446214c2363440000, 0x6b44619502363440000, 0x39a4c294c2363440000, 0x2ae88118c2363440000, 0x66e8a5c442963440000, 0x55880a4a42763440000, 0x642089835a363440000, 0x64208a82ea363440000, 0x662b940312363440000, 0x382c9402d2363440000, 0x23989404e2363440000, 0x222c8c04ea363440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 518], checked_children (n := 0) [row21, row22, row23, row24, row25, row26] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 259], checked_leaf (checkRow_sound (codes := [0x1c5e421b43563440000, 0x4b352e1602563440000, 0x2a1dc53044563440000, 0x4c252e3a42563440000, 0x2a0c753101563440000, 0x2c2c4c8845563440000, 0x2b2e2d3204563440000, 0x1582a20a63563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 262], checked_leaf (checkRow_sound (codes := [0x59346e9401563440000, 0x671c641545563440000, 0x542b4442c4563440000, 0x342b543301563440000, 0x358b543844563440000, 0x3a2b2e0214563440000, 0x562b701811563440000, 0x4381a40713563440000, 0x5605645854563440000, 0x2a0c698305563440000, 0x2b2e299803563440000, 0x2b8b89c045563440000, 0x2624c42a43563440000, 0x2708162a43563440000, 0x220184272b563440000, 0x260584286b563440000, 0x220194a623563440000, 0x180498266b563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 274], checked_leaf (checkRow_sound (codes := [0x4b3570b401563440000, 0x2a2b2888c4563440000, 0x281e2a8644563440000, 0x4c2571d441563440000, 0x2b4bc98844563440000, 0x671c629541563440000, 0x542b4242c1563440000, 0x582e74b444563440000, 0x358b42ba44563440000, 0x562b609814563440000, 0x43410eb111563440000, 0x5805748654563440000, 0x5746620851563440000, 0x2b2e68b801563440000, 0x2824c2a641563440000, 0x29080ea644563440000, 0x26238c2341563440000, 0x220181a729563440000, 0x340550866c563440000, 0x260581a869563440000, 0x3202b1e06c563440000, 0x220195a621563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 276], checked_leaf (checkRow_sound (codes := [0x1bac70b401563440000, 0x221c2a88c1563440000, 0x221d298b01563440000, 0x4c2971d444563440000, 0x2b5e898841563440000, 0x32198e0a11563440000, 0x6803b48654563440000, 0x233169d801563440000, 0x2b9ca9c041563440000, 0x283469d044563440000, 0x298408866c563440000, 0x23446b3a44563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 290], checked_leaf (checkRow_sound (codes := [0x579c301543563440000, 0x561c328443563440000, 0x262b2a8303563440000, 0x6b743014c3563440000, 0x278b8a8843563440000, 0x671c229543563440000, 0x561c161443563440000, 0x5429425643563440000, 0x6824b4b443563440000, 0x640b565843563440000, 0x562b809813563440000, 0x4743021a53563440000, 0x6960068653563440000, 0x4b66221613563440000, 0x4760228853563440000, 0x261c08ca43563440000, 0x290e89d203563440000, 0x2624232a43563440000, 0x290812a643563440000, 0x262bc42303563440000, 0x1774c84a43563440000, 0x1401529623563440000, 0x1422a2b80b563440000, 0x16039aaa0b563440000, 0x442542e60b563440000, 0x294482a0cb563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 304], checked_leaf (checkRow_sound (codes := [0x2b9c2888c5563440000, 0x6b9c303445563440000, 0x2273283b05563440000, 0x6b9c3014c5563440000, 0x265bc84a45563440000, 0x461b021a55563440000, 0x1b0bc21615563440000, 0x2b846a1645563440000, 0x358290ba45563440000, 0x17a3c84a45563440000, 0x279c684a45563440000, 0x29a4683a0d563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 322], checked_leaf (checkRow_sound (codes := [0x55332e9802563440000, 0x651b229942563440000, 0x542b2242c2563440000, 0x441e161642563440000, 0x342ba0b302563440000, 0x6423b4b842563440000, 0x358ba23842563440000, 0x3419918a42563440000, 0x558b91d202563440000, 0x3508a2c642563440000, 0x442671d042563440000, 0x441d10d642563440000, 0x622b91ea42563440000, 0x642d224642563440000, 0x640b764a42563440000, 0x4423644342563440000, 0x4423021a5a563440000, 0x542380835a563440000, 0x1421a21a1a563440000, 0x456022885a563440000, 0x15a561d842563440000, 0x35a3a1ca42563440000, 0x1423a2b80a563440000, 0x15a0128aca563440000, 0x1421629622563440000, 0x1425a18662563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548, 324], checked_leaf (checkRow_sound (codes := [0x45832e1b44563440000, 0x44056e1a44563440000, 0x554398ba44563440000, 0x541162b844563440000, 0x1593a1d844563440000, 0x3442a2c644563440000, 0x144261c344563440000, 0x441a021a5c563440000, 0x140aa21a1c563440000, 0x159561d844563440000, 0x359aa1ca44563440000, 0x140a629624563440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 548], checked_children (n := 0) [row12, row13, row14, row15, row16, row17, row18, row19] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 262], checked_leaf (checkRow_sound (codes := [0x18e1831685d63440000, 0x59618c2642d63440000, 0x348b543844d63440000, 0x44a1c84643d63440000, 0x578b8c2842d63440000, 0x3593424645d63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560, 324], checked_leaf (checkRow_sound (codes := [0x2b4428b8c2d63440000, 0x44326e1a42d63440000, 0x2b4388b842d63440000, 0x6ba1619502d63440000, 0x290cc13a42d63440000, 0x6b6161c442d63440000, 0x2b742142c2d63440000, 0x1accc0b812d63440000, 0x56ec221c12d63440000, 0x1ae5c14642d63440000, 0x1acca118c2d63440000, 0x2964613c0ad63440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584, 560], checked_children (n := 0) [row9, row10] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064, 584], checked_children (n := 1) [row8, row11, row20, row27, row39, row41, row49] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 2) [row7, row51, row102] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 3) [row6, row105, row393, row394, row395, row396, row397, row398] ?_⟩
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
  refine ⟨[3968, 2144, 2072], checked_children (n := 4) [row2, row5, row399, row409] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 6 := by
  refine ⟨[3968, 2144], checked_children (n := 5) [row1, row411, row426] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthEight

open OMA.Erdos19Branch2144LengthEight
open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand (prefixKey ((root ++ tail).drop 2)) = true := by
    change inBand (prefixKey tail) = true
    exact decide_eq_true hp.2
  exact route (m := 6) (pre := root) hs hm rfl (by decide) hp.1.2 hsorted hp.1.1 hband row0.property
