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

private def inBand (k : Nat) : Bool := decide (142405282202184 < k)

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
private def row519 : Checked 4 := by
  refine ⟨[3968, 2144, 1048, 518], checked_children (n := 3) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row518 : Checked 5 := by
  refine ⟨[3968, 2144, 1048], checked_children (n := 4) [row519] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row517 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 259], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row516 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 524, 266], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row515 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 524], checked_children (n := 3) [row516, row517] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row514 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row513 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 276], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row512 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 552, 280], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row511 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 552], checked_children (n := 3) [row512, row513, row514] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row510 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 560, 268], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row509 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 560], checked_children (n := 3) [row510] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row508 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 262], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row507 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 292], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row506 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 304], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row505 : Checked 3 := by
  refine ⟨[3968, 2144, 1104, 584, 324], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row504 : Checked 4 := by
  refine ⟨[3968, 2144, 1104, 584], checked_children (n := 3) [row505, row506, row507, row508] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row503 : Checked 5 := by
  refine ⟨[3968, 2144, 1104], checked_children (n := 4) [row504, row509, row511, row515] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row502 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1030, 517], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row501 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1030], checked_children (n := 3) [row502] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row500 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 515], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row499 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row498 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 530], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row497 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 532], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row496 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 546], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row495 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row494 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 578], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row493 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1027], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row492 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1092, 1042], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row491 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1092], checked_children (n := 3) [row492, row493, row494, row495, row496, row497, row498, row499, row500] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row490 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 518], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row489 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 548], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row488 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 552], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row487 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 580], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row486 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 584], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row485 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1030], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row484 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1060], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row483 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 1104, 1064], checked_children (n := 2) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row482 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 1104], checked_children (n := 3) [row483, row484, row485, row486, row487, row488, row489, row490] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row481 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529, 261], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row480 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 529], checked_children (n := 1) [row481] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row479 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273, 133], checked_leaf (checkRow_sound (codes := [0x10528e104ad3440000, 0xc288e1052e3440000, 0xdab0e1052a3440000, 0x11d88ea016a3440000, 0x133b103416a3440000, 0xe8288d02b1b440000, 0xed2a0b022e3440000, 0x15a90e4052e3440000, 0xda108d052a3440000, 0x12b40ca456a3440000, 0x15aa651016a3440000, 0x15a90e40531b440000, 0xc28ae1052e3440000, 0x12bc6a045713440000, 0x11d88ea01713440000, 0x15ac0e3056a3440000, 0xed089b068d3440000, 0x10528e104a9b440000, 0x11eb02341713440000, 0xe8288d02ae3440000, 0x11d08ca45713440000, 0x163c550456a3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row478 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273, 137], checked_leaf (checkRow_sound (codes := [0xc234e103b13440000, 0xc288e1052e3440000, 0x19e46a101ae3440000, 0x11d88ea016a3440000, 0x15aa611056a3440000, 0xe588ea032a3440000, 0xc28ae1052e3440000, 0xc234e103aa3440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row477 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545, 273], checked_children (n := 0) [row478, row479] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row476 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089, 545], checked_children (n := 1) [row477] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row475 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1089], checked_children (n := 2) [row476, row480] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row474 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517, 259], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row473 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 517], checked_children (n := 1) [row474] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row472 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 261, 131], checked_leaf (checkRow_sound (codes := [0xd0a70b0429b440000, 0x12c471a044db440000, 0x1a956870189b440000, 0x111b31a028db440000, 0xd0a70b0189b440000, 0x1695203054db440000, 0x115d612028db440000, 0x1358552044db440000, 0x1959419022db440000, 0x1603509014db440000, 0x19506c1022db440000, 0x1414751044db440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row471 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 261], checked_children (n := 0) [row472] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row470 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 265, 133], checked_leaf (checkRow_sound (codes := [0x1622250842db440000, 0xd636e10189b440000, 0x12c471802adb440000, 0x144661052db440000, 0x1743114058db440000, 0x111b31404adb440000, 0xd0c7030589b440000, 0x169520b022db440000, 0x1a210d84569b440000, 0x1728a120571b440000, 0x1a44458152db440000, 0x162da120469b440000, 0x16050901571b440000, 0x2147410569b440000, 0x16232804469b440000, 0x155844b0169b440000, 0x1a2b5110175b440000, 0x1a580a04275b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row469 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545, 265], checked_children (n := 0) [row470] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row468 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 545], checked_children (n := 1) [row469, row471] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row467 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 265, 131], checked_leaf (checkRow_sound (codes := [0x12c3ac20269b440000, 0x16694c20269b440000, 0x14ad7090169b440000, 0x1a4a0d04269b440000, 0x1add0b10229b440000, 0x1a1a9d10189b440000, 0x16e90c20269b440000, 0x17590c60229b440000, 0x1342aca0169b440000, 0x1ad34190269b440000, 0x1662a420569b440000, 0x12e14884269b440000, 0x1ac00c30269b440000, 0x1652b0701a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row466 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 265], checked_children (n := 0) [row467] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row465 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548, 266], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row464 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 548], checked_children (n := 1) [row465, row466] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row463 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552, 261, 131], checked_leaf (checkRow_sound (codes := [0x1053709022db440000, 0xad330b022db440000, 0xa6a64202adb440000, 0xad350d042db440000, 0x1053709014db440000, 0x1a98a42054db440000, 0xa6b0c202adb440000, 0x1ac2a42054db440000, 0x110b419022db440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row462 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552, 261], checked_children (n := 0) [row463] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row461 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 552], checked_children (n := 1) [row462] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row460 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 261, 131], checked_leaf (checkRow_sound (codes := [0x1a8c6870429b440000, 0x156a5d02429b440000, 0x175a8862429b440000, 0x115a6862429b440000, 0x105a880e429b440000, 0x1b546870429b440000, 0x1a8d18b4429b440000, 0x13296960429b440000, 0x1a844570429b440000, 0x130b110c429b440000, 0x105a6862429b440000, 0x105a880e429b440000, 0x104a5d14429b440000, 0x102969ac429b440000, 0x185a8870429b440000, 0x12a80174429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row459 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 261], checked_children (n := 0) [row460] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row458 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 265, 133], checked_leaf (checkRow_sound (codes := [0x16a04590169b440000, 0x115874a0169b440000, 0x17588e10169b440000, 0x15a6c10169b440000, 0x1a2b0d80169b440000, 0x3591194169b440000, 0x1b546890169b440000, 0x170b30b0169b440000, 0x13296980169b440000, 0x168444b0169b440000, 0x1ad421b0169b440000, 0x17682a10169b440000, 0x25a6c10169b440000, 0x12dd88b0169b440000, 0x24b51b0169b440000, 0x185a6e90169b440000, 0x145888b0169b440000, 0x162a01b0169b440000, 0x16580d10169b440000, 0x17591180169b440000, 0x1b442db0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row457 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 265], checked_children (n := 0) [row458] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row456 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268, 131], checked_leaf (checkRow_sound (codes := [0x12a9ab80129b440000, 0x1b0b4390129b440000, 0x132b6380129b440000, 0x1b0aa08c129b440000, 0x19eaa0b0129b440000, 0x1758a380129b440000, 0x160ae0b0129b440000, 0x12852d8c129b440000, 0x22b640c129b440000, 0x198d6510129b440000, 0x1a856310129b440000, 0x17282bb0129b440000, 0x160d6070129b440000, 0x1a056474129b440000, 0x16695401929b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row455 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268, 133], checked_leaf (checkRow_sound (codes := [0x12a9ab20429b440000, 0x16a02b30429b440000, 0x142b8ba2429b440000, 0x1aa1652c429b440000, 0x12d42962429b440000, 0x1ad42064429b440000, 0x1a8ce830429b440000, 0x2c5a90c429b440000, 0x135d0174429b440000, 0x1350ab04429b440000, 0x1a58ab20429b440000, 0x12a02d22429b440000, 0x12856b22429b440000, 0x142b8bb0429b440000, 0x11e54434429b440000, 0x12540306c29b440000, 0x165404a4429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row454 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 268], checked_children (n := 0) [row455, row456] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row453 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 273, 133], checked_leaf (checkRow_sound (codes := [0x12a85d14429b440000, 0x115873a0429b440000, 0x195c03b0429b440000, 0x15d610c429b440000, 0x1a2b6160429b440000, 0x11eb1014429b440000, 0x129533a0429b440000, 0x2a05d16429b440000, 0x135433a2429b440000, 0x1350550e429b440000, 0x12d40d62429b440000, 0x29d6b10429b440000, 0x298b50c429b440000, 0x11ea2114429b440000, 0x1a531560429b440000, 0x135073a2429b440000, 0x102d690e429b440000, 0x12854d62429b440000, 0x1a6a2174429b440000, 0x1a6a1474429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row452 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 273], checked_children (n := 0) [row453] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row451 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 133], checked_leaf (checkRow_sound (codes := [0x162c6c10169b440000, 0x154874a0169b440000, 0x15a6510169b440000, 0x12eb1180169b440000, 0x12ab4110169b440000, 0x1b444594169b440000, 0x1a0d44b0169b440000, 0x1b544590169b440000, 0x1751a2b0169b440000, 0x1a5060b0169b440000, 0x1ad81110169b440000, 0x1ad91180169b440000, 0x145860b0169b440000, 0x3652db0169b440000, 0x12cc1194169b440000, 0x12ca1110169b440000, 0x1b0565b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row450 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 137], checked_leaf (checkRow_sound (codes := [0x1b034590169b440000, 0x191d6c10169b440000, 0x16a6c10169b440000, 0x35a8c10169b440000, 0x13535480169b440000, 0x35a6c10169b440000, 0x2e956b0169b440000, 0x165c8d10169b440000, 0x12539580169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row449 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 140], checked_leaf (checkRow_sound (codes := [0x1629a520169b440000, 0x162d6030169b440000, 0x12ccac20169b440000, 0x2e95404169b440000, 0x1a8d4430169b440000, 0x1350a884169b440000, 0x1a58a980169b440000, 0x1a856030169b440000, 0x2c56910169b440000, 0x12853434169b440000, 0x168524a4169b440000, 0x12894230169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row448 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289, 145], checked_leaf (checkRow_sound (codes := [0x162a6510169b440000, 0x195a6c10169b440000, 0x16d6c10169b440000, 0x174d50b0169b440000, 0x29d6c10169b440000, 0x2d8a910169b440000, 0x1a531580169b440000, 0x1ae815b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row447 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 289], checked_children (n := 0) [row448, row449, row450, row451] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row446 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 131], checked_leaf (checkRow_sound (codes := [0x18eb4390149b440000, 0x10e12b94149b440000, 0x14d023b0149b440000, 0x10e1608c149b440000, 0x17682870149b440000, 0x1ae34390149b440000, 0x12e36380149b440000, 0x299650c149b440000, 0x3436474149b440000, 0x1ad32b10149b440000, 0x253640c149b440000, 0x1a836310149b440000, 0x1ac36380149b440000, 0x16102bb0149b440000, 0x15833510149b440000, 0x1a036474149b440000, 0x12832b10149b440000, 0x144384a1949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row445 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 133], checked_leaf (checkRow_sound (codes := [0x12c3a3a0149b440000, 0xecb8d10149b440000, 0x2d36310149b440000, 0x2cb8c0c149b440000, 0x1a586c60149b440000, 0x13594b80149b440000, 0x12da0b10149b440000, 0x1a6ac4b0149b440000, 0x134b4b80149b440000, 0x1359488c149b440000, 0x1ad10d70149b440000, 0x36b2bb0149b440000, 0x104b4d8c149b440000, 0x3696bb0149b440000, 0x16500bb0149b440000, 0x15ca0530149b440000, 0x1a616d70149b440000, 0x16096c21949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row444 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 137], checked_leaf (checkRow_sound (codes := [0x10cb7420349b440000, 0x14cd4d10349b440000, 0x2d36110349b440000, 0x12e94980349b440000, 0x24d4b04549b440000, 0x13594b20449b440000, 0x1ae34430349b440000, 0x1b1b2c20349b440000, 0x15d98830549b440000, 0x3532d30349b440000, 0x2ca6304449b440000, 0x2532d30349b440000, 0x16102d30349b440000, 0x1a832d30349b440000, 0x128a6584349b440000, 0x12e12524349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row443 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 138], checked_leaf (checkRow_sound (codes := [0x12cd19a0149b440000, 0x14cd5d10149b440000, 0x24d4d0c149b440000, 0x12e94b80149b440000, 0x24d5d04149b440000, 0x13595c20149b440000, 0x26b488c149b440000, 0x130b5884149b440000, 0x1a4b5980149b440000, 0x19d234b0149b440000, 0x20bac05949b440000, 0x16036c81949b440000, 0x16616c64149b440000, 0x1b316c30149b440000, 0x17006c70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row442 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 145], checked_leaf (checkRow_sound (codes := [0x12c39ca0149b440000, 0x25d9d10149b440000, 0x2eb0c0c149b440000, 0x1a5b0b80149b440000, 0x15cb80b0149b440000, 0x1652e0b0149b440000, 0x2c3a88c149b440000, 0x2d86b10149b440000, 0x15d1a0b0149b440000, 0x26b488c149b440000, 0x1a4b4b80149b440000, 0x2ca6b10149b440000, 0x1a8ba3b0149b440000, 0x1b316c30149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row441 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292, 161], checked_leaf (checkRow_sound (codes := [0x18cba520349b440000, 0x3534c10349b440000, 0x24d4d04349b440000, 0x1a494d20349b440000, 0x12982884349b440000, 0x16636030349b440000, 0x2c33434349b440000, 0x2d86404349b440000, 0x2cb0ca4349b440000, 0x1a032830349b440000, 0x1a532c20349b440000, 0x2d32404349b440000, 0x12833434349b440000, 0x168864a4349b440000, 0x168908a4349b440000, 0x105b20a4349b440000, 0x174b20a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row440 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 292], checked_children (n := 0) [row441, row442, row443, row444, row445, row446] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row439 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 133], checked_leaf (checkRow_sound (codes := [0x111bac10169b440000, 0xb53ac10169b440000, 0x12e50ca0169b440000, 0x19486d80169b440000, 0x13588d80169b440000, 0x115a0d10169b440000, 0x17238590169b440000, 0x106b84b0169b440000, 0x19594d80169b440000, 0x1b0b08b0169b440000, 0x1aa128b0169b440000, 0x1ac06d10169b440000, 0x1ac08d10169b440000, 0x1ac88d80169b440000, 0x18296eb0169b440000, 0x166a0230169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row438 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 137], checked_leaf (checkRow_sound (codes := [0x181b8590169b440000, 0x8ebac10169b440000, 0x1ae464a0169b440000, 0xe52d10169b440000, 0x191d2d80169b440000, 0x1686d10169b440000, 0x191d2d80169b440000, 0x174076b0169b440000, 0x1740b6b0169b440000, 0x17436a10169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row437 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 145], checked_leaf (checkRow_sound (codes := [0x1153a510169b440000, 0xad3ac10169b440000, 0x2d50d10169b440000, 0x195b0d80169b440000, 0x174a80b0169b440000, 0x174148b0169b440000, 0x2c54d10169b440000, 0x1a98ad80169b440000, 0x104a6a10169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row436 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296, 161], checked_leaf (checkRow_sound (codes := [0x15437102469b440000, 0x8eb7022469b440000, 0x2d50d04469b440000, 0x35a8506469b440000, 0x16d61a2469b440000, 0x1610a0a4469b440000, 0x2546504469b440000, 0x1ac88d20469b440000, 0x30b2a80c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row435 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577, 296], checked_children (n := 0) [row436, row437, row438, row439] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row434 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 577], checked_children (n := 1) [row435, row440, row447, row452, row454, row457, row459] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row433 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 265, 131], checked_leaf (checkRow_sound (codes := [0x1ad31d10229b440000, 0x14591030569b440000, 0x1ae90c20269b440000, 0xa93510169b440000, 0x1a536420269b440000, 0x1a890c74229b440000, 0x1ad22c30269b440000, 0x1b521530469b440000, 0x12d14830269b440000, 0x16510844569b440000, 0x168b0c30269b440000, 0x16c00c30269b440000, 0x1a5808a4269b440000, 0x176b0d10229b440000, 0x1ad308702c9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row432 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 265], checked_children (n := 0) [row433] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row431 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 266, 137], checked_leaf (checkRow_sound (codes := [0x1a5b1180329b440000, 0x12ea1190329b440000, 0x14511530329b440000, 0x1a5b1180329b440000, 0x25a1430329b440000, 0x1b511484329b440000, 0x25d2988329b440000, 0x1a516a30329b440000, 0x1b50a990329b440000, 0x12d14150329b440000, 0x17510444329b440000, 0x168b2150329b440000, 0x125a0188329b440000, 0x1a580544329b440000, 0x1a5a8530329b440000, 0x166342b0329b440000, 0x1aca2005329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row430 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 266], checked_children (n := 0) [row431] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row429 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 131], checked_leaf (checkRow_sound (codes := [0x14eb1e10229b440000, 0x17531e10229b440000, 0x2d91d10229b440000, 0x253640c229b440000, 0x1a536460229b440000, 0x19d12d10229b440000, 0x12eb0b80229b440000, 0x13532b80229b440000, 0x14510bb0229b440000, 0x144343b0229b440000, 0x158b4430229b440000, 0x148b18b0229b440000, 0x10eb008c229b440000, 0x1a894d70229b440000, 0x2d32b10229b440000, 0x1751088c229b440000, 0x12d14870229b440000, 0x15eb08b0229b440000, 0x16036070229b440000, 0x12d12870229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row428 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 133], checked_leaf (checkRow_sound (codes := [0x14ea1e42429b440000, 0xf5015c2429b440000, 0x12d01d42429b440000, 0x1053404e429b440000, 0x128a406a429b440000, 0x12eb0b40429b440000, 0x13532b40429b440000, 0x10414b54429b440000, 0x18534350429b440000, 0x11e16528429b440000, 0x1a5b0a60429b440000, 0x12ea0a70429b440000, 0x1a550ba0429b440000, 0x1ad06a70429b440000, 0x26a142c429b440000, 0x188b5850429b440000, 0x10eb004c429b440000, 0x129b0068429b440000, 0x1a18ad60429b440000, 0x12e35302429b440000, 0x1751084c429b440000, 0x19e06542c29b440000, 0x12d80868429b440000, 0x13588074429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row427 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 137], checked_leaf (checkRow_sound (codes := [0x14eb0550329b440000, 0x145394b0329b440000, 0x2e92850329b440000, 0x1a536440329b440000, 0x2ca6408329b440000, 0x1a5b0a80329b440000, 0x12ea0a90329b440000, 0x1a5b0a80329b440000, 0x2e82ab0329b440000, 0x25a1430329b440000, 0x148bac50329b440000, 0x129b0088329b440000, 0x2e35090329b440000, 0x12d14850329b440000, 0x12d80888329b440000, 0x16036050329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row426 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273, 138], checked_leaf (checkRow_sound (codes := [0x12eb1c40129b440000, 0xf0b94b0129b440000, 0x14511d50129b440000, 0x158b4450129b440000, 0x11e16588129b440000, 0x1a5b1380129b440000, 0x12ea1390129b440000, 0x1a551d80129b440000, 0x26a148c129b440000, 0x25a1470129b440000, 0x1a8a1470129b440000, 0x12dd044c129b440000, 0x11d12888129b440000, 0x15cd4550129b440000, 0x2ea9890129b440000, 0x1751044c129b440000, 0x12d14350129b440000, 0x15eb0550129b440000, 0x12d80388129b440000, 0x2b94481129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row425 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 273], checked_children (n := 0) [row426, row427, row428, row429] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row424 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 274, 133], checked_leaf (checkRow_sound (codes := [0x1ad82b50129b440000, 0x1ae92340129b440000, 0x18582b50129b440000, 0x144b204c129b440000, 0x128b2068129b440000, 0x1aeb1c40129b440000, 0xf0b4450129b440000, 0x14415c50129b440000, 0x184b5d50129b440000, 0x15c16c88129b440000, 0x18495474129b440000, 0x175c1470129b440000, 0x1adb1460129b440000, 0x2d81570129b440000, 0x2ca148c129b440000, 0x2d8ab10129b440000, 0x12d8044c129b440000, 0x17480468129b440000, 0x19c96a80129b440000, 0x16ea2350129b440000, 0x16c02350129b440000, 0x19d802b0129b440000, 0x16c12068129b440000, 0x1acc83b0129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row423 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 274], checked_children (n := 0) [row424] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row422 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 276], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row421 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 137], checked_leaf (checkRow_sound (codes := [0x18dd2830349b440000, 0x145901b0349b440000, 0x2a330b0169b440000, 0x1a036434349b440000, 0x3586404349b440000, 0x13550d20389b440000, 0x12ea0990349b440000, 0x166d0980349b440000, 0x2dc0d90149b440000, 0x26a1424389b440000, 0x2e36110349b440000, 0x129b0084349b440000, 0x1b522990349b440000, 0x165108a4349b440000, 0x1a5808443a9b440000, 0x166a8830569b440000, 0x1ad308b0349b440000, 0x12d06084349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row420 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 138], checked_leaf (checkRow_sound (codes := [0x1aca2950169b440000, 0x1ae92140169b440000, 0x1aca2150169b440000, 0x13092844169b440000, 0x15c16830149b440000, 0x1a5b0b80149b440000, 0x12ea0b90149b440000, 0x1a550d80169b440000, 0x26a1464189b440000, 0x1a8a1430169b440000, 0x135a83301a9b440000, 0x15cd41501a9b440000, 0x1acb0150169b440000, 0x166103441a9b440000, 0x17530550169b440000, 0x1a5803441a9b440000, 0x1a5a83301a9b440000, 0x103065b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row419 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 145], checked_leaf (checkRow_sound (codes := [0x10e92854169b440000, 0x17536050169b440000, 0x2d92850169b440000, 0x2eb3550169b440000, 0x12eb0c40169b440000, 0x13532c40169b440000, 0x14510d50169b440000, 0x14434550169b440000, 0x1a5b0b80149b440000, 0x12ea0b90149b440000, 0x1a550d80169b440000, 0x2e82bb0149b440000, 0x1a8a1430169b440000, 0x148b0550169b440000, 0x15cd40501a9b440000, 0x1a18ad80169b440000, 0x2e35890149b440000, 0x15eb08501a9b440000, 0x19e828b0149b440000, 0x174a80b0169b440000, 0x12d12850169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row418 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 146], checked_leaf (checkRow_sound (codes := [0x1ad94850169b440000, 0x3594850169b440000, 0x19d921a0149b440000, 0x1a892044169b440000, 0x1aeb2140169b440000, 0x14416150169b440000, 0x170b6150169b440000, 0x1a530550169b440000, 0x19c961a0149b440000, 0x1adb2320149b440000, 0x2dc2990149b440000, 0x2ea1430169b440000, 0x16881484169b440000, 0x2eb1910149b440000, 0x12d80444169b440000, 0x19c96c20149b440000, 0x16696910149b440000, 0x1acc8530169b440000, 0x1ad303b0149b440000, 0x16c10444169b440000, 0x1b0845b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row417 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289, 148], checked_leaf (checkRow_sound (codes := [0xc5a3430149b440000, 0x15b3030169b440000, 0x1cb6910149b440000, 0x198b2830149b440000, 0x185a6c50169b440000, 0x16616530149b440000, 0x185a2c30149b440000, 0x1a8951b0169b440000, 0x11d16990149b440000, 0x2686b94149b440000, 0x2e161b0149b440000, 0x2eaa1b0169b440000, 0x25b1830149b440000, 0x1a586c40169b440000, 0x1d92c04149b440000, 0x13456980169b440000, 0x1a0b2884149b440000, 0x176941b0149b440000, 0x1add0530149b440000, 0x103129b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row416 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 289], checked_children (n := 0) [row417, row418, row419, row420, row421] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row415 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 131], checked_leaf (checkRow_sound (codes := [0x1699a910269b440000, 0x14c9a910269b440000, 0x1ac86520269b440000, 0x134a6520269b440000, 0x134a6034269b440000, 0x18486504269b440000, 0x126a61a0269b440000, 0x17486520269b440000, 0x14482930269b440000, 0x145a2130269b440000, 0x18494184269b440000, 0x12c20584269b440000, 0x1a996910269b440000, 0x16084584269b440000, 0x16e84230569b440000, 0x1acb0884269b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row414 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 133], checked_leaf (checkRow_sound (codes := [0x169b8450169b440000, 0x35b8450169b440000, 0x1a586c40169b440000, 0x144a6888169b440000, 0x1a88b0b0169b440000, 0x12cc6c40169b440000, 0x1ac854a0169b440000, 0x14482950169b440000, 0x18590188169b440000, 0x160b4150169b440000, 0x17585580169b440000, 0x1b0a5590169b440000, 0x12e0a9b0169b440000, 0x128a6c08169b440000, 0x128a6a10169b440000, 0x1a4a6a80169b440000, 0x1ac142b0169b440000, 0x1ac011b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row413 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 137], checked_leaf (checkRow_sound (codes := [0x1699a850169b440000, 0xdd4450169b440000, 0x18c96540169b440000, 0x134a6540169b440000, 0x34a6508169b440000, 0x1ac862a0169b440000, 0x21b6a10169b440000, 0x1ad31580169b440000, 0x12915590169b440000, 0x18688db0169b440000, 0x210a5b0169b440000, 0x1b0b4c50169b440000, 0x12d20588169b440000, 0x166a02b0169b440000, 0x188b0550169b440000, 0x168d02b0169b440000, 0x171815b0169b440000, 0x16cc0c81169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row412 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 138], checked_leaf (checkRow_sound (codes := [0x126b0d40169b440000, 0x17492940169b440000, 0x2c94150169b440000, 0x145a2150169b440000, 0x18590428169b440000, 0x18494444169b440000, 0x160b4230169b440000, 0x146a8cb0169b440000, 0x16e0ac30169b440000, 0x1a88ad30169b440000, 0x250a1b0169b440000, 0x2c16284169b440000, 0x1a8b6230169b440000, 0x12894888169b440000, 0x128b5030169b440000, 0x26b5110169b440000, 0x1b594850169b440000, 0x1ac96044169b440000, 0x1ac96140169b440000, 0x1a912d50169b440000, 0x161c16b0169b440000, 0x16882405169b440000, 0x2ca2421169b440000, 0x10032d50169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row411 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 140], checked_leaf (checkRow_sound (codes := [0x162b6620169b440000, 0x1ad94c40169b440000, 0x2594c08169b440000, 0x1a595420169b440000, 0x2c95404169b440000, 0x194bac20169b440000, 0x2eb4c50169b440000, 0x18616530169b440000, 0x175c2150169b440000, 0x105a2188169b440000, 0x145c2230169b440000, 0x128a2284169b440000, 0x1b588d80169b440000, 0x1b0a8cb0169b440000, 0x170466b0169b440000, 0x1b0561b0169b440000, 0x1b0a62b0169b440000, 0x104b4888169b440000, 0x104b5084169b440000, 0x1a6b5180169b440000, 0x1acb4850169b440000, 0x1acb5030169b440000, 0x1b4a11b0169b440000, 0x17408eb0169b440000, 0x1448ad84169b440000, 0x1b40ad30169b440000, 0x14486d81169b440000, 0x1b414d50169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row410 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 145], checked_leaf (checkRow_sound (codes := [0x6eba050169b440000, 0x171ba050169b440000, 0x1a9b2c40169b440000, 0x2532c08169b440000, 0x1a896850169b440000, 0x174a6c40169b440000, 0x35a6c50169b440000, 0x145a2150169b440000, 0x130b2988169b440000, 0x10685594169b440000, 0x13505590169b440000, 0x250a1b0169b440000, 0x1a8b6150169b440000, 0x12886888169b440000, 0x26a6a10169b440000, 0x18cd6a80169b440000, 0x1a996850169b440000, 0x1ac86c40169b440000, 0x1b4142b0169b440000, 0x1b4215b0169b440000, 0x2ca2181169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row409 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 146], checked_leaf (checkRow_sound (codes := [0x1ac92940169b440000, 0x1a592940169b440000, 0x34b2908169b440000, 0x1ac911a0169b440000, 0x18492844169b440000, 0x134b6140169b440000, 0x185a2150169b440000, 0x181a2550169b440000, 0x160b6428169b440000, 0x181d2d50169b440000, 0x1a4aa1a0169b440000, 0x1b50a530169b440000, 0x1b0aa530169b440000, 0x1b0b6230169b440000, 0x2cb6284169b440000, 0x130b6028169b440000, 0x26b5404169b440000, 0x1a4b5420169b440000, 0x1acb0444169b440000, 0x1ac01530169b440000, 0x1ac216b0169b440000, 0x16cc2421169b440000, 0x16882405169b440000, 0x1b422d50169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row408 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 148], checked_leaf (checkRow_sound (codes := [0x1a4b0d40169b440000, 0x1a592940169b440000, 0x2c92908169b440000, 0x25b5110169b440000, 0x18595030169b440000, 0x1ad8ac20169b440000, 0x2442d30169b440000, 0x2eb0d50169b440000, 0x10580d88169b440000, 0x174a0ab0169b440000, 0x128aa990169b440000, 0x170561b0169b440000, 0x2052d30169b440000, 0x1a8b0ab0169b440000, 0x18582950169b440000, 0x1a4b5420169b440000, 0x2c95404169b440000, 0x2cd4d50169b440000, 0x1280a584169b440000, 0x1740ad30169b440000, 0x14488584169b440000, 0x2414d81169b440000, 0x10094d50169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row407 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 161], checked_leaf (checkRow_sound (codes := [0x759a830269b440000, 0x18dba030269b440000, 0x1a1b2520269b440000, 0x2c32504269b440000, 0x144860a4269b440000, 0x6617530269b440000, 0x17196c20269b440000, 0x10198534269b440000, 0x12830584269b440000, 0x174a4ca0269b440000, 0x13504d90269b440000, 0x2d12984269b440000, 0x2dd2930269b440000, 0x10896884269b440000, 0x3436504269b440000, 0x1a586520269b440000, 0x2197434269b440000, 0x2997530269b440000, 0x2992c04269b440000, 0x1ad10506269b440000, 0x128b2810a69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row406 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296, 162], checked_leaf (checkRow_sound (codes := [0x1a1b3520269b440000, 0x14c93520269b440000, 0x16193520269b440000, 0x2533504269b440000, 0x105330a4269b440000, 0x74b3520269b440000, 0xc82d30269b440000, 0x31d2d30269b440000, 0x14480ca4269b440000, 0x144364a4269b440000, 0x1a433520269b440000, 0x12e14d30269b440000, 0x2112d30269b440000, 0x2510ca4269b440000, 0x2d864a4269b440000, 0x108ba0a4269b440000, 0x21ba504269b440000, 0x1643a520269b440000, 0x16c064a4269b440000, 0x161024a4269b440000, 0x144364a4269b440000, 0x101944a4269b440000, 0x17402414a69b440000, 0x14416414a69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row405 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 296], checked_children (n := 0) [row406, row407, row408, row409, row410, row411, row412, row413, row414, row415] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row404 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 137], checked_leaf (checkRow_sound (codes := [0x1ad2e850189b440000, 0x145881b0389b440000, 0x1ae90940389b440000, 0xa9a830389b440000, 0x1a536140389b440000, 0x1e94d08189b440000, 0x19d90aa0189b440000, 0x3586204389b440000, 0x1402c652989b440000, 0x158060aa189b440000, 0x1460a316189b440000, 0x1488c542989b440000, 0x2d94942389b440000, 0x144c2342989b440000, 0x168b0950389b440000, 0x16c00950389b440000, 0x16c060a8189b440000, 0x128a6354189b440000, 0x290b316189b440000, 0x14434142389b440000, 0x2e00b56189b440000, 0x2d38216189b440000, 0x12ea4284389b440000, 0x2b80195189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row403 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 138], checked_leaf (checkRow_sound (codes := [0x160d3142989b440000, 0x15c12828189b440000, 0x15c11034189b440000, 0x158d6942189b440000, 0x168a1942189b440000, 0x16882942189b440000, 0x2d94b42189b440000, 0x15882846189b440000, 0x17521d42189b440000, 0x168b1950189b440000, 0x15ca2944489b440000, 0x1ad10328189b440000, 0x1a896b44189b440000, 0x1ac11334189b440000, 0x12d83544189b440000, 0x12d10234189b440000, 0x105a6a64489b440000, 0x16b10405189b440000, 0x2b94421189b440000, 0x2ba4442989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row402 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 145], checked_leaf (checkRow_sound (codes := [0x14eaf050189b440000, 0x1752f050189b440000, 0x2d8e850189b440000, 0x253604c189b440000, 0x1a536340189b440000, 0x2ca6308189b440000, 0x19c16054189b440000, 0x14eb5842189b440000, 0x2ea084e189b440000, 0x29a230a189b440000, 0x158d4d42189b440000, 0x1a1aa3a0189b440000, 0x2d35850189b440000, 0x1758084e189b440000, 0x2d94b42189b440000, 0x15ea0aa2189b440000, 0x19e06aa2189b440000, 0x2d10b0a189b440000, 0x170aa3a2189b440000, 0x14434342189b440000, 0x2d82b42189b440000, 0x1b3a4294189b440000, 0x2b94421189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row401 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 146], checked_leaf (checkRow_sound (codes := [0x1ad60e50189b440000, 0x1ae91940189b440000, 0xad5830489b440000, 0x144b014c189b440000, 0x1a528ba0489b440000, 0x128b0328189b440000, 0x19d911a0189b440000, 0x1a891844189b440000, 0x17074150189b440000, 0x148d0d42589b440000, 0x15c06828489b440000, 0x158b3542189b440000, 0x15c156a4489b440000, 0x16ea1950189b440000, 0x16c01950189b440000, 0x19d96044189b440000, 0x15c202a4489b440000, 0x1ad04328489b440000, 0x168c53a4489b440000, 0x169098a4489b440000, 0x144b7142189b440000, 0x1ad213a2189b440000, 0x2d81d42189b440000, 0x12d83144589b440000, 0x1ab302a4489b440000, 0x16b10105489b440000, 0x2b94121489b440000, 0x1a8b0264489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row400 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 148], checked_leaf (checkRow_sound (codes := [0xecd4850189b440000, 0x135459a0489b440000, 0x2c55830189b440000, 0x2c5282c189b440000, 0x19994d40489b440000, 0x1d92908189b440000, 0x3531304489b440000, 0x17085844489b440000, 0x141c1d42189b440000, 0x17407542189b440000, 0x1aca2b22189b440000, 0x17505d42189b440000, 0x14581506189b440000, 0x1aa81d30189b440000, 0x16805950489b440000, 0x19db0844489b440000, 0x15c014a4189b440000, 0x16830328489b440000, 0x1a8b13a4489b440000, 0x1a8b10a4189b440000, 0x141a0b42489b440000, 0x2d21306489b440000, 0x2d19522189b440000, 0x16e214a4489b440000, 0x17435064489b440000, 0x103950a4189b440000, 0x2ba2921489b440000, 0x2ba3440c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row399 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 161], checked_leaf (checkRow_sound (codes := [0x18dd5830289b440000, 0x18582950389b440000, 0xa9a830389b440000, 0x19c36520289b440000, 0x3586304289b440000, 0x1a890844389b440000, 0x148a4550389b440000, 0x14116306289b440000, 0x158ba522289b440000, 0x1460b506389b440000, 0x168219a2289b440000, 0x17080846389b440000, 0x17520d42389b440000, 0x14530506289b440000, 0x168d0ba4289b440000, 0x1ac163a4289b440000, 0x1a9160a4289b440000, 0x1ad20ba2289b440000, 0x2d84306289b440000, 0x2d23522289b440000, 0x128b02a4389b440000, 0x2b94580a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row398 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321, 168], checked_leaf (checkRow_sound (codes := [0x169d4850389b440000, 0x14cd4850389b440000, 0x1a5a5940489b440000, 0x1a9b0b40489b440000, 0x34a6908389b440000, 0x1ac851a0389b440000, 0x2c39304489b440000, 0x184a5844489b440000, 0x16086828389b440000, 0x148b10a4389b440000, 0x146a6942389b440000, 0x170b9506389b440000, 0x18ca2942389b440000, 0x14406846389b440000, 0x16e051a2389b440000, 0x16981506389b440000, 0x1acb0844389b440000, 0x161014a4389b440000, 0x17435064489b440000, 0x101950a4389b440000, 0x16882105389b440000, 0x2ca2121389b440000, 0x1ad82544389b440000, 0x2ca2c40b89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row397 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580, 321], checked_children (n := 0) [row398, row399, row400, row401, row402, row403, row404] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row396 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 580], checked_children (n := 1) [row397, row405, row416, row422, row423, row425, row430, row432] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row395 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 261, 131], checked_leaf (checkRow_sound (codes := [0x2d2a862431b440000, 0x14a9408c151b440000, 0xad22962291b440000, 0x1740882c451b440000, 0xaea0862231b440000, 0xa8d4862231b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row394 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 261], checked_children (n := 0) [row395] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row393 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273, 133], checked_leaf (checkRow_sound (codes := [0x1a952c60231b440000, 0x2e073b0231b440000, 0x156d0a60431b440000, 0x12a06d61431b440000, 0x2e8152c231b440000, 0x14aa2b82231b440000, 0x14ad408c231b440000, 0x16954070231b440000, 0x181aa262c31b440000, 0xae35302431b440000, 0x1740888c231b440000, 0x142a6a62431b440000, 0x115a0868431b440000, 0x16950064291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row392 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273, 137], checked_leaf (checkRow_sound (codes := [0x2aa0a90331b440000, 0x2e2b2b0331b440000, 0x16640ca1331b440000, 0x1742b280331b440000, 0x14295030331b440000, 0x18ab5082331b440000, 0x1514d0a331b440000, 0x115a0888331b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row391 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 273], checked_children (n := 0) [row392, row393] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row390 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 131], checked_leaf (checkRow_sound (codes := [0x160a7561431b440000, 0x1600a961431b440000, 0x102a6861431b440000, 0x151599a0491b440000, 0x1280a90d431b440000, 0x14554382131b440000, 0xa8a458c231b440000, 0x16844568431b440000, 0xf2b9580131b440000, 0x15518342131b440000, 0x19556b02131b440000, 0xee0ae42131b440000, 0x16958168491b440000, 0x142a5304491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row389 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 133], checked_leaf (checkRow_sound (codes := [0x17206661531b440000, 0x16a12961431b440000, 0x15685660431b440000, 0x14226061591b440000, 0x150a1ac431b440000, 0x14554322431b440000, 0xa8a454c431b440000, 0xd5142a4431b440000, 0x15518322231b440000, 0x3556b22231b440000, 0xd5014a4431b440000, 0x11504568431b440000, 0x19544570631b440000, 0x190b2a04431b440000, 0x16e283a4291b440000, 0x115191a1c31b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row388 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 137], checked_leaf (checkRow_sound (codes := [0x160a7581331b440000, 0x1600a981331b440000, 0x142860a1331b440000, 0x15159980591b440000, 0x1ac1a981331b440000, 0x1ac01111331b440000, 0x172066a1331b440000, 0x16a12981331b440000, 0x15685680331b440000, 0x142260a1391b440000, 0x2d12988331b440000, 0x14554422331b440000, 0x16844588331b440000, 0x15518222331b440000, 0x19556822331b440000, 0x11504588331b440000, 0x195445d0331b440000, 0x16958188391b440000, 0x16e28344591b440000, 0x1ad08111331b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row387 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 138], checked_leaf (checkRow_sound (codes := [0x160b8b811b1b440000, 0x1600ab81131b440000, 0x142903a1131b440000, 0x1280a88d131b440000, 0x1ac1ac61131b440000, 0x1ac01071131b440000, 0x16a12b21191b440000, 0x16a12b81131b440000, 0x1568b380131b440000, 0x150a58c131b440000, 0x2d12c68131b440000, 0x2d52b81131b440000, 0xa0a254c131b440000, 0x16842b88131b440000, 0x16a09ea2131b440000, 0x17201aa2131b440000, 0xf21ad42131b440000, 0x11502b88131b440000, 0x19542bd0131b440000, 0x154140b1931b440000, 0x1ad08071131b440000, 0x1d432a2131b440000, 0x2d81262131b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row386 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 140], checked_leaf (checkRow_sound (codes := [0xf2a8882991b440000, 0xed44581191b440000, 0x15630342991b440000, 0x1454408d191b440000, 0x2a54170191b440000, 0x2a58464191b440000, 0x1da8ca1191b440000, 0xc2b08a1191b440000, 0x142843a1191b440000, 0x142303a1191b440000, 0x2a9410d191b440000, 0x15d981a1191b440000, 0x1aaa2a2c191b440000, 0xc2b4888191b440000, 0xf542154191b440000, 0x19029d94191b440000, 0xee08e54191b440000, 0x14234388191b440000, 0x16aca304191b440000, 0x16850045991b440000, 0x2d50065191b440000, 0x1852d21191b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row385 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276, 145], checked_leaf (checkRow_sound (codes := [0x195a6b40431b440000, 0x172063a1191b440000, 0x15159d80191b440000, 0x165c81a1431b440000, 0x144b4168431b440000, 0x144b5064431b440000, 0x1b2a6b01431b440000, 0x15685380631b440000, 0x16a3a301191b440000, 0x142d01a1431b440000, 0x176b0161431b440000, 0x2d52961431b440000, 0x155cca02531b440000, 0xa0a454c431b440000, 0x1a854328431b440000, 0xf2b9520431b440000, 0x16c08344431b440000, 0x11504388531b440000, 0x16a80344431b440000, 0x16958388191b440000, 0x1b2a4344591b440000, 0x15ab90a4431b440000, 0x1a829a1431b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row384 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 276], checked_children (n := 0) [row385, row386, row387, row388, row389, row390] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row383 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 133], checked_leaf (checkRow_sound (codes := [0x19550d60191b440000, 0x156a0970451b440000, 0x156d0960451b440000, 0x102a48a1471b440000, 0x3528582171b440000, 0x16950064451b440000, 0x171aa220471b440000, 0x1aa34b02451b440000, 0x16c21084271b440000, 0x195a88701b1b440000, 0x19116504451b440000, 0x16c050a4271b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row382 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 145], checked_leaf (checkRow_sound (codes := [0x2aa0b90151b440000, 0x165c8b80151b440000, 0x16640ba1191b440000, 0x1742b380151b440000, 0x17406a81171b440000, 0x18ab5882151b440000, 0x16854a82171b440000, 0x181aa282971b440000, 0x151b00a4451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row381 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289, 148], checked_leaf (checkRow_sound (codes := [0x170c73a1191b440000, 0x142843a1191b440000, 0x15158d80471b440000, 0x2e01175191b440000, 0x17401405171b440000, 0x154063c2951b440000, 0x15687380151b440000, 0x142243a1491b440000, 0x2d52981171b440000, 0x14642c22171b440000, 0xf2b94201b1b440000, 0xd514584151b440000, 0x195443d01b1b440000, 0x190b2884151b440000, 0x16e28544471b440000, 0x142a5084471b440000, 0x2d81142171b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row380 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 289], checked_children (n := 0) [row381, row382, row383] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row379 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 131], checked_leaf (checkRow_sound (codes := [0x1a156560151b440000, 0x18dc2970251b440000, 0x1615b160451b440000, 0x315288c151b440000, 0x29a108e151b440000, 0x141a1076151b440000, 0x144b93a4451b440000, 0x185a4322251b440000, 0xc4b8844451b440000, 0x169583b0151b440000, 0x18546a04491b440000, 0x1ba055951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row378 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 133], checked_leaf (checkRow_sound (codes := [0xc536901451b440000, 0x14530861451b440000, 0x10526861451b440000, 0x1053480d451b440000, 0x25a558c151b440000, 0x181b53a4451b440000, 0x185443a2151b440000, 0xc4b6142951b440000, 0x12828564451b440000, 0x536045c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row377 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 145], checked_leaf (checkRow_sound (codes := [0x1615a3a0151b440000, 0x1615b380151b440000, 0x315282c451b440000, 0x144a8170151b440000, 0x141aa064451b440000, 0xc536881151b440000, 0x170323a1151b440000, 0x53608d151b440000, 0x28b0865451b440000, 0x25a518c551b440000, 0x185d6b44451b440000, 0x181b5384551b440000, 0x168443a4451b440000, 0x18b8846c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row376 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 146], checked_leaf (checkRow_sound (codes := [0xe9b8550151b440000, 0x161533a0151b440000, 0x29504ac151b440000, 0x1ca8530151b440000, 0x19aaca4451b440000, 0x14530381151b440000, 0x144303a1151b440000, 0x1053408d151b440000, 0x1a830071151b440000, 0x17090305151b440000, 0x185a1942151b440000, 0xc4b8284151b440000, 0xc4b6222951b440000, 0x169433b0151b440000, 0x18555084191b440000, 0x1b8295951b440000, 0x2834276151b440000, 0x15894206151b440000, 0x2836262151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row375 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 148], checked_leaf (checkRow_sound (codes := [0x18ab2b20451b440000, 0x2ea0b50151b440000, 0x14accd80451b440000, 0xad418c451b440000, 0x14540970451b440000, 0x3154464451b440000, 0x14550384151b440000, 0xc1b08a1451b440000, 0x141843a1451b440000, 0x141303a1451b440000, 0x141829a1451b440000, 0x14086b05451b440000, 0x2d2a98c451b440000, 0x186a9d84451b440000, 0x185a9d84151b440000, 0x1aab5822151b440000, 0xc5c4284451b440000, 0xc5b0a22c51b440000, 0x169423c4451b440000, 0x14529884451b440000, 0x1b02a5c51b440000, 0x158a4206451b440000, 0x14052d64451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row374 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 161], checked_leaf (checkRow_sound (codes := [0x1a156b20451b440000, 0x16158ba0451b440000, 0x342a864451b440000, 0x141aa084351b440000, 0x18534881351b440000, 0x16e30b01451b440000, 0x17020d11351b440000, 0x28b0885351b440000, 0xc5a5084551b440000, 0x145a10c6351b440000, 0x181b5584351b440000, 0x16958530351b440000, 0x12828584351b440000, 0x18546884291b440000, 0x2836142351b440000, 0x28b7046351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row373 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292, 162], checked_leaf (checkRow_sound (codes := [0x2142b34451b440000, 0xd5442c451b440000, 0x1842ad64451b440000, 0x141a8384451b440000, 0x14524381451b440000, 0x53818d451b440000, 0x1a824071451b440000, 0x17084305451b440000, 0xf406d44451b440000, 0xe902a84451b440000, 0x5b8a05c51b440000, 0x144b4a21c51b440000, 0x2834a62451b440000, 0x1408ad64451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row372 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 292], checked_children (n := 0) [row373, row374, row375, row376, row377, row378, row379] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row371 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 133], checked_leaf (checkRow_sound (codes := [0xadc5160491b440000, 0x11b5821491b440000, 0xb0aa92c491b440000, 0xad04168491b440000, 0x1aaa6a60191b440000, 0x14855304491b440000, 0xa834264491b440000, 0xa8215a4491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row370 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 161], checked_leaf (checkRow_sound (codes := [0x14234181391b440000, 0x1a9a4581391b440000, 0x1ae28564291b440000, 0xee28538291b440000, 0x15504384291b440000, 0x1aaa6b20291b440000, 0x14855084391b440000, 0xf50b014a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row369 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 164], checked_leaf (checkRow_sound (codes := [0x18ab4b80291b440000, 0x172a098c291b440000, 0x3540974291b440000, 0x1a942d64291b440000, 0xd543a4291b440000, 0xdac181291b440000, 0x1481488d291b440000, 0x14614b05291b440000, 0x16e14b21291b440000, 0x1ad29980291b440000, 0x1a9aab04291b440000, 0x2d29884291b440000, 0x1aa14d81a91b440000, 0x14142885a91b440000, 0x18554d64291b440000, 0xe8c6aa4291b440000, 0x1b542d64291b440000, 0x1b542d60a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row368 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304, 168], checked_leaf (checkRow_sound (codes := [0x171a31a8391b440000, 0x1a9542a4391b440000, 0x18d542a4391b440000, 0x1a9a82a4391b440000, 0x18da82a4391b440000, 0x1951aaa4391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row367 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 304], checked_children (n := 0) [row368, row369, row370, row371] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row366 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 133], checked_leaf (checkRow_sound (codes := [0x2d34382151b440000, 0x1405488e151b440000, 0x1a818876151b440000, 0x16808876151b440000, 0x1a808b16151b440000, 0x1602c582951b440000, 0x1540088e951b440000, 0x1aac0316151b440000, 0x16046b82951b440000, 0x11d7322551b440000, 0xea80434151b440000, 0x16c06870151b440000, 0x1ac08c74151b440000, 0x16c08b14151b440000, 0x102a6d64451b440000, 0x2a80435951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row365 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 145], checked_leaf (checkRow_sound (codes := [0x2d39982551b440000, 0x14852c2c551b440000, 0xe913094151b440000, 0x1a846b84551b440000, 0x1a90a394151b440000, 0x1ac06b30551b440000, 0x1a90a384551b440000, 0x15d842d4151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row364 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 148], checked_leaf (checkRow_sound (codes := [0x145a1c22151b440000, 0x1501442e151b440000, 0xe818532951b440000, 0x1aa15d22151b440000, 0x16a01886151b440000, 0x14295c22951b440000, 0x16b9d22151b440000, 0xee0ae22151b440000, 0xea02c84151b440000, 0x1a884394151b440000, 0x12859994151b440000, 0x16851884151b440000, 0x145b0330151b440000, 0x142363a4451b440000, 0x142a5884451b440000, 0x2a02195951b440000, 0x2d01176151b440000, 0x15d01406151b440000, 0x1d431a2151b440000, 0x2d81162151b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row363 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 161], checked_leaf (checkRow_sound (codes := [0x3522982351b440000, 0xe90a884551b440000, 0x1a846d84351b440000, 0x1a90a194351b440000, 0x12854d84351b440000, 0x1ac08e34351b440000, 0x1690a084351b440000, 0x2d404a6351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row362 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 164], checked_leaf (checkRow_sound (codes := [0x14116c22251b440000, 0x2916b22251b440000, 0x1a915d22251b440000, 0x16901886251b440000, 0xeb9d22251b440000, 0xe913522a51b440000, 0xe902c84251b440000, 0x181b2334251b440000, 0x10536b84251b440000, 0x144a5884251b440000, 0x281a985a51b440000, 0x2e02931a51b440000, 0x14520d62251b440000, 0x1d82922251b440000, 0x2d02566251b440000, 0x3522962251b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row361 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321, 176], checked_leaf (checkRow_sound (codes := [0x17604b94451b440000, 0x142a6b84451b440000, 0x14859994451b440000, 0x14855884451b440000, 0x17108d81c51b440000, 0x1ae21564451b440000, 0xee21538451b440000, 0x2e21174451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row360 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 321], checked_children (n := 0) [row361, row362, row363, row364, row365, row366] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row359 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 131], checked_leaf (checkRow_sound (codes := [0x1690ab22451b440000, 0x16c2042c251b440000, 0x16c20384251b440000, 0x16914b82251b440000, 0x128a442c251b440000, 0x168a4170251b440000, 0x170a4464251b440000, 0x1a1a4394251b440000, 0x17504322251b440000, 0x146a4322251b440000, 0xf0ab016151b440000, 0x16c043a4251b440000, 0x141b0170251b440000, 0x1a9a43b0251b440000, 0x160a4384251b440000, 0x141b0811a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row358 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 133], checked_leaf (checkRow_sound (codes := [0x1aa86560151b440000, 0x17505170451b440000, 0x30aa970151b440000, 0x17685160451b440000, 0x2605434551b440000, 0x350a12c451b440000, 0x1690ab82151b440000, 0x16c2044c151b440000, 0x1ad20468151b440000, 0x14d80264451b440000, 0x1ad503a4451b440000, 0x16914b42451b440000, 0x128a444c151b440000, 0xe9142a4451b440000, 0x16e04342151b440000, 0x146a4342151b440000, 0xc1b5006c51b440000, 0x12d04168451b440000, 0x175443b0151b440000, 0x188b2a04451b440000, 0x12834264451b440000, 0x12835005c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row357 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 145], checked_leaf (checkRow_sound (codes := [0x1ad85380151b440000, 0x17505390151b440000, 0x17685380151b440000, 0x26051b4451b440000, 0x350a18c151b440000, 0x2d0a170151b440000, 0x14408d64451b440000, 0x16909982551b440000, 0x16c2014c451b440000, 0x1ad20328451b440000, 0x16c20344451b440000, 0x175583a4451b440000, 0x171a9c02151b440000, 0x128a414c451b440000, 0x168a4350151b440000, 0x1a1a4354451b440000, 0xe1142a4451b440000, 0x12d04388151b440000, 0x14d802a4451b440000, 0x141b0350151b440000, 0x160a4344451b440000, 0x19915006c51b440000, 0x15c14805451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row356 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 146], checked_leaf (checkRow_sound (codes := [0x1aa32b20451b440000, 0x1ae0ab30151b440000, 0x1722cd80451b440000, 0x260a1b4151b440000, 0x350898c451b440000, 0x2d08970451b440000, 0x3508c64451b440000, 0x1440ab84151b440000, 0x16c0214c151b440000, 0x1ad02328151b440000, 0x16c01c44151b440000, 0x1ad41d84451b440000, 0x172b5902151b440000, 0x146a1942151b440000, 0xc5b8046151b440000, 0xc1b5086c51b440000, 0x17520b88451b440000, 0x16e21d44451b440000, 0x14855884451b440000, 0x185a2950151b440000, 0x1a9a1d50151b440000, 0x160a1c44151b440000, 0x141b0051951b440000, 0x19150a6451b440000, 0x1a834071151b440000, 0x15c14085151b440000, 0x2c15066c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row355 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 148], checked_leaf (checkRow_sound (codes := [0xe8aa990151b440000, 0x17054bb0151b440000, 0x1742b380151b440000, 0x20ca1b4151b440000, 0x2850d8c151b440000, 0x1852d30151b440000, 0x1d86aa4451b440000, 0x1052254c151b440000, 0x14522b50151b440000, 0x1a521c54151b440000, 0xe8a1584151b440000, 0x17021d42151b440000, 0x12d80e42951b440000, 0xc5c0856151b440000, 0xf0a80a6151b440000, 0x12822b88151b440000, 0x16a233b0151b440000, 0x18595084151b440000, 0x16d83330151b440000, 0x171a13a4451b440000, 0x1ad21d44451b440000, 0x141a80a5c51b440000, 0x29a8066551b440000, 0x18aa0a6151b440000, 0x1da40a5451b440000, 0x158b0054c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row354 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 161], checked_leaf (checkRow_sound (codes := [0x1aa86b20451b440000, 0x17504b90251b440000, 0x17684b80251b440000, 0x26061b4251b440000, 0x350a164451b440000, 0x14408d84351b440000, 0x16915982251b440000, 0x14d80384251b440000, 0x16c20444351b440000, 0x1ad50584351b440000, 0x16906c42351b440000, 0x170a4344451b440000, 0x1a1a4454351b440000, 0xe914584251b440000, 0x16c04544351b440000, 0x17544530351b440000, 0x188b2884251b440000, 0x1a9a4550351b440000, 0x12834384251b440000, 0x160a4444351b440000, 0x158b6006251b440000, 0x15896014a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row353 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 162], checked_leaf (checkRow_sound (codes := [0x1ac32b20251b440000, 0x30b4b30251b440000, 0x17438b80251b440000, 0x351098c251b440000, 0x2d10970251b440000, 0x3510c64251b440000, 0x14406b84251b440000, 0x6c02c2c251b440000, 0x18d02b84251b440000, 0x16901d84251b440000, 0x1ad81d84251b440000, 0x171b5902251b440000, 0xf0b8036251b440000, 0xf1140a6251b440000, 0x12822b84251b440000, 0x17521d30251b440000, 0x188b5084451b440000, 0x21b0035a51b440000, 0x12834085a51b440000, 0x2d34066251b440000, 0x19160a6251b440000, 0x170b4066251b440000, 0x15894094a51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row352 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 164], checked_leaf (checkRow_sound (codes := [0x52a334451b440000, 0x550b34451b440000, 0x282a334451b440000, 0x18554c2c451b440000, 0x185b0a64451b440000, 0x14046b84451b440000, 0x1452214c451b440000, 0x18522b44451b440000, 0x18d21c54451b440000, 0xc8a14a4451b440000, 0x14035954451b440000, 0xe846d84451b440000, 0xc80a5c4451b440000, 0x17581d44451b440000, 0x141a13a4451b440000, 0x14521c44451b440000, 0x14510845c51b440000, 0x141a80a5c51b440000, 0x35b0065451b440000, 0x158a4085451b440000, 0x28aa066c51b440000, 0x170a8074c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row351 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 176], checked_leaf (checkRow_sound (codes := [0x19534b80451b440000, 0x1812ab94451b440000, 0x1855498c451b440000, 0x1b054974451b440000, 0x18554d64451b440000, 0x2846ba4451b440000, 0x16820b88451b440000, 0x1a821384451b440000, 0x16ac2b84451b440000, 0x42b5884451b440000, 0xea0b54451b440000, 0x18d21394451b440000, 0x141a1384451b440000, 0x14521d44451b440000, 0x14540885c51b440000, 0x141a8085c51b440000, 0x1a90ad64451b440000, 0xcdc85c4451b440000, 0x1a8a0865451b440000, 0xe8a40a5451b440000, 0x170a8066c51b440000, 0x186a8074c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row350 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 193], checked_leaf (checkRow_sound (codes := [0x4464454551b440000, 0x18637142551b440000, 0xe8a6028551b440000, 0x8d5306551b440000, 0x142a5982551b440000, 0x3059c06d51b440000, 0x4541c22551b440000, 0x14114c42551b440000, 0x1a914b42551b440000, 0x2915322551b440000, 0x17505942551b440000, 0xe901086551b440000, 0x104a5954551b440000, 0x12805954551b440000, 0xec10d44551b440000, 0xe901484551b440000, 0x1a884328551b440000, 0x18586344551b440000, 0x1a895384551b440000, 0x188b1084551b440000, 0x12918b42d51b440000, 0x1a105382d51b440000, 0x2521306d51b440000, 0x2511942d51b440000, 0x1651a144551b440000, 0x12821584551b440000, 0x13521564551b440000, 0x199a1584551b440000, 0x158a2105551b440000, 0x1ca2121551b440000, 0x144a1464551b440000, 0x1d82540d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row349 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324, 194], checked_leaf (checkRow_sound (codes := [0x1610214c551b440000, 0x1a902328551b440000, 0x14c01384551b440000, 0x16101c44551b440000, 0x1aa81d84551b440000, 0x1282214c551b440000, 0x16820b50551b440000, 0x17022344551b440000, 0x1a121c54551b440000, 0xe901584551b440000, 0x17021942551b440000, 0x14621942551b440000, 0xc5c4046551b440000, 0xf1080a6551b440000, 0x12820b88551b440000, 0x16021d44551b440000, 0x17221d30551b440000, 0x10a01d84551b440000, 0x14180b50551b440000, 0x1a921d50551b440000, 0x12821384551b440000, 0x16021c44551b440000, 0x14184051d51b440000, 0x12828085d51b440000, 0x2d28066551b440000, 0x190a0a6551b440000, 0x1a824071551b440000, 0x15c04085551b440000, 0x158b0046551b440000, 0x15890054d51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row348 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584, 324], checked_children (n := 0) [row349, row350, row351, row352, row353, row354, row355, row356, row357, row358, row359] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row347 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 584], checked_children (n := 1) [row348, row360, row367, row372, row380, row384, row391, row394] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row346 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 515], checked_children (n := 0) [] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row345 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545, 259], checked_leaf (checkRow_sound (codes := [0x66d0a70b0445b440000, 0x1b2c471a0469b440006, 0x2da956870151b440001, 0x5311b31a0271b440006, 0x26d0a70b0151b440000, 0x1d6952030569b440000, 0x1b15d6120271b440001, 0x1b3585520469b440000, 0x6b9594190265b440000, 0x6b6035090169b440000, 0x5d9506c10265b440000, 0x534147510469b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row344 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545, 265], checked_leaf (checkRow_sound (codes := [0x596280e08565b440000, 0x46d636e10445b440000, 0x1b2c47180569b440006, 0x541446610565b440000, 0x537431140475b440000, 0x5311b3140571b440006, 0x26d0a7030551b440000, 0x1d69520b0169b440000, 0x4d6510a84569b440000, 0x55728a120395b440000, 0x4da454181565b440000, 0x2b62da120351b440000, 0x432054901571b440000, 0x522147410569b440000, 0x59642b0043a9b440000, 0x2d55844b0345b440000, 0x65a2b51103a5b440000, 0x596580a04569b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row343 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 545], checked_children (n := 0) [row344, row345] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row342 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 259], checked_leaf (checkRow_sound (codes := [0x1db592870149b440001, 0x5da1a2474149b440001, 0x4d29a24ac149b440001, 0x4b2993560149b440006, 0x6b6cc6460149b440000, 0x5da992870149b440000, 0x6b683240c149b440000, 0x6b61d6380149b440001, 0x66e0a6890149b440000, 0x6b6982b90149b440000, 0x6ba99408c149b440000, 0x6b81b0470149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row341 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 265], checked_leaf (checkRow_sound (codes := [0x6ba580830349b440000, 0x2da1a9d10445b440001, 0x637194a10355b440000, 0x537430a60455b440000, 0x5921b7420349b440006, 0x6b74a6420349b440000, 0x555637090345b440000, 0x4bad80c04349b440000, 0x5532b0ca0345b440000, 0x575cd4190149b440000, 0x6b65d0c20349b440000, 0x69a4340a4349b440000, 0x6b81b0430349b440000, 0x4b6694a80345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row340 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 266], checked_leaf (checkRow_sound (codes := [0x6ba580170149b440000, 0x2d6842b90145b440001, 0x63a996b10149b440000, 0x682c9690c149b440000, 0x537431380155b440000, 0x6595a1d90145b440000, 0x64d0b20b0145b440000, 0x6556a1990155b440000, 0x63aa06570155b440000, 0x557292160155b440000, 0x4542a2570145b440000, 0x5975119b0149b440000, 0x596682c2c149b440000, 0x6826b110c155b440000, 0x6bad81310145b440000, 0x637115390155b440000, 0x4b6695460145b440000, 0x5928ba441945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row339 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 289], checked_leaf (checkRow_sound (codes := [0x1c2586d30349b440001, 0x1d6992910349b440001, 0x53ac30a80355b440000, 0x5c25332a4351b440000, 0x1b2537180349b440006, 0x1d69901b0349b440000, 0x1d6406d30349b440000, 0x6b3182c34349b440000, 0x6556a0990355b440000, 0x696510ca4349b440000, 0x693506d30349b440000, 0x4ba6a6c20349b440000, 0x69a422a04355b440000, 0x1b6632a20351b440000, 0x1d6622d30349b440000, 0x6b6522204351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row338 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546, 521], checked_leaf (checkRow_sound (codes := [0x176ba580830349b440000, 0x172da1a9d10445b4400c1, 0xb637194a10355b440020, 0xb537430a60455b440020, 0x175921b7420349b4400e6, 0x176b74a6420349b440000, 0x17555637090345b4400c0, 0x174bad80c04349b440000, 0x135532b0ca0345b440020, 0x1ad75cd4190149b440000, 0x176b65d0c20349b440000, 0x1369a4340a4349b440000, 0x176b81b0430349b440020, 0xb4b6694a80345b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row337 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 546], checked_children (n := 0) [row338, row339, row340, row341, row342] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row336 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 259], checked_leaf (checkRow_sound (codes := [0x592533560245b440006, 0x6b6598c60245b440001, 0x5da532870245b440001, 0x6bad10c0c245b440000, 0x1db592870245b440000, 0x5da890c74245b440000, 0x4d2894cac245b440000, 0x6b7590b80245b440000, 0x66e0b4190245b440000, 0x6b60b4b90245b440000, 0x4ba51488c245b440000, 0x6bac00c70245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row335 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 265], checked_leaf (checkRow_sound (codes := [0x6b7406408345b440000, 0x6b643a540345b440006, 0x6ba6a6440345b440001, 0x1d7614450345b440000, 0x557458d10345b440000, 0x2c2c98a94345b440000, 0x1d6890550345b440000, 0x6b7590c40345b440000, 0x2dad10ab0345b440000, 0x1ba416a10345b440000, 0x4d64a0d81345b440000, 0x59a8b2101345b440000, 0x4b6094c01345b440000, 0x6bac00c50345b440000, 0x15b5110b0345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row334 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 266], checked_leaf (checkRow_sound (codes := [0x69a4158a8145b440000, 0x59259ab40145b440006, 0x6b6696340145b440001, 0x69a41684c145b440000, 0x65ac56870145b440000, 0x2b74b1380145b440000, 0x6b7591c40145b440000, 0x66f592850145b440000, 0x559e950b0145b440000, 0x556415070145b440000, 0x4ba8b1c01145b440000, 0x6964a2c61145b440000, 0x59aca040d145b440000, 0x4ba51444c145b440000, 0x557581481945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row333 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 268], checked_leaf (checkRow_sound (codes := [0x1d6882b50445b440000, 0x2d68c53b0445b440000, 0x2d68854ac445b440000, 0x2dad05570445b440000, 0x179d150b0445b440000, 0x5968c5d50445b440000, 0x66e882950445b440000, 0x692885d54445b440000, 0x659d08db0445b440000, 0x557508170445b440000, 0x582d04571445b440000, 0x4a2d02971445b440000, 0x5928a6861445b440000, 0x4b4500d8d445b440000, 0x54284650e445b440000, 0x1970b93c2445b440000, 0x2d45853a2445b440000, 0x2758b2942445b440000, 0x1da8b9570445b440000, 0x2b4518151c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row332 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 289], checked_leaf (checkRow_sound (codes := [0x4b2e14888345b440000, 0x6b643ac40345b440006, 0x2c2d2a510345b440000, 0x2bacb0a80345b440000, 0x2b2da0a10345b440000, 0x5360dac50345b440006, 0x1c36b2ab0345b440000, 0x6b7590c40345b440000, 0x6b60b4c50345b440000, 0x556415030345b440000, 0x4ba8b0c01345b440000, 0x4b7094881345b440000, 0x15ad810b0345b440000, 0x1575110b0345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row331 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548, 290], checked_leaf (checkRow_sound (codes := [0x1c2ca5988455b440001, 0x6ba636340445b440001, 0x642a36c0c445b440000, 0x2c35d5564451b440000, 0x2c29d5384455b440000, 0x6b6e86340445b440000, 0x5da88654c445b440000, 0x275d050a4451b440000, 0x66c4b4842445b440000, 0x5430a5066c51b440000, 0x579894881445b440000, 0x6a28b088d445b440000, 0x271d20544451b440000, 0x2a20a6845c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row330 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 548], checked_children (n := 0) [row331, row332, row333, row334, row335, row336] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row329 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 259], checked_leaf (checkRow_sound (codes := [0x670537090265b440000, 0x66ad330b0265b440000, 0x16a6a6420275b440001, 0x26ad350d0465b440000, 0x270537090169b440000, 0x17a98a420569b440000, 0x16a6b0c20275b440001, 0x17ac2a420569b440000, 0x6710b4190265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row328 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 289], checked_leaf (checkRow_sound (codes := [0x27ac148b0265b440000, 0x46b1b7410265b440000, 0x57aa37410265b440000, 0x57ac50d80265b440000, 0x57ac40d10265b440000, 0x26b538590265b440000, 0x1686b84b0265b440000, 0x1790b2eb0265b440000, 0x2762c6d80265b440001, 0x26b4b4d80265b440000, 0x275416830265b440000, 0x2756b0d80265b440000, 0x279614d90265b440000, 0x271514d10265b440000, 0x573550d80265b440000, 0x1795828b0265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row327 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 290], checked_leaf (checkRow_sound (codes := [0x67a536830269b440000, 0x6741c0d90269b440000, 0x6774a5510265b440000, 0x57a585580265b440000, 0x5729810a4271b440000, 0x174dc0d90269b440000, 0x57a532520269b440000, 0x472506884269b440000, 0x570e96520269b440001, 0x670534430269b440000, 0x67a506c84269b440000, 0x57a532520269b440000, 0x176522c30269b440000, 0x57a112c04269b440000, 0x1729d0434269b440000, 0x57ac20484269b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row326 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 292], checked_leaf (checkRow_sound (codes := [0x472836888265b440000, 0x6769d4450265b440000, 0x5725c6c40265b440001, 0x27a435580265b440000, 0x27a585580265b440000, 0x272d05510265b440000, 0x1735b8450265b440000, 0x570587454265b440000, 0x27b5850b0265b440000, 0x17a8950b0265b440000, 0x57ac86c40265b440000, 0x6705a0c50265b440000, 0x642e88db0265b440000, 0x55a8881b0265b440000, 0x474586c01265b440000, 0x5784b0881265b440000, 0x15ac086b0265b440000, 0x276502950265b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row325 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552, 515], checked_leaf (checkRow_sound (codes := [0x15670537090265b440160, 0x1a66ad330b0265b440160, 0x1716a6a6420275b440041, 0x726ad350d0465b4400e0, 0x1aa70537090169b4400c0, 0x1717a98a420569b440040, 0x1716a6b0c20275b440041, 0x1717ac2a420569b440040, 0x1ae710b4190265b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row324 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 552], checked_children (n := 0) [row325, row326, row327, row328, row329] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row323 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 259], checked_leaf (checkRow_sound (codes := [0x2da8c6870445b440000, 0x2d56a5d02445b440000, 0x6b75a8862445b440000, 0x2d15a6862445b440000, 0x6b05a880e445b440000, 0x5db546870445b440000, 0x1da8d18b4445b440000, 0x2b3296960445b440000, 0x5da844570445b440000, 0x6b30b110c445b440000, 0x2d05a6862445b440000, 0x6b05a880e445b440000, 0x2d04a5d14445b440000, 0x2d02969ac445b440000, 0x6b85a8870445b440000, 0x2b2a80174445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row322 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 265], checked_leaf (checkRow_sound (codes := [0x2d6a04590345b440001, 0x4515874a0345b440006, 0x2b7588e10345b440001, 0x2c15a6c10345b440000, 0x2ba2b0d80345b440000, 0x2c3591194345b440001, 0x5db546890345b440000, 0x1970b30b0345b440000, 0x2b3296980345b440000, 0x4d68444b0345b440000, 0x2dad421b0345b440000, 0x1b7682a10345b440000, 0x2c25a6c10345b440000, 0x2d2dd88b0345b440000, 0x2c24b51b0345b440001, 0x6585a6e90345b440006, 0x6945888b0345b440000, 0x2962a01b0345b440000, 0x2b6580d10345b440000, 0x6b7591180345b440000, 0x1db442db0345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row321 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 266], checked_leaf (checkRow_sound (codes := [0x2db0b4390145b440000, 0x45159a3a0145b440006, 0x66ee8ad10145b440000, 0x6a268ac0c145b440000, 0x2da2b0474145b440000, 0x59a5913a0145b440000, 0x6a2c8ac0c145b440000, 0x279d83510145b440000, 0x6bad81310145b440000, 0x2d458e0b0145b440000, 0x2d0296d8c145b440000, 0x69750a3b0145b440000, 0x2b6583070145b440000, 0x4da581474145b440000, 0x594612c41945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row320 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 268], checked_leaf (checkRow_sound (codes := [0x2b6a3ab80445b440006, 0x196a033b0445b440000, 0x2d6a18bb0445b440000, 0x2d2a14d8c445b440000, 0x2dad40d70445b440000, 0x179d428b0445b440000, 0x2c2c32b14445b440000, 0x6a2c54c0c445b440000, 0x2c3598c74445b440000, 0x2c2d88c74445b440001, 0x2c3588b94445b440001, 0x2a2a10c0ec45b440000, 0x1b7642382c45b440000, 0x2d42b0ba2445b440000, 0x275856522445b440000, 0x1dae42474445b440000, 0x290542035c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row319 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 273], checked_leaf (checkRow_sound (codes := [0x4daac6b02445b440000, 0x2d16858a2c45b440000, 0x2c15a6b10445b440000, 0x6a25a8c0c445b440000, 0x2b7218d62445b440000, 0x2a2ab6162445b440000, 0x5db546b02445b440000, 0x1d82d58a2445b440000, 0x5db545d02445b440000, 0x6a34a110e445b440000, 0x2b7642962445b440000, 0x2c25a6b10445b440000, 0x6a25a8c0c445b440000, 0x279ca0c14445b440000, 0x6bad91160445b440000, 0x2d45858b0445b440000, 0x2d42b21ac445b440000, 0x1c3656474445b440000, 0x2b4510d62445b440000, 0x6a28b1162445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row318 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 289], checked_leaf (checkRow_sound (codes := [0x5d62c6c10345b440000, 0x5554874a0345b440006, 0x2c15a6510345b440000, 0x6b2eb1180345b440000, 0x2b2ab4110345b440000, 0x5db444594345b440000, 0x1da0d44b0345b440000, 0x5db544590345b440000, 0x1d751a2b0345b440000, 0x2da5060b0345b440000, 0x6bad81110345b440000, 0x6bad91180345b440000, 0x2d45860b0345b440000, 0x1c3652db0345b440000, 0x4d2cc1194345b440000, 0x6b2ca1110345b440000, 0x1db0565b0345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row317 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 290], checked_leaf (checkRow_sound (codes := [0x2dae34390245b440001, 0x66f586e10245b440000, 0x6a2586c0c245b440000, 0x59a590ba0245b440000, 0x6bacb4b10245b440000, 0x5db534390245b440000, 0x5d3094b94245b440000, 0x4d68223b0245b440000, 0x6b30b088c245b440000, 0x1b7682870245b440000, 0x6a25a640c245b440000, 0x6bad80b10245b440000, 0x6bad90b80245b440000, 0x6945843b0245b440000, 0x575cd4030245b440000, 0x4da580c74245b440000, 0x6b2ca0b10245b440000, 0x594612c21a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row316 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 292], checked_leaf (checkRow_sound (codes := [0x452c3a3a0245b440006, 0x26ecb8d10245b440000, 0x2c2d36310245b440000, 0x2a2cb8c0c245b440000, 0x2ba586c60245b440000, 0x2b3594b80245b440000, 0x2b2da0b10245b440000, 0x1da6ac4b0245b440000, 0x2b34b4b80245b440000, 0x2b359488c245b440000, 0x2dad10d70245b440000, 0x1c36b2bb0245b440000, 0x2d04b4d8c245b440000, 0x1c3696bb0245b440000, 0x296500bb0245b440000, 0x275ca0530245b440000, 0x1da616d70245b440000, 0x296096c21a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row315 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 296], checked_leaf (checkRow_sound (codes := [0x6711bac10345b440000, 0x26b53ac10345b440000, 0x272e50ca0345b440001, 0x279486d80345b440000, 0x573588d80345b440000, 0x2715a0d10345b440000, 0x577238590345b440000, 0x1706b84b0345b440000, 0x279594d80345b440000, 0x27b0b08b0345b440000, 0x17aa128b0345b440000, 0x27ac06d10345b440000, 0x57ac08d10345b440000, 0x57ac88d80345b440000, 0x178296eb0345b440000, 0x5766a0230345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row314 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 522], checked_leaf (checkRow_sound (codes := [0x112db0b4390145b440160, 0x1745159a3a0145b4400e6, 0xb66ee8ad10145b440020, 0xb6a268ac0c145b440020, 0x132da2b0474145b4400c0, 0xb59a5913a0145b440020, 0xb6a2c8ac0c145b440020, 0x17279d83510145b440000, 0x176bad81310145b440000, 0xb2d458e0b0145b4400c0, 0x72d0296d8c145b440100, 0xb69750a3b0145b440020, 0x172b6583070145b440000, 0xb4da581474145b4400c0, 0x1ad94612c41945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row313 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577, 524], checked_leaf (checkRow_sound (codes := [0x72b6a3ab80445b4400e6, 0x19196a033b0445b4400c0, 0x1a2d6a18bb0445b4400c0, 0x72d2a14d8c445b4400e0, 0x1aadad40d70445b4400c0, 0xb179d428b0445b440000, 0xb2c2c32b14445b4400c0, 0xb6a2c54c0c445b440020, 0x152c3598c74445b440160, 0x72c2d88c74445b440101, 0x72c3588b94445b4400e1, 0x172a2a10c0ec45b440040, 0xb1b7642382c45b440000, 0x72d42b0ba2445b4400e0, 0x1aa75856522445b440000, 0x151dae42474445b4400c0, 0x17290542035c45b440040]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row312 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 577], checked_children (n := 0) [row313, row314, row315, row316, row317, row318, row319, row320, row321, row322, row323] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row311 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 259], checked_leaf (checkRow_sound (codes := [0x1d8592870149b440001, 0x4da9b0570149b440001, 0x6b61d6460149b440001, 0x4c29b9cb0149b440006, 0x6b291640c149b440000, 0x6b61d6380149b440001, 0x6b74a6380149b440000, 0x66e0a6890149b440000, 0x69a812bb0149b440000, 0x6b6034390149b440000, 0x5da1b5c10149b440001, 0x6b619408c149b440000, 0x6829bac70149b440006, 0x6b652208c149b440000, 0x6b41b0470149b440000, 0x6b4586c70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row310 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 265], checked_leaf (checkRow_sound (codes := [0x1d8592830349b440001, 0x5dae31510345b440000, 0x6b61d6420349b440001, 0x541433510345b440000, 0x6bacb0c20349b440000, 0x2c3590c54345b440001, 0x5c2535410345b440000, 0x1b2d34030349b440000, 0x575c300a4449b440000, 0x5d7522990349b440000, 0x6b41b0430349b440000, 0x6b4586c30349b440000, 0x656686d10345b440000, 0x6b7590c40345b440000, 0x596580864549b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row309 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 266], checked_leaf (checkRow_sound (codes := [0x46f588d10159b440000, 0x6b758b310145b440000, 0x4515d23a0145b440001, 0x6a25b210c149b440000, 0x6bacb2160149b440000, 0x579d922a0145b440000, 0x6bb5a1990149b440000, 0x553295d80145b440000, 0x44f0b30b0145b440000, 0x4768194b0145b440000, 0x575e12830149b440000, 0x575e82850145b440000, 0x6a2cb210c149b440000, 0x6bad94170149b440000, 0x6ba4b4270145b440000, 0x5d85ac890149b440000, 0x6b358018c149b440000, 0x5381bab90149b440001, 0x6b6580170149b440000, 0x6b7592260145b440000, 0x534506481949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row308 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 268], checked_leaf (checkRow_sound (codes := [0x6b66b1c20149b440001, 0x6b74b1c20149b440000, 0x66e0b4430149b440000, 0x6ba0a1c30149b440000, 0x175d10530149b440000, 0x597580464149b440000, 0x5d768e830149b440000, 0x6b64a042c149b440000, 0x1b2da0170149b440000, 0x6bac80384149b440000, 0x192e96b20149b440000, 0x5d84b2c2c149b440000, 0x1da896b30149b440000, 0x6b4596330149b440000, 0x6398969b0149b440000, 0x5965803a4149b440000, 0x59aca2005949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row307 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 273], checked_leaf (checkRow_sound (codes := [0x4b7531e10149b440000, 0x6b7531e10149b440000, 0x1c2cb1d10149b440000, 0x6a25b0c0c149b440000, 0x6bacb0c60149b440000, 0x179cb4510149b440000, 0x6bb5a0b90149b440000, 0x1b3586b80149b440000, 0x696810bb0149b440000, 0x1968843b0149b440000, 0x575e12830149b440000, 0x1c29b2b10149b440000, 0x6a2cb0c0c149b440000, 0x1b2d34070149b440000, 0x1b6636460149b440000, 0x4d45318b0149b440000, 0x6b358088c149b440000, 0x1da894d70149b440000, 0x6b6580870149b440000, 0x1b2cb4070149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row306 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 274], checked_leaf (checkRow_sound (codes := [0x66c5b8190149b440000, 0x16e5d21a0149b440001, 0x5415ba310145b440000, 0x6414b250c145b440000, 0x45a296560145b440000, 0x579d82a10145b440000, 0x63a915d90149b440000, 0x64e2144b0145b440000, 0x67a815590145b440000, 0x656215cb0145b440000, 0x621eb0db0149b440000, 0x5c25aa310145b440000, 0x6425b2c0c145b440000, 0x55ad80570145b440000, 0x43a436b80149b440000, 0x6785a2990149b440000, 0x65aa823b0145b440000, 0x621cd4db0149b440000, 0x65a594570145b440000, 0x67ae942b0145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row305 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 289], checked_leaf (checkRow_sound (codes := [0x1d8590530349b440001, 0x5dae32b10245b440000, 0x541433510345b440000, 0x579d90ca0245b440000, 0x6b7422404349b440000, 0x56e19ac20549b440001, 0x16e6a61a0449b440000, 0x476818cb0245b440000, 0x6b6034430349b440000, 0x579ca0884449b440000, 0x5c2536310245b440000, 0x575c30084549b440000, 0x53ac30d80349b440000, 0x5d8534890349b440000, 0x4b2d84084349b440000, 0x6b7590c60245b440000, 0x576c30084255b440000, 0x5965808a4349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row304 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 290], checked_leaf (checkRow_sound (codes := [0x1da816322449b440001, 0x69a9a2b22449b440000, 0x641536c0c445b440000, 0x582ea03c6449b440000, 0x542aa6b82445b440000, 0x63a935d02449b440000, 0x66c586822449b440000, 0x276cc50a2445b440001, 0x6a30b0866449b440000, 0x622136c0c449b440000, 0x575c20584449b440000, 0x53ac26b80449b440000, 0x6901a2b34449b440000, 0x6758a6584449b440000, 0x6b7586260445b440000, 0x6b6c20384449b440000, 0x6a28b0885c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row303 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 292], checked_leaf (checkRow_sound (codes := [0x55719ab10245b440000, 0x5564c63a0245b440001, 0x5429d6310245b440000, 0x64253250c245b440000, 0x45a436560245b440000, 0x45a4a63a0245b440000, 0x552d06b10245b440000, 0x5534a5d80245b440000, 0x64e0a0cb0245b440000, 0x6560a5cb0245b440000, 0x641dd0db0245b440000, 0x556414170245b440000, 0x552c0458c245b440000, 0x15ad803b0245b440000, 0x65ac063b0245b440000, 0x641e969b0245b440000, 0x1575103b0245b440000, 0x557582181a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row302 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 296], checked_leaf (checkRow_sound (codes := [0x674c9a910349b440000, 0x174d9a910349b440000, 0x570eb2520349b440001, 0x572e32520349b440000, 0x1729d2034349b440000, 0x57a112504349b440000, 0x570cd6c20349b440001, 0x1735321a0349b440000, 0x670534430349b440000, 0x577094130349b440000, 0x57a504484349b440000, 0x67a5a6910349b440000, 0x5729802a4351b440000, 0x57a586a80345b440000, 0x472c20584349b440000, 0x67ac22c84349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row301 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 321], checked_leaf (checkRow_sound (codes := [0x1d8594330449b440001, 0x5dae2ab10445b440000, 0x6b61d6320449b440001, 0x54143ab10445b440000, 0x6414a650c445b440000, 0x6bacb0960449b440000, 0x579d90aa0445b440000, 0x6b7422304449b440000, 0x4d41b4322449b440000, 0x6741a2522449b440000, 0x1a2d36162449b440000, 0x575822506449b440000, 0x437034ba2449b440000, 0x4d452c8b0449b440000, 0x6746b09a2449b440000, 0x1758d4d22449b440000, 0x6b41b0330449b440000, 0x6b4586b30449b440000, 0x679d84584449b440000, 0x6b4510962449b440000, 0x4ba8b4066449b440000, 0x1a28b6322449b440000, 0x4da894d64449b440000, 0x6728d4d84449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row300 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578, 521], checked_leaf (checkRow_sound (codes := [0x171d8592830349b4400c1, 0xb5dae31510345b4400c0, 0x176b61d6420349b440021, 0x17541433510345b4400c0, 0x176bacb0c20349b440000, 0x132c3590c54345b4400e1, 0xb5c2535410345b4400c0, 0x131b2d34030349b440020, 0x17575c300a4449b440020, 0x75d7522990349b4400c0, 0x176b41b0430349b440020, 0x76b4586c30349b440060, 0xb656686d10345b440020, 0x176b7590c40345b440000, 0x13596580864549b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row299 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 578], checked_children (n := 0) [row300, row301, row302, row303, row304, row305, row306, row307, row308, row309, row310, row311] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row298 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 259], checked_leaf (checkRow_sound (codes := [0x4dad30570245b440000, 0x1d8592870245b440000, 0x6bae90c60245b440000, 0x682d39cb0245b440006, 0x6b44b0c0c245b440000, 0x4baea6380245b440001, 0x6b7590b80245b440000, 0x66e890530245b440000, 0x6baca0b90245b440000, 0x1984b43b0245b440000, 0x4c2d3ac70245b440006, 0x6b2d8408c245b440000, 0x5dac35c10245b440000, 0x6b651088c245b440000, 0x6b68b0c70245b440000, 0x6b6c00c70245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row297 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 265], checked_leaf (checkRow_sound (codes := [0x4dad30550345b440000, 0x1d45910b0345b440000, 0x6bae90c40345b440000, 0x4d8530550345b440000, 0x4b28b0c08345b440000, 0x157415510345b440000, 0x2bac94a80345b440000, 0x294510ab0345b440000, 0x5575c1190345b440000, 0x2bada6280345b440000, 0x282d80ab0345b440000, 0x2c2d31510345b440000, 0x6b7484088345b440000, 0x2da514d50345b440000, 0x5d6c22c50345b440000, 0x6b68b0c50345b440000, 0x6b6c00c50345b440000, 0x6b6c06408345b440000, 0x2b74b0c40345b440000, 0x1b6416850345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row296 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 266], checked_leaf (checkRow_sound (codes := [0x6b6695c40145b440001, 0x26f5914a0145b440000, 0x66c592850145b440000, 0x6baca1c50145b440000, 0x5798b2088145b440000, 0x275c16850145b440000, 0x2bac95460145b440000, 0x294511570145b440000, 0x454511570145b440000, 0x45b055cb0145b440000, 0x45a41558c145b440000, 0x642456c0c145b440000, 0x6b7494468145b440000, 0x6535a8570145b440000, 0x5dacae050145b440000, 0x6b651044c145b440000, 0x6b68b2350145b440000, 0x4b6c1a068145b440000, 0x2b74b2260145b440000, 0x4500b2a81945b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row295 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 268], checked_leaf (checkRow_sound (codes := [0x5561ca3a0445b440006, 0x1d7082b50445b440000, 0x4d45c6b50445b440000, 0x4b05a604c445b440000, 0x4b28a6068445b440000, 0x159d0a8d0445b440000, 0x6b74a5c40445b440001, 0x26f5854a0445b440000, 0x66c594150445b440000, 0x1b8581c54445b440000, 0x5798b0188445b440000, 0x279d14150445b440000, 0x2b74a5460445b440000, 0x294505570445b440000, 0x45450a970445b440000, 0x2d2d05562445b440000, 0x453508dac445b440000, 0x2c21aa314445b440000, 0x6b652044c445b440000, 0x6b7420468445b440000, 0x1badc0270445b440000, 0x275e862a0445b440000, 0x576806542445b440000, 0x175d1a2a2445b440000, 0x6b6884342445b440000, 0x455e19182c45b440000, 0x192d10274445b440000, 0x452d01194445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row294 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 273], checked_leaf (checkRow_sound (codes := [0x2bad213c2445b440000, 0x1da502b42445b440000, 0x15aa01ea2445b440000, 0x6b60a084e445b440000, 0x6a2ca086a445b440000, 0x4baea6340445b440001, 0x26f590aa0445b440000, 0x6baca0b50445b440000, 0x6b70b4b50445b440000, 0x5798b2028445b440000, 0x2bac94a60445b440000, 0x2b0414a74445b440000, 0x2bada6260445b440000, 0x2a2ea0a70445b440000, 0x542ca118c445b440000, 0x2c2e35310445b440000, 0x6b2d8404c445b440000, 0x6b7484068445b440000, 0x279c94d40445b440000, 0x5dac35850445b440000, 0x6b651084c445b440000, 0x179ca2054445b440000, 0x6bad80868445b440000, 0x263594d42445b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row293 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 274], checked_leaf (checkRow_sound (codes := [0x4dad82b50145b440000, 0x6bae92340145b440000, 0x4d8582b50145b440000, 0x6b44b204c145b440000, 0x4b28b2068145b440000, 0x4baeb1c40145b440001, 0x66f0b4450145b440000, 0x6b4415c50145b440000, 0x6984b5d50145b440000, 0x675c16c88145b440000, 0x2b8495474145b440000, 0x5575c1470145b440000, 0x2badb1460145b440000, 0x282d81570145b440000, 0x542ca148c145b440000, 0x2c2d8ab10145b440000, 0x6b2d8044c145b440000, 0x6b7480468145b440000, 0x279c96a80145b440000, 0x4b6ea2350145b440000, 0x6b6c02350145b440000, 0x559d802b0145b440000, 0x6b6c12068145b440000, 0x55acc83b0145b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row292 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 276], checked_leaf (checkRow_sound (codes := [0x1da812b42445b440000, 0x56e8c6e42445b440000, 0x5d71b0342445b440000, 0x6b458604c445b440000, 0x4b60a6068445b440000, 0x1570aac62445b440000, 0x4da8a5d42445b440000, 0x66e812942445b440000, 0x6b4435842445b440000, 0x594605852c45b440000, 0x4758b480a445b440000, 0x2758b6142445b440000, 0x2d6505562445b440000, 0x65650a962445b440000, 0x2b7635062445b440000, 0x2940a5072c45b440000, 0x5570a880e445b440000, 0x4da98e854445b440000, 0x59688454c445b440000, 0x179d142b0445b440000, 0x6a2e32354445b440001, 0x6b6806350445b440000, 0x559d011b0445b440000, 0x6b6832068445b440000, 0x2b7586260445b440000, 0x557046b10445b440000, 0x1b40b6262445b440000, 0x4540b5181c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row291 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 289], checked_leaf (checkRow_sound (codes := [0x5da430554345b440000, 0x1d45d4450345b440000, 0x2dad34390245b440000, 0x1da0bad70245b440000, 0x4baea6440345b440001, 0x26f590ca0245b440000, 0x6baca0c50345b440000, 0x1984b4550345b440000, 0x275c16830245b440000, 0x2bac94c60245b440000, 0x294510d70245b440000, 0x2bada6460245b440000, 0x282d80d70245b440000, 0x2c2d32b10245b440000, 0x1535a8070545b440000, 0x279c94d80245b440000, 0x5dac36050345b440000, 0x179d828b0245b440000, 0x2b74b0c60245b440000, 0x15acc80b0345b440000, 0x1b6416870245b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row290 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 290], checked_leaf (checkRow_sound (codes := [0x5571b8390245b440000, 0x557586b80245b440000, 0x5571b8390245b440000, 0x55058688c245b440000, 0x157416870245b440000, 0x65ad05d90245b440000, 0x64c5901b0245b440000, 0x558539d90245b440001, 0x65a8b2970245b440000, 0x45a5a6c60245b440000, 0x5575c0c70245b440000, 0x443536c70245b440000, 0x542ca0c8c245b440000, 0x6424a6c0c245b440000, 0x553506b10245b440000, 0x55ac86b80245b440000, 0x65a836b90245b440000, 0x559d801b0245b440000, 0x557486b80245b440000, 0x15acc03b0245b440000, 0x4500b2981a45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row289 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 292], checked_leaf (checkRow_sound (codes := [0x1da816342445b440000, 0x69a8a6b42445b440000, 0x6a28a444e445b440000, 0x6a2d0446a445b440000, 0x143508572c45b440000, 0x5da885c42c45b440000, 0x66e816142445b440000, 0x4d85a5d42445b440000, 0x561d00c8ac45b440000, 0x261d02952c45b440000, 0x2d2d05462c45b440000, 0x55750b162445b440000, 0x2d60a5462c45b440000, 0x542d08c8c445b440000, 0x6b688444c445b440000, 0x179d10294445b440000, 0x692806b54445b440000, 0x559d011b0445b440000, 0x1b60b4270445b440000, 0x642515111c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row288 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 296], checked_leaf (checkRow_sound (codes := [0x4769b8450345b440000, 0x1635b8450345b440000, 0x57a586c40345b440000, 0x4744a6888345b440000, 0x15a88b0b0345b440000, 0x572cc6c40345b440001, 0x27ac854a0345b440000, 0x674482950345b440000, 0x578590188345b440000, 0x2760b4150345b440000, 0x277585580345b440000, 0x27b0a5590345b440000, 0x452e0a9b0345b440000, 0x4728a6c08345b440000, 0x2728a6a10345b440000, 0x27a4a6a80345b440000, 0x17ac142b0345b440000, 0x55ac011b0345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row287 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 321], checked_leaf (checkRow_sound (codes := [0x4dad22b50445b440000, 0x1d7082b50445b440000, 0x6bae90b40445b440000, 0x58353ab50445b440006, 0x6b44b084c445b440000, 0x4b28b0868445b440000, 0x153511074445b440000, 0x4dad34342445b440000, 0x6a2d0604e445b440000, 0x6b700606a445b440000, 0x4435a8d62445b440000, 0x279cb0aa0445b440000, 0x5d6834342445b440000, 0x6b458084e445b440000, 0x179d12aa2445b440000, 0x6b68b0b50445b440000, 0x6b6c00b50445b440000, 0x459d80234445b440000, 0x6bad10868445b440000, 0x4585a8ba2445b440000, 0x45b0a8ba2445b440000, 0x1b4096a62445b440000, 0x4500b2a21c45b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row286 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 322], checked_leaf (checkRow_sound (codes := [0x69ad05d50445b440000, 0x6bae85c40445b440000, 0x66c594150445b440000, 0x6bad05c50445b440000, 0x270621534451b440000, 0x5798b0188445b440000, 0x271d04544451b440000, 0x1d4d0cc42455b440000, 0x6b652044c445b440000, 0x6b7420468445b440000, 0x2b61a0264451b440000, 0x5566583a4451b440000, 0x5da9ae050445b440000, 0x6b650444c445b440000, 0x275d202a4451b440000, 0x6b6d04342445b440000, 0x6b6884342445b440000, 0x555e21006c51b440000, 0x6b2d04168451b440000, 0x652e44394445b440000, 0x2729a02a4451b440000, 0x2b2d04264451b440000, 0x552d05005c51b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row285 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 521], checked_leaf (checkRow_sound (codes := [0x74dad30550345b4400e0, 0x191d45910b0345b4400c0, 0x176bae90c40345b440000, 0x174d8530550345b4400c0, 0x174b28b0c08345b440000, 0x17157415510345b440000, 0x172bac94a80345b440020, 0x17294510ab0345b440000, 0x1ad575c1190345b440000, 0x132bada6280345b440020, 0x17282d80ab0345b440000, 0x132c2d31510345b4400c0, 0x176b7484088345b440000, 0x132da514d50345b4400c0, 0x75d6c22c50345b440100, 0x76b68b0c50345b440060, 0x176b6c00c50345b440000, 0x176b6c06408345b440000, 0x172b74b0c40345b440020, 0xb1b6416850345b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row284 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580, 529], checked_leaf (checkRow_sound (codes := [0x62bad213c2445b440160, 0x1a9da502b42445b4400c0, 0x1315aa01ea2445b4400c0, 0x176b60a084e445b440000, 0x176a2ca086a445b440000, 0x74baea6340445b440041, 0x1726f590aa0445b440040, 0xf6baca0b50445b440040, 0x136b70b4b50445b440020, 0x1ad798b2028445b440000, 0x172bac94a60445b440020, 0x132b0414a74445b440000, 0x132bada6260445b440020, 0x172a2ea0a70445b440000, 0x1ad42ca118c445b440000, 0x12ac2e35310445b4400c0, 0x136b2d8404c445b440020, 0x176b7484068445b440000, 0x17279c94d40445b440020, 0xf5dac35850445b4400e0, 0x176b651084c445b440000, 0xb179ca2054445b440000, 0x176bad80868445b440000, 0x7263594d42445b440040]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row283 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 580], checked_children (n := 0) [row284, row285, row286, row287, row288, row289, row290, row291, row292, row293, row294, row295, row296, row297, row298] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row282 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 259], checked_leaf (checkRow_sound (codes := [0x2c2d2a862485b440000, 0x6b4a9408c189b440000, 0x1cad22962291b440001, 0x6b740882c489b440000, 0x4aaea0862285b440000, 0x4aa8d4862285b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row281 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 265], checked_leaf (checkRow_sound (codes := [0x46c544612989b440000, 0x16f034612989b440000, 0x16c435402989b440000, 0x2b56d0a20391b440000, 0x4302a4d01391b440000, 0x2c2d2a882385b440000, 0x46c544616189b440000, 0x16c558616189b440000, 0x5daa35102391b440000, 0x4aaea0842385b440000, 0x4aa8d4842385b440000, 0x4b15a0828391b440000, 0x6595a88b0385b440000, 0x596c05064589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row280 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 266], checked_leaf (checkRow_sound (codes := [0x697040172989b440000, 0x4d6a82561185b440000, 0x696a82561185b440000, 0x2b56d1160191b440000, 0x5416a142c191b440000, 0x6b42a018e189b440000, 0x697056962189b440000, 0x59705aa62185b440000, 0x5daaa8b02191b440000, 0x4aa51444c185b440000, 0x4aaea0342185b440000, 0x4b15a0168191b440000, 0x6595a8570185b440000, 0x6414a2a11985b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row279 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 268], checked_leaf (checkRow_sound (codes := [0x1daca2961191b440000, 0x1b6a00171191b440000, 0x5342b0861191b440000, 0x4302a6861191b440000, 0x53b0b080d191b440000, 0x1d5514b82189b440000, 0x6b54a042c189b440000, 0x1b5580168191b440000, 0x6b6a80264191b440000, 0x1b8551322991b440000, 0x54154282e191b440000, 0x1b42b5322191b440000, 0x4ba854322189b440000, 0x42f0aa9a2189b440000, 0x59ac08564189b440000, 0x59688a005989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row278 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 273], checked_leaf (checkRow_sound (codes := [0x1ba952c60189b440000, 0x182e073b0189b440000, 0x2b56d0a60191b440000, 0x1d2a06d61191b440000, 0x682e8152c189b440000, 0x1d4aa2b82189b440000, 0x1b4ad408c189b440000, 0x1b6954070189b440000, 0x1b81aa262991b440000, 0x2cae35302191b440000, 0x6b740888c189b440000, 0x1b42a6a62191b440000, 0x4b15a0868191b440000, 0x6b6950064489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row277 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 274], checked_leaf (checkRow_sound (codes := [0x536983561191b440000, 0x5342a6061191b440000, 0x637146062c89b440000, 0x4302a6861191b440000, 0x53b0a600d191b440000, 0x2c2d54382185b440000, 0x634aa058c189b440000, 0x536940570189b440000, 0x46f5a9580185b440000, 0x4b7655302185b440000, 0x4aa8d4342185b440000, 0x26c2bae42185b440000, 0x535106868491b440000, 0x6b6909304491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row276 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 276], checked_leaf (checkRow_sound (codes := [0x437206661195b440000, 0x636a12961191b440000, 0x235685660191b440000, 0x430226861591b440000, 0x52150a1ac191b440000, 0x2d4554322191b440000, 0x42a8a454c191b440000, 0x26d5142a4191b440000, 0x4b5518322189b440000, 0x4c3556b22189b440000, 0x54d5014a4191b440000, 0x431504568191b440000, 0x659544570585b440000, 0x2790b2a04191b440000, 0x596e283a4489b440000, 0x4315191a1991b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row275 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 289], checked_leaf (checkRow_sound (codes := [0x559550d60485b440000, 0x2b56a0970291b440000, 0x2b56d0960291b440000, 0x4302a48a1391b440000, 0x2c2d28382585b440000, 0x6b6950064291b440000, 0x1b71aa220391b440000, 0x5daa34b02291b440000, 0x4b6c21084389b440000, 0x6595a8870585b440000, 0x279116504291b440000, 0x596c050a4389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row274 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 290], checked_leaf (checkRow_sound (codes := [0x559586560285b440000, 0x43b522970289b440000, 0x555687160291b440000, 0x5834a212c289b440000, 0x6b40a508e285b440000, 0x696805076285b440000, 0x5d6e113a4291b440000, 0x4b76a5302285b440000, 0x56ee20444291b440000, 0x6595a4570285b440000, 0x279116a04491b440000, 0x682e80155a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row273 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 292], checked_leaf (checkRow_sound (codes := [0x16c536901291b440000, 0x534530861291b440000, 0x430526861291b440000, 0x43053480d291b440000, 0x2c25a558c285b440000, 0x2d81b53a4291b440000, 0x4585443a2285b440000, 0x26c4b6142a85b440000, 0x5968283a4489b440000, 0x2a0536045a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row272 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 296], checked_leaf (checkRow_sound (codes := [0x474237530389b440000, 0x16a915530391b440000, 0x17a90b530389b440000, 0x168896908391b440000, 0x474855504391b440000, 0x178d51520391b440000, 0x476108584389b440000, 0x57a901444391b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row271 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 304], checked_leaf (checkRow_sound (codes := [0x2aadc5160491b440000, 0x1a11b5821491b440000, 0x44b0aa92c491b440000, 0x4aad04168491b440000, 0x69aaa6a60485b440000, 0x4b4855304491b440000, 0x2aa834264491b440000, 0x44a8215a4491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row270 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 321], checked_leaf (checkRow_sound (codes := [0x2c2d34382285b440000, 0x6b405488e285b440000, 0x29a818876285b440000, 0x696808876285b440000, 0x69a808b16285b440000, 0x2d602c582a85b440000, 0x2b540088ea85b440000, 0x19aac0316285b440000, 0x2d6046b82a85b440001, 0x2c11d7322295b440000, 0x26ea80434285b440000, 0x2b6c06870285b440000, 0x4dac08c74285b440000, 0x696c08b14285b440000, 0x2d02a6d64291b440000, 0x282a80435a85b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row269 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 322], checked_leaf (checkRow_sound (codes := [0x1d4d14b82289b440000, 0x6b4ca042c289b440000, 0x1b69a0170289b440000, 0x4b69c0464289b440000, 0x63a984394289b440000, 0x2d4d0ab22291b440001, 0x55540458c285b440000, 0x4b6c20384289b440000, 0x4b4d18322289b440000, 0x4ba834322289b440000, 0x44eac0116285b440000, 0x6b6c04170289b440000, 0x63a9a43b0289b440000, 0x6b6980384289b440000, 0x596c043a4289b440000, 0x536c20111a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row268 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 324], checked_leaf (checkRow_sound (codes := [0x55aa86560285b440000, 0x2b7505170291b440000, 0x4430aa970285b440000, 0x2b7685160291b440000, 0x262605434295b440000, 0x54350a12c291b440000, 0x2d690ab82285b440000, 0x6b6c2044c285b440000, 0x4bad20468285b440000, 0x2b4d80264291b440000, 0x65ad503a4291b440000, 0x1d6914b42291b440001, 0x4b28a444c285b440000, 0x26e9142a4291b440000, 0x4b6e04342285b440000, 0x4b46a4342285b440000, 0x44c1b5006a91b440000, 0x4b2d04168291b440000, 0x6575443b0285b440000, 0x2788b2a04291b440000, 0x2b2834264291b440000, 0x452835005a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row267 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584, 515], checked_leaf (checkRow_sound (codes := [0x1a68ad23562285b4400c0, 0x13694ab00ac189b440020, 0x171cad22962291b4400e1, 0x172a153420e191b440040, 0x134aaea0862285b440020, 0x134aa8d4862285b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row266 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029, 584], checked_children (n := 0) [row267, row268, row269, row270, row271, row272, row273, row274, row275, row276, row277, row278, row279, row280, row281, row282] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row265 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1029], checked_children (n := 1) [row266, row283, row299, row312, row324, row330, row337, row343, row346] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row264 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 517, 259], checked_leaf (checkRow_sound (codes := [0x2d50a6870429b440001, 0x5d3444562c29b440000, 0x5d2844562429b440000, 0x2d95a6870429b440000, 0x1d1096874429b440000, 0x2d95a6870429b440000, 0x26ec58da0429b440001, 0x26d6969a0429b440000, 0x67a840db0429b440000, 0x672e111b4429b440000, 0x5d0546862429b440000, 0x2d14a4574429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row263 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 517], checked_children (n := 0) [row264] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row262 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521, 261], checked_leaf (checkRow_sound (codes := [0x2ba582910169b440000, 0x2d50a6890169b440001, 0x5dae46510169b440000, 0x5c2c46510169b440000, 0x4da588194169b440000, 0x2d95a6890169b440000, 0x1d50b20b0169b440000, 0x2d95a6890169b440000, 0x1da2175b0169b440000, 0x2baa92980169b440000, 0x2942a21b0169b440000, 0x2baab4c80169b440000, 0x282ab01b0169b440000, 0x5c2546c10169b440000, 0x2c24aa9b0169b440001, 0x2d55844b0169b440000, 0x6b6e8a180169b440000, 0x1b6282d10169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row261 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 521], checked_children (n := 0) [row262] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row260 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 259], checked_leaf (checkRow_sound (codes := [0x2ba0b6070129b440000, 0x2d95d2b10129b440000, 0x2d50b4390129b440000, 0x279a964a0129b440000, 0x26ead2d80129b440001, 0x66f50ad90129b440000, 0x57660b4b0129b440000, 0x679d0a890129b440000, 0x6942a2570129b440000, 0x6bacaa460129b440000, 0x4ba4a8474129b440000, 0x2d62a23b0129b440001, 0x2ba2b2870129b440000, 0x6b6e8a460129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row259 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 261], checked_leaf (checkRow_sound (codes := [0x1d56b4b02429b440000, 0x1d56a0ba2429b440000, 0x2b32a0066429b440000, 0x26ead2d20429b440001, 0x66f50ad30429b440000, 0x17b0a81b0429b440000, 0x271aa2884429b440000, 0x1baad6160429b440000, 0x1b02a2970429b440000, 0x1baaa2970429b440000, 0x1c32b4b10429b440000, 0x6b2d50064429b440000, 0x179a9ad20429b440000, 0x1718d5522429b440000, 0x2b2aa2064429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row258 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 265], checked_leaf (checkRow_sound (codes := [0x2ba0b6030329b440000, 0x2d95d2830329b440000, 0x2d50b4430329b440000, 0x2da216434329b440000, 0x2a32b2404329b440000, 0x1b2ad4190329b440000, 0x69a58ad20329b440000, 0x582d8b530329b440000, 0x5826b1404329b440000, 0x1baad6180329b440000, 0x1b02a2990329b440000, 0x1baaa2990329b440000, 0x23a0561b0329b440000, 0x1c32b4c10329b440000, 0x6b2d50084329b440000, 0x2c22b2d30329b440000, 0x6b6e8a420329b440000, 0x296a820a4329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row257 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 266], checked_leaf (checkRow_sound (codes := [0x26eabac20429b440001, 0x26d5d6c20429b440000, 0x679d0a830429b440000, 0x271aa2884429b440000, 0x59721ab30429b440000, 0x6b74aa320429b440000, 0x577381006c29b440000, 0x2342a73b0429b440000, 0x194280bb4429b440000, 0x23a852974429b440000, 0x6a2d42306429b440000, 0x5798aa830429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row256 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524, 515], checked_leaf (checkRow_sound (codes := [0xb23a094874429b440020, 0x151d56b4b10429b4400c0, 0x151d1694b14429b4400c0, 0x19a39a94dc0429b440000, 0xb16f2c29b0429b440020, 0xb16d69a9a0429b440000, 0xb17b0881b4429b440020, 0x9e39e881b4429b440020, 0xb1b2ad4170429b440020, 0xb1ba58a960429b440020, 0xb1ba58a960429b440020, 0xb1d32b4b02429b4400c0, 0x763368a874429b440000, 0xb5334a8d60429b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row255 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 524], checked_children (n := 0) [row256, row257, row258, row259, row260] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row254 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 261], checked_leaf (checkRow_sound (codes := [0x2d2ea3174429b440000, 0x5d1686b14429b440000, 0x5d7546b10429b440000, 0x1c355ab10429b440000, 0x171ea86d4429b440000, 0x1d51d6b02429b440000, 0x1c1606b16429b440000, 0x1d15c03a2429b440000, 0x16f55a1a0429b440001, 0x16d6a74a0429b440000, 0x67b0421b4429b440000, 0x17b0a50b0429b440000, 0x2ba2b6160429b440000, 0x2b2ad4170429b440000, 0x2ba2b6160429b440000, 0x1baaa0d70429b440000, 0x1c3156b10429b440000, 0x179a335a0429b440000, 0x2d15c6b02429b440000, 0x1718d4aa2429b440000, 0x17a6aa014429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row253 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 265], checked_leaf (checkRow_sound (codes := [0x2d66831b0329b440000, 0x4d56a6510329b440000, 0x5d7546c10329b440000, 0x1c2e56c10329b440000, 0x6b0554190329b440000, 0x6baeb1180329b440000, 0x182d5a0b0329b440000, 0x1ba585580329b440000, 0x1c3156c10329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row252 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529, 268], checked_leaf (checkRow_sound (codes := [0x1d60da3b0129b440000, 0x1d56b5890129b440000, 0x1d56b18b0129b440000, 0x16f2c2d90129b440000, 0x16d69ad80129b440000, 0x17b0a84b0129b440000, 0x1b2ad4390129b440000, 0x1ba58ab80129b440000, 0x1ba58ab80129b440000, 0x17a895510129b440000, 0x1baad6380129b440000, 0x1b02a2b90129b440000, 0x182ad2bb0129b440000, 0x1c32b5c10129b440000, 0x179a9ad80129b440000, 0x161cd5510129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row251 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 529], checked_children (n := 0) [row252, row253, row254] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row250 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 259], checked_leaf (checkRow_sound (codes := [0x2daab4390129b440001, 0x2daab4390129b440001, 0x2ba0b6070129b440000, 0x2d90b4390129b440000, 0x2c1592b10129b440000, 0x279a16510129b440000, 0x26d6b6580129b440000, 0x4772c2cb0129b440000, 0x2790b4590129b440000, 0x6b84aa474129b440000, 0x682ab0570129b440000, 0x6b76a8470129b440000, 0x2c14b6310129b440000, 0x471e8ad80129b440000, 0x57aeaa0b0129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row249 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 261], checked_leaf (checkRow_sound (codes := [0x23a510874429b440000, 0x2daab4330429b440001, 0x2daab4330429b440001, 0x179d52d20429b440000, 0x471d42d04429b440000, 0x2d10b4334429b440000, 0x2d1502b22429b440000, 0x171a16d22429b440000, 0x26d6b6520429b440000, 0x5732c2534429b440000, 0x2790b4530429b440000, 0x639e15434429b440000, 0x171aa2d30429b440000, 0x23a2b0d60429b440000, 0x1622c2534429b440000, 0x2d10b4322429b440000, 0x271aa0506429b440000, 0x17329ad20429b440000, 0x27a216504429b440000, 0x1770d5522429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row248 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 265], checked_leaf (checkRow_sound (codes := [0x23ac148b0329b440000, 0x2daab4430329b440001, 0x2daab4430329b440001, 0x179d52d80129b440000, 0x1758ba0b0129b440000, 0x2d90b4430329b440000, 0x2c1592830329b440000, 0x161a96d10129b440000, 0x179caa4a0129b440000, 0x162ab8590129b440000, 0x6b76a8430329b440000, 0x536695030329b440000, 0x171aa2d90129b440000, 0x23a2b0d80329b440000, 0x162ac2cb0129b440000, 0x2c14b6030329b440000, 0x17329ad80129b440000, 0x176695510129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row247 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 266], checked_leaf (checkRow_sound (codes := [0x23ac143b0129b440000, 0x53aab9c10129b440000, 0x539d52e80129b440000, 0x22d697580129b440000, 0x5372c3590129b440000, 0x639e115b0129b440000, 0x53758ab80129b440000, 0x63aaa2b90129b440000, 0x536695070129b440000, 0x2332a2b90129b440000, 0x23a2b2b80129b440000, 0x23ab42cb0129b440000, 0x522ad5890129b440000, 0x535cab580129b440000, 0x233296b80129b440000, 0x2303425b0129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row246 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 268], checked_leaf (checkRow_sound (codes := [0x29a894334429b440000, 0x2d9595830429b440000, 0x161ad6910429b440000, 0x26d696520429b440000, 0x279082534429b440000, 0x639e0a9b0429b440000, 0x537546b80429b440000, 0x592d5ab20429b440000, 0x17aba8630429b440000, 0x662baa584429b440000, 0x161ab6902429b440000, 0x172aba902429b440000, 0x261ab2c04429b440000, 0x172aba114429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row245 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 273], checked_leaf (checkRow_sound (codes := [0x23a894ba2429b440000, 0x4daab5822429b440000, 0x4daab5822429b440000, 0x261d12d06429b440000, 0x2b84b4322429b440000, 0x2d94b5822429b440000, 0x2c14b5834429b440000, 0x279a94522429b440000, 0x26d692d20429b440000, 0x4772c2d30429b440000, 0x279090534429b440000, 0x179caa1a0429b440000, 0x4a2ad4330429b440000, 0x6b76a8330429b440000, 0x5768d1404429b440000, 0x175a821b4429b440000, 0x23a294ba0429b440000, 0x162ac29b0429b440000, 0x23a342534429b440000, 0x2c14b5830429b440000, 0x471e8ad20429b440000, 0x461cd5504429b440000, 0x278294506429b440000, 0x47a688522c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row244 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 274], checked_leaf (checkRow_sound (codes := [0x23a0a6b82c29b440000, 0x6b6281e22c29b440000, 0x575c420a4429b440000, 0x2c26b6b30429b440000, 0x2c1595830429b440000, 0x261ad7530429b440000, 0x574218632c29b440000, 0x5744c8522429b440000, 0x694214332c29b440000, 0x5964c8322c29b440000, 0x576381006c29b440000, 0x23a2a6b80429b440000, 0x1622c2994429b440000, 0x23ab429b0429b440000, 0x5768420a6429b440000, 0x57708a034429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row243 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532, 515], checked_leaf (checkRow_sound (codes := [0xb16eaba902429b4400c0, 0xb1732b81a2429b4400c0, 0xb17189a834429b440000, 0x1916d0981b4429b4400c0, 0x151616b7110429b4400c0, 0x5a31a1ae14429b440000, 0x19a2d694ea0429b440000, 0x9d372c0eb0429b440020, 0x5e330886b4429b440000, 0xb179d8ad20429b440020, 0xb63aaa0d70429b440020, 0xb173688534429b440020, 0xb162aba910429b4400c0, 0x19d35ca8ea0429b440000, 0x5e3a08ae14429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row242 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 532], checked_children (n := 0) [row243, row244, row245, row246, row247, row248, row249, row250] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row241 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 259], checked_leaf (checkRow_sound (codes := [0x296a3a320589b440006, 0x280ada3b4189b440006, 0x2daa14d64489b440001, 0x2b81b4462189b440000, 0x2d5536302189b440000, 0x275aa0e22589b440000, 0x275a00886589b440000, 0x46f1ab502189b440000, 0x57462a0a2189b440000, 0x675d284a2189b440000, 0x1b352a960489b440000, 0x4b61ab460189b440000, 0x6b2d08864489b440000, 0x279a32d80189b440000, 0x6b6e2a460189b440000, 0x476508884589b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row240 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 261], checked_leaf (checkRow_sound (codes := [0x2c2dc6474189b440000, 0x296a3a3a0189b440006, 0x4c2a36314189b440000, 0x2c3554d70189b440001, 0x461d58e94189b440000, 0x1d55023a2189b440000, 0x1b72c0072989b440000, 0x26d5d0ca0189b440000, 0x4746a88a2189b440000, 0x275a16830189b440000, 0x2d2aa0c62989b440000, 0x2d6214c62989b440000, 0x179aa2094189b440000, 0x1b6216870189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row239 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 265], checked_leaf (checkRow_sound (codes := [0x279d06830689b440000, 0x296a3a1a0389b440006, 0x4c2a36114389b440000, 0x2daa10ca4389b440001, 0x2c3554d30389b440001, 0x2b81b4422389b440000, 0x2d5536022389b440000, 0x275aa0ea2189b440000, 0x275ac4606589b440000, 0x1b352a980389b440000, 0x4b61ab420389b440000, 0x536635030389b440000, 0x1a32a6902389b440000, 0x2b70d4822389b440000, 0x2743581a2189b440000, 0x6b2d08884389b440000, 0x6b6e2a420389b440000, 0x296a060a4389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row238 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 266], checked_leaf (checkRow_sound (codes := [0x23a9143b0189b440000, 0x296ad19a0189b440006, 0x661ab2504189b440000, 0x2c3556b30189b440001, 0x42f1ab0a2189b440000, 0x635ea84a2189b440000, 0x275a068a4489b440000, 0x6b752a320489b440000, 0x536635070189b440000, 0x2a2ab8b02189b440000, 0x274358122589b440000, 0x274358106589b440000, 0x6b2d08384189b440000, 0x279a32c20589b440000, 0x274342894c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row237 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 268], checked_leaf (checkRow_sound (codes := [0x261dba522189b440000, 0x2d55b1822189b440000, 0x275a1b522189b440000, 0x261ab6c04189b440000, 0x26d5d7022189b440000, 0x2750b3522189b440000, 0x675d42522189b440000, 0x261aba806189b440000, 0x1b3554b80189b440000, 0x4a255a334189b440000, 0x462baa884189b440000, 0x162baae30189b440000, 0x1a32b4b02189b440000, 0x1d6a18ba2189b440000, 0x234340ea2189b440000, 0x29aab0334189b440000, 0x161aba910189b440000, 0x6b6e52320189b440000, 0x296a103a4189b440000, 0x5343c81b0189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row236 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 273], checked_leaf (checkRow_sound (codes := [0x2c2ed4bb0189b440000, 0x296a399a0489b440006, 0x4c2a35914489b440000, 0x479d40e34489b440000, 0x2b81b4322489b440000, 0x2d5535822489b440000, 0x175ac24c2989b440000, 0x26d1d6520489b440000, 0x176e2a0a2189b440000, 0x1b352ab80189b440000, 0x4b61ab320489b440000, 0x4763350c4489b440000, 0x1a32a6b02189b440000, 0x1962c6302989b440000, 0x276358422989b440000, 0x279a32d20489b440000, 0x261a36504489b440000, 0x17660b094189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row235 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 274], checked_leaf (checkRow_sound (codes := [0x279d14630189b440000, 0x4c2ab1914189b440000, 0x661aa6c04489b440000, 0x461d5b434189b440000, 0x23ad223a2189b440000, 0x275aa31a2189b440000, 0x275a004a6189b440000, 0x2750d21c2989b440000, 0x435d286a2189b440000, 0x5961ab320489b440000, 0x5763350c4489b440000, 0x2d6216322989b440000, 0x274358522189b440000, 0x274340486989b440000, 0x53662ab80189b440000, 0x4765084a4189b440000, 0x5343c50b0189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row234 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 276], checked_leaf (checkRow_sound (codes := [0x23a8a43b0189b440000, 0x2d9481d34189b440001, 0x2d9481d34189b440001, 0x179ab21a0189b440000, 0x575a120a4189b440000, 0x2b85a2322189b440000, 0x2d95b1822189b440000, 0x161ab6910189b440000, 0x279aa2c22189b440000, 0x46f55a822189b440000, 0x2795b2822189b440000, 0x439ea8116189b440000, 0x533546b80189b440000, 0x4b655a320189b440000, 0x1623aa830189b440000, 0x47a0aa884189b440000, 0x2232a6b02189b440000, 0x1762ba102989b440000, 0x23ab541a2189b440000, 0x279a96c20189b440000, 0x261ab2c04189b440000, 0x1762ba910189b440000, 0x47a654434189b440000, 0x2223429a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row233 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 290], checked_leaf (checkRow_sound (codes := [0x261dc4dd0589b440000, 0x661a86c04589b440000, 0x461e5b4a4589b440000, 0x46195b4a4589b440000, 0x161e30cd4589b440000, 0x161adb584589b440000, 0x261aa6c04589b440000, 0x261ac7584589b440000, 0x661d0a106589b440000, 0x261aa7006589b440000, 0x462ba5084589b440000, 0x6623354a4589b440000, 0x262b42184589b440000, 0x262b54c84589b440000, 0x1623154a0d89b440000, 0x262b54480d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row232 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 515], checked_leaf (checkRow_sound (codes := [0x72d8a903b4189b4400e1, 0x72d8a903b4189b4400e1, 0x10ddaa13474189b440160, 0xb2b81b4462189b440020, 0x1aad5536302189b4400c0, 0x172b7222462989b440020, 0x17279a34582189b440020, 0xb46ee2ad02189b440020, 0xb57462a0a2189b440020, 0xae75d284a2189b440020, 0x176bad2a460189b440000, 0x174b61ab460189b440000, 0x729aa16074189b440020, 0x17279a32d80189b440020, 0x176b6e2a460189b440000, 0x747a60a894189b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row231 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 521], checked_leaf (checkRow_sound (codes := [0x1aa79d06830689b440000, 0x13296a3a1a0389b4400e6, 0x746323a514189b4400c0, 0x172daa10ca4389b4400c1, 0x132c3554d30389b4400e1, 0xb2b81b4422389b440020, 0x1aad5536022389b4400c0, 0x1a275aa0ea2189b440000, 0xb175a200b2989b440000, 0x176bad2a420389b440000, 0x174b61ab420389b440000, 0x1ad36635030389b440000, 0xb1a32a6902389b440000, 0x172b70d4822389b440000, 0x1a274354182989b440000, 0x176b2d08884389b440000, 0x176b6e2a420389b440000, 0x17296a060a4389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row230 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548, 529], checked_leaf (checkRow_sound (codes := [0x10ac2ed4bb0189b440160, 0xb1b7239d80189b4400c6, 0x71c3291d14189b4400c0, 0x6975e586b0189b4400c0, 0xa9985343c2189b440000, 0x191955398a2189b4400c0, 0xa179ab45c2189b440000, 0x1316f52b0a2189b440000, 0xb176e2a0a2189b440020, 0xb1b352ab80189b440020, 0xb1a252b394189b440020, 0xa1623a5694189b440020, 0xb1a32a6b02189b440000, 0xb1962c6302989b440000, 0x6262357422989b440020, 0x17271ab8d80189b440000, 0xb161aa7510189b440000, 0x717a60a894189b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row229 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 548], checked_children (n := 0) [row230, row231, row232, row233, row234, row235, row236, row237, row238, row239, row240, row241] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row228 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 261], checked_leaf (checkRow_sound (codes := [0x27ac148b0169b440000, 0x46b1b7410169b440000, 0x57aa37410169b440000, 0x57ac50d80169b440000, 0x57ac40d10169b440000, 0x26b538590169b440000, 0x1686b84b0169b440000, 0x1790b2eb0169b440000, 0x2762c6d80169b440001, 0x26b4b4d80169b440000, 0x275416830169b440000, 0x2756b0d80169b440000, 0x279614d90169b440000, 0x271514d10169b440000, 0x573550d80169b440000, 0x1795828b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row227 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 265], checked_leaf (checkRow_sound (codes := [0x2774068b0169b440000, 0x6681b8590169b440000, 0x174ab7410169b440000, 0x662a86d10169b440000, 0x17a952d80169b440000, 0x672aa4590169b440000, 0x17a98ad80169b440000, 0x162435510169b440000, 0x1774540b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row226 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 268], checked_leaf (checkRow_sound (codes := [0x2785b0530169b440000, 0x26b5ba030169b440000, 0x26b5ba030169b440000, 0x2794b2c20169b440000, 0x261592c04169b440000, 0x275696c20169b440001, 0x67a856c30169b440000, 0x67a854430169b440000, 0x271514484169b440000, 0x4755c2c30169b440000, 0x177540cb0169b440000, 0x562d8a084169b440000, 0x17acaa830169b440000, 0x1796b0d80169b440000, 0x179614cb0169b440000, 0x23b214cb0169b440000, 0x271096884169b440000, 0x1794d6980169b440000, 0x470556830169b440000, 0x1626aa910169b440000, 0x5304a81b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row225 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 273], checked_leaf (checkRow_sound (codes := [0x277418eb0169b440000, 0x46b53a510169b440000, 0x57aa3ac10169b440000, 0x1774436b0169b440000, 0x17a2d4d80169b440001, 0x170ad4590169b440000, 0x173428594169b440000, 0x17aca5510169b440000, 0x2614d4d10169b440000, 0x17919ad80169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row224 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 276], checked_leaf (checkRow_sound (codes := [0x1760d41b0169b440000, 0x1755b8c10169b440000, 0x17aa96980169b440000, 0x472a16884169b440000, 0x1745d01b0169b440000, 0x26b5ba030169b440000, 0x1614b6910169b440000, 0x2790b2830169b440000, 0x26b5b2c20169b440000, 0x63b08a9b0169b440000, 0x17a5521a0169b440000, 0x1624aa830169b440000, 0x576e8a084169b440000, 0x171516990169b440000, 0x23aa161b0169b440000, 0x473456c20169b440000, 0x4626aac04169b440000, 0x2302129b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row223 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 292], checked_leaf (checkRow_sound (codes := [0x27a838530469b440000, 0x165498d14469b440000, 0x661586c04469b440000, 0x662aa7530469b440000, 0x462ac7434469b440000, 0x27a9a2522469b440000, 0x26a9d2822469b440000, 0x2755071a2469b440000, 0x2750230a6469b440000, 0x2750044a6469b440000, 0x478d5a822469b440000, 0x676942522469b440000, 0x2750344a4469b440000, 0x176958ca0469b440000, 0x1761a8630469b440000, 0x4761a8684469b440000, 0x2615c4d02469b440000, 0x2742c0d22469b440000, 0x2742c0d06469b440000, 0x570546884469b440000, 0x279196c20469b440000, 0x2611b2c04469b440000, 0x2742b4484469b440000, 0x274214494c69b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row222 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 517], checked_leaf (checkRow_sound (codes := [0xb27ac148b0169b440020, 0x546b1b7410169b440160, 0xb57aa37410169b4400c0, 0xb57ac50d80169b440020, 0xb57ac40d10169b440020, 0x1726b538590169b4400c0, 0x111686b84b0169b4400c0, 0x191790b2eb0169b4400c0, 0x72762c6d80169b440041, 0x1326b4b4d80169b440040, 0x1aa75416830169b440000, 0x132756b0d80169b440020, 0x17279614d90169b440000, 0x13271514d10169b440020, 0xb573550d80169b440020, 0xb1795828b0169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row221 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552, 529], checked_leaf (checkRow_sound (codes := [0x6a77418eb0169b4400c0, 0x14c6b53a510169b440160, 0x757aa3ac10169b4400c0, 0x69774436b0169b4400c0, 0xb17a2d4d80169b440021, 0xb170ad4590169b440020, 0xb173428594169b440020, 0x1a97aca5510169b440000, 0x72614d4d10169b440020, 0xb17919ad80169b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row220 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 552], checked_children (n := 0) [row221, row222, row223, row224, row225, row226, row227, row228] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row219 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 261], checked_leaf (checkRow_sound (codes := [0x26e807616189b440000, 0x5d4222b82189b440000, 0x46e840e16189b440000, 0x46e8408d6189b440000, 0x1cadd4b02489b440000, 0x16d518616189b440000, 0x434ab8d02689b440000, 0x562e88882989b440000, 0x26d512034189b440000, 0x2956a6560189b440000, 0x2d5510d62189b440000, 0x4bae54c60189b440000, 0x4729540a4489b440000, 0x195512074189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row218 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 265], checked_leaf (checkRow_sound (codes := [0x16e91a094189b440000, 0x1d72b4882389b440000, 0x66ea14e84589b440000, 0x16e942694189b440000, 0x6772a6502189b440000, 0x59698b520389b440000, 0x175d310d4189b440000, 0x6b62a0884389b440000, 0x4bae54c20389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row217 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 268], checked_leaf (checkRow_sound (codes := [0x26e81a832989b440000, 0x26d517522189b440000, 0x26d502886189b440000, 0x26a897422989b440000, 0x46f543522189b440000, 0x26d514484189b440000, 0x4d685ab22189b440000, 0x575d08406189b440000, 0x161d08636189b440000, 0x1d1518b82989b440000, 0x221aa0ea2189b440000, 0x2b95ba320189b440000, 0x2b5510384189b440000, 0x521ca81b0189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row216 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 273], checked_leaf (checkRow_sound (codes := [0x26f5a0d98189b440000, 0x1d82a1d82189b440000, 0x16f554598189b440000, 0x672aa0e82989b440000, 0x1d32a0b82989b440001, 0x1d302ab82989b440000, 0x1746a5510189b440000, 0x1766540b0189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row215 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 276], checked_leaf (checkRow_sound (codes := [0x2370a43b0189b440000, 0x6955a1e22189b440000, 0x16c2bb1a2189b440000, 0x46ea16884189b440000, 0x297014336189b440000, 0x2ca815c22189b440000, 0x16d0b6982189b440000, 0x26c617036189b440000, 0x47551ae22189b440000, 0x462e54422989b440000, 0x22d0da9a2189b440000, 0x2d5512b22189b440001, 0x4b6e54322189b440000, 0x1618aac22189b440000, 0x475d08506189b440000, 0x17551b1a2189b440000, 0x1746941a2189b440000, 0x2398c2916189b440000, 0x2394a6b80189b440000, 0x472aa0584189b440000, 0x17758a114189b440000, 0x478556830189b440000, 0x221a129b0189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row214 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 292], checked_leaf (checkRow_sound (codes := [0x16c8d0194589b440000, 0x1d95a5882589b440000, 0x66d0a7584589b440000, 0x16ca13194589b440000, 0x46ca16884589b440000, 0x16f114dc2589b440000, 0x26d116e22589b440000, 0x26d022886589b440000, 0x26d116e22589b440000, 0x22b1a68c2589b440000, 0x46f143522589b440000, 0x26d034484589b440000, 0x594c5ab20589b440000, 0x175988634589b440000, 0x4759886a4589b440000, 0x17519a902589b440000, 0x261a80d22589b440000, 0x235a231a2589b440000, 0x2b91ba320589b440000, 0x2b5030384589b440000, 0x576044584589b440000, 0x261a94684589b440000, 0x261a105b0d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row213 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 296], checked_leaf (checkRow_sound (codes := [0x1748d0194389b440000, 0x6750a7584389b440000, 0x174a13194389b440000, 0x474a16884389b440000, 0x47a943522389b440000, 0x176988634389b440000, 0x4769886a4389b440000, 0x261594684389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row212 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560, 517], checked_leaf (checkRow_sound (codes := [0x132945c4076189b440000, 0xb5d4222b82189b4400c0, 0x13698554d62189b440000, 0xa26c518e16189b440020, 0x1328b53ab02189b4400c0, 0xb1990d6d62189b440000, 0x1326a8b8882989b440020, 0xb562e88882989b440020, 0x1a26d0b2522989b440000, 0x132b55b8862189b440020, 0x1aad5510d62189b4400c0, 0xb4b7554c60189b440020, 0x13279514d10189b440020, 0xb195512074189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row211 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 560], checked_children (n := 0) [row212, row213, row214, row215, row216, row217, row218, row219] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row210 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 261], checked_leaf (checkRow_sound (codes := [0x2d9532b10189b440001, 0x5dae46b10189b440000, 0x5c2c46b10189b440000, 0x579d8a1a0189b440000, 0x479d88114189b440000, 0x2d94843b4189b440000, 0x1d50b03b0189b440000, 0x2d94843b4189b440000, 0x1daa13474189b440000, 0x2c15a6b10189b440000, 0x4b80aa962189b440000, 0x575e8a1a0189b440000, 0x2c10a6b16189b440000, 0x179aa25a2189b440000, 0x6b6e8a160189b440000, 0x47ae0a9a2189b440000, 0x1b4212d62189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row209 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 265], checked_leaf (checkRow_sound (codes := [0x2d50301b0389b440001, 0x5dae46910389b440000, 0x5c2c46910389b440000, 0x6a3456104389b440000, 0x4da588134389b440000, 0x2c15a6910389b440000, 0x2c2d8a134389b440001, 0x6a0556106389b440000, 0x43862a9a2389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row208 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 268], checked_leaf (checkRow_sound (codes := [0x2d95d5830189b440000, 0x2d9535830489b440000, 0x279a96520189b440000, 0x2a32b2304189b440000, 0x1c32a5d10189b440000, 0x6a2d42306189b440000, 0x661e566a4489b440000, 0x661d8a522989b440000, 0x261aa6d04489b440000, 0x6386a8ba2189b440000, 0x2a02b2b06189b440000, 0x278356884489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row207 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 273], checked_leaf (checkRow_sound (codes := [0x4d56a5d10189b440000, 0x4d3445d14189b440000, 0x1c3455d10189b440000, 0x179d8a0d4189b440000, 0x1c11b9d10189b440000, 0x275a1a1a2989b440000, 0x17582b5a2189b440000, 0x17ae0aca2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row206 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 276], checked_leaf (checkRow_sound (codes := [0x292a399a0489b440006, 0x5c2a35910489b440000, 0x2c3550b34489b440001, 0x575c420a4189b440000, 0x2d9595830189b440000, 0x2c1595830189b440000, 0x261aa6504489b440000, 0x275a108a4489b440000, 0x4c2ab5830189b440000, 0x161eaa6a4489b440000, 0x461dd1504189b440000, 0x438654ba2189b440000, 0x660556506189b440000, 0x6a05c5306489b440000, 0x2602b4d06489b440000, 0x1743a14a4489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row205 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 292], checked_leaf (checkRow_sound (codes := [0x2b4a99d20489b440006, 0x4c3235914489b440000, 0x661ab0d04489b440000, 0x479d54d20489b440000, 0x5759420a4489b440000, 0x2d9621d34489b440000, 0x279a36520489b440000, 0x261aa6d04489b440000, 0x279a36034489b440000, 0x4798a88a4489b440000, 0x575e2a520489b440000, 0x261a36d04489b440000, 0x5da82a334489b440000, 0x4d68c53a4489b440000, 0x47a8a88a4489b440000, 0x274356884489b440000, 0x274342894c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row204 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 296], checked_leaf (checkRow_sound (codes := [0x66a99a910389b440000, 0x577237110389b440000, 0x6a32b0b04489b440000, 0x57ac50d20389b440000, 0x5761420a4389b440000, 0x2c2c50b34589b440001, 0x662aa6504389b440000, 0x463554506389b440000, 0x274296884389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row203 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 304], checked_leaf (checkRow_sound (codes := [0x4baa39914489b440000, 0x4daa18ba4489b440000, 0x46ee58d20489b440000, 0x46ee40834489b440000, 0x2d50ba334489b440000, 0x2d56163a4489b440000, 0x2751170a4489b440000, 0x261ab28c4489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row202 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 524], checked_leaf (checkRow_sound (codes := [0x162d95d5830189b4400c0, 0x12ad95d5830189b4400c0, 0x17279a96520189b440020, 0x172a32b2304189b440000, 0xacd72d5822189b4400c0, 0x176a2d42306189b440000, 0x1317585a9a2189b440000, 0x132b82a2b22189b440020, 0x131758d11a2989b440000, 0x176b6e8a320189b440000, 0x172a2ab0306189b440000, 0x19c343b1034189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row201 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 532], checked_leaf (checkRow_sound (codes := [0x72da281d34189b4400e1, 0x72da281d34189b4400e1, 0xb179c561a0189b440020, 0xb575c420a4189b440020, 0x1aad9595830189b4400c0, 0x172c1595830189b4400c0, 0xb161ab2114189b440000, 0x13279a16034189b440020, 0xb4c2ab5830189b4400c0, 0xb575e8a520189b440020, 0x17461dd1504189b440000, 0xb1732ba1a0189b440000, 0x17262a16506189b440020, 0xb1772c29a2189b440000, 0xb57aea8522189b440020, 0x19a34342c34189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row200 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 548], checked_leaf (checkRow_sound (codes := [0x172922399a0589b4400e6, 0xb5c2235910589b4400c0, 0xb661a94d04589b440020, 0x132c3450b34589b4400e1, 0xb479c40834589b440020, 0x1aa6d19a830589b4400c0, 0x19161a936a4589b4400c0, 0x17261a86504589b440000, 0x13279a908a4589b440040, 0xb4758888a4589b440020, 0x13279a36520589b440020, 0x13261a32d04589b440000, 0xb1da88a3a4589b4400c0, 0xa1d28d1334589b4400c0, 0xb47a8888a4589b440020, 0x12a703528c4589b440000, 0x19a22b44422d89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row199 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 552], checked_leaf (checkRow_sound (codes := [0x566a99a910389b440160, 0xb57aa3a910389b4400c0, 0xb6622b0d04389b440020, 0xb57ac50d20389b440020, 0xb5761420a4389b440020, 0xb1616d61a2389b440000, 0xb662aa6504389b440020, 0x7463554506389b440020, 0x1aa74296884389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row198 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577, 560], checked_leaf (checkRow_sound (codes := [0x132daa219944a9b4400c1, 0x132daa14b844a9b4400c1, 0x75dae423844a9b4400c0, 0xb46e9428844a9b440020, 0x172da2a0b844a9b4400c1, 0x13693554b204a9b440000, 0x132711170844a9b440000, 0x1a261ab20a44a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row197 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 577], checked_children (n := 0) [row198, row199, row200, row201, row202, row203, row204, row205, row206, row207, row208, row209, row210] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row196 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 259], checked_leaf (checkRow_sound (codes := [0x2d8dd2b10149b440000, 0x2d4534390149b440000, 0x2c0d92b10149b440000, 0x279c364a0149b440000, 0x279836510149b440000, 0x26ce82d98149b440000, 0x26f1b6580149b440000, 0x274cc2cb0149b440000, 0x2746344b0149b440000, 0x275837090149b440000, 0x2d4ea23b0149b440000, 0x275eb00b0149b440000, 0x2c0cb6310149b440000, 0x2ba512870149b440000, 0x279c32d80149b440000, 0x2b6682870149b440000, 0x29a436074149b440000, 0x27ad1a0b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row195 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 261], checked_leaf (checkRow_sound (codes := [0x2dad34390149b440000, 0x1d45903b0149b440000, 0x2dad34390149b440000, 0x1da0bad70149b440000, 0x26edc0d90149b440000, 0x26f4b4d80149b440000, 0x278507590149b440000, 0x1746b84b0149b440000, 0x275c16830149b440000, 0x2bac94c60149b440000, 0x294510d70149b440000, 0x2bada6460149b440000, 0x282d80d70149b440000, 0x2c2d32b10149b440000, 0x271d14d10149b440000, 0x279c94d80149b440000, 0x2d6c223b0149b440000, 0x179d828b0149b440000, 0x2b74b0c60149b440000, 0x273514d10149b440000, 0x1b6416870149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row194 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 265], checked_leaf (checkRow_sound (codes := [0x2d8dd2830349b440000, 0x2d4534430349b440000, 0x2c0d92830349b440000, 0x2da036434349b440000, 0x2a3586404349b440000, 0x2b3594980349b440000, 0x2b2ea0990349b440000, 0x2b6686c20349b440000, 0x262dc0d90149b440000, 0x262ba2524449b440000, 0x2c2d32910349b440000, 0x2b29b0084349b440000, 0x2db522990349b440000, 0x2c2532d30349b440000, 0x2966808a4349b440000, 0x2b74b0c20349b440000, 0x2bad32830349b440000, 0x2b2d06084349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row193 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 266], checked_leaf (checkRow_sound (codes := [0x26edc2990149b440000, 0x26f4b6980149b440000, 0x2775c0d90149b440000, 0x271897084149b440000, 0x275c16830149b440000, 0x2ba5b0b80149b440000, 0x2b2ea0b90149b440000, 0x282eb2b30149b440000, 0x262b82c84149b440000, 0x27ab16c30149b440000, 0x271d16830149b440000, 0x261cd6910149b440000, 0x2db515990149b440000, 0x2b2c14384149b440000, 0x271e94194149b440000, 0x2966803a4149b440000, 0x2b74b2320149b440000, 0x2303065b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row192 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 268], checked_leaf (checkRow_sound (codes := [0x2dae95830149b440000, 0x2d45a1c30149b440000, 0x279cb2520149b440000, 0x2a3592304149b440000, 0x26f417434149b440000, 0x26e8d6c30149b440000, 0x2746a2530149b440000, 0x2758b8430149b440000, 0x271d14484149b440000, 0x1baeb0b80149b440000, 0x1b0514b90149b440000, 0x1bad14b90149b440000, 0x23a0b0d70149b440000, 0x1c35a5c10149b440000, 0x2b2d80384149b440000, 0x179cd6980149b440000, 0x2ba594330149b440000, 0x179e941b0149b440000, 0x23ad843b0149b440000, 0x2b2d10384149b440000, 0x23b0829b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row191 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 273], checked_leaf (checkRow_sound (codes := [0x1d4eb5890149b440000, 0x1d75318b0149b440000, 0x1c2dd5890149b440000, 0x1758da6b0149b440000, 0x26f5c0d90149b440000, 0x16f437580149b440000, 0x2775c0d90149b440000, 0x1785384b0149b440000, 0x2ba5b0b80149b440000, 0x2b2ea0b90149b440000, 0x2ba5b0b80149b440000, 0x182e82bb0149b440000, 0x27ab16c30149b440000, 0x1c0eb1d10149b440000, 0x261cd4d10149b440000, 0x17999ad80149b440000, 0x2c2e35890149b440000, 0x271e94894149b440000, 0x179e828b0149b440000, 0x17acd40b0149b440000, 0x17ad1a0b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row190 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 274], checked_leaf (checkRow_sound (codes := [0x2dada1990149b440000, 0x2dada1990149b440000, 0x279cb6980149b440000, 0x2718b6884149b440000, 0x26f616990149b440000, 0x278616990149b440000, 0x2770ba1b0149b440000, 0x239d384b0149b440000, 0x279c961a0149b440000, 0x2badb2320149b440000, 0x262dc2990149b440000, 0x27ab1ac30149b440000, 0x262b96c84149b440000, 0x2c2d95910149b440000, 0x261cd6c04149b440000, 0x279c96c20149b440000, 0x276696910149b440000, 0x273516830149b440000, 0x23a434394149b440000, 0x272514584149b440000, 0x23b0845b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row189 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 276], checked_leaf (checkRow_sound (codes := [0x2d85a1c30149b440000, 0x2c2c95830149b440000, 0x161cb6910149b440000, 0x2798b2830149b440000, 0x26f5b2c20149b440000, 0x276616530149b440000, 0x2785a2c30149b440000, 0x235e941b0149b440000, 0x171d16990149b440000, 0x23a586b80149b440000, 0x162e161b0149b440000, 0x23ab161b0149b440000, 0x2c25b1830149b440000, 0x279c96c20149b440000, 0x261d92c04149b440000, 0x1734d6980149b440000, 0x27a0b2884149b440000, 0x1776941b0149b440000, 0x27add0530149b440000, 0x2303129b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row188 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 290], checked_leaf (checkRow_sound (codes := [0x454dd1d20449b440006, 0x2c0db1834449b440000, 0x2c3536b30449b440000, 0x261d86504449b440000, 0x261e37434449b440000, 0x26f636902449b440000, 0x2760c41a2449b440000, 0x6758a81a4489b440000, 0x275896922449b440000, 0x2b35a4b80449b440000, 0x2b6636320449b440000, 0x262ba2984449b440000, 0x262bba930449b440000, 0x2b29a0384449b440000, 0x661a36c04489b440000, 0x579d46c20489b440000, 0x696a043a4489b440000, 0x2b6cc6320449b440000, 0x2761a04a4449b440000, 0x174311094ca9b440000, 0x234306994449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row187 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 292], checked_leaf (checkRow_sound (codes := [0x2d69b1822449b440000, 0x275d071a2449b440000, 0x2758230a6449b440000, 0x2758044a6449b440000, 0x26f196520449b440000, 0x2771b0522449b440000, 0x2759a2622449b440000, 0x2758344a4449b440000, 0x1a3534b02449b440000, 0x2b76a4322449b440000, 0x2743c0d22449b440000, 0x2743c0d06449b440000, 0x2b28a4384449b440000, 0x279996c20449b440000, 0x2619b2c04449b440000, 0x2b71b2320449b440000, 0x2968303a4449b440000, 0x2768844a4449b440000, 0x2743b4484449b440000, 0x274314494c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row186 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 296], checked_leaf (checkRow_sound (codes := [0x26759a830349b440000, 0x278dba030349b440000, 0x27a1b2520349b440000, 0x262c32504349b440000, 0x2744860a4349b440000, 0x266617530349b440000, 0x277196c20349b440000, 0x270198534349b440000, 0x272830584349b440000, 0x2774a4ca0349b440000, 0x273504d90349b440000, 0x262d12984349b440000, 0x262dd2930349b440000, 0x270896884349b440000, 0x263436504349b440000, 0x27a586520349b440000, 0x262197434349b440000, 0x262997530349b440000, 0x262992c04349b440000, 0x27ad10506349b440000, 0x2728b2810b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row185 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 304], checked_leaf (checkRow_sound (codes := [0x1d6ea5c02449b440000, 0x26e916e22449b440000, 0x26e822886449b440000, 0x26e916e22449b440000, 0x4255c6e024a9b440000, 0x274eba822449b440000, 0x26e982e22c49b440000, 0x26e834484449b440000, 0x297532b20449b440000, 0x17699a902449b440000, 0x261d80d22449b440000, 0x235d231a2449b440000, 0x6b5504384489b440000, 0x4bb2a63204a9b440000, 0x274ca0584449b440000, 0x2ba9ba320449b440000, 0x2b6830384449b440000, 0x2728a4584449b440000, 0x261d94684449b440000, 0x261d105b0c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row184 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 321], checked_leaf (checkRow_sound (codes := [0x2d8dd5830449b440000, 0x2da995830449b440000, 0x2c0d95830449b440000, 0x279c36520449b440000, 0x2a3586304449b440000, 0x2758908a4449b440000, 0x2748b8530449b440000, 0x2759160a4449b440000, 0x2758ba522449b440000, 0x274617506449b440000, 0x2d68219a2449b440000, 0x234580ba2449b440000, 0x275ea09a2449b440000, 0x274530506449b440000, 0x2d68d0ba4449b440000, 0x2dac163a4449b440000, 0x27a9160a4449b440000, 0x2bad22b22449b440000, 0x2a2d84306449b440000, 0x262d23522449b440000, 0x27a8b04a4449b440000, 0x262b94580c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row183 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 322], checked_leaf (checkRow_sound (codes := [0x26ce17530449b440000, 0x26ee36c20449b440000, 0x274e16530449b440000, 0x270622c34449b440000, 0x271838534449b440000, 0x271d04584449b440000, 0x294d19d22449b440000, 0x2b61a0384449b440000, 0x275e204a4449b440000, 0x275eb8584449b440000, 0x2c0db1830449b440000, 0x2c2536b30449b440000, 0x261d37530449b440000, 0x261d32c04449b440000, 0x292e043a4449b440000, 0x2329c4394449b440000, 0x2729a0584449b440000, 0x2bad34330449b440000, 0x2b2d04384449b440000, 0x276c044a4449b440000, 0x27aba0506449b440000, 0x272b16810c49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row182 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 515], checked_leaf (checkRow_sound (codes := [0x162d8dd2b10149b4400c0, 0x1aad4534390149b4400c0, 0x172c0d92b10149b4400c0, 0x17279c364a0149b440020, 0x17279836510149b440020, 0x1726ce82d98149b440020, 0x726f1b6580149b440040, 0x7274cc2cb0149b440040, 0x132746344b0149b440020, 0x1aa75837090149b440020, 0x1a2d4ea23b0149b440160, 0x7275eb00b0149b440020, 0x172c0cb6310149b4400c0, 0x72ba512870149b440020, 0x17279c32d80149b440020, 0x72b6682870149b440020, 0x1729a436074149b440040, 0x1727ad1a0b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row181 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 521], checked_leaf (checkRow_sound (codes := [0x162d8dd2830349b4400c0, 0x1aad4534430349b4400c0, 0x172c0d92830349b4400c0, 0x132da036434349b4400c0, 0x172a3586404349b440000, 0x72b3594980349b440020, 0x172b2ea0990349b440000, 0x132b6686c20349b440020, 0x17262dc0d90149b440000, 0x1aa62ba2524449b440000, 0x132c2d32910349b4400c0, 0x172b29b0084349b440020, 0x172db522990349b4400c0, 0x72c2532d30349b440100, 0x132966808a4349b440020, 0x172b74b0c20349b440020, 0x132bad32830349b440040, 0x172b2d06084349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row180 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580, 529], checked_leaf (checkRow_sound (codes := [0x151d4eb5890149b4400c0, 0x111d75318b0149b4400c0, 0x51c2dd5890149b4400c0, 0x51758da6b0149b4400c0, 0x726f5c0d90149b440020, 0xb16f437580149b440000, 0x72775c0d90149b440020, 0xb1785384b0149b440000, 0x72ba5b0b80149b440020, 0x172b2ea0b90149b440000, 0x72ba5b0b80149b440020, 0xb182e82bb0149b440000, 0x1aa7ab16c30149b440000, 0x111c0eb1d10149b4400c0, 0x7261cd4d10149b440020, 0xb17999ad80149b440000, 0x6ac2e35890149b4400c0, 0x7271e94894149b440020, 0xb179e828b0149b440000, 0xb17acd40b0149b440000, 0xb17ad1a0b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row179 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 580], checked_children (n := 0) [row180, row181, row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192, row193, row194, row195, row196] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row178 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 261], checked_leaf (checkRow_sound (codes := [0x2995b0d60189b440000, 0x2b56a0970489b440000, 0x2b56d0960489b440000, 0x4b4294861191b440000, 0x5c2a34382189b440000, 0x696840876189b440000, 0x66f5560a4489b440000, 0x2d4aa2b22489b440001, 0x26d5228a4489b440000, 0x6595a8870195b440000, 0x279116504489b440000, 0x59ac05064295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row177 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 265], checked_leaf (checkRow_sound (codes := [0x6a2aa0990389b440000, 0x1975281b0389b440000, 0x6b4852821391b440000, 0x1b742b180389b440000, 0x582e85404389b440000, 0x2cad22982389b440000, 0x6b6950084389b440000, 0x699580844395b440000, 0x6595a8830395b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row176 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 268], checked_leaf (checkRow_sound (codes := [0x2d54a2322989b440001, 0x197540bb0189b440000, 0x1b7458b80189b440000, 0x59a88a066989b440000, 0x179d15421191b440000, 0x1db580ba1191b440000, 0x16ea80d15191b440000, 0x1b6ad0b01191b440000, 0x439d548a1191b440000, 0x1d95a5882189b440000, 0x6b6a80384189b440000, 0x16c5511c2991b440000, 0x59b542b22189b440000, 0x16c6aa982189b440000, 0x45aa54330195b440000, 0x59ac08344195b440000, 0x5218aa1a2189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row175 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 273], checked_leaf (checkRow_sound (codes := [0x6a2aa0b90189b440000, 0x1975283b0189b440000, 0x4d6640ba1191b440000, 0x1b742b380189b440000, 0x478435504489b440000, 0x1d8ab5882189b440000, 0x66ea840a4489b440000, 0x26d6d28a4489b440000, 0x2751b00a4489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row174 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 276], checked_leaf (checkRow_sound (codes := [0x69a956b20489b440000, 0x6b4294321191b440000, 0x1b7158b80489b440000, 0x561d2a0a4489b440000, 0x4784aa884189b440000, 0x16d516990189b440000, 0x235687380189b440000, 0x1742d01a1191b440000, 0x261ab0da4489b440000, 0x2c85a1c22189b440000, 0x16f554584489b440000, 0x26d514584189b440000, 0x6395443d0195b440000, 0x2790b2884189b440000, 0x4b6e28344491b440000, 0x4742c6844491b440000, 0x179d0a006c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row173 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 292], checked_leaf (checkRow_sound (codes := [0x538d46b80489b440000, 0x156158ba0291b440000, 0x5371a8170489b440000, 0x4781aa884489b440000, 0x2a10a6334489b440000, 0x4b44a4321291b440000, 0x261a161a4489b440000, 0x278216134489b440000, 0x6b6844384489b440000, 0x16ee54584489b440000, 0x46f1aac04489b440000, 0x45a954330295b440000, 0x452828384295b440000, 0x574646884489b440000, 0x175d08414c89b440000, 0x179d0a806489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row172 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 296], checked_leaf (checkRow_sound (codes := [0x675522990389b440000, 0x170d43194389b440000, 0x1621aa830389b440000, 0x47a1aa884389b440000, 0x16b6a01b0389b440000, 0x675520584389b440000, 0x67aab0584389b440000, 0x2750b6006389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row171 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 304], checked_leaf (checkRow_sound (codes := [0x6b90a4b94489b440000, 0x1b7154b80489b440000, 0x69ae28564489b440000, 0x16ee28538489b440000, 0x6b5504384489b440000, 0x69aaa6b20489b440000, 0x474aa0584489b440000, 0x16f50b014c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row170 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 321], checked_leaf (checkRow_sound (codes := [0x278898534291b440000, 0x46ee08834291b440000, 0x46ee46d04291b440000, 0x46eec8d20291b440000, 0x2d6850ba4291b440001, 0x4dac08b34291b440000, 0x476c08834291b440000, 0x4345c4234291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row169 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 324], checked_leaf (checkRow_sound (codes := [0x55aa86b20291b440000, 0x2b7504b90289b440000, 0x2b7684b80289b440000, 0x2626061b4289b440000, 0x54350a164291b440000, 0x278510d84289b440000, 0x2d6915982289b440000, 0x2b4d80384289b440000, 0x66ec20444295b440000, 0x26edd0584289b440000, 0x2c6e15c22289b440000, 0x46e8a4544291b440000, 0x26e6a4194289b440000, 0x26e914584289b440000, 0x69ac04344295b440000, 0x65ad44330295b440000, 0x2788b2884289b440000, 0x23a9a43d0289b440000, 0x2b2834384289b440000, 0x47a8a4544291b440000, 0x2758b6006289b440000, 0x275896014a89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row168 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 517], checked_leaf (checkRow_sound (codes := [0x132b9594c60189b440020, 0x17281614d70189b440000, 0x132d9580c62989b4400c0, 0x174b4294861191b440000, 0xb5c2a34382189b4400c0, 0xb1bb554070189b440020, 0xb56f550d80189b440020, 0x1328a8383a2189b4400c0, 0x1316f415582989b440000, 0x136595a8870195b440020, 0x1347a9540a4291b440020, 0x1359ac05064295b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row167 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584, 529], checked_leaf (checkRow_sound (codes := [0x76a2aa0b90189b440020, 0x176b65c8b80189b440000, 0x14cd6640ba1191b440160, 0xa99602a3c2989b4400c0, 0x1a979d06a81191b440000, 0xb1d8ab5882189b4400c0, 0x726d0d4d82189b440020, 0x1a96c1aa2c2991b440000, 0x717b550094189b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row166 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057, 584], checked_children (n := 0) [row167, row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row165 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1057], checked_children (n := 1) [row166, row179, row197, row211, row220, row229, row242, row251, row255, row261, row263] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row164 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 521, 259], checked_leaf (checkRow_sound (codes := [0x4b2c3ac20269b440006, 0x6b6694c20269b440001, 0x554ad7090169b440000, 0x69a4a0d04269b440000, 0x6badd0b10229b440000, 0x2da1a9d10189b440000, 0x6b6e90c20269b440000, 0x6b7590c60229b440000, 0x45342aca0169b440000, 0x63ad34190269b440000, 0x15662a420569b440000, 0x4b2e14884269b440000, 0x6bac00c30269b440000, 0x45652b0701a9b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row163 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 521], checked_children (n := 0) [row164] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row162 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522, 265], checked_leaf (checkRow_sound (codes := [0x69a4a01a8329b440000, 0x592597140329b440006, 0x4b2eb2140329b440001, 0x2b66b1180329b440000, 0x69a4a2844329b440000, 0x65a556830329b440000, 0x6bad92140329b440000, 0x634192850329b440000, 0x556095030329b440000, 0x53b4350b0329b440000, 0x4a2eb2101329b440000, 0x6964a2c21329b440000, 0x59a5a2005329b440000, 0x4b2e14444329b440000, 0x5574a1484329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row161 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 522], checked_children (n := 0) [row162] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row160 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 259], checked_leaf (checkRow_sound (codes := [0x1d3434394229b440001, 0x1d65103b0229b440000, 0x1d2ca0d8c229b440001, 0x1ba036070229b440000, 0x1dae32b10229b440000, 0x1a2c32c0c229b440000, 0x179e16510229b440000, 0x1b2e32b80229b440000, 0x1966343b0229b440000, 0x6b7590c60229b440000, 0x1bac32c60229b440000, 0x182c3350c229b440000, 0x6bae1088c229b440000, 0x579dd08b0229b440000, 0x1b2e12870229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row159 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 261], checked_leaf (checkRow_sound (codes := [0x4b35a0868429b440000, 0x1b2c37340429b440006, 0x1dae14350429b440000, 0x2a2eb0a0c429b440000, 0x2ba5b0a60429b440000, 0x171d98214429b440000, 0x1d68283b0429b440000, 0x1d683a2ac429b440000, 0x1b2d06a62429b440000, 0x16e83ad50429b440000, 0x1ba83ab50429b440000, 0x151dc5094429b440000, 0x150506d70429b440000, 0x152507674429b440000, 0x1565074ac429b440000, 0x1528280ae429b440000, 0x1b28a6a62429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row158 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 265], checked_leaf (checkRow_sound (codes := [0x4b35a0888329b440000, 0x1b2c3ac40329b440006, 0x1dae14450329b440000, 0x2ba5b0a80329b440000, 0x1ba036050329b440000, 0x1d7034450329b440000, 0x1a2d86a10329b440000, 0x4b2cd4c40329b440000, 0x1b6636440329b440000, 0x556095030329b440000, 0x4a2eb0c01329b440000, 0x1d6c064a1329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row157 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 266], checked_leaf (checkRow_sound (codes := [0x4b35a0388129b440000, 0x1b2cb9c40129b440006, 0x2a2eb140c129b440000, 0x2ba5b1380129b440000, 0x65b0a9cb0129b440000, 0x659e115b0129b440000, 0x59459ab50129b440000, 0x692d9284c129b440000, 0x556095070129b440000, 0x582696b01129b440000, 0x6906b280d129b440000, 0x5966b2061129b440000, 0x2834b10ac129b440000, 0x2b2d99380129b440000, 0x27b316c50129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row156 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529, 522], checked_leaf (checkRow_sound (codes := [0x7171da0588429b440020, 0x7636599d40429b4400c6, 0x149d2ea2c4c429b440160, 0x715ac563a0429b440020, 0xf196635d40429b440040, 0x19951ea5094429b440000, 0x171c3536b42429b4400e0, 0x171b053a84e429b440040, 0x1a950505562429b440000, 0x171a2d86301429b440000, 0x1a9728a6881429b440000, 0x1a97ab96881429b440000, 0x171a343604c429b440020, 0x715768a3a0429b440020, 0x1995b311594429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row155 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 529], checked_children (n := 0) [row156, row157, row158, row159, row160] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row154 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 259], checked_leaf (checkRow_sound (codes := [0x5da512334229b440001, 0x5da594330229b440001, 0x6b651202c229b440000, 0x1d6416b30229b440001, 0x4335358b0229b440000, 0x6b6e92320229b440000, 0x522c3250c229b440000, 0x6bad92320229b440000, 0x6b7592304229b440000, 0x66e0b4430229b440000, 0x6b60b5c30229b440000, 0x636530570229b440000, 0x63ad34470229b440000, 0x623536c70229b440000, 0x62253608c229b440000, 0x6bac02330229b440000, 0x679896084229b440000, 0x53ae30570229b440000, 0x6b6e10384229b440000, 0x633522c81a29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row153 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 261], checked_leaf (checkRow_sound (codes := [0x6bac12068129b440000, 0x5d6e12b50129b440000, 0x5d76a2350129b440000, 0x6b651204c129b440000, 0x292eb1560129b440000, 0x2b2da1310129b440000, 0x6b6e92340129b440000, 0x5da89254c129b440000, 0x2dad11570129b440000, 0x66e0b4450129b440000, 0x6b60b5c50129b440000, 0x659d115b0129b440000, 0x5970b2061129b440000, 0x5928b2861129b440000, 0x59758040d129b440000, 0x6bac02350129b440000, 0x275ca0550129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row152 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 265], checked_leaf (checkRow_sound (codes := [0x575c120a8129b440000, 0x5d6e12950329b440000, 0x542aba110329b440000, 0x279db1420529b440000, 0x2a36b1310129b440000, 0x433535850529b440000, 0x6b6e92140329b440000, 0x275d99030529b440000, 0x6b7592340129b440000, 0x63ad34450329b440000, 0x522d3ac50329b440000, 0x5423950b0129b440000, 0x579896021429b440000, 0x4360860a1329b440000, 0x538584481329b440000, 0x6bac02150329b440000, 0x5526aab80129b440000, 0x277316c50129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row151 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 266], checked_leaf (checkRow_sound (codes := [0x575c10528429b440000, 0x5d6e15950429b440000, 0x6b651014c429b440000, 0x279daa520429b440000, 0x2a2dc9910429b440000, 0x66e0b4150429b440000, 0x659c15434429b440000, 0x63ad283b0429b440000, 0x6375283b0429b440000, 0x63053404e429b440000, 0x550315522429b440000, 0x579c14031429b440000, 0x5384a440d429b440000, 0x574394421429b440000, 0x576b10405429b440000, 0x679c14046429b440000, 0x630634441c29b440000, 0x277316a30429b440000, 0x274382a84429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row150 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 268], checked_leaf (checkRow_sound (codes := [0x4330a2b50129b440000, 0x537595c40129b440000, 0x522c9284c129b440000, 0x222d8ab10129b440000, 0x537591d40129b440000, 0x62e0a2550129b440000, 0x6360ae550129b440000, 0x635c0aeb0129b440000, 0x636582b50129b440000, 0x63ada2350129b440000, 0x522dd6350129b440000, 0x6225b044c129b440000, 0x522588570129b440000, 0x63a88abb0129b440000, 0x5328b0381129b440000, 0x4360903a1129b440000, 0x522cb040d129b440000, 0x538582461129b440000, 0x6384b1d50129b440000, 0x235e82ab0129b440000, 0x2365ca3a0129b440000, 0x232cd4281929b440000, 0x2344b2a70129b440000, 0x230594270129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row149 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 273], checked_leaf (checkRow_sound (codes := [0x57588052a429b440000, 0x4d450e942429b440000, 0x674096942429b440000, 0x457056b22429b440000, 0x2a2db1322429b440000, 0x623535d42429b440000, 0x6760d3142c29b440000, 0x275d19522429b440000, 0x575c12844429b440000, 0x6b60b5950429b440000, 0x659c15434429b440000, 0x522d3ab50429b440000, 0x62253604c429b440000, 0x442bb1034429b440000, 0x63a0a5474429b440000, 0x4d7511d21429b440000, 0x6366065a1429b440000, 0x576b82005429b440000, 0x6b7510344429b440000, 0x274382c44429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row148 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 517], checked_leaf (checkRow_sound (codes := [0x176b2d11828429b440000, 0x1316ecd6940429b440041, 0xf1d2cac154429b4400e1, 0x7632c1684c429b440020, 0x7271dd1034429b440020, 0x723a581314429b440020, 0x17638536b42429b440040, 0x1753052284e429b440040, 0x17232d05562429b440000, 0x19e2e830554429b440020, 0xf632831d54429b440040, 0x19631d054d4429b440020, 0x1ad328a6061429b440000, 0x174320a6861429b440000, 0x1ad328a440d429b440000, 0x132345393b0429b440060, 0x19a31ea0454429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row147 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530, 521], checked_leaf (checkRow_sound (codes := [0x176bac12028329b440000, 0x65d6e12950329b440160, 0x65d76a2150329b440160, 0x13292eb1520329b440020, 0x7537696850329b440021, 0x17433034550329b440020, 0x176b6e92140329b440000, 0x17222d85510329b440000, 0x1323ad310b0329b440040, 0x12e3ad34450329b440020, 0x13623536c50329b440020, 0x195225850b0329b440000, 0x1ad328a6081329b440000, 0x174b6096021329b440000, 0x1ad34684481329b440000, 0x176bac02150329b440000, 0x132375314a0329b440020, 0x1aa344a6550329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row146 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 530], checked_children (n := 0) [row147, row148, row149, row150, row151, row152, row153, row154] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row145 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 265], checked_leaf (checkRow_sound (codes := [0x1b28b1888129b440000, 0x1b6ecc450129b440000, 0x5556b2c20329b440001, 0x6595cc430529b440000, 0x23a585580329b440000, 0x1b36b1380129b440000, 0x1ba5b1850129b440000, 0x16f5584b0129b440000, 0x2b35b1420329b440000, 0x179e950b0129b440000, 0x1a24b5310129b440000, 0x179db2c40129b440000, 0x658554430329b440000, 0x1b75a1c50129b440000, 0x15b0885b0129b440000, 0x1434aa870129b440000, 0x1a34b1c01129b440000, 0x1718b6081129b440000, 0x1b60b1881129b440000, 0x2ba815430329b440000, 0x1b74b5310129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row144 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 266], checked_leaf (checkRow_sound (codes := [0x53a094388129b440000, 0x5326b5c40129b440001, 0x6320b444c129b440000, 0x23a58ab80129b440000, 0x23a4a9d80129b440000, 0x53358ec40129b440000, 0x62f494550129b440000, 0x535e886b0129b440000, 0x53ae883b0129b440000, 0x53a596340129b440000, 0x634494350129b440000, 0x6365b044c129b440000, 0x53a888570129b440000, 0x53b4a8570129b440000, 0x4224b6301129b440000, 0x63a516381129b440000, 0x53459040d129b440000, 0x5366b0381129b440000, 0x52349604c129b440000, 0x23a589ca0129b440000, 0x53989ad50129b440001, 0x2360b6281929b440000, 0x23b3162b0129b440000, 0x237016270129b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row143 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 273], checked_leaf (checkRow_sound (codes := [0x1a2ca190a429b440000, 0x1b6ecc842429b440000, 0x4595ce822429b440000, 0x2a34a102e429b440000, 0x23a4a53a0429b440000, 0x2b4581306429b440000, 0x1b85a1942429b440000, 0x16f5588a2429b440000, 0x2b748102ec29b440000, 0x179e151a2429b440000, 0x2bad15322429b440000, 0x537485d40429b440000, 0x45b441d34429b440000, 0x439d881d4429b440000, 0x179db2940429b440000, 0x1b75a1950429b440000, 0x6365b014c429b440000, 0x15b0a8434429b440000, 0x55688a064429b440000, 0x1a34b1901429b440000, 0x1b44a1911429b440000, 0x53459010d429b440000, 0x5366b0161429b440000, 0x2a25b102c429b440000, 0x2bacb1320429b440000, 0x2a2d91304429b440000, 0x2a2c15322429b440000, 0x23b312954429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row142 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 274], checked_leaf (checkRow_sound (codes := [0x1b60ac188429b440000, 0x659519d22429b440000, 0x2b68c842c429b440000, 0x23a52ab80429b440000, 0x2b6509884429b440000, 0x1c25ae950429b440000, 0x2b35a9c20429b440000, 0x282caa82c429b440000, 0x179ea8194429b440000, 0x2c35a9d30429b440000, 0x62f014d42429b440000, 0x55464c522429b440000, 0x539d08dc2429b440000, 0x65a554322429b440000, 0x15754c1a2429b440000, 0x6345a084e429b440000, 0x15b30ad22429b440000, 0x556c08306429b440000, 0x1718b4181429b440000, 0x1b60ac181429b440000, 0x53650088d429b440000, 0x5346a0b11429b440000, 0x2b2809c34429b440000, 0x659854530429b440000, 0x271d02a84429b440000, 0x2b68c9830429b440000, 0x23b314ab0429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row141 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532, 521], checked_leaf (checkRow_sound (codes := [0x1753a086888329b440020, 0x6adb554430329b440160, 0x75556b2c20329b440041, 0x6adb554430329b440160, 0x1723a585580329b440020, 0x1723ae85094329b440020, 0xb65a5b0530329b440000, 0x6ad6e42c30329b4400e0, 0x72b35b1420329b440040, 0x723ae950b0329b440000, 0x723a4d50b0329b440000, 0x1353a586c40329b440020, 0x12e58554430329b440020, 0x13643556c30329b440020, 0x1953a8881b0329b440000, 0x1953b4a81b0329b440000, 0x174224a6c01329b440000, 0x6e3a0b6081329b440000, 0x75368920a1329b440000, 0x72ba815430329b440040, 0x723b4b5510329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row140 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 532], checked_children (n := 0) [row141, row142, row143, row144, row145] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row139 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 259], checked_leaf (checkRow_sound (codes := [0x2d8eb4390149b440000, 0x2d0e12b94149b440000, 0x2d4d023b0149b440000, 0x2b0e1608c149b440000, 0x2b7682870149b440000, 0x2dae34390149b440000, 0x2b2e36380149b440000, 0x28299650c149b440000, 0x2c3436474149b440000, 0x2bad32b10149b440000, 0x2a253640c149b440000, 0x2ba836310149b440000, 0x2bac36380149b440000, 0x296102bb0149b440000, 0x275833510149b440000, 0x2da036474149b440000, 0x2b2832b10149b440000, 0x2944384a1949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row138 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 261], checked_leaf (checkRow_sound (codes := [0x452c3a3a0149b440006, 0x26ecb8d10149b440000, 0x2c2d36310149b440000, 0x2a2cb8c0c149b440000, 0x2ba586c60149b440000, 0x2b3594b80149b440000, 0x2b2da0b10149b440000, 0x1da6ac4b0149b440000, 0x2b34b4b80149b440000, 0x2b359488c149b440000, 0x2dad10d70149b440000, 0x1c36b2bb0149b440000, 0x2d04b4d8c149b440000, 0x1c3696bb0149b440000, 0x296500bb0149b440000, 0x275ca0530149b440000, 0x1da616d70149b440000, 0x296096c21949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row137 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 265], checked_leaf (checkRow_sound (codes := [0x550cb7420349b440006, 0x234cd4d10349b440000, 0x2c2d36110349b440000, 0x2b2e94980349b440000, 0x2824d4b04549b440000, 0x2b3594b20449b440000, 0x2dae34430349b440000, 0x2bb1b2c20349b440000, 0x275d98830549b440000, 0x2c3532d30349b440000, 0x2a2ca6304449b440000, 0x2c2532d30349b440000, 0x296102d30349b440000, 0x2da832d30349b440000, 0x2d28a6584349b440000, 0x292e12524349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row136 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 266], checked_leaf (checkRow_sound (codes := [0x452cd19a0149b440006, 0x234cd5d10149b440000, 0x2824d4d0c149b440000, 0x2b2e94b80149b440000, 0x2824d5d04149b440000, 0x2b3595c20149b440000, 0x2a26b488c149b440000, 0x2b30b5884149b440000, 0x2ba4b5980149b440000, 0x239d234b0149b440000, 0x2820bac05949b440000, 0x236036c81949b440000, 0x296616c64149b440000, 0x27b316c30149b440000, 0x237006c70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row135 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 268], checked_leaf (checkRow_sound (codes := [0x2db5a1c30149b440000, 0x297495d20149b440000, 0x2a269602c149b440000, 0x1a2d94b10149b440000, 0x2c3596b30149b440000, 0x2a2cb1c04149b440000, 0x2a25b202c149b440000, 0x2ba8b1830149b440000, 0x1a2cb5910149b440000, 0x297415d30149b440000, 0x235e829b0149b440000, 0x2da896b30149b440000, 0x2d28b2b84149b440000, 0x292c17421949b440000, 0x282582505949b440000, 0x2344b0d70149b440000, 0x230594170149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row134 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 273], checked_leaf (checkRow_sound (codes := [0x152c39ca0149b440006, 0x1825d9d10149b440000, 0x2a2eb0c0c149b440000, 0x2ba5b0b80149b440000, 0x175cb80b0149b440000, 0x1d652e0b0149b440000, 0x1a2c3a88c149b440000, 0x1a2d86b10149b440000, 0x175d1a0b0149b440000, 0x2a26b488c149b440000, 0x2ba4b4b80149b440000, 0x1a2ca6b10149b440000, 0x1da8ba3b0149b440000, 0x27b316c30149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row133 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 274], checked_leaf (checkRow_sound (codes := [0x26edd2910149b440000, 0x2c2db1910149b440000, 0x2a2dd210c149b440000, 0x279db2520149b440000, 0x2a36b1910149b440000, 0x2b2da1830149b440000, 0x2b34b5980149b440000, 0x2b359418c149b440000, 0x275d98530149b440000, 0x2ba4b5980149b440000, 0x2ba595884149b440000, 0x2965019b0149b440000, 0x27189a884149b440000, 0x275ca0530149b440000, 0x2d20d5994149b440000, 0x2b6095884149b440000, 0x232c3a881949b440000, 0x277316c30149b440000, 0x274382c84149b440000, 0x230586870149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row132 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 276], checked_leaf (checkRow_sound (codes := [0x2b6ec1c30149b440000, 0x232e85c14149b440000, 0x2d6811d30149b440000, 0x2b30b042c149b440000, 0x23a586b80149b440000, 0x1b36b1980149b440000, 0x2b6511884149b440000, 0x2db5a1c30149b440000, 0x2b35b1c20149b440000, 0x282cb282c149b440000, 0x179e941b0149b440000, 0x1a24b5910149b440000, 0x2bad95830149b440000, 0x2a25b202c149b440000, 0x2bacb1c20149b440000, 0x2a2d91c04149b440000, 0x296015d30149b440000, 0x27589a830149b440000, 0x271d02c84149b440000, 0x1b66b5910149b440000, 0x2b2895830149b440000, 0x2360b6181949b440000, 0x23b3161b0149b440000, 0x237016170149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row131 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 289], checked_leaf (checkRow_sound (codes := [0x458cba520349b440006, 0x2c3534c10349b440000, 0x2824d4d04349b440000, 0x29a494d20349b440000, 0x2b2982884349b440000, 0x2d6636030349b440000, 0x2c2c33434349b440000, 0x2a2d86404349b440000, 0x2c2cb0ca4349b440000, 0x2ba032830349b440000, 0x2ba532c20349b440000, 0x2a2d32404349b440000, 0x2d2833434349b440000, 0x2d68864a4349b440000, 0x2968908a4349b440000, 0x2905b20a4349b440000, 0x2974b20a0b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row130 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 522], checked_leaf (checkRow_sound (codes := [0x17452cd19a0149b4400e6, 0x13234cd5d10149b440020, 0x72824d4d0c149b440020, 0x72b2e94b80149b440020, 0x132824d5d04149b440020, 0x132b3595c20149b440020, 0x72a26b488c149b440020, 0x132b30b5884149b440020, 0x72ba4b5980149b440020, 0x19a39d234b0149b440020, 0x12a820bac05949b440020, 0x1aa36036c81949b440000, 0x1aa96616c64149b440000, 0x1aa7b316c30149b440000, 0x1aa37006c70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row129 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 524], checked_leaf (checkRow_sound (codes := [0x12adb5a1c30149b4400e0, 0x13297495d20149b440040, 0x172a269602c149b440020, 0xb1a2d94b10149b440000, 0x132c3596b30149b4400e0, 0x172a2cb1c04149b440000, 0x172a25b202c149b440040, 0x172ba8b1830149b440020, 0xb1a2cb5910149b440000, 0x7297415d30149b440060, 0x19a35e829b0149b440000, 0x172da896b30149b4400c0, 0x1aad28b2b84149b4400c0, 0x1aa92c17421949b440020, 0x1aa82582505949b440000, 0x1aa344b0d70149b440000, 0x1aa30594170149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row128 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 530], checked_leaf (checkRow_sound (codes := [0x1326edd2910149b440020, 0x132c2db1910149b4400c0, 0x132a2dd210c149b440020, 0x13279db2520149b440020, 0x72a36b1910149b440020, 0x132b2da1830149b440020, 0x72b34b5980149b440040, 0x72b359418c149b440040, 0x17275d98530149b440000, 0x72ba4b5980149b440020, 0xf2ba595884149b440040, 0x72965019b0149b440040, 0x1aa7189a884149b440020, 0x1aa75ca0530149b440000, 0x72d20d5994149b4400c0, 0x172b6095884149b440020, 0x1aa32c3a881949b440020, 0x1aa77316c30149b440000, 0x1aa74382c84149b440000, 0x1aa30586870149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row127 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577, 532], checked_leaf (checkRow_sound (codes := [0x6ab6ec1c30149b440160, 0x17232e85c14149b440020, 0x132d6811d30149b4400c0, 0x172b30b042c149b440020, 0x1723a586b80149b440020, 0xb1b36b1980149b440000, 0x172b6511884149b440020, 0x6adb5a1c30149b4400e0, 0x72b35b1c20149b440040, 0x7282cb282c149b440040, 0xb179e941b0149b440000, 0xb1a24b5910149b440000, 0x72bad95830149b440040, 0x72a25b202c149b440040, 0x172bacb1c20149b440020, 0x172a2d91c04149b440000, 0x7296015d30149b440040, 0x1aa7589a830149b440020, 0x1aa71d02c84149b440000, 0xb1b66b5910149b440000, 0x172b2895830149b440020, 0x1aa360b6181949b440000, 0x19a3b3161b0149b440000, 0x1aa37016170149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row126 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 577], checked_children (n := 0) [row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row125 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 259], checked_leaf (checkRow_sound (codes := [0x554eb8390149b440000, 0x554eb2b80149b440001, 0x554eb8390149b440000, 0x6508b288c149b440000, 0x657416870149b440000, 0x65a835d90149b440000, 0x64e022cb0149b440000, 0x55b1a1d90149b440000, 0x65ad22c70149b440000, 0x45a536c60149b440000, 0x654534470149b440000, 0x6431b6c70149b440000, 0x65719058c149b440000, 0x542532c0c149b440000, 0x453036b10149b440000, 0x55ac32b80149b440000, 0x6581b6b90149b440000, 0x6598360b0149b440000, 0x557432b80149b440000, 0x55ae103b0149b440000, 0x650522c81949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row124 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 261], checked_leaf (checkRow_sound (codes := [0x55719ab10149b440000, 0x5564c63a0149b440001, 0x5429d6310149b440000, 0x64253250c149b440000, 0x45a436560149b440000, 0x45a4a63a0149b440000, 0x552d06b10149b440000, 0x5534a5d80149b440000, 0x64e0a0cb0149b440000, 0x6560a5cb0149b440000, 0x641dd0db0149b440000, 0x556414170149b440000, 0x552c0458c149b440000, 0x15ad803b0149b440000, 0x65ac063b0149b440000, 0x641e969b0149b440000, 0x1575103b0149b440000, 0x557582181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row123 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 265], checked_leaf (checkRow_sound (codes := [0x55719a910349b440000, 0x454eb2520349b440001, 0x54219a910349b440000, 0x45a436520349b440000, 0x6434a6504349b440000, 0x65ac86034349b440000, 0x453436520349b440000, 0x654534430349b440000, 0x1566321a0349b440000, 0x556094130349b440000, 0x442686884349b440000, 0x556404584349b440000, 0x6581b6c30349b440000, 0x456538330549b440000, 0x452504584349b440000, 0x5574a2184349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row122 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 266], checked_leaf (checkRow_sound (codes := [0x452e919a0149b440001, 0x64359290c149b440000, 0x45a4b0ba0149b440000, 0x6434b2b04149b440000, 0x45a4b1d20149b440000, 0x5534ae980149b440000, 0x44f5981b0149b440000, 0x559e94530149b440000, 0x65a4b4384149b440000, 0x556414330149b440000, 0x55a4b4b80149b440000, 0x4341983b0149b440000, 0x652d9418c149b440000, 0x556094170149b440000, 0x53b434570149b440000, 0x5426b488c149b440000, 0x5530b5884149b440000, 0x55a4b5980149b440000, 0x53583a6b0149b440001, 0x642896405949b440000, 0x557582421949b440000, 0x5574a2464149b440000, 0x55b316530149b440000, 0x537006570149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row121 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 268], checked_leaf (checkRow_sound (codes := [0x65a8aec30149b440000, 0x64e016530149b440000, 0x65a0ae530149b440000, 0x155e829b0149b440000, 0x65ad16330149b440000, 0x552d02384149b440000, 0x15a4b4b80149b440000, 0x6545a2330149b440000, 0x15a4acd80149b440000, 0x1424d418c149b440000, 0x142594170149b440000, 0x442694464149b440000, 0x1528b4330149b440000, 0x54259602c149b440000, 0x4530b5830149b440000, 0x142cb5910149b440000, 0x6544b1d30149b440000, 0x635894eb0149b440000, 0x556696320149b440000, 0x456696304149b440000, 0x650516421949b440000, 0x554582405949b440000, 0x436606d70149b440000, 0x530580d70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row120 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 273], checked_leaf (checkRow_sound (codes := [0x5569b9c10149b440000, 0x142599d10149b440000, 0x642d86c0c149b440000, 0x55a586b80149b440000, 0x159ca30b0149b440000, 0x152635d80149b440000, 0x15b521cb0149b440000, 0x155cc45b0149b440000, 0x5564c6b80149b440000, 0x15a435d80149b440000, 0x652d9418c149b440000, 0x556094170149b440000, 0x1528a6870149b440000, 0x14253688c149b440000, 0x55a4a6b80149b440000, 0x142ca6b10149b440000, 0x1575103b0149b440000, 0x55b3161b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row119 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 274], checked_leaf (checkRow_sound (codes := [0x5566919a0149b440001, 0x64259290c149b440000, 0x45a4b2b20149b440000, 0x643595910149b440000, 0x552d15830149b440000, 0x64e0a21b0149b440000, 0x6560ae1b0149b440000, 0x659d12d30149b440000, 0x63ad223b0149b440000, 0x63ad223b0149b440000, 0x55a4ae980149b440000, 0x62243458c149b440000, 0x542394530149b440000, 0x63a886bb0149b440000, 0x65ac119b0149b440000, 0x651894584149b440000, 0x641e96d30149b440000, 0x5534b5980149b440000, 0x556095884149b440000, 0x630422d81949b440000, 0x436606d70149b440000, 0x554382584149b440000, 0x530584570149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row118 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 276], checked_leaf (checkRow_sound (codes := [0x557595c20149b440001, 0x65059442c149b440000, 0x155cb7180149b440000, 0x153595980149b440000, 0x556095884149b440000, 0x55b58ec20149b440000, 0x44f4c2d30149b440000, 0x55b50ec30149b440000, 0x535e80eb0149b440000, 0x53ae80bb0149b440000, 0x159d9a1a0149b440000, 0x6585a2330149b440000, 0x6435b6330149b440000, 0x657482c2c149b440000, 0x15b082d30149b440000, 0x1434b4330149b440000, 0x556890384149b440000, 0x54259602c149b440000, 0x55ac95c20149b440000, 0x4424b5c04149b440000, 0x6585b5c30149b440000, 0x6598b0530149b440000, 0x6518b6584149b440000, 0x1574b5910149b440000, 0x55ae81d30149b440000, 0x5360b0d81949b440000, 0x53ab10eb0149b440000, 0x537010d70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row117 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 289], checked_leaf (checkRow_sound (codes := [0x55a99a910349b440000, 0x5431d4c10349b440000, 0x642586504349b440000, 0x45a4a6520349b440000, 0x5561120a4349b440000, 0x6520a7194349b440000, 0x55b1a2c30349b440000, 0x65a4b4184349b440000, 0x556414130349b440000, 0x1531a31b0349b440000, 0x55a4a6980349b440000, 0x142636034349b440000, 0x556036084349b440000, 0x55a0a6884349b440000, 0x4566861a0349b440000, 0x442436c04349b440000, 0x4560a71b0349b440000, 0x152037194349b440000, 0x556086884349b440000, 0x152e80510b49b440000, 0x142c96806349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row116 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 296], checked_leaf (checkRow_sound (codes := [0x447593520349b440001, 0x556193520349b440000, 0x642533504349b440000, 0x556433520349b440000, 0x4508b30a4349b440000, 0x458cb3520349b440000, 0x650116530349b440000, 0x642e86d30349b440000, 0x656c10ca4349b440000, 0x5560224a4349b440000, 0x55a193520349b440000, 0x4531d4530349b440000, 0x5424a4530349b440000, 0x4424344a4349b440000, 0x6429964a4349b440000, 0x45053a0a4349b440000, 0x55619a520349b440000, 0x4421ba504349b440000, 0x6544844a4349b440000, 0x6541964a4349b440000, 0x554590ca4349b440000, 0x5505064a4349b440000, 0x154590414b49b440000, 0x557090414b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row115 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 321], checked_leaf (checkRow_sound (codes := [0x5571d5910449b440000, 0x454eb1d20449b440001, 0x5421d5910449b440000, 0x64253290c449b440000, 0x45a436b20449b440000, 0x6434a6b04449b440000, 0x45a4a5d20449b440000, 0x5561118a4449b440000, 0x6545871a2449b440000, 0x554086b06449b440000, 0x1540d9d06449b440000, 0x1558b2e22449b440000, 0x654435d30449b440000, 0x6558908a4449b440000, 0x655832ca4449b440000, 0x1568933a4449b440000, 0x4568873a4449b440000, 0x4568858a4449b440000, 0x6568901a4449b440000, 0x65a886ca4449b440000, 0x5574a2164449b440000, 0x5503a0ca4449b440000, 0x142b125a0c49b440000, 0x152816c64449b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row114 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 517], checked_leaf (checkRow_sound (codes := [0x1355719ab10149b4400c0, 0x135564c63a0149b440041, 0x135429d6310149b4400c0, 0x1764253250c149b440020, 0x1745a436560149b440020, 0x1745a4a63a0149b440020, 0x13552d06b10149b440020, 0xf5534a5d80149b440040, 0x19e4e0a0cb0149b440020, 0x76560a5cb0149b440040, 0x5e41dd0db0149b440040, 0x1ad56414170149b440000, 0x17552c0458c149b440040, 0x1715ad803b0149b440000, 0x765ac063b0149b440040, 0x5e41e969b0149b440040, 0x171575103b0149b440000, 0x1ad57582181949b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row113 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 521], checked_leaf (checkRow_sound (codes := [0x1355719a910349b4400c0, 0x7454eb2520349b440041, 0x1754219a910349b4400c0, 0x1745a436520349b440020, 0x136434a6504349b440020, 0x1765ac86034349b440020, 0x17453436520349b440020, 0x12e54534430349b440020, 0x131566321a0349b440020, 0x1ad56094130349b440000, 0x1ac42686884349b440000, 0x17556404584349b440020, 0x76581b6c30349b440040, 0x17456538330549b440000, 0x17452504584349b440000, 0x1ad574a2184349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row112 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 524], checked_leaf (checkRow_sound (codes := [0xf65a8aec30149b440040, 0x19e4e016530149b440020, 0xf65a0ae530149b440040, 0x19955e829b0149b440000, 0x1ae5ad16330149b440020, 0x1ad52d02384149b440000, 0x1715a4b4b80149b440020, 0x12e545a2330149b440020, 0x1715a4acd80149b440020, 0x1a9424d418c149b440020, 0x1a942594170149b440000, 0x1ac42694464149b440000, 0x1a9528b4330149b440000, 0x1754259602c149b440040, 0x174530b5830149b440020, 0x17142cb5910149b440000, 0x76544b1d30149b440060, 0x19635894eb0149b440020, 0x13556696320149b440020, 0x17456696304149b440000, 0x12e50516421949b440020, 0x1ad54582405949b440000, 0x19436606d70149b440000, 0x19530580d70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row111 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 529], checked_leaf (checkRow_sound (codes := [0x75569b9c10149b4400c0, 0x7142599d10149b4400c0, 0x7642d86c0c149b440020, 0x755a586b80149b440020, 0x19959ca30b0149b440000, 0xf152635d80149b440040, 0xf15b521cb0149b440040, 0x19955cc45b0149b440000, 0x75564c6b80149b440020, 0x1715a435d80149b440020, 0x6e52d9418c149b440020, 0x1ad56094170149b440000, 0x1a9528a6870149b440000, 0x1314253688c149b440040, 0x755a4a6b80149b440020, 0x17142ca6b10149b440000, 0x71575103b0149b440020, 0x19d5b3161b0149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row110 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 532], checked_leaf (checkRow_sound (codes := [0x7557595c20149b440041, 0x1765059442c149b440020, 0x19955cb7180149b440000, 0x17153595980149b440020, 0x17556095884149b440020, 0x755b58ec20149b440040, 0x5c4f4c2d30149b440040, 0x755b50ec30149b440040, 0x19535e80eb0149b440000, 0x1953ae80bb0149b440000, 0x19959d9a1a0149b440000, 0x12e585a2330149b440020, 0x136435b6330149b440020, 0x1ae57482c2c149b440020, 0x1995b082d30149b440000, 0x1a9434b4330149b440000, 0x1ad56890384149b440000, 0x754259602c149b440040, 0x1755ac95c20149b440020, 0x174424b5c04149b440000, 0x76585b5c30149b440040, 0x15e598b0530149b440020, 0x19e518b6584149b440020, 0x171574b5910149b440000, 0x1755ae81d30149b440020, 0x195360b0d81949b440000, 0x1953ab10eb0149b440000, 0x19537010d70149b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row109 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 545], checked_leaf (checkRow_sound (codes := [0x1355a99a910349b4400c0, 0x75431d4c10349b4400c0, 0x13642586504349b440020, 0x1745a4a6520349b440020, 0x135561120a4349b440020, 0x1ae520a7194349b440020, 0x755b1a2c30349b440040, 0x1ae5a4b4184349b440020, 0x1ad56414130349b440000, 0x1a1531a31b0349b440000, 0x755a4a6980349b440020, 0x1a142636034349b440000, 0x1ad56036084349b440000, 0x1355a0a6884349b440020, 0x74566861a0349b440020, 0x17442436c04349b440000, 0x74560a71b0349b4400c0, 0x1a152037194349b4400c0, 0x17556086884349b440020, 0x1a952e80510b49b440000, 0x1a942c96806349b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row108 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578, 552], checked_leaf (checkRow_sound (codes := [0x19c47593520349b440021, 0x19d56193520349b440000, 0x11e42533504349b440020, 0x19d56433520349b440000, 0x19c508b30a4349b440000, 0x19c58cb3520349b440000, 0x19e50116530349b440020, 0x5e42e86d30349b440040, 0x19e56c10ca4349b440020, 0x19d560224a4349b440000, 0x19d5a193520349b440000, 0x11c531d4530349b440020, 0x19d424a4530349b440000, 0x19c424344a4349b440000, 0x15e429964a4349b440020, 0x19c5053a0a4349b440000, 0x19d5619a520349b440000, 0x15c421ba504349b440000, 0x15e544844a4349b440020, 0x19e541964a4349b440020, 0x19d54590ca4349b440000, 0x19d505064a4349b440000, 0x19954590414b49b440000, 0x19d57090414b49b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row107 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 578], checked_children (n := 0) [row108, row109, row110, row111, row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row106 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 259], checked_leaf (checkRow_sound (codes := [0x2d8d4ec10189b440000, 0x2971953a0189b440000, 0x2a0d9540c189b440000, 0x2ba995380189b440000, 0x2ba5a5304489b440000, 0x6985a5d30289b440000, 0x66c5a0c30289b440000, 0x6b45a5c30289b440000, 0x65a554164489b440000, 0x2a29b140c189b440000, 0x2c29b1474189b440000, 0x1c26b93a4489b440000, 0x5835c6b30289b440000, 0x2618a0e46c89b440000, 0x2981a1076189b440000, 0x5985c6b06289b440000, 0x2901b8455989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row105 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 261], checked_leaf (checkRow_sound (codes := [0x1985c2b50189b440000, 0x4d85a6b50189b440000, 0x5d4586c4c189b440000, 0x2b70a5670189b440000, 0x1ba0b5070189b440000, 0x6985a5d50189b440000, 0x66c5a0c50189b440000, 0x6b45a5c50189b440000, 0x5598a8eb0189b440000, 0x5560a8170189b440000, 0x557506e70189b440000, 0x457517170189b440000, 0x542d06c70189b440000, 0x642d14c8c189b440000, 0x4568444ac189b440000, 0x1575083d0189b440000, 0x2968053b0189b440000, 0x275d02950189b440000, 0x19ad19562189b440000, 0x29ad1a141989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row104 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 265], checked_leaf (checkRow_sound (codes := [0x2d8d4e830489b440000, 0x297195520389b440000, 0x2badc5030389b440000, 0x2ba995320489b440000, 0x2a2d31304489b440000, 0x1a2d32101389b440000, 0x522d20c11389b440000, 0x520526c11389b440000, 0x538520c81389b440000, 0x2c25a5584389b440000, 0x5835c6950389b440000, 0x2806a5316189b440000, 0x1941d53a2189b440000, 0x2944b6144389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row103 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 266], checked_leaf (checkRow_sound (codes := [0x6985ae950189b440000, 0x46c5c2950189b440000, 0x6598aa9d0189b440000, 0x65a554384189b440000, 0x5560a8330189b440000, 0x1a2d30b01489b440000, 0x522d20b11489b440000, 0x19053410d489b440000, 0x538520c61489b440000, 0x6b4600b85489b440000, 0x220daa88c189b440000, 0x2c25aab84189b440000, 0x1c2dd5c44489b440000, 0x2618b8a06489b440000, 0x2305a3281989b440000, 0x2946b6221989b440000, 0x2944b6264189b440000, 0x274314a84489b440000, 0x1583aad84489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row102 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 268], checked_leaf (checkRow_sound (codes := [0x43ad35850189b440000, 0x182d9484c189b440000, 0x1a2dc8b10189b440000, 0x237429ca0189b440000, 0x2a2d89c04189b440000, 0x1986acd50189b440000, 0x64c216530189b440000, 0x63452e550189b440000, 0x155e429b0189b440000, 0x632d06354189b440000, 0x5528423a4189b440000, 0x1a2d90b01189b440000, 0x6345a2311189b440000, 0x1b050cc15189b440000, 0x1905a210d189b440000, 0x538506461189b440000, 0x1a2dc888c189b440000, 0x2bad09c22189b440000, 0x1a2da9910189b440000, 0x236e298a2189b440000, 0x221dc0a16189b440000, 0x29a8aab22189b440000, 0x282d0ab06189b440000, 0x2928ba221989b440000, 0x282d16205989b440000, 0x237006a62189b440000, 0x2305a0a70189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row101 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 273], checked_leaf (checkRow_sound (codes := [0x1d69ae050189b440000, 0x2a0d9502c489b440000, 0x1da8353b0189b440000, 0x575886844489b440000, 0x4b05c5954489b440000, 0x6b45a5950489b440000, 0x155e285b0189b440000, 0x1a2d32301189b440000, 0x520526b11489b440000, 0x19053440d189b440000, 0x6b4600c65489b440000, 0x2a29b102c489b440000, 0x1c2dd2b44489b440000, 0x2a21b5304489b440000, 0x2b40a5306489b440000, 0x274314c44489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row100 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 274], checked_leaf (checkRow_sound (codes := [0x26f58a1a0189b440000, 0x22298a0ac189b440000, 0x2badc8330189b440000, 0x23a989ca0189b440000, 0x2ba5a9884189b440000, 0x66c5a2150189b440000, 0x6b45ae150189b440000, 0x6598cad30189b440000, 0x6965a0b44489b440000, 0x522d22311189b440000, 0x520536311189b440000, 0x62053640d189b440000, 0x538522461189b440000, 0x6b4602385189b440000, 0x582ed5950189b440000, 0x2618ba206189b440000, 0x2618b4232989b440000, 0x5945d5942189b440000, 0x2b40a9c06189b440000, 0x2201ba215989b440000, 0x230536274189b440000, 0x274316284189b440000, 0x230534270189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row99 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 276], checked_leaf (checkRow_sound (codes := [0x26eeab030189b440000, 0x2a2caa02c189b440000, 0x161dca910189b440000, 0x1a25a9910189b440000, 0x29a589834189b440000, 0x43352e540189b440000, 0x64f2a2530189b440000, 0x55720e530189b440000, 0x535e40eb0189b440000, 0x536640bb0189b440000, 0x161d96101189b440000, 0x161da2111189b440000, 0x1b450e111189b440000, 0x534580c0d189b440000, 0x43aca0b81189b440000, 0x2a2d8a02c189b440000, 0x2758cb522189b440000, 0x2a25a9c04189b440000, 0x282d09832989b440000, 0x2758d6222189b440000, 0x261db8206189b440000, 0x1805c9916189b440000, 0x2a28a9c22189b440000, 0x2345a0a11989b440000, 0x222b18aa2189b440000, 0x222c14a62189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row98 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 289], checked_leaf (checkRow_sound (codes := [0x1d69a6050389b440000, 0x2c2999434389b440000, 0x2a2d31404389b440000, 0x2c26a5584389b440000, 0x6985a6950389b440000, 0x6b45a6150389b440000, 0x65a554184389b440000, 0x5560a8130389b440000, 0x1a2d30b01489b440000, 0x1b41a2111389b440000, 0x538520c61489b440000, 0x6b4600c85389b440000, 0x2c25a5384589b440000, 0x1a2db14c4389b440000, 0x2a21b5404389b440000, 0x5945c6942389b440000, 0x1801b9116389b440000, 0x2b40a5406389b440000, 0x2944b4444389b440000, 0x1905b7444389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row97 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 296], checked_leaf (checkRow_sound (codes := [0x278caa520389b440000, 0x26352a910389b440000, 0x278caac20389b440000, 0x26298ac04389b440000, 0x270528584389b440000, 0x662d3a950389b440000, 0x662d06150389b440000, 0x558547530389b440000, 0x676d10c44389b440000, 0x558540d30389b440000, 0x162990d01389b440000, 0x6229a2511389b440000, 0x5341064a1389b440000, 0x574606405389b440000, 0x2c2d2ab84489b440000, 0x1a2d89cc4589b440000, 0x260daac04389b440000, 0x2605c6206389b440000, 0x260db8206389b440000, 0x2745b0a84389b440000, 0x2740a6284389b440000, 0x2745a2284389b440000, 0x1746ba284389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row96 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 304], checked_leaf (checkRow_sound (codes := [0x69ad3414c489b440000, 0x26f528434489b440000, 0x26f528194489b440000, 0x26c1a84a4489b440000, 0x26c528584489b440000, 0x158a0cd94489b440000, 0x44ee40e34489b440000, 0x64ea14d84489b440000, 0x5541423a4489b440000, 0x1969d4b01489b440000, 0x59680602d489b440000, 0x422907381489b440000, 0x582d06305489b440000, 0x454ac1c34489b440000, 0x454141ca4489b440000, 0x554221d84489b440000, 0x220d07281c89b440000, 0x2829a2205c89b440000, 0x441d54d84489b440000, 0x2618a62a4489b440000, 0x2229a0a70489b440000, 0x275dc22a0c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row95 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 321], checked_leaf (checkRow_sound (codes := [0x2d8d76030289b440000, 0x297195d20289b440000, 0x2a0d9602c289b440000, 0x2badc4330289b440000, 0x2ba995c20289b440000, 0x2a2d31c04289b440000, 0x2ba5a5884289b440000, 0x2968041ae289b440000, 0x2758044a6289b440000, 0x2975059a2289b440000, 0x2971018a6289b440000, 0x294815d30289b440000, 0x275917422289b440000, 0x275902ca4289b440000, 0x29a916b22289b440000, 0x282d22b06289b440000, 0x2a2915c22289b440000, 0x2a281a985a89b440000, 0x2a2d02931a89b440000, 0x2a2e02966289b440000, 0x262bc2922289b440000, 0x282c02c66a89b440000, 0x222c22962289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row94 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 322], checked_leaf (checkRow_sound (codes := [0x65852f1b0289b440000, 0x64c116530289b440000, 0x6581ae530289b440000, 0x5598a7530289b440000, 0x65a5a0b84289b440000, 0x5560a0b30289b440000, 0x4568221ac289b440000, 0x556022b84289b440000, 0x1566c1d84289b440000, 0x456101ca4289b440000, 0x4541a1d22289b440000, 0x6558060a6289b440000, 0x4559140a6289b440000, 0x4529c1c34289b440000, 0x4568223a4289b440000, 0x552821d84289b440000, 0x6528a0885a89b440000, 0x642d14831a89b440000, 0x642e14866289b440000, 0x55ab040a6289b440000, 0x152b028b0a89b440000, 0x142cb4066289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row93 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 515], checked_leaf (checkRow_sound (codes := [0x1aad8d4ec10189b4400c0, 0x12a6cdd5610189b440000, 0x72a0d9540c189b440040, 0x1729a1b13a0189b440020, 0x136935a6b04289b440000, 0xf6985a5d30289b440040, 0x1ae6c5a0c30289b440020, 0x76b45a5c30289b440040, 0x1a679db01a4289b440020, 0x172a29b140c189b440040, 0x72c29b1474189b440100, 0x1a9c2dd2b84289b4400c0, 0x75835c6b30289b440040, 0x175618c0ca6289b440020, 0x172981a1076189b440040, 0xf5985c6b06289b440040, 0x172901b8455989b440040]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row92 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 521], checked_leaf (checkRow_sound (codes := [0x1aa94143530389b4400c0, 0x13297195520389b440040, 0x172badc5030389b440000, 0x1aa9a995320689b440000, 0x1729a8310a4389b440000, 0x171a2d32101389b440000, 0x1ad22d20c11389b440000, 0x17520526c11389b440040, 0x1ad38520c81389b440000, 0x132c25a5584389b440100, 0x75835c6950389b440040, 0x72806a5316189b440020, 0xb1941d53a2189b440000, 0x1aa944b6144389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row91 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 529], checked_leaf (checkRow_sound (codes := [0x1a9d69ae050189b4400c0, 0x131829b284c189b440040, 0x191da8353b0189b4400c0, 0xb1718d5094189b440000, 0xf1981d5d50189b440040, 0xf1981d5d50189b440040, 0x19955e285b0189b440000, 0x171a2d32301189b440000, 0x131b0521c15189b440000, 0x1a99053440d189b440000, 0x12e92eb4161189b440000, 0xb1a29b908c189b440000, 0x72975053a2189b440020, 0xb1a2d35310189b440000, 0xb19adc13a2189b440000, 0x1a262ba2142989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row90 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 545], checked_leaf (checkRow_sound (codes := [0x1a9d69a6050389b4400c0, 0x1aac2999434389b4400c0, 0x172a2d31404389b440000, 0x172c26a5584389b4400c0, 0xf4b05c6154389b440040, 0x76b45a6150389b440040, 0x1ae965a2144389b440020, 0x1ad560a8130389b440000, 0x131a3534c01389b440000, 0x171b41a2111389b440000, 0x1ac30620d81389b440000, 0x1ad905a0c05389b440000, 0x172c26a5584389b4400c0, 0x191a2db14c4389b4400c0, 0x132a21b5404389b440000, 0x75945c6942389b440020, 0xb1801b9116389b440000, 0x172b40a5406389b440020, 0x1aa944b4444389b440000, 0xa9905b7444389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row89 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 552], checked_leaf (checkRow_sound (codes := [0x17278caa520389b440040, 0x1726352a910389b440000, 0x17278caac20389b440020, 0x1726298ac04389b440000, 0x17270528584389b440020, 0x1a662d3a950389b440020, 0x1ae62d06150389b440020, 0x19d58547530389b440020, 0x1ae76d10c44389b440020, 0x19d58540d30389b440000, 0x131629b4c01389b440000, 0x5e229a2511389b440000, 0x19c30106d81389b440000, 0x1ad74606405389b440000, 0x1726352b584389b4400c0, 0x19162d8acc4389b4400c0, 0x13260daac04389b440000, 0x1aa605c6206389b440020, 0x12a60db8206389b440000, 0x1aa745b0a84389b440000, 0x1aa740a6284389b440000, 0x1aa745a2284389b440000, 0xa9746ba284389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row88 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580, 560], checked_leaf (checkRow_sound (codes := [0x74c253294c4a9b4400e0, 0x1329b4283344a9b440000, 0x1ac38d39c404a9b440000, 0x1326c1a85844a9b440000, 0x1346c5305444a9b440020, 0x768242e9544a9b440040, 0x1994f1421944a9b440000, 0x1ae96414b444a9b440020, 0x1ad541423844a9b440000, 0x1a1d01b4b814a9b4400c0, 0x13680406d2d4a9b440000, 0x1ad82e063214a9b440000, 0x12e92e14b214a9b440000, 0x131532a2b844a9b440020, 0x17450142b844a9b440000, 0x13550221d844a9b440020, 0x12a308c6a81ca9b440020, 0x1ac50142885ca9b440000, 0x1aa82c94a644a9b440000, 0x1a261886aa44a9b440000, 0x1aa38114a704a9b440000, 0x7261882ab0ca9b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row87 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 580], checked_children (n := 0) [row88, row89, row90, row91, row92, row93, row94, row95, row96, row97, row98, row99, row100, row101, row102, row103, row104, row105, row106] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row86 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 259], checked_leaf (checkRow_sound (codes := [0x45a156560189b440000, 0x438dc2970289b440000, 0x15615b160489b440000, 0x64315288c189b440000, 0x2a29a108e189b440000, 0x2941a1076189b440000, 0x1d44b93a4489b440000, 0x4b85a4322289b440000, 0x26c4b8844489b440000, 0x4569583b0189b440000, 0x578546a04491b440000, 0x2801ba055989b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row85 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 261], checked_leaf (checkRow_sound (codes := [0x16c536901489b440000, 0x534530861489b440000, 0x430526861489b440000, 0x43053480d489b440000, 0x2c25a558c189b440000, 0x2d81b53a4489b440000, 0x4585443a2189b440000, 0x26c4b6142989b440000, 0x452828564489b440000, 0x2a0536045c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row84 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 265], checked_leaf (checkRow_sound (codes := [0x45a156520389b440000, 0x438dc2950389b440000, 0x15615b180389b440000, 0x5544a8130389b440000, 0x44342a884389b440000, 0x1d8536981389b440000, 0x534530881389b440000, 0x1b6e32101389b440000, 0x53a830811389b440000, 0x2d85a5584389b440000, 0x4b85a4142389b440000, 0x456958330589b440000, 0x452828584389b440000, 0x2970b6144389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row83 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 266], checked_leaf (checkRow_sound (codes := [0x2da8b4b81191b440000, 0x63480ab81191b440000, 0x63880a88d191b440000, 0x275e161a1191b440000, 0x53a901071191b440000, 0x556e1ab30189b440000, 0x456e1ab30189b440000, 0x44150b42c191b440000, 0x542d1a464189b440000, 0x622d32b81189b440000, 0x4aa8a214c191b440000, 0x4568423a4189b440000, 0x296e099a2189b440000, 0x42e91ae42189b440000, 0x6950a2045991b440000, 0x641515031991b440000, 0x29ad1a264189b440000, 0x261d82a22189b440000, 0x223522a62189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row82 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 268], checked_leaf (checkRow_sound (codes := [0x19ad14b50189b440000, 0x656294322989b440000, 0x1562d8b80189b440000, 0x64329442c189b440000, 0x142c54170189b440000, 0x55a850066989b440000, 0x182daa321191b440000, 0x1b6800b91189b440000, 0x534584381189b440000, 0x1b6e90b01189b440000, 0x53858408d189b440000, 0x53a884071189b440000, 0x542a1442e189b440000, 0x29ae0ab22189b440000, 0x1b45a9982189b440000, 0x2badc9822189b440000, 0x22c6d4aa2189b440000, 0x45aaa2b30189b440000, 0x452842b84189b440000, 0x642a94031989b440000, 0x556850085989b440000, 0x2228a4276189b440000, 0x2228b0a62189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row81 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 273], checked_leaf (checkRow_sound (codes := [0x15615a3a0189b440000, 0x15615b380189b440000, 0x64315282c489b440000, 0x5544a8170189b440000, 0x5541aa064489b440000, 0x16c536881189b440000, 0x1d70323a1189b440000, 0x1a053608d189b440000, 0x6a28b0865489b440000, 0x2c25a518c589b440000, 0x1d85d6b44489b440000, 0x2d81b5384589b440000, 0x4568443a4489b440000, 0x2618b8846c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row80 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 274], checked_leaf (checkRow_sound (codes := [0x42e9b8550189b440000, 0x4361533a0189b440000, 0x6229504ac189b440000, 0x541ca8530189b440000, 0x6419aaca4489b440000, 0x534530381189b440000, 0x4344303a1189b440000, 0x43053408d189b440000, 0x53a830071189b440000, 0x597090305189b440000, 0x4b85a1942189b440000, 0x26c4b8284189b440000, 0x26c4b6222989b440000, 0x4369433b0189b440000, 0x578555084191b440000, 0x2201b8295989b440000, 0x222834276189b440000, 0x275894206189b440000, 0x222836262189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row79 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 276], checked_leaf (checkRow_sound (codes := [0x458ab2b20489b440000, 0x422ea0b50189b440000, 0x154accd80489b440000, 0x140ad418c489b440000, 0x554540970489b440000, 0x443154464489b440000, 0x554550384189b440000, 0x16c1b08a1489b440000, 0x5341843a1489b440000, 0x4341303a1489b440000, 0x1741829a1489b440000, 0x694086b05489b440000, 0x2c2d2a98c489b440000, 0x1d86a9d84489b440000, 0x2d85a9d84189b440000, 0x45aab5822189b440000, 0x26c5c4284489b440000, 0x26c5b0a22c89b440000, 0x4569423c4489b440000, 0x2b4529884489b440000, 0x2801b02a5c89b440000, 0x2758a4206489b440000, 0x154052d64489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row78 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 289], checked_leaf (checkRow_sound (codes := [0x45a156b20489b440000, 0x156158ba0489b440000, 0x44342a864489b440000, 0x5541aa084389b440000, 0x1b8534881389b440000, 0x1b6e30b01489b440000, 0x437020d11389b440000, 0x6a28b0885389b440000, 0x26c5a5084589b440000, 0x1945a10c6389b440000, 0x2d81b5584389b440000, 0x456958530389b440000, 0x452828584389b440000, 0x578546884291b440000, 0x222836142389b440000, 0x1a28b7046389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row77 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 290], checked_leaf (checkRow_sound (codes := [0x642142b34489b440000, 0x640d5442c489b440000, 0x65842ad64489b440000, 0x5541a8384489b440000, 0x534524381489b440000, 0x1a053818d489b440000, 0x53a824071489b440000, 0x597084305489b440000, 0x66f406d44489b440000, 0x26e902a84489b440000, 0x2805b8a05c89b440000, 0x2944b4a21c89b440000, 0x222834a62489b440000, 0x15408ad64489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row76 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 296], checked_leaf (checkRow_sound (codes := [0x166d1a950389b440000, 0x47aea4150389b440000, 0x542544530389b440000, 0x140d58530389b440000, 0x640d52d84389b440000, 0x1629b4881389b440000, 0x522984581389b440000, 0x620186d11389b440000, 0x574684085389b440000, 0x262d2a884389b440000, 0x162d0a8c6389b440000, 0x260dab584389b440000, 0x2625c4284389b440000, 0x2625b0a22b89b440000, 0x2746b0aa4389b440000, 0x2744a4206389b440000, 0x2201b0aa2389b440000, 0x1746b8206389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row75 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 304], checked_leaf (checkRow_sound (codes := [0x158ab4b80489b440000, 0x6572a098c489b440000, 0x443540974489b440000, 0x45a942d64489b440000, 0x440d543a4489b440000, 0x1a0dac181489b440000, 0x43481488d489b440000, 0x694614b05489b440000, 0x696e14b21489b440000, 0x2bad29980489b440000, 0x29a9aab04489b440000, 0x2a2d29884489b440000, 0x63aa14d81c89b440000, 0x454142885c89b440000, 0x458554d64489b440000, 0x26e8c6aa4489b440000, 0x45b542d64489b440000, 0x45b542d60c89b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row74 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 321], checked_leaf (checkRow_sound (codes := [0x274116c22289b440000, 0x282916b22289b440000, 0x29a915d22289b440000, 0x2b6901886289b440000, 0x2c0eb9d22289b440000, 0x26e913522a89b440000, 0x26e902c84289b440000, 0x2d81b2334289b440000, 0x2d0536b84289b440000, 0x2b44a5884289b440000, 0x2a281a985a89b440000, 0x2a2e02931a89b440000, 0x234520d62289b440000, 0x261d82922289b440000, 0x2a2d02566289b440000, 0x223522962289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row73 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 322], checked_leaf (checkRow_sound (codes := [0x55711ab30289b440000, 0x4571d4330289b440000, 0x1561d8b80289b440000, 0x64319442c289b440000, 0x5544a0970289b440000, 0x542c30664289b440000, 0x5541b0384289b440000, 0x55602298c289b440000, 0x55a822b84289b440000, 0x15aca1d84289b440000, 0x456901d84289b440000, 0x458db5822289b440000, 0x44e8c40a6289b440000, 0x44ee00836289b440000, 0x4569c1d30289b440000, 0x452822b84289b440000, 0x578535084291b440000, 0x6528a0885a89b440000, 0x642c10835a89b440000, 0x642d14866289b440000, 0x541d840a6289b440000, 0x155d02094a89b440000, 0x157502866289b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row72 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 324], checked_leaf (checkRow_sound (codes := [0x2a052a334291b440000, 0x540550b34291b440000, 0x2a282a334291b440000, 0x458554c2c291b440000, 0x2985b0a64291b440000, 0x454046b84291b440000, 0x4b452214c291b440000, 0x698522b44291b440000, 0x438d21c54291b440000, 0x26c8a14a4291b440000, 0x694035954291b440000, 0x64e846d84291b440000, 0x54c80a5c4291b440000, 0x197581d44291b440000, 0x2941a13a4291b440000, 0x4b4521c44291b440000, 0x694510845a91b440000, 0x4541a80a5a91b440000, 0x1835b0065291b440000, 0x4758a4085291b440000, 0x6428aa066a91b440000, 0x4570a8074a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row71 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 515], checked_leaf (checkRow_sound (codes := [0x1345a956c60189b440020, 0x12c38dc2970289b440020, 0xb4b8d55460191b440020, 0x12e40d5288c189b440020, 0x172a29a108e189b440040, 0x132941a1076189b440020, 0x171945c2b06289b440000, 0x134b85a4322289b440020, 0x1656c4d08a4289b440020, 0x1745a954570189b440040, 0x174b50a4384291b440020, 0x132801ba055989b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row70 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 517], checked_leaf (checkRow_sound (codes := [0xac5ac06674189b440000, 0xa55ac13174189b440000, 0x174b44a6061189b440000, 0xa642c10dac189b440000, 0x1755604458c189b440040, 0xa9984b93c2989b440000, 0x134585443a2189b440020, 0x1a26c4b6142989b440000, 0x135968283a4291b440000, 0x1aa96c1a141989b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row69 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 529], checked_leaf (checkRow_sound (codes := [0x74b66a6340189b440020, 0x129d41d2342989b4400c0, 0x6e5a55418c189b440020, 0x1ad544a8170189b440000, 0x1a982d35461191b440000, 0x1316c536881189b440000, 0x129d70323a1189b4400c0, 0x171a053608d189b440040, 0x1ad97590161189b440000, 0x1a1c29d6c4c189b4400c0, 0x72bac05382989b440020, 0xb1b4535382189b440000, 0x51d84d5394189b4400c0, 0x1aa61d82942189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row68 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 530], checked_leaf (checkRow_sound (codes := [0x114369583b0189b440020, 0x755a54e980189b440020, 0x1562215458c189b440020, 0x19d41ca8530189b440000, 0x1ac22d35381191b440000, 0x1ad34530381189b440000, 0x174344303a1189b440000, 0x1ad3853008d189b440000, 0x1ad3a830071189b440000, 0x1ad97090305189b440000, 0x134b85a1942189b440020, 0x15e4c454584189b440020, 0x19c4f0aad22189b440000, 0xb537155380191b440020, 0xb578555084191b440020, 0x11633154581989b440020, 0x1953ae28562189b440000, 0x19d55888506189b440000, 0x1aa22836262189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row67 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 532], checked_leaf (checkRow_sound (codes := [0x1723453ab81191b4400c0, 0x1ae34054b81191b440020, 0x131baeae140189b440000, 0x1ae3805488d191b440020, 0x1a23a8b0d61191b440000, 0x1ad3a808871191b440000, 0x1ad9700a305191b440000, 0xf536822b91189b440080, 0x1ae36894b81189b440020, 0x171b458c181189b440000, 0x19421054cac191b440000, 0x12e22d94b81189b440020, 0x1742852254c191b440040, 0x1326f5cac20189b440000, 0x1326d0a14a4191b440000, 0x72c2d89c22989b4400e0, 0x11c2e8d4e42189b440020, 0x19d4d00a6a4191b440000, 0x191d05c9994189b4400c0, 0x13294589834189b440020, 0x192350a08b1991b440000, 0x19c21a14d81191b440000, 0x1aa23514a62189b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row66 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 545], checked_leaf (checkRow_sound (codes := [0x13198da2950389b440020, 0xb19a950ba0291b440020, 0x1a1431aa034389b440000, 0x1ad541aa084389b440000, 0x131b8534881389b440000, 0x171b41b0181389b440000, 0x1ac37020d11389b440000, 0x176a28b0885389b440000, 0x132b85a5084389b440020, 0xa9945a10c6389b440000, 0x1a2d81b5584389b4400c0, 0x17456958530389b440000, 0x17452828584389b440000, 0xb578546884291b440020, 0x1aa22836142389b440000, 0xb1a28b7046389b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row65 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584, 546], checked_leaf (checkRow_sound (codes := [0x1ae34814b81291b440020, 0x76a301498d291b440020, 0x1ad3a900871291b440000, 0x1ad941a2305291b440000, 0x1a5410b0b34291b440000, 0x1ad82e1094c291b440000, 0x1a5582b0d64291b440000, 0x1ac54206b84291b440000, 0xae6c5a4284291b440020, 0x1a56f102544291b440000, 0xae96912a21a91b440020, 0x12e82e22a05a91b440000, 0x1a5542a2564291b440000, 0x1ad22d20a62291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row64 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 584], checked_children (n := 0) [row65, row66, row67, row68, row69, row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83, row84, row85, row86] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row63 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 515], checked_leaf (checkRow_sound (codes := [0xe9d0cd5894229b440160, 0x1316ecc6d80229b440041, 0xf1d65318b0229b4400e1, 0x171d6406d70229b4400c1, 0xf1ba1b6310229b440040, 0xe9db1b5890229b4400e0, 0x756ee90c14229b440020, 0x176bad90c60229b440000, 0x131799b6580229b440020, 0x6e79eb4190229b440020, 0x176b6e90b80229b440000, 0x71ba512870229b440020, 0x13177102cb0229b440020, 0x7592e90874229b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row62 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 522], checked_leaf (checkRow_sound (codes := [0x176b2d05888429b440000, 0xf434d8f540429b4400e6, 0x1716eea6c40429b440041, 0x7271ea5580429b440020, 0x72a2dc5310429b440020, 0x199599574a0429b440000, 0xf1c31b5d42429b4400e0, 0x5e59ea81b0429b440020, 0x19d503151a2429b440000, 0x1a953035562429b440000, 0x17161c36c01429b440000, 0x1a961c34511429b440000, 0x757ab80195429b440020, 0x715ad083b0429b440020, 0x1aa77316950429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row61 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 524], checked_leaf (checkRow_sound (codes := [0xf19a995854429b440040, 0x1a9d698e850429b4400c0, 0x1296e9d7050429b440000, 0xb161d39510429b440000, 0x72b35a5380429b440020, 0xb1a3535310429b440000, 0x161759c3550429b440000, 0x6e75d94850429b440020, 0x176b6e85c40429b440000, 0x19d42bc88b0429b440000, 0x15942b2b0b0429b440000, 0x13161d36c01429b440000, 0x12961d38511429b440000, 0x171968318a1429b440000, 0x1ac743a0d81429b440000, 0x7161dd6542429b440020, 0xf174197542429b4400e0, 0x6cd28c6354429b4400c0, 0x191d68393b0429b4400c0, 0x6a743b8d42429b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row60 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 545], checked_leaf (checkRow_sound (codes := [0x176b2d06088329b440000, 0xe9d8eb4450329b440160, 0xcdd7634450329b440160, 0x72a36a6210329b440020, 0xb1b31d6280329b440000, 0xf1c21b6550329b4400e0, 0x1a9d6992850329b4400c0, 0x176bad90c40329b440000, 0xb1a2436a10329b440000, 0x131ba1b0454329b440020, 0x176b6e90c40329b440000, 0x1a943435510329b440000, 0x171a3436401329b440000, 0x171968320a1329b440000, 0x12e906b01a1329b440000, 0x71ba512850329b440020, 0x6cd2898c54329b4400c0, 0xb1b7436a10329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row59 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 546], checked_leaf (checkRow_sound (codes := [0x176a2d21c0a429b440000, 0x1316e636540429b440041, 0x7682d20356429b440020, 0xcac34d53a4489b440160, 0x131799b6850429b440040, 0x756ee861404a9b440040, 0x176b7586340429b440000, 0x172a2d85304489b440000, 0x6e79eb4842429b440020, 0x19d42b850a4489b440000, 0x1ad79894821489b440000, 0x7583510875429b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row58 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 552], checked_leaf (checkRow_sound (codes := [0x7572832888329b440020, 0x12966ed4450329b440160, 0x13176636c40329b440041, 0xb178e95580329b440000, 0x7177416850329b440020, 0xb178e95580329b440000, 0x13178d96850329b440040, 0x12974ed4450329b4400e0, 0x13178d96c40329b440040, 0x172634a5510329b440000, 0x7577586850329b440020, 0xb17b0950b0329b440000, 0x13178db2c40329b440020, 0x6e7b5a0c50329b440020, 0x19d424a88b0329b440000, 0x1995b1885b0329b440000, 0x171621b2c01329b440000, 0x1a9701b2881329b440000, 0x1ad744a0c81329b440000, 0x717a894550329b440020, 0x1aa770b4c50329b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row57 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 560], checked_leaf (checkRow_sound (codes := [0x176b6831888429b440000, 0x72da94e882429b4400c0, 0x1aa6c4a51c2c89b440000, 0x131d6832354429b4400c1, 0x72db4153a4489b4400c0, 0x759b505d42429b440020, 0x1726f0a5582429b440000, 0x729b5053a2429b440020, 0xb156900396429b440000, 0xf43a9a58424a9b440040, 0x19d418a8ca2429b440000, 0x19c59d285a4489b440000, 0x135985858214a9b440000, 0x759ac00c75429b440020, 0x172b66c5380429b440000, 0x172b7531304489b440000, 0x1aa79d12944489b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row56 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 578], checked_leaf (checkRow_sound (codes := [0x17158daf410229b4400c0, 0x1994ed32cc0229b440021, 0x75431cec10229b4400c0, 0x19955996e80229b440000, 0x7643532b10229b440020, 0x171531b2b80229b440020, 0x19959997580229b440000, 0x5e59ea0cb0229b440020, 0x755a4a5d80229b440020, 0x19d423948b0229b440000, 0x1a943436870229b440000, 0x715ad103b0229b440020, 0x5e545c74b0229b440020, 0x75534a6b80229b440020, 0x17157436b10229b440000, 0x19d57314cb0229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row55 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033, 584], checked_leaf (checkRow_sound (codes := [0x1a16cda3550429b440000, 0x6c6f5d4850429b440020, 0x131b8dd5c40429b440000, 0x19d41ca88b0429b440000, 0x159419ab0b0429b440000, 0x1716c1a2891429b440000, 0x1a96c1b6081429b440000, 0x171b41b1881429b440000, 0x1ad758b0811429b440000, 0x1316c5c2852c29b440000, 0xf160db3442c29b4400e0, 0x6cd45c6b50429b4400c0, 0x191d01b9394429b4400c0, 0x132618b8852c29b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row54 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1033], checked_children (n := 0) [row55, row56, row57, row58, row59, row60, row61, row62, row63] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row53 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 577], checked_leaf (checkRow_sound (codes := [0x17452cd19a0229b4400e6, 0x13234cd5d10229b440020, 0x72824d4d0c229b440020, 0x72b2e94b80229b440020, 0x132824d5d04229b440020, 0x132b3595c20229b440020, 0x72a26b488c229b440020, 0x132b30b5884229b440020, 0x72ba4b5980229b440020, 0x19a39d234b0229b440020, 0x12a820bac05a29b440020, 0x1aa36036c81a29b440000, 0x1aa96616c64229b440000, 0x1aa7b316c30229b440000, 0x1aa37006c70229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row52 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 578], checked_leaf (checkRow_sound (codes := [0x17452e919a0229b440041, 0x1364359290c229b440020, 0x745a4b0ba0229b440020, 0x136434b2b04229b440020, 0x1745a4b1d20229b440020, 0xf5534ae980229b440040, 0x15c4f5981b0229b440040, 0x19d59e94530229b440000, 0x1ae5a4b4384229b440020, 0x1ad56414330229b440000, 0x755a4b4b80229b440020, 0x154341983b0229b440020, 0x6e52d9418c229b440020, 0x1ad56094170229b440000, 0x1953b434570229b440000, 0x75426b488c229b440020, 0x135530b5884229b440020, 0x755a4b5980229b440020, 0x1953583a6b0229b440021, 0x1ae42896405a29b440020, 0x1ad57582421a29b440000, 0x1ad574a2464229b440000, 0x19d5b316530229b440000, 0x19537006570229b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row51 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034, 584], checked_leaf (checkRow_sound (codes := [0x72da8b4b81431b4400c0, 0x1ae3480ab81431b440020, 0x1ae3880a88d431b440020, 0x1a275e161a1431b440000, 0x1ad3a901071431b440000, 0xa556e1ab30429b440000, 0xac56e1ab30429b440000, 0x1ac4150b42c431b440020, 0xad42d1a464429b440000, 0x12e22d32b81429b440020, 0x174aa8a214c431b440040, 0x134568423a4429b440020, 0x7296e099a2429b440020, 0x11c2e91ae42429b440020, 0x1ae950a2045c31b440020, 0x1ae41515031c31b440020, 0x12a9ad1a264429b440020, 0x1aa61d82a22429b440000, 0x1aa23522a62429b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row50 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060, 1034], checked_children (n := 0) [row51, row52, row53] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row49 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1060], checked_children (n := 1) [row50, row54, row64, row87, row107, row126, row140, row146, row155, row161, row163] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row48 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 517, 259], checked_leaf (checkRow_sound (codes := [0x5d9034174451b440000, 0x2b6239560431b440006, 0x4aaeb0c60231b440001, 0x1b2a35e20451b440006, 0x1d9034174291b440000, 0x4bac2ac60151b440000, 0x68aeb0ba0231b440001, 0x4b16b4b80231b440000, 0x6710b4434231b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row47 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 517], checked_children (n := 0) [row48] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row46 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 261], checked_leaf (checkRow_sound (codes := [0x5d9020b942b1b440000, 0x29622b3a0191b440006, 0x4aaeb0b40191b440001, 0x2b56b0960451b440000, 0x6595548701b1b440000, 0x2b51a2304451b440000, 0x1b2a2f1802b1b440006, 0x1d9020b544b1b440000, 0x4bac2ab20291b440000, 0x4b5094868191b440000, 0x59a5050642b1b440000, 0x4c15b0d68191b440001, 0x69a10ab04551b440000, 0x1b718ab20451b440000, 0x2da222b84551b440000, 0x577520284451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row45 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 265], checked_leaf (checkRow_sound (codes := [0x5d9020a943b1b440000, 0x29622b1a0391b440006, 0x4aaeb0940391b440001, 0x6a2ab0908391b440000, 0x2b56b0980351b440000, 0x6994a08443b1b440000, 0x6595548303b1b440000, 0x4c15b0d28391b440001, 0x1595883981b1b440000, 0x634436a30351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row44 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 273], checked_leaf (checkRow_sound (codes := [0x1d542ea14191b440001, 0x196229ea0191b440006, 0x6a2ab0b08191b440000, 0x2b56b0b80151b440000, 0x2791940a4451b440000, 0x1791128a8191b440000, 0x6a2c46b04451b440000, 0x1b718ab80151b440000, 0x474436a04451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row43 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577, 289], checked_leaf (checkRow_sound (codes := [0x2c84219b4291b440001, 0x2962399a0291b440006, 0x2daa10ba4291b440001, 0x53a940bd02b1b440000, 0x2b51a2084351b440000, 0x69a10a8a4351b440000, 0x6a2c46c04351b440000, 0x1b718a980351b440000, 0x294456884351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row42 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 577], checked_children (n := 0) [row43, row44, row45, row46] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row41 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 259], checked_leaf (checkRow_sound (codes := [0x1b51af140491b440006, 0x2c81423b4191b440000, 0x4561563c0151b440000, 0x157152160551b440000, 0x45a956870151b440000, 0x554446b04451b440000, 0x4b66a5c20251b440001, 0x4ab5a5c20291b440000, 0x6425a8134451b440000, 0x678542928491b440000, 0x6545a8164451b440000, 0x6b6520384251b440000, 0x6b6844168491b440000, 0x296884264551b440000, 0x4b6cc6320251b440000, 0x4774d4884251b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row40 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 261], checked_leaf (checkRow_sound (codes := [0x1b51af180291b440006, 0x2c8142334591b440000, 0x456156320651b440000, 0x4b44a6068151b440000, 0x45a82a864451b440000, 0x4b66a5c40151b440001, 0x4ab5a5c40191b440000, 0x6425a8194151b440000, 0x5746b0188151b440000, 0x6546b5170151b440000, 0x158ad5902551b440000, 0x2d6c05562151b440000, 0x656c0a962151b440000, 0x1b4ca0168451b440000, 0x458856304551b440000, 0x154c57320451b440000, 0x4b6908384291b440000, 0x5569014c4451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row39 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 265], checked_leaf (checkRow_sound (codes := [0x1b51af280191b440006, 0x2c8142534391b440000, 0x456156620351b440000, 0x1571521a0351b440000, 0x1a2c36108351b440000, 0x45a956830351b440000, 0x45a82a884351b440000, 0x55aa21dc2151b440000, 0x2d6c05522351b440000, 0x656c0a922351b440000, 0x5544a8122351b440000, 0x2b40b8146351b440000, 0x1b4ca0188351b440000, 0x15ac40394151b440000, 0x6b6844188391b440000, 0x2968842a4351b440000, 0x5341b91b0351b440000, 0x4b40b4185351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row38 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 266], checked_leaf (checkRow_sound (codes := [0x4b66ae140151b440001, 0x6a358e154151b440000, 0x6425a8194151b440000, 0x678542988191b440000, 0x5746b0428151b440000, 0x6545a8384151b440000, 0x6546b5330151b440000, 0x2c2dcab22151b440000, 0x2d6c0ab22151b440000, 0x695516321191b440000, 0x442c0a974151b440000, 0x282d1a264151b440000, 0x642d8ab22151b440000, 0x4c2cb6328151b440001, 0x2c2eb5330151b440000, 0x642a91914151b440000, 0x6b6840b88191b440000, 0x2968813a4151b440000, 0x4b6cd1940151b440000, 0x23911aa94191b440000, 0x522919072951b440000, 0x682d12865151b440000, 0x462d82c21151b440000, 0x422d21462951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row37 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 268], checked_leaf (checkRow_sound (codes := [0x4562b1e20151b440000, 0x1562d4b80151b440000, 0x1a2cb0b08151b440000, 0x45aab4330151b440000, 0x45a854384151b440000, 0x4516ae520151b440001, 0x4baaae220191b440000, 0x662442a341b1b440000, 0x47421ac28191b440000, 0x178582988151b440000, 0x654442b30151b440000, 0x455042ba4191b440000, 0x1d7508ba2151b440000, 0x1815b4b01191b440000, 0x5374443a2151b440000, 0x156c58162151b440000, 0x23a8a4276151b440000, 0x1b6500b88151b440000, 0x2b6501384151b440000, 0x1572919a0151b440000, 0x4c2ab6328191b440000, 0x2c2cb5330151b440000, 0x1634511141b1b440000, 0x43ac08cd4151b440000, 0x542c88066951b440000, 0x15a8ca422951b440000, 0x536884071151b440000, 0x43a8c8c62951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row36 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 273], checked_leaf (checkRow_sound (codes := [0x1951acac0491b440006, 0x1881c1d54191b440000, 0x1571523a0151b440000, 0x1a2c36308151b440000, 0x4c15a6b44491b440000, 0x4b66a5940451b440001, 0x4ab5a5940491b440000, 0x678542988191b440000, 0x5746b0188151b440000, 0x158ad58a2151b440000, 0x2d6c05322551b440000, 0x5544a8162151b440000, 0x4b4200d65491b440000, 0x1b4ca0388151b440000, 0x6b6520344451b440000, 0x154c57380151b440000, 0x6b6844388191b440000, 0x4b6cc6340151b440000, 0x2771102a4451b440000, 0x5541b10a4451b440000, 0x454208da4491b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row35 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 274], checked_leaf (checkRow_sound (codes := [0x456151e20551b440000, 0x43714a3a0191b440000, 0x422c32b08151b440000, 0x43a9583b0151b440000, 0x554455884151b440000, 0x696e2e940451b440001, 0x628182c541b1b440000, 0x6745409a8491b440000, 0x6746b4988451b440000, 0x4545c8ba4451b440001, 0x638aaf0a2151b440000, 0x656c08b22551b440000, 0x6546a8962c51b440000, 0x2940b8a66c51b440000, 0x4b4202b85191b440000, 0x1b8d00b88451b440000, 0x6b6501c44151b440000, 0x154c59980551b440000, 0x4774d4444151b440000, 0x556901684451b440000, 0x6541b54c4451b440000, 0x6b40b4c65451b440000, 0x45420ad84191b440000, 0x6580b1566551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row34 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 276], checked_leaf (checkRow_sound (codes := [0x454ab1e20451b440000, 0x456ad6320151b440000, 0x1a29b0b08451b440000, 0x442951d04451b440000, 0x554235884451b440000, 0x42ad2e640191b440000, 0x63ad10c54151b440000, 0x63aaa0d88191b440000, 0x534580e88151b440000, 0x2345b8ad0151b440000, 0x2d682ab22451b440000, 0x63a850b82951b440000, 0x434540c62951b440000, 0x654046b06451b440000, 0x4b82a2328191b440000, 0x436e31d40151b440000, 0x2770814a4151b440000, 0x65a846d84451b440000, 0x55680a684151b440000, 0x5345c8d70151b440000, 0x554588584151b440000, 0x674086d05451b440000, 0x15408ad64451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row33 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 289], checked_leaf (checkRow_sound (codes := [0x1b51b8a80391b440006, 0x2c0da1c34251b440000, 0x4545471b0351b440000, 0x1d41aa950391b440000, 0x554446884351b440000, 0x4b66a6140351b440001, 0x4ab5a6140391b440000, 0x6545a8184351b440000, 0x6546b5130351b440000, 0x158ad48a2351b440000, 0x2d6c06b22251b440000, 0x2b40b8166251b440000, 0x4b4200d85391b440000, 0x4588560a4351b440000, 0x6b6520444351b440000, 0x154c57180351b440000, 0x2968843a4251b440000, 0x4b6cc6140351b440000, 0x2771104a4251b440000, 0x5540b10a6351b440000, 0x1540915a4351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row32 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 290], checked_leaf (checkRow_sound (codes := [0x4561b1e20251b440000, 0x157190ba0251b440000, 0x45a9b4330251b440000, 0x45a834384251b440000, 0x554435884251b440000, 0x456e2e980251b440001, 0x662182a342b1b440000, 0x15a1829d4251b440000, 0x6545a0b84251b440000, 0x6341b4b50291b440000, 0x158eac8a2251b440000, 0x656c14b22251b440000, 0x5544a0962251b440000, 0x5570a0b06251b440000, 0x556884306251b440000, 0x4588b18a4251b440000, 0x6421b5c04251b440000, 0x154cb9980251b440000, 0x65ac06d84251b440000, 0x55a902584251b440000, 0x457434464251b440000, 0x5541b0584251b440000, 0x1570b6460a51b440000, 0x154092d64251b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row31 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 292], checked_leaf (checkRow_sound (codes := [0x69ad35940291b440000, 0x26352a114291b440000, 0x1c35c9d84291b440000, 0x2829a9d04291b440000, 0x4c2d35c44291b440000, 0x4bad2e140291b440000, 0x662d10954291b440000, 0x45ae40c34291b440000, 0x696d10b44291b440000, 0x554540b30291b440000, 0x4bb52e021291b440000, 0x6968b0b21291b440000, 0x694606b21291b440000, 0x596e10b21291b440000, 0x2bad29884291b440000, 0x2b6e29980291b440000, 0x2a0da9c04291b440000, 0x65aaa4584291b440000, 0x2748162a4291b440000, 0x2945b0a64291b440000, 0x454046d84291b440000, 0x2945a2264291b440000, 0x457642d60a91b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row30 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 321], checked_leaf (checkRow_sound (codes := [0x1b5178a80591b440006, 0x2c8111d34291b440000, 0x456155e20451b440000, 0x157150ba0451b440000, 0x1a2c34b08451b440000, 0x45a954330551b440000, 0x45a828384551b440000, 0x6b8545884291b440000, 0x4c2d86b28451b440001, 0x4588558a4451b440000, 0x4a3235c04291b440000, 0x154c55980651b440000, 0x4c2956328591b440000, 0x4d70c6b44451b440000, 0x4b6cc5940451b440000, 0x2a11b5c04291b440000, 0x4774d4844451b440000, 0x5569014c4451b440000, 0x5341b9170551b440000, 0x5541b1084551b440000, 0x4b40b4165451b440000, 0x454208d84591b440000, 0x5540b1066551b440000, 0x154091564551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row29 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 322], checked_leaf (checkRow_sound (codes := [0x4b752e140451b440001, 0x44b52e1a0291b440000, 0x642540994551b440000, 0x678514988291b440000, 0x5746a0c28451b440000, 0x654540ba4451b440000, 0x6546a8b30551b440000, 0x1b4d00b88451b440000, 0x658ab5884451b440000, 0x6b6901c44451b440000, 0x5572c1d84451b440000, 0x6b6820b88291b440000, 0x2968213a4451b440000, 0x596c39940451b440000, 0x2771014a4451b440000, 0x6774a4644451b440000, 0x6551166a4291b440000, 0x6341a8e70551b440000, 0x5541a8584451b440000, 0x5940a0d65451b440000, 0x454206d84291b440000, 0x5540a8566451b440000, 0x154202d66291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row28 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 515], checked_leaf (checkRow_sound (codes := [0xf1951ce140591b4400e6, 0x1a2c81423b4191b4400c0, 0x1ac561563c0151b440000, 0x13157152160551b440020, 0x1745a956870151b440040, 0x17554446b04451b440020, 0xf456ac5d20451b440041, 0xf4ab5a5c20291b440040, 0x19e425a8134451b440020, 0x166781425a8191b440020, 0x12e545a8164451b440020, 0xb6ba5203842b1b440020, 0x74c2956c68191b440100, 0x13296884264551b440020, 0x13276cc6220551b440000, 0x19c56cc8884551b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row27 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 521], checked_leaf (checkRow_sound (codes := [0xf1b51af280191b4400e6, 0x1a2c8142534391b4400c0, 0x1ac56156620351b440000, 0x131571521a0351b440020, 0x131a2c36108351b440000, 0x1745a956830351b440040, 0x1745a82a884351b440000, 0x755aa21dc2151b4400c0, 0x1aad6c05522351b4400c0, 0x1ae56c0a922351b440020, 0x1ad544a8122351b440000, 0x172b40b8146351b440000, 0x171b4ca0188351b440020, 0x715ac40394151b440020, 0x176b6844188391b440000, 0x132968842a4351b440020, 0x115341b91b0351b440020, 0x134b40b4185351b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row26 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 522], checked_leaf (checkRow_sound (codes := [0xf4b66ae140151b440041, 0x136a358e154151b440020, 0x19e425a8194151b440020, 0x6e78542988191b440020, 0x1ad746b0428151b440000, 0x12e545a8384151b440020, 0x12e546b5330151b440020, 0x1a2c2dcab22151b440160, 0x1aad6c0ab22151b4400c0, 0x1ae95516321191b440020, 0x1a442c0a974151b440000, 0x12a82d1a264151b440020, 0x6e42d8ab22151b440020, 0x74c2cb6328151b440101, 0x1a2c2eb5330151b440160, 0x7642a91914151b440020, 0x176b6840b88191b440000, 0x132968813a4151b440020, 0x174b6cd1940151b440000, 0x19a3911aa94191b440020, 0x11522919072951b440020, 0x12e82d12865151b440020, 0x1ac62d82c21151b440000, 0x19422d21462951b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row25 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 529], checked_leaf (checkRow_sound (codes := [0xf1b51cca80591b4400e6, 0x1a1881c1d54191b4400c0, 0x131571523a0151b440020, 0x131a2c36308151b440000, 0x134d85a6b44451b4400c0, 0xf4b66a5940451b440041, 0x1368b5a5940591b440000, 0x6e78542988191b440020, 0x1ad746b0188151b440000, 0x13158ad58a2151b440020, 0x1aad6c05322551b4400c0, 0x1ad544a8162151b440000, 0x134b4200d654b1b440020, 0x171b4ca0388151b440020, 0x136b6520344451b440020, 0x1a954c57380151b440000, 0x176b6844388191b440000, 0x174b6cc6340151b440000, 0x172629d2a04451b440000, 0x19d541b10a4451b440000, 0x9e58510da4451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row24 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 530], checked_leaf (checkRow_sound (codes := [0x1ac56151e20551b440000, 0xb43714a3a0191b440020, 0x17422c32b08151b440000, 0x1943a9583b0151b440000, 0x17554455884151b440020, 0x13696e2e940451b440021, 0x19e28182c541b1b440020, 0x15e38142d88191b440020, 0x6e746b4988451b440020, 0x1a4545c8ba4451b440021, 0x11638aaf0a2151b440020, 0x1ae56c08b22551b440020, 0x66546a8962c51b440020, 0x132940b8a66c51b440020, 0x174b4202b85191b440020, 0x171b8d00b88451b440020, 0x136b6501c44151b440020, 0x1a954c59980551b440000, 0xec774d4444151b440040, 0x19d5a901584451b440000, 0x11e541b54c4451b440020, 0x136b40b4c65451b440020, 0x19c5420ad84191b440000, 0x76580b1566551b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row23 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 545], checked_leaf (checkRow_sound (codes := [0xf1b51b8a80391b4400e6, 0x51c35a1994291b4400e0, 0x74545471b0351b4400c0, 0x1a9d41aa950391b4400c0, 0x17554446884351b440020, 0xf4b66a6140351b440041, 0xf4ab5a6140391b440040, 0x12e545a8184351b440020, 0x12e546b5130351b440020, 0x13158ad48a2351b440020, 0x15557407322551b4400c0, 0x135580a8166551b440020, 0x174b4200d85391b440020, 0x134588560a4351b440020, 0x136b6520444351b440020, 0x1a954c57180351b440000, 0x13597084344551b440020, 0x174b6cc6140351b440000, 0xb5571104a4351b440000, 0x75540b10a6351b440020, 0x1a1540915a4351b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row22 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580, 546], checked_leaf (checkRow_sound (codes := [0x17597195a20291b440040, 0x174b4dca320291b440000, 0xb59a989d20291b440020, 0x13583529d04291b440000, 0x176b8529884291b440000, 0xae5a82f194291b440020, 0x19e20da0a94291b440020, 0x99586b09d4291b440021, 0xae545a0b84291b440020, 0x1ae341b4b50291b440020, 0xb457536320291b440020, 0x1a5381b0b54291b440000, 0x19422914c74291b440000, 0x1a542e10d64291b440000, 0xac5ad07384291b440020, 0x176b7029830291b440000, 0xb4a31a9c04291b440020, 0x74b70b9c44291b4400c0, 0xae7aea4284291b440020, 0x1a57a902544291b440000, 0xae341b4a70291b440020, 0x1ac741b4284291b440000, 0x7582e02266a91b440020, 0x1ad22d20a62291b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row21 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 580], checked_children (n := 0) [row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row20 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 261], checked_leaf (checkRow_sound (codes := [0x1d8e829614b1b440000, 0x4d1506c611b1b440000, 0x1611d60214b1b440000, 0x1a8ca01684b1b440000, 0x2a8ca02644b1b440000, 0x1b8c553204b1b440000, 0x4b29083842b1b440000, 0x271102c445b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row19 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 289], checked_leaf (checkRow_sound (codes := [0x2c5582b222b1b440001, 0x4da844ba22b1b440000, 0x4b852a8662b1b440000, 0x53a8311813b1b440000, 0x2a8ca03842b1b440000, 0x6aa5204443b1b440000, 0x1b8c551803b1b440000, 0x5205311423b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row18 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 292], checked_leaf (checkRow_sound (codes := [0x454ad63202b1b440000, 0x527610b542b1b440000, 0x1429501742b1b440000, 0x4421585642b1b440000, 0x458e543842b1b440000, 0x4d28363212b1b440000, 0x160eb01812b1b440000, 0x4381a40712b1b440000, 0x596610b212b1b440000, 0x550222b842b1b440000, 0x2b2e299802b1b440000, 0x450841ca42b1b440000, 0x4626a44442b1b440000, 0x2708162a42b1b440000, 0x2960d0a642b1b440000, 0x45b0474a42b1b440000, 0x220194a622b1b440000, 0x222114a622b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row17 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 304], checked_leaf (checkRow_sound (codes := [0x54b0509625b1b440000, 0x5981880655b1b440000, 0x538188b815b1b440000, 0x59a1882645b1b440000, 0x470ec82845b1b440000, 0x538188a625b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row16 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 321], checked_leaf (checkRow_sound (codes := [0x1d8cc0b942b1b440000, 0x5d8c42b842b1b440000, 0x2da221ca42b1b440001, 0x1b8c559802b1b440000, 0x662c888a42b1b440000, 0x5974310642b1b440000, 0x4761c16842b1b440000, 0x5205311622b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row15 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 324], checked_leaf (checkRow_sound (codes := [0x2a3428b942b1b440000, 0x23882b3942b1b440000, 0x538850b942b1b440000, 0x4420549742b1b440000, 0x2828d0a642b1b440000, 0x45a8473842b1b440000, 0x1a6500b882b1b440000, 0x2a65013842b1b440000, 0x6b2901c442b1b440000, 0x1472919a02b1b440000, 0x590420b542b1b440000, 0x2944213a42b1b440000, 0x4b66319402b1b440000, 0x2748815842b1b440000, 0x47a6a44442b1b440000, 0x55880a4a42b1b440000, 0x438e08c742b1b440000, 0x458ec84a42b1b440000, 0x5746840312b1b440000, 0x462c14c212b1b440000, 0x4381c8c62ab1b440000, 0x422908c62ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row14 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 517], checked_leaf (checkRow_sound (codes := [0x131d8aa29622b1b4400c0, 0x1acd1506c611b1b4400c0, 0x1ae915161611b1b440020, 0x17190a801742b1b440020, 0x13598c405642b1b440020, 0x131b8ab23202b1b440020, 0x174b29083842b1b440000, 0x1ad7a9014842b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row13 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 545], checked_leaf (checkRow_sound (codes := [0x7699084bb42b1b440020, 0xb1ba140b942b1b440020, 0x12e8342a8642b1b440000, 0x1ac7a9c85842b1b440000, 0x172a8ca03842b1b440020, 0xb6715205842b1b440020, 0xb178ab21a02b1b440020, 0x19c3b02a982ab1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row12 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 548], checked_leaf (checkRow_sound (codes := [0x17454ad63202b1b440000, 0x16527610b542b1b440020, 0x1a1429501742b1b440000, 0x164421585642b1b440000, 0x1ac58e543842b1b440000, 0x1acd28363212b1b4400c0, 0x1a960eb01812b1b440000, 0x1ac381a40712b1b440000, 0x1ad96610b212b1b440000, 0x17550222b842b1b440020, 0x172b2e299802b1b440000, 0x17450841ca42b1b440000, 0x1ac626a44442b1b440020, 0x1a2708162a42b1b440000, 0x1aa960d0a642b1b440020, 0x15c5b0474a42b1b440000, 0x1aa20194a622b1b440000, 0x1aa22114a622b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row11 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584, 560], checked_leaf (checkRow_sound (codes := [0x1ad4a8509626b1b440000, 0x1ad941880656b1b440000, 0x1ad34188b816b1b440000, 0x1ad9a1882646b1b440000, 0xac70ec82846b1b440020, 0x1ad38188a626b1b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row10 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 584], checked_children (n := 0) [row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row9 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 515], checked_leaf (checkRow_sound (codes := [0x132c81b5074431b4400c1, 0x172b6239560431b4400e6, 0x174aaeb0c60231b440041, 0xf1b2a35e20451b4400e6, 0x1a2d44318b4151b4400c0, 0x174bac2ac60151b440040, 0xf4aacd4b80231b440041, 0xf5994b0ba0231b440040, 0x1a6710b4434231b440020]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row8 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 578], checked_leaf (checkRow_sound (codes := [0x132c0da8394231b4400c1, 0x172b61cab80231b4400e6, 0x1744ae863a0231b440041, 0x164415c7474231b440160, 0x136595a6870231b440020, 0xf4c2956b84451b4400e1, 0xf4aaea5c40431b440041, 0xf5594a5d80231b440040, 0x1a6710a2154531b440020, 0x1a5790941a8431b440000, 0x1ad56214170231b440000, 0x74c15a6c68431b440101, 0x1359a940564451b440020, 0xb5371453804b1b440020, 0x174b6520384251b440000, 0xe6745395c4451b440040]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row7 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 580], checked_leaf (checkRow_sound (codes := [0xf1b51af180451b4400e6, 0x1a2c218c534551b4400c0, 0x17597152b20451b440040, 0x174b44a6068231b440000, 0x1359a82a864451b440000, 0xf4b66a5c40231b440041, 0xf4ab5a5c40431b440040, 0x19e425a8194231b440020, 0x1a5784b01a8231b440000, 0x1a6584b1174231b440020, 0xe1c0ab99a2551b440160, 0x1aad6c05562231b4400c0, 0x1ae56c0a962231b440020, 0x74c2ca6c68231b440101, 0x13698856b04451b440000, 0xe1c0e52334551b440160, 0x174b6908384451b440000, 0x1a57a9014a4451b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row6 : Checked 0 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029, 584], checked_leaf (checkRow_sound (codes := [0x131d8aa2962551b4400c0, 0x1acd1506c61531b4400c0, 0x1ae91516161531b440020, 0x17190a80174551b440020, 0x13598c40564551b440020, 0x131b8ab2320551b440020, 0x174b2908384551b440000, 0x1ad7a901484551b440000]) rfl ?_)⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row5 : Checked 1 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064, 1029], checked_children (n := 0) [row6, row7, row8, row9] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row4 : Checked 2 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104, 1064], checked_children (n := 1) [row5, row10, row21, row42, row47] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row3 : Checked 3 := by
  refine ⟨[3968, 2144, 2072, 2054, 1104], checked_children (n := 2) [row4, row49, row165, row265, row347, row396, row434, row461, row464, row468, row473] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row2 : Checked 4 := by
  refine ⟨[3968, 2144, 2072, 2054], checked_children (n := 3) [row3, row475] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row1 : Checked 5 := by
  refine ⟨[3968, 2144, 2072], checked_children (n := 4) [row2, row482, row491, row501] ?_⟩
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private def row0 : Checked 6 := by
  refine ⟨[3968, 2144], checked_children (n := 5) [row1, row503, row518] ?_⟩
  decide +kernel

end OMA.Erdos19Branch2144LengthEight

open OMA.Erdos19Branch2144LengthEight
open private prefixKey from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro tail hs hm hp
  have hsorted := tail_sorted (pre := root) hs hm rfl (by decide)
  have hband : inBand (prefixKey ((root ++ tail).drop 2)) = true := by
    change inBand (prefixKey tail) = true
    exact decide_eq_true hp.2
  exact route (m := 6) (pre := root) hs hm rfl (by decide) hp.1.2 hsorted hp.1.1 hband row0.property
