import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH3_2

open private Shape Shape.lo Shape.hi Shape.bound Shape.size Shape.nodup Shape.linear
  Maximal PaintCertificate nextBlocks nextBlocks_mem eligible eligible_true smaller smaller_false
  maximal_prefix clearBit clearBit_zero_iff count12 pop pop_eq ordered_digits digit
  required missing Group verifies paint_of_verifies sameRows badRows readMask rowOrder better
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def base : List Nat := [3968,2144,2072,2054,1104,1060]

private def allowed : List Nat :=
  ((List.range 1060).reverse).filter fun a =>
    128 ≤ a && pop a == 3 && base.all (fun b => clearBit (b &&& a) == 0)

private def smallPool : List Nat := [1034, 1033, 1027, 584, 580, 578, 577, 560, 552, 546, 545, 532, 530, 529, 524, 522, 521, 517, 515, 328, 324, 322, 321, 304, 296, 290, 289, 276, 274, 273, 268, 266, 265, 261, 259, 200, 196, 194, 193, 176, 168, 162, 161, 148, 146, 145, 140, 138, 137, 133, 131]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem smallPool_eq : smallPool = allowed := by decide +kernel

private def candidates (pre : List Nat) : List Nat :=
  smallPool.filter fun a =>
    a < pre.getLastD 3968 && badRows (sameRows pre) a == 0 &&
      pre.all (fun b => clearBit (b &&& a) == 0)

private def readFast (a : Nat) : List (Fin 12) → Nat
  | [] => 0
  | i :: is => a / 2 ^ i.val % 2 + 2 * readFast a is

private theorem readFast_eq (a : Nat) (ord : List (Fin 12)) :
    readFast a ord = readMask a ord := by
  induction ord with
  | nil => rfl
  | cons i is ih =>
    rw [readFast, readMask, ih, Nat.testBit_eq_decide_div_mod_eq]
    have h : a / 2^i.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcases : a / 2^i.val % 2 = 0 ∨ a / 2^i.val % 2 = 1 := by omega
    rcases hcases with h | h <;> simp [h, Nat.bit, Nat.add_comm]

private def nybbles : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, w => w % 16 :: nybbles n (w / 16)

private def reject (pre : List Nat) (code : Nat) : Bool :=
  let ord := (nybbles 12 code).map (Fin.ofNat 12)
  let alt := (nybbles pre.length (code / 2^48)).map fun i => pre[i]?.getD 0
  alt.isPerm pre && ord.isPerm rowOrder &&
    (pre.map digit).lex ((alt.map (fun a => readFast a ord)).map digit)

private theorem reject_false {pre : List Nat} (hm : Maximal pre) (code : Nat) :
    reject pre code = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [reject, Bool.and_eq_true, List.isPerm_iff, List.lex_eq_true_iff_lex,
    decide_eq_true_eq, readFast_eq] at h
  exact hm _ h.1.1 _ h.1.2 h.2

private def addColor (gs : List Group) (a c : Nat) : List Group :=
  gs.modify c fun (u,g) => (u, a :: g)

private def assign : List Nat → Nat → List Group → List Group
  | [], _, gs => gs
  | a :: as, w, gs => assign as (w / 8) (addColor gs a (w % 8))

private def extras : Nat → Nat → List Group → List Group
  | 0, _, gs => gs
  | n+1, w, gs =>
    extras n (w / 32768) (addColor gs (w % 4096) (w / 4096 % 8))

private def checkColor (cs : List Nat) (w : Nat) : Bool :=
  let rs := required cs
  let ps := missing cs
  let gs := assign rs w (List.replicate 7 (0,[]))
  verifies rs ps (extras (2 * ps.length) (w / 2 ^ (3 * rs.length)) gs)

private theorem checkColor_sound {cs : List Nat} {w : Nat} (h : checkColor cs w = true) :
    PaintCertificate cs := paint_of_verifies h

private def here (pre : List Nat) (w : Nat) : Option Nat :=
  if eligible pre then
    let cs := pre.tail
    let radix := 2 ^ (3 * (required cs).length + 30 * (missing cs).length)
    if checkColor cs (w % radix) then some (w / radix) else none
  else some w

private def rejectRadix (p : List Nat) : Nat := 2 ^ (48 + 4 * p.length)

private def visit : Nat → List Nat → Nat → Option Nat
  | n, pre, w =>
    (here pre w).bind fun rest =>
      match n with
      | 0 => some rest
      | fuel+1 =>
        (candidates pre).foldlM (fun input b =>
          let p := pre ++ [b]
          if input % 2 == 0 then visit fuel p (input / 2)
          else if reject p (input / 2 % rejectRadix p) then
            some (input / 2 / rejectRadix p)
          else none) rest

private theorem foldlM_step {α σ : Type} {step : σ → α → Option σ}
    {as : List α} {a : α} {init out : σ}
    (h : as.foldlM step init = some out) (ha : a ∈ as) :
    ∃ x y, step x a = some y := by
  induction as generalizing init with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldlM_cons] at h
    cases he : step init b with
    | none => simp [he] at h
    | some x =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨init, x, he⟩
      · exact ih (by simpa [he] using h) ha

private theorem candidate_mem {pre tail : List Nat} {b : Nat}
    (hs : Shape (pre ++ b :: tail)) (hm : Maximal (pre ++ b :: tail))
    (hp : pre.head? = some 3968) (hbase : base ⊆ pre)
    (hb : 128 ≤ b ∧ b < 1060 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3) : b ∈ candidates pre := by
  have hn := nextBlocks_mem hs hm hp
  unfold nextBlocks at hn
  have h := (List.mem_filter.mp hn).2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    hb.2.2, hlast, lt_self_iff_false, false_or, true_and] at h
  apply List.mem_filter.mpr
  have hmem : b ∈ smallPool := by
    rw [smallPool_eq]
    apply List.mem_filter.mpr
    refine ⟨List.mem_reverse.mpr (List.mem_range.mpr hb.2.1), ?_⟩
    simp [hb.1, hb.2.2]
    exact fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h.2 a (hbase ha))
  refine ⟨hmem, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨h.1.1.2, h.1.2⟩, fun a ha => beq_iff_eq.mp (List.all_eq_true.mp h.2 a ha)⟩

private theorem here_sound {pre : List Nat} {w : Nat} (hs : Shape pre)
    (hh : here pre w ≠ none) : PaintCertificate pre.tail := by
  unfold here at hh
  rw [if_pos (eligible_true hs)] at hh
  dsimp only at hh
  split at hh
  · exact checkColor_sound (by assumption)
  · exact False.elim (hh rfl)

private theorem visit_sound {pre tail : List Nat} {n w out : Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hbase : base ⊆ pre)
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 1060 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3)
    (hlen : tail.length ≤ n) (hv : visit n pre w = some out) :
    PaintCertificate (pre ++ tail).tail := by
  induction n generalizing pre tail w out with
  | zero =>
    have he : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst tail
    simp only [List.append_nil] at hs ⊢
    rw [visit] at hv
    exact here_sound (w := w) hs (fun he => by simp [he] at hv)
  | succ n ih =>
    cases tail with
    | nil =>
      simp only [List.append_nil] at hs ⊢
      rw [visit] at hv
      exact here_sound (w := w) hs (fun he => by simp [he] at hv)
    | cons b bs =>
      have hb := candidate_mem hs hm hp hbase (ht b (by simp)) hlast
      have hs' : Shape ((pre ++ [b]) ++ bs) := by simpa using hs
      have hm' : Maximal ((pre ++ [b]) ++ bs) := by simpa using hm
      rw [visit] at hv
      rcases he : here pre w with _ | rest
      · simp [he] at hv
      simp only [he, Option.bind_some] at hv
      obtain ⟨x,y,hxy⟩ := foldlM_step hv hb
      have hno := reject_false (maximal_prefix _ _ hm') (x / 2 % rejectRadix (pre ++ [b]))
      have hv' : visit n (pre ++ [b]) (x / 2) = some y := by
        by_cases hx : x % 2 = 0
        · simpa [hx] using hxy
        · simp [hx, hno] at hxy
      rw [show pre ++ b :: bs = (pre ++ [b]) ++ bs by simp]
      apply ih hs' hm' ?_ ?_ (fun a ha => ht a (by simp [ha])) ?_ (by simpa using hlen) hv'
      · obtain ⟨ps, rfl⟩ := List.head?_eq_some_iff.mp hp
        rfl
      · exact fun a ha => List.mem_append_left _ (hbase ha)
      · simpa using (ht b (by simp)).2.2

private def acceptChild (pre : List Nat) (s : Nat × List Nat) (b : Nat) :
    Option (Nat × List Nat) :=
  let p := pre ++ [b]
  if s.1 % 2 == 0 then some (s.1 / 2, b :: s.2)
  else if reject p (s.1 / 2 % rejectRadix p) then some (s.1 / 2 / rejectRadix p, s.2)
  else none

private def frontier (pre : List Nat) (w : Nat) : Option (Nat × List Nat) :=
  ((candidates pre).foldlM (acceptChild pre) (w, [])).map
    fun (out, bs) => (out, bs.reverse)

private theorem foldlM_covers {α β : Type}
    {step : Nat × List β → α → Option (Nat × List β)} {xs : List α}
    (hg : ∀ s a r, step s a = some r → s.2 ⊆ r.2)
    {s r : Nat × List β} (h : xs.foldlM step s = some r) :
    s.2 ⊆ r.2 ∧ ∀ a ∈ xs, ∃ x y, step x a = some y ∧ y.2 ⊆ r.2 := by
  induction xs generalizing s with
  | nil => simp at h; subst r; simp
  | cons a as ih =>
    simp only [List.foldlM_cons] at h
    cases he : step s a with
    | none => simp [he] at h
    | some t =>
      obtain ⟨ht, hs⟩ := ih (by simpa [he] using h)
      exact ⟨fun _ hb => ht (hg _ _ _ he hb), fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨s,t,he,ht⟩
        · exact hs b hb⟩

private theorem frontier_mem {pre tail : List Nat} {b w : Nat} {bs : List Nat}
    (hp : b ∈ candidates pre) (hm : Maximal (pre ++ b :: tail))
    (hf : frontier pre w = some (0, bs)) : b ∈ bs := by
  unfold frontier at hf
  cases he : (candidates pre).foldlM (acceptChild pre) (w, []) with
  | none => simp [he] at hf
  | some cfg =>
    obtain ⟨out, rs⟩ := cfg
    simp [he] at hf
    have hc := (foldlM_covers (h := he) (by
      intro ⟨x,xs⟩ a ⟨y,ys⟩ h
      by_cases hx : x % 2 = 0
      · simp [acceptChild, hx] at h
        exact fun _ hh => h.2 ▸ List.mem_cons_of_mem _ hh
      · by_cases ht : reject (pre ++ [a]) (x / 2 % rejectRadix (pre ++ [a])) = true
        · simp [acceptChild, hx, ht] at h
          exact h.2 ▸ List.Subset.refl _
        · simp [acceptChild, hx, ht] at h)).2
    obtain ⟨⟨x,xs⟩,⟨y,ys⟩,hxy,hy⟩ := hc b hp
    have hm' : Maximal ((pre ++ [b]) ++ tail) := by simpa using hm
    have hno := reject_false (maximal_prefix _ _ hm') (x / 2 % rejectRadix (pre ++ [b]))
    have hx : x % 2 = 0 := by
      by_contra h
      simp [acceptChild, h, hno] at hxy
    simp [acceptChild, hx] at hxy
    rw [← hf.2]
    exact List.mem_reverse.mpr (hy (hxy.2 ▸ List.mem_cons_self))

private inductive Tree where
  | endScan (word : Nat)
  | layer (color prune : Nat) (children : List (Nat × Tree))

private def valid : Nat → List Nat → Tree → Bool
  | 0, pre, .endScan w => visit 1 pre w == some 0
  | n+1, pre, .layer c w ks =>
    (here pre c == some 0) &&
    (frontier pre w == some (0, ks.map Prod.fst)) &&
    ks.all (fun (b, t) => valid n (pre ++ [b]) t)
  | _, _, _ => false

private theorem valid_sound {n : Nat} {t : Tree} {pre tail : List Nat}
    (hs : Shape (pre ++ tail)) (hm : Maximal (pre ++ tail))
    (hp : pre.head? = some 3968) (hb : base ⊆ pre)
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 1060 ∧ pop b = 3)
    (hlast : pop (pre.getLastD 3968) = 3)
    (hlen : tail.length ≤ n+1) (hv : valid n pre t = true) :
    PaintCertificate (pre ++ tail).tail := by
  induction n generalizing t pre tail with
  | zero =>
    cases t with
    | layer => contradiction
    | endScan w => exact visit_sound hs hm hp hb ht hlast hlen (beq_iff_eq.mp hv)
  | succ n ih =>
    cases t with
    | endScan => contradiction
    | layer c w ks =>
      simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
      cases tail with
      | nil =>
        simp only [List.append_nil] at hs ⊢
        exact here_sound (w := c) hs (fun he => by simp [he] at hv)
      | cons b bs =>
        have hbc := candidate_mem hs hm hp hb (ht b (by simp)) hlast
        have hmem := frontier_mem hbc hm hv.1.2
        rw [List.mem_map] at hmem
        obtain ⟨⟨a,t⟩,ha,rfl⟩ := hmem
        have hs' : Shape ((pre ++ [a]) ++ bs) := by simpa using hs
        have hm' : Maximal ((pre ++ [a]) ++ bs) := by simpa using hm
        rw [show pre ++ a :: bs = (pre ++ [a]) ++ bs by simp]
        apply ih hs' hm' ?_ ?_ (fun x hx => ht x (by simp [hx])) ?_ (by simpa using hlen)
          (List.all_eq_true.mp hv.2 _ ha)
        · obtain ⟨ds,rfl⟩ := List.head?_eq_some_iff.mp hp
          rfl
        · exact fun x hx => List.mem_append_left _ (hb hx)
        · simpa using (ht a (by simp)).2.2

private theorem layer_ok {n : Nat} {pre : List Nat} {color prune : Nat} {kids : List (Nat × Tree)}
    (hc : here pre color = some 0)
    (hf : frontier pre prune = some (0, kids.map Prod.fst))
    (hk : (kids.all fun (b, t) => valid n (pre ++ [b]) t) = true) :
    valid (n+1) pre (.layer color prune kids) = true := by
  simp only [valid, hc, hf, hk, beq_self_eq_true, Bool.and_self]

private theorem branch_triples {tail : List Nat} (hs : Shape ([3968, 2144] ++ tail))
    (hm : Maximal ([3968, 2144] ++ tail)) : ∀ a ∈ tail, pop a = 3 := by
  intro a ha
  have hamem : a ∈ [3968, 2144] ++ tail := List.mem_append_right _ ha
  have hb := Shape.bound hs a hamem
  have hne : a ≠ 3968 := by
    intro he
    exact (List.nodup_append.mp (Shape.nodup hs)).2.2 3968 (by simp) a ha he.symm
  have hd := (List.pairwise_append.mp (ordered_digits (Shape.bound hs) hm)).2.2 2144 (by simp) a ha
  have h2144 : count12 2144 = 3 := by decide
  rcases Shape.size hs a hamem with h3 | h4 | he
  · rw [pop_eq hb, h3]
  · unfold digit at hd
    omega
  · exact (hne he).elim

private theorem triple_lt {pre tail : List Nat} {a b : Nat}
    (hs : Shape (pre ++ a :: tail)) (hm : Maximal (pre ++ a :: tail))
    (ha : pop a = 3) (hb : pop b = 3) (hbt : b ∈ tail) : b < a := by
  have ham : a ∈ pre ++ a :: tail := by simp
  have hbm : b ∈ pre ++ a :: tail := by simp [hbt]
  have hca := (pop_eq (Shape.bound hs a ham)).symm.trans ha
  have hcb := (pop_eq (Shape.bound hs b hbm)).symm.trans hb
  have ho := (List.pairwise_cons.mp (List.pairwise_append.mp (ordered_digits (Shape.bound hs) hm)).2.1).1 b hbt
  have hn := (List.nodup_cons.mp (List.nodup_append.mp (Shape.nodup hs)).2.1).1
  have hne : b ≠ a := by
    intro he
    subst b
    exact hn hbt
  unfold digit at ho
  omega

private theorem inside_ge {tail : List Nat} (hc : outsideCount tail = 0) :
    ∀ a ∈ tail, 128 ≤ a := by
  intro a ha
  by_contra! he
  have hmem : a ∈ tail.filter (fun a => a < 128) :=
    List.mem_filter.mpr ⟨ha, by simp [he]⟩
  have hn : tail.filter (fun a => a < 128) = [] := by
    apply List.length_eq_zero_iff.mp
    simpa only [outsideCount, List.countP_eq_length_filter] using hc
  simp [hn] at hmem

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem firstMask :
    (nextBlocks [3968,2144]).filter (fun a => 2054 < a) = [2072] := by decide +kernel

private def thirdChoices : List Nat :=
  (nextBlocks [3968,2144,2072,2054]).filter fun c => 1060 < c &&
    (nextBlocks [3968,2144,2072,2054,c]).contains 1060 &&
      !smaller [3968,2144,2072,2054,c,1060]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem thirdMask : thirdChoices = [1104] := by decide +kernel

private theorem prefix_data {tail : List Nat} (hs : Shape ([3968,2144] ++ tail))
    (hm : Maximal ([3968,2144] ++ tail))
    (hc : outsideCount tail = 0) (h2 : tail.getD 1 0 = 2054)
    (h4 : tail.getD 3 0 = 1060) :
    ∃ ts, [3968,2144] ++ tail = base ++ ts ∧
      ∀ b ∈ ts, 128 ≤ b ∧ b < 1060 ∧ pop b = 3 := by
  have hlo := Shape.lo hs
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo
  have hpop := branch_triples hs hm
  have hin := inside_ge hc
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, es⟩⟩⟩⟩⟩ <;> try simp at hlo
  have hb : b = 2054 := h2
  have hd : d = 1060 := h4
  subst b
  subst d
  have ham := nextBlocks_mem hs hm (by decide : ([3968,2144] : List Nat).head? = some 3968)
  have hab := triple_lt hs hm (hpop a (by simp)) (hpop 2054 (by simp)) (by simp)
  have ha : a ∈ [2072] := firstMask ▸ List.mem_filter.mpr ⟨ham, by simp [hab]⟩
  simp only [List.mem_singleton] at ha
  subst a
  have hsc : Shape ([3968,2144,2072,2054] ++ c :: 1060 :: e :: es) := hs
  have hmc : Maximal ([3968,2144,2072,2054] ++ c :: 1060 :: e :: es) := hm
  have hcm := nextBlocks_mem hsc hmc (by decide : ([3968,2144,2072,2054] : List Nat).head? = some 3968)
  have hcd := triple_lt hsc hmc (hpop c (by simp)) (hpop 1060 (by simp)) (by simp)
  have hsd : Shape ([3968,2144,2072,2054,c] ++ 1060 :: e :: es) := hs
  have hmd : Maximal ([3968,2144,2072,2054,c] ++ 1060 :: e :: es) := hm
  have hdm := nextBlocks_mem hsd hmd (rfl : ([3968,2144,2072,2054,c] : List Nat).head? = some 3968)
  have hsmall := smaller_false (maximal_prefix [3968,2144,2072,2054,c,1060] (e :: es) hm)
  have hcm' : c ∈ thirdChoices := List.mem_filter.mpr
    ⟨hcm, by
      have hcontains : (nextBlocks [3968,2144,2072,2054,c]).contains 1060 = true :=
        List.contains_iff_mem.mpr hdm
      simp [hcd, hdm, hsmall]⟩
  have heq : c = 1104 := by simpa [thirdMask] using hcm'
  subst c
  refine ⟨e :: es, rfl, fun x hx => ⟨hin x (by simp [hx]), ?_, hpop x (by simp [hx])⟩⟩
  exact triple_lt (pre := [3968,2144,2072,2054,1104]) hs hm (by decide) (hpop x (by simp [hx])) hx

private def t_a584_546_324 : Tree := .layer 0x0 0x0 [(304, .endScan 0x1512ce8a46217530eac42861a8967452310ba9875621430e17114631d4a46d10544b3a291885d4c3ab10a1840d7119d86a5236881512ce8a46217530eac42861a8967452310ba98756214308386ba306d4a46d103b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac86421),
(296, .endScan 0x15128ace46217350eac24681a8945672310b9a8756123408bb115e10d4a46d10a8945672310b9a87561234085c31cc1b2a52368815128ace46217350eac24681a8945672310b9a8756123408b8638b12d4a46d103b2a54499085c54bab1a1085d952a24c842e2a5d58d0842eca951264217152eac68421),
(289, .endScan 0x2e06e025c5a5236880da8a6c18b4a46d1016ec45c216948da2170a352342d291b4406b70d2825a5236885c0dc05c634a46d10c05b853a16948da2146c2dc442d291b4405c31d01b5a52368803b0b7112b4a46d10b811ac18d6948da2170380971ad291b441d9256a084c2e2a5c8594d02ec92b5042617152e42ca86181048206e06e025c5a523688),
(274, .endScan 0x2e170d5985291b4405c2e1ab84a5236880b85c353194a46d1005c2e19994a5236883016e14e8ca52368802e2368c1b5291b440ec94b3042617152e42ca861),
(273, .endScan 0x29d7019d31291b4405c353730625236880a75c06a5c4a46d10a06b867612948da202e175cc425291b4405c2e19986a5236885186b7304c4a46d10b81b80b8b8948da202e18e60db1291b4400d7119d94a5236880b88bb31294a46d1014ec0674d8948da20ec92b5042617152e42ca6818104820453ae033a62523688),
(266, .endScan 0xa06b862ec2948da2185d40b1e25291b442e146a0e8ca523688281ae19d84a523688170a3523465291b44016e1b16252948da20),
(265, .endScan 0x14eb80d296948da2170b88a342d291b442e146a0e85a5236880d46bac04b4a46d1014eb80d4c6948da202e170d4c2d291b4428c35ba025a5236880b7622e1194a46d1017622bc252948da2185c4518cad291b442e206ac694a5236880a76034a6b4a46d108104820453ae034a5a523688),
(259, .endScan 0xa35075c198948da2029d701a565291b44281ae18ba625236880b85d746094a46d1014eb80cec2948da2029d40d1dc5291b4428c35ba304a5236885c0dc04b994a46d10170c7380da948da2185c45199b1291b4428386ba314a5236880a760347694a46d108104820453ae03474a523688),
(194, .endScan 0xa8954763210b9a786534120d44aa3b19085cd3c329a0906a2551d8c842e69e194d0483512a8ec6421734f0ca68241a8954763210b9a786534120d44aa3b19085cd3c329a0906a2551d8c842e69e194d0483512a8ec6421734f0ca68241),
(193, .endScan 0x16e1b1621a948da202e1768c135291b4428d46c1986a5236885186ba304d4a46d1089a45672310b9a785612340c4d33a291885d4bc2b10a1868386ba306a523688),
(176, .endScan 0x1512ce8a4621752f0ac42861a8967452310ba9785621430d44b3a291885d4bc2b10a186a259d148c42ea5e158850c3512ce8a4621752f0ac42861),
(168, .endScan 0x15128ace4621734f0ac24681a8945672310b9a785612340d44a2b391885cd3c2b091a06a25159c8c42e69e15848d035128ace4621734f0ac24681),
(161, .endScan 0x2e146a4685a5236880d6e1a504b4a46d10c05b853a16948da2146c2dc442d291b442e06e025c5a523688),
(148, .endScan 0x6168d9d2214a46d10c28bb580b2948da210eca95226416f5308642ca1),
(146, .endScan 0xda835c18d4a46d10170b86a632948da210eca95226416f5308624ca1),
(145, .endScan 0x170d6e6418948da202e175cc131291b44053ae033a62523688),
(140, .endScan 0xb85d716214a46d10),
(138, .endScan 0x5035c317294a46d10),
(137, .endScan 0x53ae034a5a523688),
(133, .endScan 0x5c29c3570a523688),
(131, .endScan 0x53ae03474a523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_324_ok : valid 1 (((base ++ [584]) ++ [546]) ++ [324]) t_a584_546_324 = true := by
  simp only [t_a584_546_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_546_321 : Tree := .layer 0x210502046b88969632523688 0x4c2a3b19085cd43b29a090530a8ec64217350eca682419854763210b9a876534120cc2a3b19085cd43b29a090426151d8c842e6a1d94d048312ce8a4621752f0ac428618976543210ba9786543210c4bb2a19085d4bc32a190866151d8c842e6a1d94d048330a8ec64217350eca6824126151d8c842e6a1d94d048312ce8a46217530eac42861 [(276, .endScan 0x36a29b9885291b442ec06a2334a5236880da8a6e1194a46d101b516e6212948da203614dcc4a5291b4428d46398b0a5236880b761ab0614a46d101b5b852232948da21314ce8a4621752f0ac4286198a67452310ba9785621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1c10442046d4537310a523688),
(274, .endScan 0x35c45b18c5291b4405b80da3a4a5236880d7116c1994a46d10c30b5dc418948da2186a2d8c625291b4406b88b58d0a5236880b761ab04c4a46d10c29c2d2338948da21314ce8a4621752f0ac4286198a67452310ba9785621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1810442046b88b6318a523688),
(161, .endScan 0x2a6151d8c842e6a1d94d0483530a8ec64217350eca68241a8967452310ba9785621430d44b3a291885d4bc2b10a1870a7096919a523688),
(148, .endScan 0x185d8574885291b4406d6e1602ca52368843b2a5489905bd4c2190b2846d4537310a523688),
(146, .endScan 0x2dc31d5831291b4406b88b60cca52368843b2a5489905bd4c218932846b88b6318a523688),
(145, .endScan 0x9a854763210b9a876534120cd42a3b19085cd43b29a09046b8896b18a523688),
(133, .endScan 0x5b803b474a523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_321_ok : valid 1 (((base ++ [584]) ++ [546]) ++ [321]) t_a584_546_321 = true := by
  simp only [t_a584_546_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_546_276 : Tree := .layer 0x0 0x9867452310ba9875621430cc33a291885d4c3ab10a1849867452310ba9875621430912eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc33a291885d4c3ab10a184eca93026417152e8642ca1 [(265, .endScan 0xd68c0a1356548da2176035a214ca91b4435a30426a59523688602cda846b2a46d10d68c0a1ac6548da2185c2ea118ca91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442075a30284d59523688),
(146, .endScan 0x5036b706542a46d10b85c131a98548da210eca95226416f5308624ca1),
(145, .endScan 0x89a54763210b9a786534120cd433a291885d4c3ab10a1875c28c83a61523688),
(138, .endScan 0x1512a8ec6421734f0ca68241),
(137, .endScan 0x30b852ac199523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_276_ok : valid 1 (((base ++ [584]) ++ [546]) ++ [276]) t_a584_546_276 = true := by
  simp only [t_a584_546_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_546_274 : Tree := .layer 0x0 0x9845672310b9a875612340cc22b391885cd43ab091a0512a8ec6421734f0ca68241225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc22b391885cd43ab091a04eca93026417152e8624ca1 [(265, .endScan 0x1ae22ab066548da202dc065a52ca91b44262951d8c842e69e194d0483ae14212e2ca91b4406b88aa8d195236884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442046b88aac199523688),
(145, .endScan 0x98a54763210b9a786534120c4d2a3b19085cd3c329a09046b88aab1a1523688),
(140, .endScan 0x1512a8ec6421734f0ca68241),
(137, .endScan 0x6b88aac199523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_274_ok : valid 1 (((base ++ [584]) ++ [546]) ++ [274]) t_a584_546_274 = true := by
  simp only [t_a584_546_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_546_273 : Tree := .layer 0x210502046b88955631523688 0x8954763210b9a786534120c4aa3b19085cd3c329a090625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190862551d8c842e6a1d94d048312a8ec64217350eca68241 [(137, .endScan 0x6b88955199523688),
(133, .endScan 0x5b8039674c523688),
(131, .endScan 0x6b88955631523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_273_ok : valid 1 (((base ++ [584]) ++ [546]) ++ [273]) t_a584_546_273 = true := by
  simp only [t_a584_546_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_546 : Tree := .layer 0x0 0x10a8ec64217350eca68241867452310ba9875621430c2a3b19085cd43b29a0906151d8c842e6a1d94d04830a8ec64217350eca6824110ce8a46217530eac42861854763210b9a876534120c33a291885d4c3ab10a1850a8ec64217350eca6824142a3b19085cd43b29a0906151d8c842e6a1d94d04830a8ec64217350eca68241 [(324, t_a584_546_324), (321, t_a584_546_321), (276, t_a584_546_276), (274, t_a584_546_274), (273, t_a584_546_273)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_546_ok : valid 2 ((base ++ [584]) ++ [546]) t_a584_546 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_546_324_ok, t_a584_546_321_ok, t_a584_546_276_ok, t_a584_546_274_ok, t_a584_546_273_ok, Bool.and_self]

private def t_a584_545_324 : Tree := .layer 0x8104c206b1a8c44a52d23688 0x3b44a291885d44bab10a184 [(304, .endScan 0x6168c417a54a46d10c2d1882e6a948da2185a3107475291b4431146c1d86a523688614620bd2d4a46d10c2d1887a1a948da21b0a082ee95291b4430c25a1e26a52368803b0b711154e46d10c283b0a63a948da21810b5831b5391b4430a3105e96a5236883b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac86421410542070b4620bd2a523688),
(296, .endScan 0x61683853a34a46d10a30c6dc216948da202e18db842d291b4430b85a4685a5236880d711a912b4a46d10c2d0703a56948da2185a30a742d291b4406171c6895a5236886a01d41d2b4a46d10c283b0a656948da21a814e074ad291b4430a0e14e95a5236883b2a54499085c54bab1a1085d952a24c842e2a5d58d0842eca951264217152eac684214104c2070b41c29d1a523688),
(274, .endScan 0x1a8d5010dc5391b4406d6a023c4ab236886a35404b894e46d10a06b86a5189c8da2035d45cc131291b44351aa00dd0a7236886145dab04c4a46d10c05b853a229c8da2185a30a7465291b443614105dd625236880da8a4b1ac4a46d10d4640437529c8da20ec94b3042617152e42ca8618104820751aa021b8a723688),
(273, .endScan 0x158d4622951691b442b1a8c45462d2368856351882ac5a46d10b88a30b9189c8da2035d60ac139291b44351aa00dc627236885182d6b04c5a46d10b81b80b8a89c8da2185a0e07475291b4430b4621e94a5236880d40b8bd294a46d10ac6188a558b48da20ec92b5042617152e42ca6818104c206b1a8c452a2d23688),
(266, .endScan 0xb88a3097229c8da2158d4612a25691b44283ae0358ca5236880d8594b1a94a46d10b88a30b9429c8da2140d70d4a85391b4405c35b9884a5236885c28d48d114e46d10c2e1691a32948da2188a360eca5291b4406a05c5e94a5236885c40c25ca94e46d1081044206e228c25c8a723688),
(265, .endScan 0x16eb8818c6948da202dd710342d291b44283ae03585a5236880d7582e04b4a46d1016eb880666948da21a8d5012e25391b4428c16b6025ad236880b7622e1114e46d10170c6dc232948da2185a31074ad291b4406a05c4e95a5236880b7620632b4a46d10410542045bae20631a523688),
(259, .endScan 0xbb0c0da198948da2029d7403565291b442bc2e00ea625236880d7582e6094a46d1014eab00ec2b48da2029d7019d85291b4428c16b6304ad236885c0dc04b914e46d10c2d070a738948da2185a3105eb1291b4406a05c4bd625236880a768067694a46d104105020453ae80674a523688),
(194, .endScan 0x5630c44a8d5a46d10af0070951ab48da202ed003aa35391b442ec0421dc6a5236880b96023a4d5a46d10c283853a3a948da2188188af495295b442b1862252aad23688),
(193, .endScan 0x7a8d4e10d4a46d10a30d29c11a9c8da2036a292c695291b4428c16b1826ad236885c08d60c554e46d10d40a703a3a948da21810b523495395b4406a05c4bd2a523688),
(176, .endScan 0x185a3105e95291b4418d81b6046ad236886168c41d1d4a46d10c2e106669a948da2186128ce935291b4430b4620bd2a523688),
(168, .endScan 0x185a0e14e8d291b4428c31b7085a5236886168381d2b4a46d10c2d1853a16948da2030b8e344ad291b4430b41c29d1a523688),
(162, .endScan 0x36a29b0629391b4405bb11708527236880d6e1a504a4e46d10b81b80b8c49c8da2146c2dc4429391b442e06e025c52723688),
(148, .endScan 0x185d41b3045391b4428c34b702ca52368843b2a5489905bd4c2190b2868c16b6304ad23688),
(146, .endScan 0x146a31a3231391b4406d6a021ccab2368843b2a5489905bd4c2189328751aa021b8a723688),
(145, .endScan 0xa35b80c5189c8da202e0aeac131691b442b1a8c452a2d23688),
(140, .endScan 0x35d48b9885291b4406bac17304a523688),
(138, .endScan 0x1a8d8505ca5291b442e228c25c8a723688),
(137, .endScan 0x5bae20631a523688),
(133, .endScan 0x2b1a8c44a8ad23688),
(131, .endScan 0x2b1a8c44a52d23688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_324_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [324]) t_a584_545_324 = true := by
  simp only [t_a584_545_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_322 : Tree := .layer 0xa10482068b36046a62713688 0x8976543210ba978654321080 [(304, .endScan 0x28da91a991389b44051b5235862713688606dc28d0c4e26d10a2ec2e06189c4da2170175c2131389b4430a46b4686271368861ad14198c4e26d10c2dc283a189c4da2028d8e360b1389b4428c31d4196271368831ae20632d4a46d1098a76543210ba9786543210bb2a54499085c54bab218905d952a24c842e2a5d590c482eca951264217152eac862418108820451b5235322713688),
(296, .endScan 0x168d881a98d291b442e141d7085a5236880c6ea2e10b4a46d10c2ea2c0716948da202ed469412d291b44351a9029d1a5236885a3603530b4a46d101aea2e2216948da2035070d4cad291b4430a31131b5a52368801aea6622b4a46d1098a76543210ba9786543210bb2a54499085c54bab1a0905d952a24c842e2a5d58d0482eca951264217152eac68241a104c206d1b103531a523688),
(276, .endScan 0x61741453314e26d10c2e828a7429c4da2185d0516625389b442ea0606e8627136880d6e18d10c4e26d10c2e82833529c4da202dd80c6585389b4430b8514cd0a7136880d751711194a46d10c2dc283a429c4da2018d8dc0cb5291b442629d950c842ea5e1950c842eca953042617152e24ca861210482070ba0a2998a713688),
(273, .endScan 0x5d70808a744e26d10bae10117189c4da21ad1a102635389b442eb00c2e84a7136880b768069494e26d101ae108a7589c4da2185d0506635389b442ea0e02e3227136886a3520539c4a46d10c291ad1a429c4da2018d75388b1291b442629d950c842ea5e1950c842eca935042617152e24ca681a1048206eb840453a2713688),
(268, .endScan 0x5bb400e94a7136880b76801d614e26d101b5b8580b2948da2130a35234a5389b4405bb4034a4a7136880b7600e9614e26d101adc31a2429c4da2030bad83185389b4405da8d282ca5236885c05d708614e26d10ac6c40c65a948da21314eca86421752f0ca86421210482045bb400e94a713688),
(265, .endScan 0x25a3620694a7136884b46c40d614e26d101ae160a716948da2036b70b012d291b4435a34204d4a7136884b46c069494e26d1016ed00d2929c4da2036a0dba085389b44063751708ca523688606dc28d214e26d10b86a210756948da21314eca86421752f0ca86421810482065a3620694a713688),
(261, .endScan 0x28b36046b0a7136885166c08d294e26d10bac030361c9c4da2176025b8131389b442eb84045d0a7136884146c46b294e26d10a2ec08d6429c4da2175c0112e85389b442e141d708ca5236880a36a46b214e26d10ac6b881a52948da21314eca86421752f0ca86421a10482068b36046b0a713688),
(193, .endScan 0x5c25188d0d4e26d108c6d40d09a94ada2158d7018c35291b443016cc1e26a523688600dba1c254e26d1002ec6e063a948da2145d81c0c95389b442b1ae20632a523688),
(176, .endScan 0x1a8235d4431389b4430d683a8862713688606dc28d0c4e26d10a2ec2e06189c4da2170175c2131389b44051b5235322713688),
(168, .endScan 0x168d881a98d291b442e141d7085a5236886a352053a34a46d10b46c06a616948da2035d45c442d291b442d1b103531a523688),
(162, .endScan 0x35c29d2831389b4406d41b740627136880c2eb60c4c4e26d101ae14eb0189c4da2185c28a6631389b442ea0e025c62713688),
(148, .endScan 0x2dda018ca5389b4428bb023196271368843b2a5489905bd4c2190b2870ba0a2998a713688),
(146, .endScan 0x1051b11ac35389b4405a76034a6271368843b2a5489905bd4c218932860a3623532a713688),
(145, .endScan 0x1b51756418948da202dd8819531391b442eb840453a2713688),
(140, .endScan 0x145d8507285391b4405bb400e94a713688),
(138, .endScan 0x12dc3007585389b442eb00c0dd0a713688),
(137, .endScan 0x25a3620694a713688),
(133, .endScan 0x28b36046b0a713688),
(131, .endScan 0x28b36046a62713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_322_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [322]) t_a584_545_322 = true := by
  simp only [t_a584_545_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_321 : Tree := .layer 0x410442066a40b88ba2713688 0x112eca86421752f0ca864218976543210ba978654321080 [(304, .endScan 0x30368c68d22713688606d18d1344e26d1014ed41c2589c4da21b0b46a0c31389b4435181b4686271368861aea0832c4e26d10c29d40ba189c4da21a8c2917431389b443520622e96271368851b0a7032c4e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d9612a4c482e2a5d0d58482ecb095262417152e86ac421410442070368c68d22713688),
(296, .endScan 0x20bae07032a7136884175c0e10d4e26d10166d08c29a9c4da2105d70c0c35389b4436015d0526a7236884175c083354e26d10c2ea09134a9c4da2106b81c0cb5389b4406845d8532a71368851b0a703254e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d521aa4c482e269cd158482ea90d5262417134e68ac421410542060bae07032a713688),
(290, .endScan 0xa6789452310ba8975621430d33c4a291885d44bab10a1846b8636c0627136880d70d6520c4e26d10a6789452310ba8975621430dd411a8c644e26d101ae1ad30189c4da2185c2994631389b44299e25148c42ea25d58850c34cf128a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a1908699e25148c42ea25d58850c34cf128a46217512eac4286141054206ea08d60c62713688),
(276, .endScan 0x13502e22e85389b4405b86870b0a7136880a35c46b0c4e26d10985a351a129c4da2035d28d4131389b4430b84a68d0a7136884d40a45d314e26d109a8188ba529c4da2106b81c0cb5389b443518522e90a7136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410442066a05c45d0a713688),
(274, .endScan 0x13520522e99389b4406b80865c6a7136880a26b86b094e26d101ae1a9b0189c4da2176015c2c25391b4406b00a6e8727136884d40a45d0e4e26d10d682341ac29c4da2185d41226b1389b4430a7502e90a7136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410442066a40a45d32713688),
(268, .endScan 0xbb00b582929c8da2175184b8185389b4406d6ac2034a7236885d805a0a694e46d10bb00b516129c8da2176015c2c25391b4406ba51a830a7136885d80d60a514e46d10d8057414d29c8da21a8c0da3485389b442629d950c842ea5e1950c843314eca86421752f0ca8642181058206ec02d60a4a723688),
(266, .endScan 0x986ba8a0c29c4da2170968c44c5389b4426a40b8694a7136885c25188d294e26d10b84b461a129c4da2035c3536085389b4426168d4684a7136885c35c203614e26d1082eb8606529c4da21b0b46a0c85389b442629d950c842ea5e1950c843314eca86421752f0ca8642141054206e12d188d0a713688),
(176, .endScan 0x18635102cd1395b4430d750688627136880a76a0e12c4e26d10d85a3506189c4da21a8c0da3431389b4430368c68d22713688),
(168, .endScan 0x1b0344d4435389b4420bae07086a713688617680894d4e26d10166d06229a9c4da2030ba1ba035389b4420bae07032a713688),
(162, .endScan 0x1ad18530631389b442e06dc068527236885d80d60a4a4e46d10c2cc29a3189c4da2185c2994631389b442ea08d60c62713688),
(148, .endScan 0x13502e22e85389b4430d453a886271368843b2a5489905bd4c2190b2866a05c45d0a713688),
(146, .endScan 0x35c0432e35389b443007656c06272b68843b2a5489905bd4c218932866a40a45d32713688),
(145, .endScan 0x1ae195a4189c8da2035da514131389b4406b00b8dd0a713688),
(140, .endScan 0x35d9506885391b442ec02d60a4a723688),
(138, .endScan 0x36a2cc6885389b442e12d188d0a713688),
(137, .endScan 0x5135c46b0a713688),
(133, .endScan 0x6b8094cb8a713688),
(131, .endScan 0x26a40b88ba2713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_321_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [321]) t_a584_545_321 = true := by
  simp only [t_a584_545_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_304 : Tree := .layer 0x8104420683b0a6e114713688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(268, .endScan 0x6a303551a18e26d10c2e06dc1431c4da2185d48434a6389b443518154694c7136886150d68d098e26d10a351b511131c4da218606dc22a6389b4400d81a7456c7136880d41da88a98e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ecb493062417152e86ac421410442075181aa8d0c713688),
(266, .endScan 0x61ae1691118e26d10c35c2d21431c4da21ae085c0ca6389b4430d85a4454c71368861ae1688898e26d10d8542e06531c4da2146b86a2226389b4430d50d4194c71368803b0b708a98e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ecb493062417152e86ac241810582070d70b4888c713688),
(265, .endScan 0x30d7522888c71368861aea450a18e26d10da840d13531c4da2186548a26a6389b440539617094c7136886d421689898e26d10a32d4616131c4da2029d811a2b6389b4405cb1184b4c7136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070d7522888c713688),
(261, .endScan 0x30d7505510c7136886b8614a1298e26d10c35d42a2131c4da2186d41544a6389b4430d7505094c7136886b86050b298e26d10d8518a16531c4da2005cb1c2ca6389b4428c863a894c7136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070d7505510c713688),
(259, .endScan 0x283b0a6e11471368861aea4510a8e26d10d8517522151c4da2185c0db842a389b4436145c6885471368861aea2830a8e26d10170d4e16151c4da2029d811acaa389b4401d853709547136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104420683b0a6e114713688),
(168, .endScan 0xec29b8456389b4428c863a886c7136880ba8c7088d8e26d10172c30329b1c4da203518ea2236389b4401d853708ac713688),
(162, .endScan 0x5cb1c2c36389b4430d51144c6c7136886171085d0d8e26d10c3540d131b1c4da2185c0aa3436389b44053b02358ac713688),
(148, .endScan 0x1a8c2942e86389b4405c3538454c71368843b2a5489905bd4c2190b2875185285d0c713688),
(146, .endScan 0x145d70c0a86389b4430a7508694c71368843b2a5489905bd4c218932870a75085d0c713688),
(145, .endScan 0xc294351a531c4da2186c29a22a6389b4428ba8c7088c713688),
(140, .endScan 0x1a8c0d54686389b4435181aa8d0c713688),
(138, .endScan 0x186b85a4286389b4430d70b4888c713688),
(137, .endScan 0x30d7522888c713688),
(133, .endScan 0x283b0a6e0a4713688),
(131, .endScan 0x283b0a6e114713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_304_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [304]) t_a584_545_304 = true := by
  simp only [t_a584_545_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_296 : Tree := .layer 0x4108c2046a15386a63523688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x355a8b8885a91b442e0b0a3194b5236880d56a2e1096a46d10a321b414d2d48da2032d45c44a5a91b4406ab517030b5236886150d41d296a46d10172c34a0d2d48da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ea94d3062417134e68ac4212104c2046ab517110b523688),
(274, .endScan 0x15da81a985a91b442a1b0b7084b5236880576a2e1096a46d10c85c291a1ad48da202e58694135a91b4435195029d0b5236886150d41d0d6a46d100b5c05c652d48da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ea94d3062417134e68ac2414104c2042bb503530b523688),
(273, .endScan 0xd4654814e8d48da202e0b53a831a91b4402d6e23086b523688642e168d096a46d10172d46a212d48da21a8ca814e31a91b4406ab51702635236880d4238532e6a46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c20751952053a3523688),
(261, .endScan 0xc85a0ed442d48da20350a9c34a5a91b4430b95160c4b5236885c103ae1296a46d101705a9d442d48da2150d85b8425a91b44060a9c3594b5236880172c74a296a46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206e1503ae10b523688),
(259, .endScan 0xc85a0ed418d48da2016b711a831a91b4432170b48c635236880b96a34a096a46d101a854e14e8d48da2015da81a931a91b4406ab51710635236880a72c34a296a46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214108c2046a15386a63523688),
(162, .endScan 0x5cb1d2835a91b443217102e86b5236880d5616604d6a46d100ae18ea21ad48da202e58694135a91b4406a11c3532b523688),
(148, .endScan 0x2e570d4885a91b4405cb51a034b52368843b2a5489905bd4c2190b2846ab517110b523688),
(146, .endScan 0x1b0a81b0635a91b440635617086b52368843b2a5489905bd4c218932842bb503530b523688),
(145, .endScan 0x1705aea418d48da202e5a8d4131a91b44351952053a3523688),
(140, .endScan 0x2e5a8c6885a91b4405cb51a504b523688),
(138, .endScan 0x150d46c44a5a91b4432170b48d0b523688),
(137, .endScan 0x6356a2e10b523688),
(133, .endScan 0x2e1503ae10b523688),
(131, .endScan 0x6a15386a63523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_296_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [296]) t_a584_545_296 = true := by
  simp only [t_a584_545_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_290 : Tree := .layer 0x41050207012d395384713688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x5c2e06c1918e26d10c2e14e15431c4da202dda81a226389b4405c1519d84e5236880d5618d10cae26d10c3517521431c4da2030b85872a6389b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953042617152e24ac861a1044206e170360c8c713688),
(273, .endScan 0x6b811751118e26d10d68c29c1431c4da2185985382a6389b440558599d04e5236880b72a33109ca46d10184b8d19531c4da2185c29d4286389b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca935042617152e24ac681c10542075a30a7088c713688),
(268, .endScan 0x5d5417304e5236880a32a34669ca46d101b558580b3548da2036a35811a5391b4405d5415838e5236880baa173109ca46d10c28bb1a1431c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502045d5417304e523688),
(265, .endScan 0x6c6dc0588c7136885d7006e0a18e26d10c15d852217548da2036ab0b012ea91b4430c68ba850c7136885c35c288898e26d10185d45d1131c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1084208606ea2e88c713688),
(261, .endScan 0x2ec28c6c08c7136885d6018e0a98e26d1016e0a6ac13948da2028ca8d1937291b442ec28c6850c7136880d70c54a298e26d1016e18ea1431c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1090204612dc7508c713688),
(148, .endScan 0x17037042e32389b4430b81ba846471368843b2a5489905bd4c2190b2870169ca9c24713688),
(146, .endScan 0x180a6ec2a86389b442ec0d03454c71368843b2a5489905bd4c21893287517614188c713688),
(145, .endScan 0xb81b8519191c4da202dca8cc133291b443012d391c2c713688),
(140, .endScan 0x2dc88d5887291b4405d5417304e523688),
(138, .endScan 0x2ac2cc58a7291b4405d4297320e523688),
(137, .endScan 0x606ea2e88c713688),
(133, .endScan 0x3012d395234713688),
(131, .endScan 0x2e10dc10b8c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_290_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [290]) t_a584_545_290 = true := by
  simp only [t_a584_545_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_276 : Tree := .layer 0x41050206e06cc10b8c713688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0xc3514e54431c4da21ae141c84a6389b4428d561708595236886144bb108d8e26d10c3514e42531c4da2186a2e54426389b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070d4539510c713688),
(259, .endScan 0xb81b3042e31c4da2030ba517428b89b4435c10a23a715236886144bb1a0a8e26d10181b3057435c4da202837057487389b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206e06cc10b8c713688),
(146, .endScan 0x28d7058ca6389b442ec10b44c6171368843b2a5489905bd4c2189328451ae0b1b0c713688),
(145, .endScan 0xb85d0519185c4da202eb8858436389b440606cc15c65713688),
(140, .endScan 0x18512ec6846389b4430a25d8d08c713688),
(138, .endScan 0x2e0b519ca4a91b4435c10a23b89523688),
(137, .endScan 0x6174a2e889713688),
(133, .endScan 0x2e06cc10a74713688),
(131, .endScan 0x2e06cc10b8c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_276_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [276]) t_a584_545_276 = true := by
  simp only [t_a584_545_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_274 : Tree := .layer 0x210882085135c16361713688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x30c68ba888c7136885d8842d1a18e26d101b50adc417148da2032ba8b842ca91b4406c6aa04d4c7136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121048206ec4216898c713688),
(261, .endScan 0x2518dc10d297136886ba813214c2e26d10d551802e9d148da202aba019d30a99b4405135c119a97136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210882085135c16329713688),
(145, .endScan 0x169c36111b1c4da21ae1601aa30b89b4405135c11b31713688),
(140, .endScan 0x2dcb0d5884a91b4405d56173109523688),
(138, .endScan 0x2ac2ec58a6291b443554600bd4c523688),
(137, .endScan 0x606e82e88d713688),
(133, .endScan 0x5135c16329713688),
(131, .endScan 0x5135c16361713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_274_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [274]) t_a584_545_274 = true := by
  simp only [t_a584_545_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_273 : Tree := .layer 0x81088208614d982b8c713688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x16e5a8cc13148da2170d90b4146391b4430d551a82cc5236885632c30a698a46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542045b96a3304c523688),
(266, .endScan 0xbb0a26a0a31c4da2170374142c6389b4406d42ba90cc5236885c368282a98e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1044206e06e828c8c713688),
(140, .endScan 0x2dcb119886a91b4405d5682b04e523688),
(138, .endScan 0x2e216a1ca7291b4435546103d49523688),
(137, .endScan 0x30c6897508c713688),
(133, .endScan 0x614d982a74713688),
(131, .endScan 0x614d982b8c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_273_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [273]) t_a584_545_273 = true := by
  simp only [t_a584_545_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_268 : Tree := .layer 0xa10502045d5682e609523688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x5196a3176152368861aaa3521c2a46d10bb013522545c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10442045b96235621523688),
(138, .endScan 0x176086b0154b91b4433c109489a952b688),
(137, .endScan 0x657582e059523688),
(133, .endScan 0x5196a34669523688),
(131, .endScan 0x5d5682e609523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_268_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [268]) t_a584_545_268 = true := by
  simp only [t_a584_545_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_266 : Tree := .layer 0x4105020755461017a9523688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1710b519ca548da21aa1b0a0c74a91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410842045c42d46729523688),
(137, .endScan 0x35436141b19523688),
(133, .endScan 0x35546101771523688),
(131, .endScan 0x355461017a9523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_266_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [266]) t_a584_545_266 = true := by
  simp only [t_a584_545_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_265 : Tree := .layer 0xc1084208606e945d11713688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x2ec409ad0a1713688),
(131, .endScan 0x606e945d11713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_265_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [265]) t_a584_545_265 = true := by
  simp only [t_a584_545_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_261 : Tree := .layer 0x41050206e10d98214e713688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e10d98214e713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_261_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [261]) t_a584_545_261 = true := by
  simp only [t_a584_545_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545_259 : Tree := .layer 0x41050206e10d982171713688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_259_ok : valid 1 (((base ++ [584]) ++ [545]) ++ [259]) t_a584_545_259 = true := by
  simp only [t_a584_545_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_545 : Tree := .layer 0x0 0x151e18c482e6a1cd194482a8f0c62417350e68ca421 [(324, t_a584_545_324), (322, t_a584_545_322), (321, t_a584_545_321), (304, t_a584_545_304), (296, t_a584_545_296), (290, t_a584_545_290), (276, t_a584_545_276), (274, t_a584_545_274), (273, t_a584_545_273), (268, t_a584_545_268), (266, t_a584_545_266), (265, t_a584_545_265), (261, t_a584_545_261), (259, t_a584_545_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_545_ok : valid 2 ((base ++ [584]) ++ [545]) t_a584_545 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_545_324_ok, t_a584_545_322_ok, t_a584_545_321_ok, t_a584_545_304_ok, t_a584_545_296_ok, t_a584_545_290_ok, t_a584_545_276_ok, t_a584_545_274_ok, t_a584_545_273_ok, t_a584_545_268_ok, t_a584_545_266_ok, t_a584_545_265_ok, t_a584_545_261_ok, t_a584_545_259_ok, Bool.and_self]

private def t_a584_532_324 : Tree := .layer 0x0 0x3b44a291885d44bab10a184 [(304, .endScan 0xd90b7460d4646d101b21468cda8c8da203642dd0175191b4401b214674ca8c8da20c3096878aa8c8da200c16ba306d4646d103b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac86421),
(296, .endScan 0x618521cd554646d101aac068cda8c8da218614872ad5191b440c30a43d54a8c8da20c30a44d53a8c8da200c352b312d4646d103b2a54499085c54bab1a1085d952a24c842e2a5d58d0842eca951264217152eac68421),
(289, .endScan 0x28c34b7109a3236880bae8062ab4646d10a30d2dc1168c8da2146b869422d191b4406d60b8855a323688617506e0a34646d10c28bb521468c8da2146c2dc444d191b4430a26c0d55a3236880d90b7112b4646d10a30d2e21568c8da202ed00c6aad191b441d9256a084c2e2a5c8594d02b2914ce26417314e8642ca1210502068c34b7109a323688),
(274, .endScan 0x14a912ce26417314e8642ca1a5489671320b98a74321650d2a44b389905cc53a190b286952259c4c82e629d0c859434a912ce26417314e8642ca1a5489671320b98a74321650e145dab0544646d10a6745982130b8a972165430a952259c4c82e629d0c85943460ae8c1b9191b4414a912ce26417314e8642ca1),
(273, .endScan 0x1460b5b9831191b4405d560333623236885182d6e05c4646d10c2ea2bc1188c8da2186a0d782b1191b4435016a1e3623236885182d6b0744646d10a30d6e60a88c8da21861487aab1191b4406c8519d3623236886184a531ac4656d10172c0674d88c8da20ec92b5042617152e42ca681810482068c16b73062323688),
(266, .endScan 0x170d6acc428c8da21a8c28732a5191b4405c35ab08ca32368830ba8af050a32368805c35b9888a3236880a305b460da8c8da20),
(265, .endScan 0xa305add0168c8da202eab01a1ad191b4405c35ab085a32368861a835c0ae4646d10a305adc0c68c8da218517674285191b4428c16b6039a3236885186b740534646d10c30a43955c8c8da203642dd01ad191b4428c16ba035a3236880b96034a6b4646d10810482068c16b7405a323688),
(259, .endScan 0x175580d1d28c8da21460b5ba065191b4406a2ecab0623236880dac1566294646d10a305adcc428c8da218517655885191b4428c16b6318a3236885186b746114646d10c289b20ed28c8da203642dd18a5191b4428c16ba314a3236880b960347694646d10810482068c16b7460a323688),
(194, .endScan 0x7a60352a54656d10172c0694ba8c8da20172c0674ca8c8da202e5808e9d5191b440),
(193, .endScan 0x5c3559886a323688602cce90ae4646d10cc6150d0ca8cada210ed348a462174f30ac42861c04b84393a8cada20305ae0e195195b4428c16ba306a323688),
(176, .endScan 0xd90b7460d4646d10c3096b056a8c8da2030d2d78235191b4410cea95262416f53086ac421),
(168, .endScan 0xc30a439aaa8c8da214612878ab9191b442152a5d8c482e5ea0d1948430a952ec624172f5068ca421),
(162, .endScan 0x5d701a33523236885186b7405a4646d105186b730624646d10),
(161, .endScan 0xb86b7310a4646d10c3506cc1568c8da2185176ac189191b4428c16b63072323688),
(146, .endScan 0x1461ae419b1191b442152a59c4c82e5ea10c859430a952ce264172f508642ca1),
(145, .endScan 0xc2ea2bc1188c8da2186a0d782b1191b4428c16b73062323688),
(140, .endScan 0x61a835cc154646d10),
(138, .endScan 0x51ae0167294646d10),
(137, .endScan 0x28c16b7405a323688),
(133, .endScan 0x5d5603466a323688),
(131, .endScan 0x28c16b7460a323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_324_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [324]) t_a584_532_324 = true := by
  simp only [t_a584_532_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_322 : Tree := .layer 0x0 0x8976543210ba978654321080 [(304, .endScan 0x5c05d7070c4626d10b80bae0cc88c4da2170175c2171189b4401ad18670d88c4da20c2dc283a388c4da20016cd03c6e4626d1098a76543210ba9786543210bb2a54499085c54bab218905d952a24c842e2a5d590c482eca951264217152eac86241),
(296, .endScan 0x351460a9d1a3236886a28c153334646d10940b85ca168ccda200bae0354634646d106a28c29d134646d1030b4650635a3236884c53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac68241),
(289, .endScan 0x6b441843ab4626d10d6883086e68c4da21ad1061352d189b4425a0617285a333688602cda982b4626d10c2ea08ab468c8da2180b750f191189b4430b8514cd1a3136886c04b4645c4656d10c2dc283a468c4da2180b2e870ad189b442629d950c842ea5e1950c842eca935042617152e24ca681210482075a20c21d5a313688),
(273, .endScan 0x775c06a8c4646d100eeb80d4a88c8da201dd70191b1191b4405c35af2062323688602cd9982d4626d1017098674d88c4da2185d4115671191b4428d46b983223136880bae03545c4646d101ac1ae60d88c4da2158b30191b1199b442629d950c842ea5e1950c842eca935042617152e24ca6818104c2043bae035462323688),
(268, .endScan 0x29159e2448c2e269c84d194348acf1224617134e4268ca1a4567891230b89a72134650d22b3c489185c4d3909a3286b130a3232a333688522b3c489185c4d3909a3287012eb0e0ea3136880c059a078da8c4da21314eca86421752f0ca86421),
(265, .endScan 0x6a26a2cc5a3136880d44d458734626d101a8b82ba168c8da2180b36760a5189b4403bae03232a323688602dd60c634626d10d688309ab28c4da202dd80d618d189b442502e1728ca3336885c05d708634626d10c0597398528c4da21314eca86421752f0ca86421810882046a26a2cc5a313688),
(261, .endScan 0x281a6b706623136885034d6e05c4626d101a89b3a4588c4da2180976a19b1189b4426c06a1336232b6885d80b583a44626d10d4694507388c4da2140dadc1991189b440612eaf11623136885c05d706644626d109b01aa0cd88cada21314eca86421752f0ca86421a108820681a6b70662313688),
(193, .endScan 0x616e51e06a3236885014cf182aa666d10c05ba078ca8c4da210ed348a462174f30ac42861c2d19418ba8c8da21b014a0e695195b443016cd03c6a313688),
(176, .endScan 0x5c05d7070c4626d10a36a3306588c4da2170175c2171189b4410cea95262416f53086ac421),
(168, .endScan 0xd45182a7468c8da21a8a3054ccd191b442152a5d8c482e5ea0d1948430a952ec624172f5068ca421),
(162, .endScan 0x5c2e1a33623136880b7603585c4626d100d86a1386c4656d10),
(161, .endScan 0xd45c2bd0a4646d10c059b530568c4da2180b750f189191b4435a20c21d5a313688),
(146, .endScan 0x17602d60e51191b442152a59c4c82e5ea10c859430a952ce264172f508642ca1),
(145, .endScan 0x170d6bc8188c8da2146835cc1b1189b4403bae035462323688),
(140, .endScan 0x6025da870d4626d10),
(138, .endScan 0xd45c157314646d10),
(137, .endScan 0x6a26a2cc5a313688),
(133, .endScan 0x6a26a2c672313688),
(131, .endScan 0x6a26a2c78a313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_322_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [322]) t_a584_532_322 = true := by
  simp only [t_a584_532_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_321 : Tree := .layer 0x8104c2063a02d45d0a333688 0x8976543210ba9786543210c4bb2a19085d4bc32a190843b44a291885d44bab10a184 [(304, .endScan 0x28d85383b223136885c06a58d2c4626d10a3614e16388c4da2146c2e0ec31189b4418d28a343723136880d6e05e12c4626d10b80c58d6588c4da21a8c2917471189b4405d81d589623136880d852f0b2c4626d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d9612a4c482e2a5d0d584830cea95262417152e86ac421410442068d85383b22313688),
(296, .endScan 0x1280b51742d199b4430ba514631a31368851aac30b0b4646d10170d2e10d68c4da21869451a1ad189b4406b6617031a3136885c06b06a634626d101add05c0c68c4da21281a8ba14d199b44300b517431a32b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ec62417314e68ca4218104c2065016a2e85a333688),
(274, .endScan 0x17518581e31189b442ec282c5d2231368857851b086c4626d10170b9dd0188c4da2198d40ba1b1189b4405c2e2f416231368857851858744626d1016ec3560a88c8da21701ac1a971189b441e146c2c3623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ce26417314e8642ca14104c206bc28d85862313688),
(268, .endScan 0x186945ce1a8c4da2030d28b9995189b44061a51742ea3136880c34b7380d4626d10c06b0bd05a8c4da2198d40ba195189b44061a519c36a3136880c351738654626d10c34a28d0ba8c4da20c69451a1d5189b442629d950c842ea5e1950c843314eca86421752f0ca86421c108820861a517386a313688),
(266, .endScan 0x82ed46ac428c4da202e166d5885189b4426a05c2e8ca3136880c34b738294626d10146d2e74428c4da202e173ba085189b4425a02c34aca3336884b40cc69514666d1094640672d28ccda2146c2e0ec85189b442629d950c842ea5e1950c843314eca86421752f0ca86421810442065a02cc694a333688),
(176, .endScan 0x3c02bb0b0c4656d10b80d4b1a588c4da2146c29c2c71189b4428d85c1d862313688433aa5498905bd4c21ab10868d85383b22313688),
(168, .endScan 0x25016a2e85a3336886174a28c634626d10854a9763120b97a83465210c2a54bb18905cbd41a3290865016a2e85a333688),
(162, .endScan 0x3d44da832a3136884740d458724666d10186a2e70d88c4da2146a31cc589191b4423a06a2e852333688),
(161, .endScan 0x4b4058694b4666d10c0583531578c4da2140b911a58d199b4405a029b195a333688),
(146, .endScan 0x6b851a066c4626d10854a9671320b97a84321650c2a54b389905cbd42190b286bc28d85862313688),
(145, .endScan 0x146d2e74188c4da2146131cc5b1189b4428d44c73162313688),
(140, .endScan 0x30d28b9c35189b44061a517386a313688),
(138, .endScan 0x2e166d5885189b4425a02cc694a333688),
(137, .endScan 0x23a02d45872333688),
(133, .endScan 0x30d44ba8662313688),
(131, .endScan 0x23a02d45d0a333688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_321_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [321]) t_a584_532_321 = true := by
  simp only [t_a584_532_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_304 : Tree := .layer 0x0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420cea93062417152e86ac421 [(266, .endScan 0x51b0b707118626d10a3616e0d430c4da202e1aea2266189b4402ed40ce2a6189b44146b86a2266189b44098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ecb493062417152e86ac241),
(265, .endScan 0x28d8537089c31368851b0a6e0a38626d10170d7511170c4da2182b86161ae189b44351a828695c31368851b03708ab8626d10a32d4616330c4da21a8c0a174ae189b443042e0f594c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442068d8537089c313688),
(261, .endScan 0x28cb519832c3136885196a3310d8626d10b80d531a1b0c4da218598660ab2989b4436086a1995432b688519619832d8626d10a32d46063b0c4da214654660cd6189b44065a8cc196c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482068cb519832c313688),
(259, .endScan 0x28d8537071431368851b0a6e11a8626d10a3616e0e150c4da218518ea1caa189b4405da823395431368851b037072a8626d10170d4e16350c4da202ec08d5caa189b4406a31ce89543136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442068d85370714313688),
(168, .endScan 0x1a8c73a22b0c4da203518e74296189b442152a5d8c482e5ea0d1948430a952ec624172f5068ca421),
(162, .endScan 0x5d811ab52c3136886a30285d1d8626d106c282839aa8656d10),
(161, .endScan 0x51ae1a888b8626d1002c1b531578c4da21a8c0a174ae189b4435185285d1c313688),
(146, .endScan 0x146c0dc1a96189b442152a59c4c82e5ea10c859430a952ce264172f508642ca1),
(145, .endScan 0x176a06711b0c4da218680d632b2989b4405da82338ac313688),
(140, .endScan 0x60ae18570d8626d10),
(138, .endScan 0x51b0b706a18626d10),
(137, .endScan 0x28d8537089c313688),
(133, .endScan 0x28d853706a4313688),
(131, .endScan 0x28d85370714313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_304_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [304]) t_a584_532_304 = true := by
  simp only [t_a584_532_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_296 : Tree := .layer 0x0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca8642115261d8c482e629cd194842a930ec62417314e68ca421 [(261, .endScan 0xb809adc0a8cc4da2035b301aa31989b442e0b0a319533236886144da82ac6626d10c2e54518c4cc8da2146b8680a95989b442e0b0a318ab3236884a06ba83126666d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c206e0b0b46313323688),
(259, .endScan 0xb809adc0c4cc4da2185d60b0629989b442e026b819533136886144da832a6626d10a3682ac2c2cc4da2146b8680d89989b442e026b419933136886a30a2c3a26626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c206e026b70313313688),
(162, .endScan 0x2e0355819533236886175144c8c6626d1051ae1854626646d10),
(161, .endScan 0x5c16031b2a6646d101859ae2158cc4da21b042d1a189995b442e0b0a31b13323688),
(146, .endScan 0x1b042897151995b442152a59c4c82e5ea10c859430a952ce264172f508642ca1),
(145, .endScan 0xa32c3214d8cc8da2030975c42b1989b4428da0ab0a63313688),
(140, .endScan 0x61a50a8d0d6626d10),
(138, .endScan 0x4a3202e3156666d10),
(137, .endScan 0x30bac160c8b313688),
(133, .endScan 0x2e0b0b46313323688),
(131, .endScan 0x2e026b70313313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_296_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [296]) t_a584_532_296 = true := by
  simp only [t_a584_532_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_290 : Tree := .layer 0x0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(273, .endScan 0xcaea0578c4646d101b5b80aca88c8da21ae14642971191b44051b559d0623236886628d818ad8626d10d701a868d88c8da21a8d4142e71191b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca935042617152e24ac681810582075c28c83a62323688),
(268, .endScan 0x301a9ac68ac3136886035358ca58626d10186a2bd11b0c4da20cc51b0315b0c4da20c051b5313b0c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0x35c28284b9c3136886b850509ab8626d10d70a1097170c4da2030d457a2a6189b4428bb0ab031c3136885c2e098d614646d10170b8ab0670c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c28284b9c313688),
(261, .endScan 0x5c2e2346ac3136886b8505099d8626d10d70a108f1b0c4da2180536748b2989b4433a10d853153236885036ab06654646d10170b8a8c6b0c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c282847ac313688),
(161, .endScan 0xb85cab80e8626d10c051b531570c4da2170b820758d191b4405c2e2ab834313688),
(146, .endScan 0x140dadc1951191b442152a59c4c82e5ea10c859430a952ce264172f508642ca1),
(145, .endScan 0xba8c03b9190c4da214618acc5b2189b4428bb0ab3064313688),
(140, .endScan 0xc350ae70d8626d10),
(138, .endScan 0x6b850847a98626d10),
(137, .endScan 0x35c28284b9c313688),
(133, .endScan 0x35c282847ac313688),
(131, .endScan 0x35c28284774313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_290_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [290]) t_a584_532_290 = true := by
  simp only [t_a584_532_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_289 : Tree := .layer 0x410442075c28850774313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108 [(274, .endScan 0x176085a0cd1989b442ec10b41d233136885d8216898c6626d10a2e1b0b118cc4da2180576a60b1989b4403c16a3436232b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ce26417314e8642ca121048206ec10b419a3313688),
(268, .endScan 0xc05836a62acc4da2180b06d4a95989b44061a517446b3136884c28da888d6626d10c06b0ad05acc4da2180576a6095989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c108420b0160da98ab313688),
(266, .endScan 0x170ba0cea30c4da21ae14441ea6189b4435c28885ccc3136884c28da88a96626d10b85d051942cc4da217614216685989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c28883b8c313688),
(146, .endScan 0x5d821683946646d10854a9671320b97a84321650c2a54b389905cbd42190b286b1b0b418a6313688),
(145, .endScan 0xb85d051918cc4da2146131585b1989b442e174068ca3313688),
(140, .endScan 0x180b06d4c55989b4430160da98ab313688),
(138, .endScan 0x1ae14441ea6189b4435c28883b8c313688),
(137, .endScan 0x35c28850b9c313688),
(133, .endScan 0x35c288507ac313688),
(131, .endScan 0x5c2e846754313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_289_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [289]) t_a584_532_289 = true := by
  simp only [t_a584_532_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_274 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210952619c4c82e629d0c85942a930ce26417314e8642ca1 [(261, .endScan 0x281b2b70654323688503656e05a8646d101a8c85ccd50c8da2180536a19b2989b4405bb20333543236884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a109020681b2b70654323688),
(145, .endScan 0x1a8d54781b0c4da201e135c42b2989b4405bb203346c323688),
(140, .endScan 0x6635085d0d8626d10),
(138, .endScan 0x5d850a07a98626d10),
(137, .endScan 0x2b1b0b7088c313688),
(133, .endScan 0x2b1b0b702a4313688),
(131, .endScan 0x2b1b0b70314313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_274_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [274]) t_a584_532_274 = true := by
  simp only [t_a584_532_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_273 : Tree := .layer 0x410542068bb415660c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xa3098acc5b0c4da2180ca9af056191b4428c262b0aec31368861ac0ab18d8626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442068c262b316c313688),
(266, .endScan 0xa35135cc230c4da2028d95b9846191b4428b96190acc323688603589e829a626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1044206ea3401dc8c313688),
(140, .endScan 0x198d6043436989b44301ac29e82d313688),
(138, .endScan 0x28d95b9846191b442ea3401dc8c313688),
(137, .endScan 0x28bb415605c313688),
(133, .endScan 0x3b95c06a54323688),
(131, .endScan 0x28bb415660c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_273_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [273]) t_a584_532_273 = true := by
  simp only [t_a584_532_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_268 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x260ae18570d3136884c15c30b19a626d10c06b2b1a154c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104820660ae18570d313688),
(138, .endScan 0x4c28d9d0a1a626d10),
(137, .endScan 0x61a515e88d313688),
(133, .endScan 0x2e1661982a5313688),
(131, .endScan 0x2e166198315313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_268_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [268]) t_a584_532_268 = true := by
  simp only [t_a584_532_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_266 : Tree := .layer 0x0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xd68d0211dc4c4da21ad1a042578989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075a34084771313688),
(137, .endScan 0x35a34084d59313688),
(133, .endScan 0x35a34084771313688),
(131, .endScan 0x35a340847a9313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_266_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [266]) t_a584_532_266 = true := by
  simp only [t_a584_532_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_265 : Tree := .layer 0x410442075a340509ab313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x35a34050973313688),
(131, .endScan 0x35a340509ab313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_265_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [265]) t_a584_532_265 = true := by
  simp only [t_a584_532_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_261 : Tree := .layer 0x410442075a340508ee313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x35a340508ee313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_261_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [261]) t_a584_532_261 = true := by
  simp only [t_a584_532_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532_259 : Tree := .layer 0x410442075a340508f5313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_259_ok : valid 1 (((base ++ [584]) ++ [532]) ++ [259]) t_a584_532_259 = true := by
  simp only [t_a584_532_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_532 : Tree := .layer 0x0 0xa90ec62417350e68ca421 [(324, t_a584_532_324), (322, t_a584_532_322), (321, t_a584_532_321), (304, t_a584_532_304), (296, t_a584_532_296), (290, t_a584_532_290), (289, t_a584_532_289), (274, t_a584_532_274), (273, t_a584_532_273), (268, t_a584_532_268), (266, t_a584_532_266), (265, t_a584_532_265), (261, t_a584_532_261), (259, t_a584_532_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_532_ok : valid 2 ((base ++ [584]) ++ [532]) t_a584_532 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_532_324_ok, t_a584_532_322_ok, t_a584_532_321_ok, t_a584_532_304_ok, t_a584_532_296_ok, t_a584_532_290_ok, t_a584_532_289_ok, t_a584_532_274_ok, t_a584_532_273_ok, t_a584_532_268_ok, t_a584_532_266_ok, t_a584_532_265_ok, t_a584_532_261_ok, t_a584_532_259_ok, Bool.and_self]

private def t_a584_530_324 : Tree := .layer 0x0 0x1519e2448c2e269c48d19423b44a291885d44bab10a184 [(304, .endScan 0x6070b5c1954646d10635c30951a8c8da2006cadd0875191b440635c30a54a8c8da20030d74353a8c8da206c02a233ad4646d103b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac86421),
(296, .endScan 0x6b7016629a32368851b0b7408b4646d101aea2e81168c8da200d6e02e2a34646d100d6e02e3134646d102e03513155a3236881d952a24c842e2a5d58d0842eca951264217152eac68421),
(289, .endScan 0x1a8d5010dcd191b442ec30a2155a3236880daea2c08b4646d10c2e0ac23568c8da21851769422d191b4405c6e03551a3236880bae1a10ab4646d10c05b853a268c8da202eb86842ad191b4400c35d0d55a32368861705611ab4646d10d4640437568c8da20ed28b5042617152e42ca6818104820751aa021b9a323688),
(273, .endScan 0x2e3700f551191b4403d6e02e4623236880b8dc03ab44646d10af01a8c5588c8da21461ad78231191b4403da8b885623236880b8dc06a9c4646d10a06d6e64288c8da2035b80b8a71191b4418d70c295623236885780d462ac4646d101b540567588c8da20ed28b5042617152e42ca681810442045c6e01eaa2323688),
(265, .endScan 0x1b5a80b0e68c8da2036b501662d191b4430b82ae0d4a3236880d7515610b4646d10171b80754c8c8da201ed45d02a5191b44351aa025cca3236880b85c353134646d101aea2e81328c8da2006cadd08ad191b4430b82ae0d4a3236880daa02c3ab4646d10810482046d6a02c39a323688),
(259, .endScan 0xbb0c2d41988c8da2176185a8171191b442bc06a863623236880bae19560c4646d101b5d404cd88c8da202ec80d19b5191b442ec30b432a232368851a8d706544646d10d4616a18b88c8da2185c8070eb5191b442ec30a833623236880b82c3566c4646d1041058206ec30b50662323688),
(194, .endScan 0x1b54058f1a8c8da21a8c8072e35191b4402e3807aa95191b442152699c4c82e5ea10c49943a8c8086e75191b44215269d8c482e5ea0d194482),
(193, .endScan 0x289867889553136885186ae608d4646d10c30950674a8cada210ed348a462174f30ac42861b80d44c53a8c8da21b0c2a0cc95195b4430b82ae11aa323688),
(176, .endScan 0x6070b5c1954646d10635c30951a8c8da20c6c28d2a35191b44219d52a4c482dea610d584830eca95262416f53086ac421),
(168, .endScan 0x1adc0598a68c8da2146c2dd022d191b442152a5d8c482e5ea0d1944830a952ec624172f5068ca241),
(162, .endScan 0xb85c3570a4646d10170b86a6348c8da20a06d6e64448c8da210ed528a462174f30ac42861),
(161, .endScan 0x61705611ab4646d101aea2e62148c8da202eb86842ad191b44351aa021b9a323688),
(148, .endScan 0x31d4072e55191b442152a59c4c82e5ea10c499430a952ce264172f508624ca1),
(145, .endScan 0xaf01a8c5588c8da21461ad78231191b4405c6e01eaa2323688),
(140, .endScan 0xd751566214646d10),
(138, .endScan 0x5d8054478d4646d10),
(137, .endScan 0x6d6a02c39a323688),
(133, .endScan 0x6d6a02c78a323688),
(131, .endScan 0x6d6a02c672323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_324_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [324]) t_a584_530_324 = true := by
  simp only [t_a584_530_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_322 : Tree := .layer 0x0 0x112eca86421752f0ca8642105489671320b98a7431265095225d8c482e629cd194482 [(304, .endScan 0x5d40d706644626d10ba81ae0e188c4da2175035c0c71189b440185b8666588c4da20c35a2833388c4da2001add8332c4626d1098a76543210ba9786543210bb2a54499085c54bab218905d952a24c842e2a5d590c482eca951264217152eac86241),
(289, .endScan 0xd7503505468c8da2035c2511e35189b4425b80c298f2313688618196642b4656d1016ec04ca968c8da218616ea508d191b443016ea0e91a3136880da8b718234626d10da01682b388cada2186b450668d189b442812cd8a15a3336884c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d032a914ce26417314e8624ca1a10482065b80c2b332313688),
(273, .endScan 0x5785c02c6c4646d10c3032d78288cada2186065ad0d1195b4430c0caf216232b6886184b5e40c4656d10c01baa78588c8da2186065b9071195b4405d46b991223136880d45d7141c4646d10146d7264588c8da2186065790b1195b442629d950c842ea5e1950c842eca935042617152e24ca681c10442070c0cb5e42232b688),
(268, .endScan 0xa06d6b19428c8da202dd8073545191b4435a060ae8ca32368830c25af210a32b68805bb0132aca3236880c05b9478528c8da21314eca86421752f0ca86421),
(265, .endScan 0x2b1a8d7050a3236880d7094598b4626d10bae0038b528c8da21ad0305742d191b4430c0cb5a13232b688602dd58d214626d1096e030a6668c4da202ea35d088d189b4405c2e1aa8ca3236885d40d703234626d10186b438b528c8da21314eca86421752f0ca86421a10482065b80c3531a313688),
(261, .endScan 0x35d40d5070a3236880d709459994626d100f51aa98528c8da213602855e31195b4430c2dd5310a3236885d80b607a14626d101ae1288f528c4da202ea35d1885189b442d1b00b58ca3236885d40d707214626d10ac6b821a528c8da21314eca86421752f0ca86421810882046b84a2c78a313688),
(193, .endScan 0x28a3670a172323688602dca3c0d4646d10c05b983a4a8c4da210ed348a462174f30ac42861035bb4283a8c8da21750360cc95189b442818eae642a323688),
(176, .endScan 0x517619832c4626d10ba81ae0e188c4da2175035c0c71189b44219d52a4c482dea610d584830eca95262416f53086ac421),
(168, .endScan 0xa351ae05468c8da2168d805ac2d191b442152a5d8c482e5ea0d1944830a952ec624172f5068ca241),
(162, .endScan 0xba8d7460c4626d101751ae84388c4da20c04d7328588cada210ed528a462174f30ac42861),
(161, .endScan 0x618196642b4656d1016ec04ca968c8da2180b750748d189b4425b80c2b332313688),
(148, .endScan 0x140b36419b1199b442152a59c4c82e5ea10c499430a952ce264172f508624ca1),
(145, .endScan 0xc3032bc8588cada218612d79031195b4430c0cb5e42232b688),
(140, .endScan 0x5036b58ca14646d10),
(138, .endScan 0x618195cc154656d10),
(137, .endScan 0x25b80c3531a313688),
(133, .endScan 0x6b84a2c78a313688),
(131, .endScan 0x201add70662313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_322_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [322]) t_a584_530_322 = true := by
  simp only [t_a584_530_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_321 : Tree := .layer 0xc10442046d4d42e622323688 0x8976543210ba9786543210c4bb2a19085d4bc32a190843b44a291885d44bab10a184 [(304, .endScan 0x1ea06b463223136883176a30b0c4626d1062ed4606588c4da21b0213c2cb5191b4430b85a1e8623136883a3617032c4626d10636a30a6588c4da21853a817471189b4418bb0c299623136880d6e14631c4626d1098a76543210ba9786543210cc53b2a19085d4bc32a1908619d52a4c482e2a5d0d584830eca95262417152e86ac4214104c2058bb5185322313688),
(296, .endScan 0x106b70a318d189b443616a02e85a3236885135c06b0b4626d10da80a8c6568c8da2034b85c44ad189b4405c34b7111a3136885c28d853234626d10c26a80a7468cada21b0b40b8c4d191b4406b70a3191a3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ec62417314e68ca241c104c207616a02e31a323688),
(276, .endScan 0x17518560e91189b442bc28d858623136885d46158d0c4626d101b10ae625a8c8da202eb83b8431189b4405c2cd991623136885188d46b1c4626d10170bb564488c4da2170a3614c71189b443518560e9623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ce26417314e8624ca141054206ea30ac1d22313688),
(268, .endScan 0x82e176ac428c4da2028d66d5885189b4406d6a1708ca3236880da85731294646d10a06d2e74428c4da202eb83b8485189b4406d6a1a88ca3236880dad1731114646d10985c0676528c4da2185c2d0f485189b442629d950c842ea5e1950c843314eca86421752f0ca86421c10442046d6a17310a323688),
(266, .endScan 0x1b5015ccca8c8da2036a02b9c35191b4406d405718ea3236880da857310d4646d10c34213c25a8cada2036215cc4b5191b4406d4059996a3236880da81733154646d10da80a8c63a8c8da21b0213c2cb5191b442629d950c842ea5e1950c843314eca86421752f0ca86421410982086d4057332a323688),
(176, .endScan 0x145390634b1199b441ea06b468623136883176a3032c4626d1086754a93120b7a984356120c3b2a5498905bd4c21ab10858bb5185322313688),
(168, .endScan 0x20d6e14631a3136886c2d405d0b4646d10854a9763120b97a83465120c2a54bb18905cbd41a328907616a02e31a323688),
(162, .endScan 0x5d85a0670a4646d101b5345c2348c8da2036b45cc429191b442818eb9d11232368843b54a291885d3cc2b10a1846d4d173112323688),
(161, .endScan 0x5d810b0b2b4646d101b5a86a2168c8da21462351ac8d189b4406d4d43511a323688),
(148, .endScan 0x51a89b066c4626d10854a9671320b97a84312650c2a54b389905cbd421893286ea30ac1d22313688),
(145, .endScan 0xa0639674588c8da2140da5ce831189b442818e573a22323688),
(140, .endScan 0x105c2ed5885189b4406d6a17310a323688),
(138, .endScan 0x36a02b9c35191b4406d4057332a323688),
(137, .endScan 0x6d4d42e11a323688),
(133, .endScan 0x2ec2d40670a323688),
(131, .endScan 0x30176568662323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_321_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [321]) t_a584_530_321 = true := by
  simp only [t_a584_530_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_304 : Tree := .layer 0x0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84219d5260c482e2a5d0d58482eca93062417152e86ac421 [(265, .endScan 0x30a70aa8d1c313688614e1551338626d10d7043506570c4da202e1aea222e189b443507508695c3136886070aa8d2b8626d10da842d13330c4da2186a8614cae189b4406b46d444cc3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442070a70aa8d1c313688),
(261, .endScan 0x1ea06aa8d0c3136886b861551198626d10d704350e530c4da2186d4215ca6189b4406155c3394c3136883c06aa8d298626d10d70c2a0e530c4da2186a8615ca6189b4428d855a88cc3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c205ea06aa8d0c313688),
(259, .endScan 0x30d7515831431368861aea2b10a8626d10d70c03a6550c4da2035175c1c2a189b4435c30a1995431368831b517032a8626d10c35d4506350c4da20e8d80d4caa189b4406b46d418d43136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070d75158314313688),
(168, .endScan 0x1ad1b506270c4da2035a36a0a8e189b442152a5d8c482e5ea0d1944830a952ec624172f5068ca241),
(162, .endScan 0x61aa18570d8626d10c35430a63b0c4da20ed1528a462174f12ac42861181b866a550cada210ed528a462174f30ac42861),
(161, .endScan 0x6a0e0a8d2b8626d10a351b511170c4da2181d42174ae189b4430a75085d1c313688),
(148, .endScan 0x181c2aa1e96189b442152a59c4c82e5ea10c499430a952ce264172f508624ca1),
(145, .endScan 0xd8111317594c4da2170a30ce236189b4435070a98d2c313688),
(140, .endScan 0xd45d707118626d10),
(138, .endScan 0x6b821a870d8626d10),
(137, .endScan 0x30a70aa8d1c313688),
(133, .endScan 0x30a70aa8734313688),
(131, .endScan 0x30a70aa87a4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_304_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [304]) t_a584_530_304 = true := by
  simp only [t_a584_530_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_296 : Tree := .layer 0x0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca8642115261d8c482e629cd194482a930ec62417314e68ca241 [(261, .endScan 0xd85b0214e8cc4da21b0b6042e31989b4400bb4ba054b3136886c2c0853ac6626d10d85b00b942cc4da202e1ae94285989b4420d6e1815633136886c2d0853a46626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c207616c0853a3313688),
(259, .endScan 0xd85b0214cccc4da2106b70d4429989b4436a04a2635331368841ae1a832a6626d10a35d0518c4cc4da21701ad83189989b4420d6e18195331368841ad1a83326626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2060d6e1a8313313688),
(162, .endScan 0x41ae1702a56626d10835a35111ccc4da20ed1528a462174f12ac42861035bb52844cc8da210ed528a462174f30ac42861),
(161, .endScan 0x6d4214632a6646d10c26a283958cc4da21a8c2a18c95989b4420d6e1818ab313688),
(148, .endScan 0x185d4583151989b442152a59c4c82e5ea10c499430a952ce264172f508624ca1),
(145, .endScan 0x1705b52858cc8da21b0545056b1991b443616c02e2a3313688),
(140, .endScan 0x41ae1a83156626d10),
(138, .endScan 0x17697408d6626d10),
(137, .endScan 0x20d6e1a888b313688),
(133, .endScan 0x3616c0853a3313688),
(131, .endScan 0x20d6e1a8313313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_296_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [296]) t_a584_530_296 = true := by
  simp only [t_a584_530_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_290 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420ed308a46217512eac42861 [(273, .endScan 0x6b46c032ac4646d10a063aacc588c8da2140c755a871191b4430d084f096a32b6886146aabc0c4646d10181d5578588c8da2180bb5a5071191b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842f2d508a46217512eac4286181044206818eab3a22323688),
(268, .endScan 0xa7698452310ba8975621430d3b4c2291885d44bab10a1875c28425ccc31368835c280f550c31368829da61148c42ea25d58850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0x2ec2a01e94c3136885d85403d618626d101b502bca528c8da21ae14212e2e189b4433c2d0295343136885d80a98ba18626d10bb0a80d2b30c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048206ec2a01e94c313688),
(261, .endScan 0x2e1aa18474c3136885c354309598626d101b5015ce528c8da21ae14211e36189b4433c2d02e50c3136885036b706a18626d10cc5c8616234c8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048206e1aa18474c313688),
(161, .endScan 0x61461a952b4646d1016ec05711d0c4da217602a06e8e189b442ec2a03195c313688),
(148, .endScan 0x140dadc1952189b442152a59c4c82e5ea10c499430a952ce264172f508624ca1),
(145, .endScan 0xa0639674588c8da21ae1407aa32189b4433c2d02e2a4313688),
(140, .endScan 0x6b850847718626d10),
(138, .endScan 0xda80ae70d4646d10),
(137, .endScan 0x2ec2a01e94c313688),
(133, .endScan 0x2ec2a01e364313688),
(131, .endScan 0x2ec2a01e32c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_290_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [290]) t_a584_530_290 = true := by
  simp only [t_a584_530_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_289 : Tree := .layer 0xc104c2073172a30a62323688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108 [(276, .endScan 0x140cb5c0d91989b4435c28c8196331368861a8b9510c6626d10c2e1352158cc4da2035d42d4431989b4405b961889633136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430a952ce26417314e8624ca1210882068196b81b23313688),
(268, .endScan 0x174b80cea30c4da202e97019aa6189b4405d2e0354cc3136884c2e1708a96626d10d70b00d542cc4da2185176ac286189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442045d2e033a8c313688),
(266, .endScan 0x1b5025c62acc4da2186a44a3295989b442b580d8586a3236884c2e17088d6626d101961a5644a8cada2185c26a4295989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210982086d409718ab313688),
(148, .endScan 0x61a8ba86548626d10854a9671320b97a84312650c2a54b389905cbd4218932868196b81b23313688),
(145, .endScan 0xc302a5c858ccada21ae1601aa31989b4433c2d8062a5313688),
(140, .endScan 0x2e97019d46189b4405d2e033a8c313688),
(138, .endScan 0x186a44a3295989b4406d409718ab313688),
(137, .endScan 0x33172a3032a323688),
(133, .endScan 0x33172a30b0a323688),
(131, .endScan 0x33172a30a62323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_289_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [289]) t_a584_530_289 = true := by
  simp only [t_a584_530_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_276 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210952619c4c82e629d0c49942a930ce26417314e8624ca1 [(259, .endScan 0x30d45d6065431368861a8bac05a8626d10af01ac18d50c4da21851769582a189b4435c28c233543136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070d45d60654313688),
(145, .endScan 0xc6d2e05594c4da202eb8278436189b4405c6e09e12c313688),
(140, .endScan 0x6145da56118626d10),
(138, .endScan 0x5d4602668d8626d10),
(137, .endScan 0x2ec10b6039c313688),
(133, .endScan 0x2ec10b6078c313688),
(131, .endScan 0x2ec10b60674313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_276_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [276]) t_a584_530_276 = true := by
  simp only [t_a584_530_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_273 : Tree := .layer 0xc104c2073c2d805c54313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x175135cc230c4da2140d95b9846191b4405b96190acc3236885032d93a298646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10442075c2c01ea8c313688),
(266, .endScan 0xc35225782b0c4da2186054af056195b4433d4202ac6c3236885032d93a0d8646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10442070c0a95e42c32b688),
(140, .endScan 0x2ea26b9846189b4435c2c01ea8c313688),
(138, .endScan 0x36a1415e36189b4430c0a95e42c32b688),
(137, .endScan 0x33c2d8052b4313688),
(133, .endScan 0x33c2d805c8c313688),
(131, .endScan 0x33c2d805c54313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_273_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [273]) t_a584_530_273 = true := by
  simp only [t_a584_530_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_268 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x35c2c0847713136886b8581095e2626d10c3512b98544c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c2c084771313688),
(138, .endScan 0x50365746152646d10),
(137, .endScan 0x35c2c084b99313688),
(133, .endScan 0x35c2c0847a9313688),
(131, .endScan 0x35c2c084771313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_268_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [268]) t_a584_530_268 = true := by
  simp only [t_a584_530_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_266 : Tree := .layer 0x0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xbb402519a34c4da201dc321ac2a991b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1050206ed0094668d313688),
(137, .endScan 0x23d40d4688d313688),
(133, .endScan 0x2ed0094668d313688),
(131, .endScan 0x2ed00946655313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_266_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [266]) t_a584_530_266 = true := by
  simp only [t_a584_530_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_265 : Tree := .layer 0xc104c2073172a32065323688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x33172a3210d323688),
(131, .endScan 0x33172a32065323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_265_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [265]) t_a584_530_265 = true := by
  simp only [t_a584_530_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_261 : Tree := .layer 0xc104c2073172a32161323688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x33172a32161323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_261_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [261]) t_a584_530_261 = true := by
  simp only [t_a584_530_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530_259 : Tree := .layer 0xc104c2073172a3214c323688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_259_ok : valid 1 (((base ++ [584]) ++ [530]) ++ [259]) t_a584_530_259 = true := by
  simp only [t_a584_530_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_530 : Tree := .layer 0x0 0xa90ec62417350e68ca241 [(324, t_a584_530_324), (322, t_a584_530_322), (321, t_a584_530_321), (304, t_a584_530_304), (296, t_a584_530_296), (290, t_a584_530_290), (289, t_a584_530_289), (276, t_a584_530_276), (273, t_a584_530_273), (268, t_a584_530_268), (266, t_a584_530_266), (265, t_a584_530_265), (261, t_a584_530_261), (259, t_a584_530_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_530_ok : valid 2 ((base ++ [584]) ++ [530]) t_a584_530 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_530_324_ok, t_a584_530_322_ok, t_a584_530_321_ok, t_a584_530_304_ok, t_a584_530_296_ok, t_a584_530_290_ok, t_a584_530_289_ok, t_a584_530_276_ok, t_a584_530_273_ok, t_a584_530_268_ok, t_a584_530_266_ok, t_a584_530_265_ok, t_a584_530_261_ok, t_a584_530_259_ok, Bool.and_self]

private def t_a584_529_324 : Tree := .layer 0x410582070bb506a622323688 0x1d9166084c2e2a5c8594d02ec8b3042617152e42ca8613b44a291885d44bab10a184 [(304, .endScan 0x1aac467654646d10d851084f5a8c8da2006ab11ac75191b4400d5619d86a3236886016b98b0d4646d10035c72744a8c8da202e40dcc4d5191b4400d5621d9aa32368801ae233b154646d101a8c72163a8c8da20351a1782b5191b443602109dd6a3236883b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac86421210882040d56233b2a323688),
(296, .endScan 0x5c2e39511a32368861b0a4272d4646d10170b8e42568c8da202e1765442d191b44061a9ab095a3236880d4635612b4646d10182c6e625a8c8da202e171d444d191b4405c31ca895a3236880d46390b2b4646d1017058e625a8c8da21861084eeb5191b441d952a24c842e2a5d58d0842eca951264217152eac684214104c2045c2e39511a323688),
(289, .endScan 0x30b8587509a3236886a3510e0ab4646d10c2e161c1568c8da2185c2cd422d191b4430a2cda845a3236886170a750a34646d10c0e42dc2568c8da2185d41d444d191b4430d4438555a3236886042d70b2b4646d10a351a1c1568c8da202e3a01aaad191b4425d916a084c2e2a5c8594d032ec8b5042617152e42ca861c10502070b8587509a323688),
(265, .endScan 0xc2ed41a8468c8da21a8d85214ad191b4430bb515085a3236880b82bae10b4646d101b514d43468c8da2186d41a84ad191b4430bb506889a3236880da8a751134646d10185d0e54568c8da2006ab11acad191b4406d45850d5a3236885d80842bab4646d10410582070bb506a11a323688),
(259, .endScan 0xd46c2909d88c8da2185da835071191b4430bb51530623236880b82bae60c4646d101710b5cc588c8da2186d41a98b1191b4430bb506b0a23236880b88bae6144646d10170b8e54388c8da2006ab119db1191b4430bb5053162323688518a18676c4646d10410582070bb506a622323688),
(194, .endScan 0x4630c46aa54656d10bb0108573a8c8da202ed007aa35191b4430d01ce852a32b6885d80843b954646d10830c46b13a8cada20c6188d6295195b442ec04213baa323688),
(193, .endScan 0x36a2c4c635191b4428c34af046a32368851a8c5e0a54646d10c3094a634a8cada210ed348a462174f30ac4286183614e113a8cada21b00a90e695195b4406d458531aa323688),
(176, .endScan 0x6ab119d95191b4430b462139aa32368801aac46b1d4646d1087654a93120b7a984356120c3b2a5498905bd4c21ab10840d56233b2a323688),
(168, .endScan 0x5c2e39511a32368851a8c7212b4646d1085476a93120b79a83456120c2a3b5498905bcd41a2b10845c2e39511a323688),
(162, .endScan 0x28c68c339523236880da8a7511a4646d10876a9452310ba7985621430c3b54a291885d3cc2b10a1845c45d73112323688),
(161, .endScan 0x30bb51588523236880b82bab10e4646d10a3518dc1468c8da2186d41ac4a9191b4430bb506b112323688),
(148, .endScan 0x186d41a9895191b4430da83508ea32368843b2a5489905bd4c2190b2870da835312a323688),
(146, .endScan 0x2e3700f2b1191b4406d45350ce232368843b2a5489905bd4c218932868d4635e0a2323688),
(140, .endScan 0x2e0aeb9885191b4405c15d7310a323688),
(138, .endScan 0x1a8d8509ca5191b4430bb515310a323688),
(137, .endScan 0x30bb506a11a323688),
(133, .endScan 0x351b0a4272a323688),
(131, .endScan 0x30bb506a622323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_324_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [324]) t_a584_529_324 = true := by
  simp only [t_a584_529_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_322 : Tree := .layer 0x810482065a30c4672a313688 0x8976543210ba978654321080 [(304, .endScan 0x35346b9891189b440616e373122313688614dc28d1c4626d10b4618672988c4da21a81a8af431189b442d046cc29623336880c68d7312c4626d10c291ad1a388c4da2035235cc4b1189b440622ecc59623136880175c7382c4626d1098a76543210ba9786543210bb2a54499085c54bab218905d952a24c842e2a5d590c482eca951264217152eac8624181048206d186233962313688),
(296, .endScan 0xb8518dc1468c8da2170a31b844d191b442d18623295a3236885c28d7050b4646d10b80d6e0a168c8da20053769508d199b4430c29b02d1a32b688614d1a8d134646d10031bb2b0468cada2181175c148d195b4400bae38295a3236884c53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac68241a104c206e14637051a323688),
(289, .endScan 0xbb0235a1468c8da202dc740358d189b4405136a750e23136885d60185d0b4626d1016ed00d2968c4da2180a6eaf091189b4405c7517091a3136880d70a758234626d10c2614d0b388cada2185235a348d189b442e108d4695a3136884c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca861210482045b8e80695a313688),
(276, .endScan 0xb8ea2bc244626d10d701487a588c4da2186b41b0671189b4430d68af08623136880bb515e10c4626d101419b274588ccda202e3a8b8471189b4430b81ce896231368801b53a3a2c4626d10176073a2588c4da2198c29816b1195b442629d950c842ea5e1950c842eca953042617152e24ca861210482045c7515e122313688),
(268, .endScan 0x28bb0a1e50a32368851741867614626d10a2e830d2b28c4da20309354f0a5195b443016eb1e10a3136880bb515e1214626d1016ed00d2b28c4da21461adce085189b442e035b828ca3236886a06a2bd214626d101849aa78528cada21314eca86421752f0ca86421210482068ba0c3394a313688),
(265, .endScan 0x26a08d45d1a3136884b46188d634626d10bac0309a968c4da2145d061a52d189b443014dd6611a31368861ad06c1a34626d109ae02913568c4da21851a9d608d189b4436065144d5a313688614dc28d234626d1014632ed0568c4da21314eca86421752f0ca86421810482065a30c4695a313688),
(261, .endScan 0x25d40c46762313688614694ea1c4626d10a30b35cc188c4da2146135b9831189b4430c2d35e1223136880a34c6e62c4626d101ae161d4388c4da2028c6eb9891189b4406a263731623136880c2dc6e6244626d10c3032e4c588cada21314eca86421752f0ca8642121048204518cbae622313688),
(193, .endScan 0x3096e8f035189b4406126a9e06a32b6886029ba3c254626d10cc614c0b4a8cada210ed348a462174f30ac42861b8518e0a3a8c8da2005d71ce095189b440518cbb382a313688),
(176, .endScan 0x17503119cb1189b442e045c33962313688614dc28d1c4626d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086d186233962313688),
(168, .endScan 0x2e14637051a3236885c28c6e1134646d1085476a93120b79a83456120c2a3b5498905bcd41a2b1086e14637051a323688),
(162, .endScan 0x3013539d0a232b6886146a7581c4626d10876a9452310ba7985621430c3b54a291885d3cc2b10a184518dd73822313688),
(161, .endScan 0x2eb00c2e85a3136880b7680694b4626d10c0537578448c8da2035370d448d189b4405b8e80695a313688),
(148, .endScan 0x2d3300f2b1199b4430d68360ce231368843b2a5489905bd4c2190b2845c7515e122313688),
(146, .endScan 0x186169af051191b443014dd660e231368843b2a5489905bd4c21893287014dd63c22313688),
(140, .endScan 0x145d850f285191b4428ba0c3394a313688),
(138, .endScan 0x1758060ecc5189b442eb00c1dd0a313688),
(137, .endScan 0x25a30c4695a313688),
(133, .endScan 0x25a30c46762313688),
(131, .endScan 0x2ba30c46aa2323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_322_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [322]) t_a584_529_322 = true := by
  simp only [t_a584_529_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_321 : Tree := .layer 0x4104c2043b30b8ea22313688 0x112eca86421752f0ca864218976543210ba978654321083b44a291885d44bab10a184 [(304, .endScan 0x1e82e046b2a3136883a3610e1654626d10185b31d03a8c4da202cda0cc535189b4430da02c4b6a3136883a360709654626d1017680e62ca8c4da2034b7038475189b44059b0398b2a31368809a8c70b1d4626d1098a76543210ba9786543210cc53b2a19085d4bc32a190861d952a4c482e2a5d0d584830eca95262417152e86ac4214105020459b407316a313688),
(296, .endScan 0x5c72a3511a3236880b8694ea234626d10170d29d0568c4da2146b84c252d189b4428d90b8585a3236880b86a758234626d10170b8ea2468c4da2184b85234ad189b4428c70b8589a32368809a8c70b2b4626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086151daa4c482e269cd1584830a8ed5262417134e68ac4214104c20689a8c70b1a313688),
(276, .endScan 0x1dc2e3a891189b44351ac058d62313688617094d19c4626d10c3512d63188c4da2186129ac6b1189b4405c062f5962313688617094d19c4626d10146d4e74488c4da202e171d4471189b4405da0398b623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410502070b84a6b1a2313688),
(274, .endScan 0x15dc06234b1189b4406b86a5d1223136886029ab5c1c4646d10a06b73d0188c4da2180b95af031191b44351a82c4d623136885035b8e81c4626d10a3037674288c8da202e1a9d6071189b441d1b0384b623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14105420681adc5e822313688),
(268, .endScan 0xa2c0b578428ccda2186154ce885195b440616ac2e8ca3236885d40598d294646d10c05cad78428c8da21860ae74485195b440512ac358ca3336885625c06b114666d10a3642e16328c8da2030aa6ce8a5191b442629d950c842ea5e1950c843314eca86421752f0ca864212104c206b12ac06b0a333688),
(266, .endScan 0xa34b7078428c4da202ea2e8f085189b4406b8096ccca3136885035d1e8294626d10a06b73d0428c4da2186a25ac685189b4405b80d34aca31368857701069714626d10a35c2612b28c4da202cda0cc5a5189b442629d950c842ea5e1950c843314eca86421752f0ca864214104c206bb80d0694a313688),
(176, .endScan 0x2e390b9895191b441d1b0870b2a3136880c2d98e81d4626d1087654a93120b7a984356120c3b2a5498905bd4c21ab108459b407316a313688),
(168, .endScan 0x5c72a3511a3236880b8694ea234626d1085476a93120b79a83456120c2a3b5498905bcd41a2b108689a8c70b1a313688),
(162, .endScan 0x6b8685d12a3136885d60188d5c4626d10876a9452310ba7985621430c3b54a291885d3cc2b10a186eb00c43d62313688),
(161, .endScan 0x5b80d34a5a3136880a25586b0b4666d101ae1a9b0468c4da2185da83448d189b4403b30b8d132313688),
(148, .endScan 0x145da0398b1189b4430b84a68ce231368843b2a5489905bd4c2190b2870b84a6b1a2313688),
(146, .endScan 0x14606ad98b1191b443014d5ae0e232368843b2a5489905bd4c2189328681adc5e822313688),
(140, .endScan 0x145816af085199b442b12ac06b0a333688),
(138, .endScan 0x2ea2e8f085189b442bb80d0694a313688),
(137, .endScan 0x2eb00988d5a313688),
(133, .endScan 0x5d45d0bc22313688),
(131, .endScan 0x5b88576622323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_321_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [321]) t_a584_529_321 = true := by
  simp only [t_a584_529_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_304 : Tree := .layer 0x810482076a15068734313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8421d95260c482e2a5d0d58482eca93062417152e86ac421 [(265, .endScan 0x30a55c28d1c31368861aea0d0a38626d10da854513170c4da2185570a342e189b443615022cd5c3136886c150689ab8626d10d7042913570c4da21b5081a26ae189b44062b518595c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482070a55c28d1c313688),
(261, .endScan 0x2e050b8672c313688518ad4611d8626d10b81428ce6b0c4da217042e19c36189b442e050c3396c3136886050d6b12e8626d10a3142ec23b0c4da21462a8c1cd6189b4430285c3396c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121048206e050b8672c313688),
(259, .endScan 0x2ea2e043d1431368861aea0d11a8626d10ba8b807a150c4da21b0a3115caa189b441a17022e95433368831b506e12a8626d10d85171a2350c4da21ae1810ecaa189b4405d463a88d43136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181054206ea2e043d14313688),
(168, .endScan 0x5d463a889c3136880ba8c750a38626d1085476a93120b79a83456120c2a3b5498905bcd41a2b10845d463a889c313688),
(162, .endScan 0x768a9452310ba7895621430e14ac28d1d8626d10876a9452310ba7985621430c3b54a291885d3cc2b10a1876a103439ac313688),
(161, .endScan 0x30d70b4445c3136886150d68d0b8626d10d8540d13570c4da21b0541166ae189b4428ba8c7089c313688),
(148, .endScan 0x1b0541a1cd6189b44360a8344cec31368843b2a5489905bd4c2190b28760a83439ac313688),
(146, .endScan 0x168d8119a96189b443615022ccec31368843b2a5489905bd4c2189328761503589ac313688),
(140, .endScan 0x1705a80f586189b442e0b501eb0c313688),
(138, .endScan 0x1ae1a80ea86189b4436a1514398c313688),
(137, .endScan 0x30a55c28d1c313688),
(133, .endScan 0x35c35043aa4313688),
(131, .endScan 0x36a15068734313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_304_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [304]) t_a584_529_304 = true := by
  simp only [t_a584_529_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_296 : Tree := .layer 0x4104c20689a8c56163313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421151da60c482e269cd158482a8ed3062417134e68ac421 [(261, .endScan 0xa35c215858cc4da2168c86234a9991b4420d6e1a846331368851b096e08c6626d10a35c0dc148cc4da2146b81d0295989b4436168850d6331368851ae0561646626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2068d70856163313688),
(259, .endScan 0xa26a315858cc4da2135146234a9989b4420d6e1a885331368851b096e10a6626d10a35c0dc244cc4da202e1a9d2889989b4430970a50d63313688518e1561546646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20689a8c56163313688),
(162, .endScan 0x768a9452310ba7895621430ea30a7052a6646d10876a9452310ba7985621430c3b54a291885d3cc2b10a1868c70ab0b13323688),
(161, .endScan 0x20d6e18446b3136886170968c8c6626d10d8142d1344ccada20351a958495989b4430970a50d2b313688),
(148, .endScan 0x2e1a9d2851989b4405c353a056331368843b2a5489905bd4c2190b2845c353a50a3313688),
(146, .endScan 0x1b035012e51995b4405c352b416331368843b2a5489905bd4c218932868d703708a3313688),
(140, .endScan 0x146c25b8445989b4428d84b7088b313688),
(138, .endScan 0x106b70d4285989b4420d6e1a888b313688),
(137, .endScan 0x26a28c468ab313688),
(133, .endScan 0x28d70856163313688),
(131, .endScan 0x289a8c56163313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_296_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [296]) t_a584_529_296 = true := by
  simp only [t_a584_529_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_290 : Tree := .layer 0x210502068d0d186754313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211da61148c42ea25d58850c2ed308a46217512eac42861 [(265, .endScan 0x201ad07589e3136886185548ba38626d10d7414217170c4da21a89a8a322e189b44061ad3aa11a3236886170a750a38626d10806aa9d0578c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104820601aaa7581e313688),
(261, .endScan 0xa7698452310ba8975621430c18558dc1ca626d10d741420f1b0c4da214ed308a46217512eac42861a30372cc4a8c8da2028da959896189b4429da61148c42ea25d58850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502045136a5662c313688),
(161, .endScan 0x5b86a9c0743136880b76a0388e8626d10c05d4ea8468c8da2185c29d428e189b4435a30a7089c313688),
(148, .endScan 0x2e22eb9852189b4430b853a84e431368843b2a5489905bd4c2190b2868bb02b3164313688),
(146, .endScan 0x140d71b9851191b44061ad3aa0e232368843b2a5489905bd4c218932868c0dcb3a22323688),
(140, .endScan 0x1a89a8a1e46189b4435135143c8c313688),
(138, .endScan 0x1ae82841ea6189b4435d05083b8c313688),
(137, .endScan 0x201aaa7581e313688),
(133, .endScan 0x3314e168ca4313688),
(131, .endScan 0x30d4d183b14313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_290_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [290]) t_a584_529_290 = true := by
  simp only [t_a584_529_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_289 : Tree := .layer 0x21054207514d836113313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x185da82a891989b44351b0a509633136886176a0a12c6626d10c2ed42a218cc4da218512ed4231989b44061743465633136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410582070bb5055123313688),
(274, .endScan 0x170d7034451989b442ec2d050d233136880ab0b8ea1c4646d101951ad78188c8da2035da816231989b4406c5502cd633136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141054206ec2d0509a3313688),
(268, .endScan 0x146ba0cea30c4da2028d7419aa6189b44051ae8354cc313688662e128ca98626d10195d40b942cc8da2035135cc286989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218108420851ae833a8c313688),
(266, .endScan 0xd740850ee30c4da21ae810a1ea6189b4435d02145ccc3136885c368288a96626d101951ad78428c8da2186a254c686989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482075d02143b8c313688),
(148, .endScan 0x36a2e35852189b4405b86a704e431368843b2a5489905bd4c2190b2870b84a551a3313688),
(146, .endScan 0x35c153a851991b4428c0d5950e632368843b2a5489905bd4c21893286ba360458a6313688),
(140, .endScan 0x28d7419d46189b44051ae833a8c313688),
(138, .endScan 0x1ae810a1ea6189b4435d02143b8c313688),
(137, .endScan 0x201aad4e81d313688),
(133, .endScan 0x35a3610a163313688),
(131, .endScan 0x3014e82dd13313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_289_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [289]) t_a584_529_289 = true := by
  simp only [t_a584_529_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_276 : Tree := .layer 0x410502070b84a55634313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x30b84a5519c3136886a3580a1ab8626d10c3512aa3170c4da2035135d422e189b4406d442a8d5c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502070b84a5519c313688),
(259, .endScan 0x2ec28c447543136880da8b8d81a8626d101b51758c150c4da2146135b982a189b4405c44d731543136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582046d45c6c614313688),
(146, .endScan 0x198c81b0656195b44051963a50ec31368843b2a5489905bd4c2189328451b42b3a2c313688),
(140, .endScan 0x35135d5846189b4406a26bab08c313688),
(138, .endScan 0x17614611aa6189b4430d44aab18c313688),
(137, .endScan 0x30b84a5519c313688),
(133, .endScan 0x351ac0531ac313688),
(131, .endScan 0x30b84a55634313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_276_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [276]) t_a584_529_276 = true := by
  simp only [t_a584_529_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_274 : Tree := .layer 0xa104c206ba36046b14313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xd7034612a70c4da21451b22354e191b4435546016a5c3236886b46410d4b8646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210502068c0d596a1c323688),
(261, .endScan 0x16e39019d50c8da2030d6a3a86a191b44281ae573054323688503656e60a8646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a105020681ae46e614323688),
(140, .endScan 0x2ad700f546191b440657501dc8c323688),
(138, .endScan 0x1aaa3009dc6191b4435546013d4c323688),
(137, .endScan 0x28c0d596a1c323688),
(133, .endScan 0x2ba36046aa4313688),
(131, .endScan 0x35d45043d14313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_274_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [274]) t_a584_529_274 = true := by
  simp only [t_a584_529_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_268 : Tree := .layer 0x210502075134a28791313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x35134a287913136886a2694519a2626d10a161a578544c8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210502075134a28791313688),
(138, .endScan 0x140d94b9854991b442b1b09708a9313688),
(137, .endScan 0x35134a28c99313688),
(133, .endScan 0x35134a286b1313688),
(131, .endScan 0x35134a28791313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_268_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [268]) t_a584_529_268 = true := by
  simp only [t_a584_529_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_266 : Tree := .layer 0x810542065b80d70711313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x96e035c1a84c4da212dc06b8270989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542065b80d706a1313688),
(137, .endScan 0x25b80d70899313688),
(133, .endScan 0x25b80d706a1313688),
(131, .endScan 0x25b80d70711313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_266_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [266]) t_a584_529_266 = true := by
  simp only [t_a584_529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_265 : Tree := .layer 0x8104820601aad4eb03313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x30c2a948ba3313688),
(131, .endScan 0x201adc0eb13313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_265_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [265]) t_a584_529_265 = true := by
  simp only [t_a584_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_261 : Tree := .layer 0x210542075a0e940794313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x33c2d108b94313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_261_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [261]) t_a584_529_261 = true := by
  simp only [t_a584_529_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529_259 : Tree := .layer 0x2104c207314eb051a2313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_259_ok : valid 1 (((base ++ [584]) ++ [529]) ++ [259]) t_a584_529_259 = true := by
  simp only [t_a584_529_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_529 : Tree := .layer 0x0 0x0 [(324, t_a584_529_324), (322, t_a584_529_322), (321, t_a584_529_321), (304, t_a584_529_304), (296, t_a584_529_296), (290, t_a584_529_290), (289, t_a584_529_289), (276, t_a584_529_276), (274, t_a584_529_274), (268, t_a584_529_268), (266, t_a584_529_266), (265, t_a584_529_265), (261, t_a584_529_261), (259, t_a584_529_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_529_ok : valid 2 ((base ++ [584]) ++ [529]) t_a584_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_529_324_ok, t_a584_529_322_ok, t_a584_529_321_ok, t_a584_529_304_ok, t_a584_529_296_ok, t_a584_529_290_ok, t_a584_529_289_ok, t_a584_529_276_ok, t_a584_529_274_ok, t_a584_529_268_ok, t_a584_529_266_ok, t_a584_529_265_ok, t_a584_529_261_ok, t_a584_529_259_ok, Bool.and_self]

private def t_a584_517_324 : Tree := .layer 0x8104c206b1a8c46952323688 0x3b22cc10985c54b90b29a04ec8b3042617152e42ca8613b44a291885d44bab10a184 [(304, .endScan 0x31ae2309554646d1003646dd03a8c8da20c6c0dd02b5191b4430a31ce056a32368831ae230aa54646d10635c30951a8c8da2036428d1935591b4418d81b605aa32368801b1b746154646d101b036e813a8c8da203508ec1cb5191b4406b810e656a3236883b2a54499085c54bab219085d952a24c842e2a5d590c842eca951264217152eac864218104c2058d71184aaa323688),
(296, .endScan 0x51b036e8134646d10a35188d1568c8da202e175d022d191b440614eba055a32368851b036e0a34646d10a3616e81168c8da200558eb18b9191b4428c31b7089a3236880b863740ab4646d101b036e81568c8da202e171d02ad191b4428c311a555a3236883b2a54499085c54bab1a1085d952a24c842e2a5d58d0842eca951264217152eac684218104c2068d81b7409a323688),
(289, .endScan 0x351b0a6c09a3236886176a088ab4646d10d46c2d81168c8da2170a31d02ad191b44351b0a6851a3236886a3606c0ab4646d1018558e94568c8da2036a29b064d191b4430d8536055a32368801aac74a2b4646d101b50a983568c8da217608112ead191b4425d916a084c2e2a5c8594d032ec8b5042617152e42ca8618105820751b0a6c09a323688),
(273, .endScan 0x158d4623551191b4406d6a205ce232368851adc03c8c4646d10b8518e61588c8da201eb7017231191b44061563ab1623236885635188ab44646d10170d4dcc288c8da2146c0db8271191b4418d711855623236880770b8e0ac4646d10ac6188d5588c8da212ec8b5042617152e42ca6818104c206b1a8c46aa2323688),
(265, .endScan 0x170a8e1ac68c8da2185d501662d191b4430151dac15a3236880dad440ba34646d101b5a80b3168c8da2030ab1d60ad191b4405bae20689a3236885c2e228d134646d1018654dd0568c8da2006c8dba0ad191b4428d423b095a3236880b82386b2b4646d10a10882045c2a386b1a323688),
(259, .endScan 0xbb0c0da8388c8da215e031a86b1191b442e01639c16a3236880daea404ec4646d10bb0c2d41988c8da2030c8d173b1191b442ec303686a232368851a83ae0d44646d10c28a7654388c8da21850b1ce0b5191b442ec303507623236880b82386aec4646d1041058206ec3036a0e2323688),
(194, .endScan 0xb82386b1d4646d10a321862e1aac8da2158c311aa95191b4405cb01a326ab2368807ae205d154646d10a30c46953a8c8da2006588d5c95195b442b186234aaa323688),
(193, .endScan 0x1dc2ed0235191b44351852e05aa3236885d8054478d4646d10c3094a0f4a8cada210ed348a462174f30ac42861a3606e813a8c8da21b0c2941c95195b4403b85c740aa323688),
(176, .endScan 0x18d81b740aa32368801b236e81d4646d1087654a93120b7a984356120c3b2a5498905bd4c21ab10858d71184aaa323688),
(168, .endScan 0x28d81b7409a32368851b036e0a34646d10a3616e81168c8da218507642cad191b4428d81b7409a323688),
(162, .endScan 0x2e1711468d232368843b54a291885d3cc2b10a1845c3537311232368843b54a291885d3cc2b10a1845c29c35712323688),
(161, .endScan 0x2b1a8c254723236885c28c740ab4646d101b5a808f1a8c8da2030ab1d28ad191b442b1a8c44ab2323688),
(148, .endScan 0x30171ce555191b4435141d908ea32368843b2a5489905bd4c2190b28461563ac62a323688),
(146, .endScan 0x6d6a02ccca32368843b2a5489905bd4c218932846d6a02c78a323688),
(145, .endScan 0xa35b8079188c8da2170a31cc2b1191b442b1a8c46aa2323688),
(140, .endScan 0x170a31ce055191b442e14639c0aa323688),
(138, .endScan 0x2b1a8c34a8a323688),
(137, .endScan 0x5c2a386b1a323688),
(131, .endScan 0x2b1a8c46952323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_324_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [324]) t_a584_517_324 = true := by
  simp only [t_a584_517_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_322 : Tree := .layer 0x810882045b843868ea313688 0x8976543210ba978654321080 [(304, .endScan 0xba818dc1c88c4da21ae029d4471189b442ea06b838623136880c2e23572c4626d10b46188ce588c4da2175035c1c31189b442e00eb8396231368861ad07511c4626d1002ec7316588c4da214618e744b1189b441894628696a3336884c53b2a19085d4bc32a19085d952a24c842e2a5d590c482eca951264217152eac86241a1048206ea06370722313688),
(296, .endScan 0xb46c405ac68c8da2170b88a342d291b442e146b8885a5236886a05dac04b4a46d10d46a4057468c8da2168d805ac2d191b4405da817185a5236885a36206b134646d10031bae80c694ada21881a8d4c8d295b4428941cb095a3336884c53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac68241a104c206d1b1016b1a323688),
(289, .endScan 0x16e10e11dc8c4da202dc21c2579189b442eb84025c5a3136885d80d6c04b4a46d1016e10e0ecc8c4da202dc2611d39189b4430ba822bd223136880d70a74a234626d10c2614d233894ada2186b41d448d189b44201aea4695a3136884c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca861810882045b84384772313688),
(276, .endScan 0x6175044af44626d10c2ea0897388c4da2035128b1e39189b4406170ccd86a52368861750447ac4626d1016ec04ce988c4da2185d4115e91189b4405c311a3b2a3136880bb502e3194a46d10b803ae0e4a8c4da2158a31434b1199b442629d950c842ea5e1950c842eca953042617152e24ca861810482070ba82257a2313688),
(273, .endScan 0xb70870cec4626d1016e10e1ab88c4da2035c2515e31189b4406bac01dc4a5236880b7098674c4626d10c2ea088f4a8c4da202dc21c1dd1189b44281a9d731223136886a35202b9c4646d10b46188ce4a8c4da2140d61d98b1189b442629d950c842ea5e1950c842eca935042617152e24ca681810882045b84386762313688),
(268, .endScan 0x6bac019b8a5236880dadc038694a46d10af01ae80d2948da2035d600ee25291b4406ba80e5c4a5236880c2e199b294a46d10bb01ad80b2948da201eb80d29a5291b443502ed602ca5236886c06b5c0694a46d10ac418a1a5a8ccda21314eca86421752f0ca86421210502046bac019b8a523688),
(265, .endScan 0x5b8438695a3136880d70b04b8b4626d101b5b80709a948da202dc21c358d189b4405b84c34a5a3136886175044ba34626d1016e10e12e68c4da2030d69d608d189b442e1711468ca5236886b80a751234626d10a04b0e58568ccda21314eca86421752f0ca86421810882045b8438695a313688),
(193, .endScan 0x100d7563435189b44051b50ce86a523688502599660d4666d10ac518a1a4a8ccda210ed348a462174f30ac42861a25072c23a8ccda2145c31c1c95189b442b128c50d2a333688),
(176, .endScan 0x35806398b2a3136886b80a7511c4626d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086ea06370722313688),
(168, .endScan 0x2d1b1016b1a3236886a35202ba34646d10b46c02d6168c8da202ed40b8c2d291b442d1b1016b1a323688),
(162, .endScan 0x61ad3ac0e231368843b54a291885d3cc2b10a184610eb53062d2b68843b54a291885d3cc2b10a18681a9d74622313688),
(161, .endScan 0x2eb84025c5a3136885d80d6c04b4a46d1016e1308e9c8c4da2145d811ac8d189b4405b84384772313688),
(148, .endScan 0x145d81133b1189b4430ba8225ce231368843b2a5489905bd4c2190b2870ba82257a2313688),
(146, .endScan 0x5b84c34aca31368843b2a5489905bd4c218932845b84c3474a313688),
(145, .endScan 0x1b51754c188c8da202dd880f531291b4405b84386762313688),
(140, .endScan 0x145d850ce85291b4406bac019b8a523688),
(138, .endScan 0x6b84a2c78a313688),
(137, .endScan 0x5b8438695a313688),
(131, .endScan 0x5b843868ea313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_322_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [322]) t_a584_517_322 = true := by
  simp only [t_a584_517_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_321 : Tree := .layer 0xa104c206bb00470d62333688 0x112eca86421752f0ca864218976543210ba978654321083b44a291885d44bab10a184 [(304, .endScan 0x1ea06368d223136886b8614d11c4626d10d70c2d0e188c4da2004ab1634b5199b441e16e2069623136883d40d68d0c4626d10780c6d1a588c4da2186ba834471189b4436a062c596231368851b037511c4626d1098a76543210ba9786543210cc53b2a19085d4bc32a190861d952a4c482e2a5d0d584830eca95262417152e86ac4214104c205ea06368d22313688),
(296, .endScan 0x20d7507511a3136880b8694e82b4626d10835d46a2168c4da2106d41d44ad189b4405c34a7511a313688012e46e12b4666d101a8b8ea2468c4da2005dac3a88d189b440097537089a33368851b03751234626d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d521aa4c482e269cd158482a90ed5262417134e68ac4214104c2060d7507511a313688),
(276, .endScan 0x1761462c591189b4428d44c70ae23136886b46158d0c4626d10cc6a40ba588c4da202e161d98b1189b442bc28d858623136885785070b344626d10170b8eac488c4da2035171d4471189b441e141d859623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14104c206bc283b0b22313688),
(274, .endScan 0x180bb2b4385191b4405b005a6aca3336886146d6560c4626d10a04ab4cc528ccda2035c32b5885191b442bc28d8590a3136885760088d664666d10aec030d6228ccda2004b91b8475199b441ea06b4690a3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a104c206bb00586b0a333688),
(268, .endScan 0xa04ab1634a8ccda2140951d3075199b440312ad2e06a333688062558cc2d4666d10a04ab4cc1a8ccda2198d4817495189b442812ac468ea33368850253a66154666d10836a0ea23a8c4da2004ab1634b5199b442629d950c842ea5e1950c843314eca86421752f0ca8642181054206812a3a662a333688),
(266, .endScan 0x96e03563428c4da2035c0592e65189b440312ad2e14a3336886146cad6214646d10c28dacac428c4da21ad18563485189b4405b005ae8ca3336880b6019dd114666d10835d46a2328c4da21ae185a1c85189b442629d950c842ea5e1950c843314eca86421752f0ca86421410942085b0059dd0a333688),
(176, .endScan 0x36828c58b2a3136886b8614d11c4626d1087654a93120b7a984356120c3b2a5498905bd4c21ab1085ea06368d22313688),
(168, .endScan 0x20d7507511a3136880b8694ea234626d10025c8dc2568ccda2035171d448d189b4420d7507511a313688),
(162, .endScan 0x5b003a6ad233368843b54a291885d3cc2b10a1868c2dc7311232368843b54a291885d3cc2b10a186bb00386b12333688),
(161, .endScan 0x5b005ae85a3336885025588d2b4666d10aec0111ae88ccda2036a2e3448d189b442bb00588d62333688),
(148, .endScan 0x146a26383b1189b4428d44c70ae231368843b2a5489905bd4c2190b286bc283b0b22313688),
(146, .endScan 0x5b005a6aca33368843b2a5489905bd4c21893286bb00586b0a333688),
(145, .endScan 0xc28d95ac188c8da21760262c5b1189b4428c2d58e622323688),
(140, .endScan 0x1409562c695199b442812a3a662a333688),
(138, .endScan 0x5b0059dd0a333688),
(137, .endScan 0x5b00474d5a333688),
(131, .endScan 0x3017646d0e2323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_321_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [321]) t_a584_517_321 = true := by
  simp only [t_a584_517_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_304 : Tree := .layer 0x4104c205ea063551a4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5d0d58482eca93062417152e86ac421 [(265, .endScan 0x35c30a5511c3136886b8615510b8626d10d80b8a16570c4da2186ba9084ae189b4435c30aa885c3136883c0635512e8626d10d70c2942570c4da2186b8842cae189b4428cb118595c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075c30a5511c313688),
(259, .endScan 0xd6e8740d531368861ae12c0caa626d10c2518e81d54c4da2030b61c338a989b44009b4b7065531368801b436e0e2a626d10166d011ab54c4da21ac031cc58a989b4430a263740d53136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582070d7086c0d5313688),
(168, .endScan 0x28d81ab511c31368851b035612b8626d10a36156a2170c4da2036a42c2cae189b4428d81ab511c313688),
(162, .endScan 0xc35c42163b0c4da210ed528a462174f30ac42861768a9452310ba7895621430c3b54a291885d3cc2b10a1876a06298b2c313688),
(161, .endScan 0x30d750a885c31368861b505512b8626d10d70c0a16570c4da21b0a3142cae189b4430d7505511c313688),
(148, .endScan 0xf018d54696189b44361462a88ec31368843b2a5489905bd4c2190b285e031aa8d2c313688),
(146, .endScan 0x35c30aa88cc31368843b2a5489905bd4c21893285ea06aa8d0c313688),
(145, .endScan 0xc35546621b0c4da2168431cc4d6189b440615538672c313688),
(140, .endScan 0x305711ab96189b44060ae23572c313688),
(138, .endScan 0x35c10ba870c313688),
(137, .endScan 0x35c30a5511c313688),
(131, .endScan 0x1ea063551a4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_304_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [304]) t_a584_517_304 = true := by
  simp only [t_a584_517_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_296 : Tree := .layer 0xa104c2068d7406e813313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0xb85c74a146626d10a5476983120b89a73456210d2a3b4c18905c4d39a2b1086951da60c482e269cd1588434a8ed3062417134e68ac421a5476983120b89a734562108b85c750a46626d10170c74a158cc4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434a8ed3062417134e68ac4218104c2045c2e3a50a3313688),
(274, .endScan 0x35b8e9428cc4da2170ab0a3425a91b4400d6ed284633136886a10dac04d6a46d10d4612ea142cc4da202e1ae94285989b44351853a85233136886a30bac0a16626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218108c2040d6e3a50a3313688),
(273, .endScan 0xd46129d428cc4da202e0b1ba831a91b4428d74170463313688616a1b51096a46d10d4612ea118cc4da21b0b0142eb1989b4435184a705633136886a30a750a46626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2075184a750a3313688),
(259, .endScan 0xc2ea88d418d48da2146ba0ba029989b4430b50dac04b5236886a3094ea226626d10035b8e9444cc4da202e171d2889989b44351858751133136886a30a758226626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2068d7406e813313688),
(162, .endScan 0xa0ec2d1a14d48da210ed528a462174f30ac42861768a9452310ba7895621430c3b54a291885d3cc2b10a18751853ac0a3313688),
(161, .endScan 0x28d74160473313688616a1b404d6a46d101661aea118cc4da2186a21c2ab1989b44351858750a3313688),
(148, .endScan 0x2e171d2851989b4436081a2cc6b52368843b2a5489905bd4c2190b2845c2e3a50a3313688),
(146, .endScan 0x53b202e86b52368843b2a5489905bd4c218932840d6e3a50a3313688),
(145, .endScan 0xd8512aa318cc4da2185a86d4131a91b4435184a750a3313688),
(140, .endScan 0x185a86d4885a91b4430b50dac04b523688),
(138, .endScan 0x28d7417408b313688),
(137, .endScan 0x283b2168d0b523688),
(131, .endScan 0x28d7406e813313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_296_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [296]) t_a584_517_296 = true := by
  simp only [t_a584_517_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_290 : Tree := .layer 0xa10502075b003b0ad4313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2291885d44bab10a184ed308a46217512eac42861 [(273, .endScan 0x14ed308a46217512eac42861d44d41c13b0c4da21ae82841e26589b4429da61148c42ea25d58850c22e82e59836189b4405b8639852c31368853b4c2291885d44bab10a186629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a46217512eac42861a10502045b30c730ac313688),
(265, .endScan 0x35d403a889c3136886b60c1034b9a26d10bb01ad1096948da21aea01c858e189b4435a36084a5c31368861703750a38626d10c2cc0dc1570c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075d4039095c313688),
(161, .endScan 0x5b86aa30743136885d80d6c04b4a46d101ae18a94570c4da202dc31d428e189b440612dc7509c313688),
(148, .endScan 0x140d8db8352189b4430b81ba84e431368843b2a5489905bd4c2190b286ea06398aa4313688),
(146, .endScan 0x35a36084acc31368843b2a5489905bd4c21893286ec2d08478c313688),
(145, .endScan 0xbb11420f192c4da21761700e931291b4406d423457a4313688),
(140, .endScan 0x1ae1480ee85291b442ec2e01ca4a523688),
(138, .endScan 0x35b0608174cd13688),
(137, .endScan 0x35d4039095c313688),
(131, .endScan 0x35d05043b94313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_290_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [290]) t_a584_517_290 = true := by
  simp only [t_a584_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_289 : Tree := .layer 0x810482075b020760ec313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x36a2e2a891989b442ec28c509633136886b851107899626d1018652dc09ad48da2036a2e284b1989b4430b843855633136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410582046d45c55123313688),
(274, .endScan 0x175830a3346189b442ed02168ccc3136886aa8c0174c5a46d10bb042dc212d48da218615437095989b442ec10b43d0c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca181054206eb0614668c313688),
(268, .endScan 0xbb0435b012d48da2176156021a5a91b442ec10d6034b5236885d821ad1096a46d10bb042dc212d48da2030ca5b81a5a91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181058206ec10d6c04b523688),
(266, .endScan 0xd7114441e32c4da21ae22888666589b440612cda854b3136886ba04287899626d1016e192ac438c8da21ae14441e26589b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c4511078cb13688),
(148, .endScan 0x186a29d4352189b442ec10368ce431368843b2a5489905bd4c2190b286ec103687a4313688),
(146, .endScan 0x2eb86050ae431368843b2a5489905bd4c21893286eb0614668c313688),
(145, .endScan 0xb81ba0a118f44da2170d90b4131a91b442ec2898d0a3313688),
(140, .endScan 0x170d90b4885a91b442ec10d6c04b523688),
(138, .endScan 0x35c4511078cb13688),
(137, .endScan 0x2eb8610a15c313688),
(131, .endScan 0x35b020760ec313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_289_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [289]) t_a584_517_289 = true := by
  simp only [t_a584_517_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_276 : Tree := .layer 0x81048206ec1036c0f4313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x2ec1036c19c3136880b4695680bc626d10d454361097548da2036aa9026ae189b442ec10b60c5c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181048206ec1036c19c313688),
(259, .endScan 0x30d453ac0d43136880b469468cac626d10d465056313548da21ae141c23aa189b4430d45d606543136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070d453ac0d4313688),
(146, .endScan 0x2ec10b60ccc31368843b2a5489905bd4c21893286ec10b6078c313688),
(145, .endScan 0x146cadcc18548da2180c8daf032a91b4403d4539612c313688),
(140, .endScan 0x1a8c88ac686a91b4435194158c4d523688),
(138, .endScan 0x5a34ab460e313688),
(137, .endScan 0x2ec1036c19c313688),
(131, .endScan 0x2ec1036c0f4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_276_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [276]) t_a584_517_276 = true := by
  simp only [t_a584_517_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_274 : Tree := .layer 0x81054206eb06144cd1313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(265, .endScan 0xd6c086d0564c4da202dc325a82e191b442ec02b468595236886b46d021632626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482075b021b4159313688),
(145, .endScan 0x1b11508f1b14ada2140d95b9830a91b442ec2d8107a1313688),
(140, .endScan 0x140d95b8384a91b4406b9501cb89523688),
(138, .endScan 0x5b864b560c323688),
(137, .endScan 0x35b021b4159313688),
(131, .endScan 0x2eb06144cd1313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_274_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [274]) t_a584_517_274 = true := by
  simp only [t_a584_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_273 : Tree := .layer 0x810882046d42868af4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x28b96143c4c5236885c3642d0598a46d10a06c8dcc53148da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442045b96203d4c523688),
(266, .endScan 0x35d45803c8c313688514ec80d598a46d10cc4d421a534c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141044206ec4581078cb13688),
(140, .endScan 0x145cb0a1e84a91b4406b95803b89523688),
(138, .endScan 0x5b8695660c313688),
(137, .endScan 0x35d4087215c313688),
(131, .endScan 0x35d45808794313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_273_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [273]) t_a584_517_273 = true := by
  simp only [t_a584_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_268 : Tree := .layer 0x210502046b95803371523688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xb86c85a0b8548da2170d90ac8b0a91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210542068b961433a1523688),
(138, .endScan 0x2ec10d5c069523688),
(137, .endScan 0x2e1b2168859523688),
(131, .endScan 0x6b95803371523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_268_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [268]) t_a584_517_268 = true := by
  simp only [t_a584_517_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_266 : Tree := .layer 0x410542045b869568c1313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x5b86956819313688),
(131, .endScan 0x5b869468d1313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_266_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [266]) t_a584_517_266 = true := by
  simp only [t_a584_517_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_265 : Tree := .layer 0x810482075b0207682b313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x35b0207682b313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_265_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [265]) t_a584_517_265 = true := by
  simp only [t_a584_517_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517_259 : Tree := .layer 0x810482075b0207681d313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_259_ok : valid 1 (((base ++ [584]) ++ [517]) ++ [259]) t_a584_517_259 = true := by
  simp only [t_a584_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_517 : Tree := .layer 0x0 0x0 [(324, t_a584_517_324), (322, t_a584_517_322), (321, t_a584_517_321), (304, t_a584_517_304), (296, t_a584_517_296), (290, t_a584_517_290), (289, t_a584_517_289), (276, t_a584_517_276), (274, t_a584_517_274), (273, t_a584_517_273), (268, t_a584_517_268), (266, t_a584_517_266), (265, t_a584_517_265), (259, t_a584_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_517_ok : valid 2 ((base ++ [584]) ++ [517]) t_a584_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_517_324_ok, t_a584_517_322_ok, t_a584_517_321_ok, t_a584_517_304_ok, t_a584_517_296_ok, t_a584_517_290_ok, t_a584_517_289_ok, t_a584_517_276_ok, t_a584_517_274_ok, t_a584_517_273_ok, t_a584_517_268_ok, t_a584_517_266_ok, t_a584_517_265_ok, t_a584_517_259_ok, Bool.and_self]

private def t_a584_515_324 : Tree := .layer 0x8104820453aac068ea323688 0x3b22cc10985c54b90b29a04ec8b3042617152e42ca8613b44a291885d44bab10a184 [(304, .endScan 0x18d71184a6a5236880c6a18695d4646d10c2d1b3809a948da218612859d35191b4430b84358c6a5236886070b5c18d4a46d101b216e8c1a8c8da21b0a2105d55691b4406346ce50aa3236886031b44c5d4a46d100705ae8c5a8c8da2031430d1db5191b441d952a24c842e2a5d590c842eca951264217152eac86421810482046350c3476a323688),
(296, .endScan 0x30b41dac05a5236880d6e23580b4a46d101a8d758096948da2036a45d08ad291b4406b7102e31a5236880d6e02cc4b4a46d101b522e8456948da2185c29131ad291b4405c31ba035a5236886031b44c6b4a46d101885768c5a8c8da200e580d1db5191b441d952a24c842e2a5d58d0842eca951264217152eac684218104c2046b7102cc5a523688),
(289, .endScan 0x351b0a6c05a5236880daea4580b4a46d10d46c2d8096948da2035ab0d282d191b442e06ac05d1a3236885c0d404bb34646d10a30d2dc416948da2035370d284d191b4406215da0b5a3236880c6a1b4a2b4646d10b810b583568c8da2029cb011db9191b4425d916a084c2e2a5c8594d032ec8b5042617152e42ca86181048206e06ac04b9a323688),
(273, .endScan 0x158d4623531291b44053aac06ae23236885c45183b8c4a46d101aeb054c1c8c8da21a914609e95191b4428c16b730623236880a755807744646d10a0e1adcc288c8da2035b8817171291b4430b84358d4a52368850705ae62c4646d1014e580ced88c8da212ec8b5042617152e42ca6818104820453aac06762323688),
(265, .endScan 0xc2ed410e1a948da2185da80e135291b4406bac15605a3236880a75580d634646d1014eb805ac68c8da21460b5ba02d191b44053ae806a9a3236880d48d758134646d101adc46b032948da2031a861a5ad191b4428382d7415a3236880a72c0696b4646d108104820453aac0695a323688),
(194, .endScan 0x2b186234a6a5236880a72c0695d4646d101768033a9a948da2029cb019d95191b4405cb01a3a6a3236880a768067554646d101ae20598ba948da2031430d5c95195b440539603476a323688),
(193, .endScan 0x31a2e70635291b4428c34ace06a5236885070d566254646d10a305ae8c1a8c8da210ed348a462174f30ac42861b80c6898ba948da200e0b5c1c95195b4428382d7462a323688),
(176, .endScan 0x18d71184a6a5236886c3034394d4a46d1087654a93120b7a984356120c3b2a5498905bd4c21ab10846350c3476a323688),
(168, .endScan 0xc2d076b016948da2035b881718d291b442151daa4c482de6a0d15848236a45d08ad291b4406b7102cc5a523688),
(162, .endScan 0x10ed528a462174f30ac428611a91aeb0348c8da210ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1868386b74612323688),
(161, .endScan 0x351b0b6025a5236880d7582e60a4646d1014eb80cec48c8da21460b5b1839191b44053ae806752323688),
(148, .endScan 0x28c16b740ca32368843b2a5489905bd4c2190b2868c16b7460a323688),
(146, .endScan 0x146a31ac631291b44053ae016ae232368843b2a5489905bd4c2189328453ae016762323688),
(145, .endScan 0xa35b807898948da202e0aeb9831191b44053aac06762323688),
(140, .endScan 0x6bac15660a323688),
(138, .endScan 0x2e1740cea5291b442e228c1cb8a523688),
(137, .endScan 0x53aac0695a323688),
(133, .endScan 0x2b1a8c4694a523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_324_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [324]) t_a584_515_324 = true := by
  simp only [t_a584_515_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_322 : Tree := .layer 0x810482060b8d186ae2313688 0x112eca86421752f0ca8642100 [(304, .endScan 0x17102eb8391189b4435206ba88e23136880b8e01dd2c4626d10a30bae0e188c4da21b103509cb1195b442e206b839623136885c05d7070c4626d10d411aea2388c4da218538662cb1189b44303a8a339623136885188bb072c4626d1098a76543210ba9786543210bb2a54499085c54bab218905d952a24c842e2a5d590c482eca951264217152eac8624181048206e205d70722313688),
(296, .endScan 0x170235ba04d191b4406a6e03455a3236885c08d740ab4646d10b80d6e81168c8da2170235b828d191b4430385d2851a32b6885186b7408b4646d10c29a3583268c8da2001dadd028d195b4401c35ca891a32b6885070d740ab4646d1098a76543210ba9786543210bb2a54499085c54bab1a0905d952a24c842e2a5d58d0482eca951264217152eac682418104c206e046b7409a323688),
(289, .endScan 0x16e3a017468c4da2185868da871189b442ec08d6055a3236880b76805d0b4626d10bb0235a1468c8da21a8a46a1e91189b4405ba602b8723136880c29d6c1a34626d10c2117615388cada21a8235d448d189b440614cd60d5a3136884c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca861a10482045b8e805d1a313688),
(276, .endScan 0xb74c06ae14626d1016e980d6328c4da2158c35d02a5191b4430b46d2b0623136880775c06aa14646d10c05bac0f428c4da202dd3015cc5189b4405bb01ab90a3136885186b740994646d10b80bae0e428c4da2158c35d02a5191b442629d950c842ea5e1950c842eca953042617152e24ca861a10482045ba603570a313688),
(273, .endScan 0x74eb80d544646d101a913517388c4da2170c60cc5b1189b4428bb0a1e4623236880d7183562c4626d100eeb80d5188c8da202dc7503271191b4405d4e1731223136885c08d6e09c4646d10c3182e62d88c4da2158386b82b1191b442629d950c842ea5e1950c842eca935042617152e24ca6818104c2043a75c06aa2323688),
(268, .endScan 0x20ba8c3570a3136884175186b194626d10bb01ab81528c8da2145d850f285191b4435146b03d0a3136886168da56214626d1016ed00ba328c4da2185170b1e85189b442e035ba04ca3236885185d707214626d10a06d2b19528c8da21314eca86421752f0ca86421810482060ba8c3570a313688),
(265, .endScan 0x20b8d186b1a313688614e83582b4626d1082ea30d6168c4da2035226a2e8d189b4435148d50d1a3236880b74c06b0b4626d10829d851a568c4da2176205a348d189b44303a5184b5a3136886a40d751234626d10a01d35c2568c4da21314eca86421752f0ca86421810482060b8d186b1a313688),
(261, .endScan 0x3006cbb50e23136884d411b3a2c4626d10946175c1988c4da2136206a13b1195b442818eb58d223136885034d6e0cc4626d109a8235d4388c4da21403b5b8391189b44260751467623136885c40bae0e44626d109b103541d88cada21314eca86421752f0ca86421a10882068074d6e0e2313688),
(193, .endScan 0x1ae045702d5191b44281b4ac646a3236886a291907a54646d10b859808f1a8c4da210ed348a462174f30ac42861b811ae813a8c8da21b103541c95195b442b070d740aa323688),
(176, .endScan 0xc74b58d2a3136886a40d7511c4626d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086e205d70722313688),
(168, .endScan 0xb811add0268c8da2170235b828d191b442151daa4c482de6a0d158483461add022d191b442e046b7409a323688),
(162, .endScan 0x10ed528a462174f30ac42861bb102d1a388c4da210ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845a76035722313688),
(161, .endScan 0x2ec08d6055a3236880b76805d0b4626d10d452350f448c8da202dd3015c39189b4405b8e805d1a313688),
(148, .endScan 0x5ba60358ca31368843b2a5489905bd4c2190b2845ba603570a313688),
(146, .endScan 0x140c75ac651191b4435148d50ce232368843b2a5489905bd4c218932875148d507a2323688),
(145, .endScan 0xb8630662d88c4da2145d850f231191b4403a75c06aa2323688),
(140, .endScan 0x20ba8c3570a313688),
(138, .endScan 0x176044af055191b442ec08d5c0aa323688),
(137, .endScan 0x20b8d186b1a313688),
(133, .endScan 0x20b8d186ae2313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_322_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [322]) t_a584_515_322 = true := by
  simp only [t_a584_515_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_321 : Tree := .layer 0xc10502046d4d505cc2323688 0x112eca86421752f0ca864218976543210ba978654321083b44a291885d44bab10a184 [(304, .endScan 0x183aac30b2232b688307558612c4656d101711a31a5a8c4da21b0ab015c31195b4430c7215896232b688618e418b2c4656d10d805a8ae188cada218639502c71195b44183ae1858a232b68803b2a06b1c4656d1098a76543210ba9786543210cc53b2a19085d4bc32a190861d952a4c482e2a5d0d584830eca95262417152e86ac4218104c20583aac30b2232b688),
(296, .endScan 0x5384d7511a3136880d4dd04c2b4626d101a91a5c2568c4da20351a5b842d189b4405c74a3511a3136880b88bb51234626d10170d2dc2168c4da2029dac1a88d189b4406a44b7099a31368803b2a06b234656d1098a76543210ba9786543210cc53b2a19085d4bc32a19086151daa4c482e269cd158482a90ed5262417134e68ac4214104c2046a4696e11a313688),
(276, .endScan 0x186a25d4385189b4406d6a82e0ca3236885d805067694646d10175986ac188c4da2036b6615885189b442ea30b03d0a3136880dad5066294646d101b5b05cc228c8da202e1a5b8465189b4436016a2b90a32b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1c10502046d6a82e60a323688),
(274, .endScan 0x145c46ac691189b442e18e160ae23136880da90ae62c4646d10c3517316188c4da202d3b2198b1191b442ea30b03c623136885d48c287a44626d1016e386ac288c8da202e22ed4471189b4435230b03d623136884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141054206ea461607a2313688),
(268, .endScan 0xc3516662c28c4da2036b5417065191b4406d4297314a32368861ad8356214626d10c3517316428c4da202eb30d5885189b4406d6a8350ca3236880dad82e6114646d101a8d2dc2328c4da21b0ab015c85195b442629d950c842ea5e1950c843314eca86421752f0ca86421c10502046d6a82e60a323688),
(266, .endScan 0xbb0214785a8c8da2036a4297075191b4406d4297306a32368867880a0d2d4656d101b5215cc4a8c8da217601419d35191b4406d4853316a3236880da912e6154646d101a91a5c23a8c4da202e234634b5189b442629d950c842ea5e1950c843314eca86421752f0ca86421c10502046d4852e62a323688),
(176, .endScan 0x5c46958d2a313688307558612c4656d1087654a93120b7a984356120c3b2a5498905bd4c21ab108583aac30b2232b688),
(168, .endScan 0x14e135d4468c4da202e3a51a88d189b442151daa4c482de6a0d1584822e1a5b842d189b4406a4696e11a313688),
(162, .endScan 0x10ed528a462174f30ac428611b5360b8348c8da210ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1846d4d82e612323688),
(161, .endScan 0x2ec08530b5a3236880dad506a0b4646d10186395a2468cada2036b5419835191b4406d4d506a1a323688),
(148, .endScan 0x6d6a82e0ca32368843b2a5489905bd4c2190b2846d6a82e60a323688),
(146, .endScan 0x1ae228d03b1189b442e18e160ae231368843b2a5489905bd4c21893286ea461607a2313688),
(145, .endScan 0xb8639062d88c8da2186b60d5831189b4428a709ae622313688),
(140, .endScan 0x6d6a82e60a323688),
(138, .endScan 0x19e20282e95195b4406d4852e62a323688),
(137, .endScan 0x6d4d505c1a323688),
(133, .endScan 0x30c689750e2313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_321_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [321]) t_a584_515_321 = true := by
  simp only [t_a584_515_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_304 : Tree := .layer 0x8104420683b0a6bc24513688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5d0d58482eca93062417152e86ac421 [(265, .endScan 0x2ea28383d0c51368861aea2830b8a26d10c2ea451a17144da2186ba83442e289b4430d7515884c51368851b0a6e10b8a26d10c35d48a233144da21852b0cc4b6189b4406b41da88cc5136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181054206ea28383d0c513688),
(261, .endScan 0xd6e8740cd51368861ae12c0c9aa26d10c2518e81d3544da21b0b6108386e89b44009b4b7064d51368801b436e0e1aa26d10166d011ab3544da21ac031cc586a89b4430a263740cd5136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582070d7086c0cd513688),
(168, .endScan 0x176a4518c7144da202ea31d442e289b442151daa4c482de6a0d15848235c0ea44ae289b4405da914631c513688),
(162, .endScan 0x43b54a291885d3cc2b10a185da2a5148c42e9e2558850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1870a56198b2c313688),
(161, .endScan 0x36145d4885c513688617036e10b8a26d10c35d450617144da202e1a9c2c2e289b44283b0a6e11c513688),
(148, .endScan 0x35086ba88cc31368843b2a5489905bd4c2190b2868d8537070c513688),
(146, .endScan 0x186ba8ac186289b4405c46ba88cc51368843b2a5489905bd4c218932870d7515830c513688),
(145, .endScan 0x14ed40ce1b144da20f01a9a34a6289b442ea2e043d0c513688),
(140, .endScan 0x351a901eb0c513688),
(138, .endScan 0x1751700ce86289b442ea2e019d0c513688),
(137, .endScan 0x2ea28383d0c513688),
(133, .endScan 0x283b0a6bc24513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_304_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [304]) t_a584_515_304 = true := by
  simp only [t_a584_515_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_296 : Tree := .layer 0x4104c20683acc16163313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421151da60c482e269cd158482 [(276, .endScan 0x28d660b0b0b31368852a3b4c18905c4d39a2b1086951da60c482e269cd1588434a8ed3062417134e68ac421a5476983120b89a73456210d2a3b4c18905c4d39a2b10868d84ab0b0b31368851ae1843616a26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2068d660b0b0b313688),
(273, .endScan 0xa0eba042cccc4da2029c26ba831a89b4430975160c4b513688519617214c6646d10c0da32834acc4da2146ba042c39989b4405986a7510b513688518d1b0b216a26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20683ae810b33313688),
(261, .endScan 0x97018dd418d44da2170a34b3025a89b4428cb0b9406b3236885075d021746626d10a0eb821ac8cc4da2146b3058531989b443518587510b5136885075c308656a26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20683acc16163313688),
(162, .endScan 0x43b54a291885d3cc2b10a185da2a5148c42e9e2558850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a18683ae184363513688),
(161, .endScan 0x2e146970263513688519617414a6646d10c25d451898d44da202e1a5d4831a89b44289a8c70a63513688),
(148, .endScan 0x5c31ba506351368843b2a5489905bd4c2190b2868d660b0b0b313688),
(146, .endScan 0x146370506b1989b44283b0b7086351368843b2a5489905bd4c2189328683ae086b23313688),
(145, .endScan 0xd4612ea098d44da2146585c8531991b44283ae810b33313688),
(140, .endScan 0x28cb0b9414b323688),
(138, .endScan 0x1a8c25d4885a89b442e14696604b513688),
(137, .endScan 0x636cc06b0b513688),
(133, .endScan 0x283acc16163313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_296_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [296]) t_a584_515_296 = true := by
  simp only [t_a584_515_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_290 : Tree := .layer 0x810882085075c168ec313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ed308a46217512eac428613b4c2291885d44bab10a185da61148c42ea25d58850c2ed308a46217512eac42861 [(265, .endScan 0xa7698452310ba8975621430dd851a884b8a26d10a7698452310ba89756214308a0eb82d638626d10d70340761d144da2028d705a52e189b4429da61148c42ea25d58850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810882085075c1695c313688),
(161, .endScan 0x2ec28d6025c5136880b76a1460e8626d10bb0340d617144da217037042e8e189b442e10dc10b9c313688),
(148, .endScan 0x51ae0b4acc31368843b2a5489905bd4c2190b28451ae0b474c313688),
(146, .endScan 0x1aea06ac186289b4435d40d442cc51368843b2a5489905bd4c218932875c0d01dd0c513688),
(145, .endScan 0xd751407899144da202dca8c9833191b4405075c16764313688),
(140, .endScan 0x35c2908474cd13688),
(138, .endScan 0x1ae2280ee86289b442ed0501ea4c513688),
(137, .endScan 0x5075c1695c313688),
(133, .endScan 0x5075c168ec313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_290_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [290]) t_a584_515_290 = true := by
  simp only [t_a584_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_289 : Tree := .layer 0x4104c206b18dd021ac313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x158374086ba189b442b06e810bb43136885c85184b896a46d10c289763418d44da20283740b4b9989b442b06e086b343136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14104c206b06e810d74313688),
(274, .endScan 0x28c6e0ae91989b440518dc159a33136885c35c2910c6a26d10174b80ce93144da2028c6e0b4b1989b440506e0ae9a33136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a1088208518dc15d23313688),
(268, .endScan 0x1745a819d30c4da202dcb41a866189b442b1961a0b4a3236880b72d066298626d1016e586ac430c4da2185d0557085989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045b9683560c313688),
(266, .endScan 0xb9114612e2d48da214696e03166289b442e1b416034b5136885c88a30ba16a46d10d71140ba42d44da217214612e25a91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181044206e445184b8b523688),
(148, .endScan 0x51ae816acc31368843b2a5489905bd4c2190b286b06e810d74313688),
(146, .endScan 0x158c6e086b2189b442b18dc10ba431368843b2a5489905bd4c21893286b18dc10d64313688),
(145, .endScan 0xbb0a26a098d44da202dcb519831191b440518dd02d2b313688),
(140, .endScan 0x5b9683560c313688),
(138, .endScan 0x176144d4885a89b442e445184b8b523688),
(137, .endScan 0x2b18dd02174313688),
(133, .endScan 0x2b18dd021ac313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_289_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [289]) t_a584_515_289 = true := by
  simp only [t_a584_515_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_276 : Tree := .layer 0x4104c206b1ae810d61313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(265, .endScan 0x2b1ae810d293136880b85d04c4baa26d101ae942b8170c4da2028d740a5cc989b442b1ae0869293136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206b1ae810d29313688),
(146, .endScan 0x28d70533b0989b442b1ae08696131368843b2a5489905bd4c21893286b1ae086b21313688),
(145, .endScan 0xa35135cc18544da2035d4811e36289b440506e813d2e313688),
(140, .endScan 0x30ba0a9dc0c313688),
(138, .endScan 0x146a26b8384a89b442e428c1cb89523688),
(137, .endScan 0x2b1ae810d29313688),
(133, .endScan 0x2b1ae810d61313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_276_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [276]) t_a584_515_276 = true := by
  simp only [t_a584_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_274 : Tree := .layer 0x4104c206b075c10d64313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xac1d70434b0c4da21762281352e289b4435c2c084a59d136880a31b8272e8626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206b075c10d2c313688),
(261, .endScan 0x141d70533b0c4da21a8bb0b0326289b4435c2c084669d136880a0eb828f58626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206b18dc141ac313688),
(145, .endScan 0xd68d808c9b144da202ea26b9830a89b440518dc13d2c313688),
(140, .endScan 0x35c2c084749d13688),
(138, .endScan 0x1ae2280ee86289b4435c4501dd0c513688),
(137, .endScan 0x2b075c10d2c313688),
(133, .endScan 0x2b075c10d64313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_274_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [274]) t_a584_515_274 = true := by
  simp only [t_a584_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_273 : Tree := .layer 0xa1088208518dd027a5313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x28b96143c8c3236880b72d464198646d10c3550578530c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542045b96a3260c323688),
(266, .endScan 0x35d45803c4c5136885d851350598a26d10b86d0560d3144da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10542075d45803c4c513688),
(140, .endScan 0x35c2c21074cd13688),
(138, .endScan 0x136a28c2b84a89b442e445183b8c523688),
(137, .endScan 0x518dd02735313688),
(133, .endScan 0x518dd027a5313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_273_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [273]) t_a584_515_273 = true := by
  simp only [t_a584_515_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_268 : Tree := .layer 0x410442075c2c2108e9d13688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(138, .endScan 0x170d90ae054991b442b196194169323688),
(137, .endScan 0x35c2c210959d13688),
(133, .endScan 0x35c2c2108e9d13688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_268_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [268]) t_a584_515_268 = true := by
  simp only [t_a584_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_266 : Tree := .layer 0x81044206e445183971523688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x26d40ba82e15136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810442065c45186ae1513688),
(137, .endScan 0x5d45d04c59513688),
(133, .endScan 0x2e445183971523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_266_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [266]) t_a584_515_266 = true := by
  simp only [t_a584_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_265 : Tree := .layer 0x4104c206b075d021a5313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x2b075d021a5313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_265_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [265]) t_a584_515_265 = true := by
  simp only [t_a584_515_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515_261 : Tree := .layer 0x4104c206b075d021ac313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_261_ok : valid 1 (((base ++ [584]) ++ [515]) ++ [261]) t_a584_515_261 = true := by
  simp only [t_a584_515_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_515 : Tree := .layer 0x0 0x0 [(324, t_a584_515_324), (322, t_a584_515_322), (321, t_a584_515_321), (304, t_a584_515_304), (296, t_a584_515_296), (290, t_a584_515_290), (289, t_a584_515_289), (276, t_a584_515_276), (274, t_a584_515_274), (273, t_a584_515_273), (268, t_a584_515_268), (266, t_a584_515_266), (265, t_a584_515_265), (261, t_a584_515_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_515_ok : valid 2 ((base ++ [584]) ++ [515]) t_a584_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_515_324_ok, t_a584_515_322_ok, t_a584_515_321_ok, t_a584_515_304_ok, t_a584_515_296_ok, t_a584_515_290_ok, t_a584_515_289_ok, t_a584_515_276_ok, t_a584_515_274_ok, t_a584_515_273_ok, t_a584_515_268_ok, t_a584_515_266_ok, t_a584_515_265_ok, t_a584_515_261_ok, Bool.and_self]

private def t_a584_324_304 : Tree := .layer 0x0 0x32a4bc19085c54bab2190859525e0c842e2a5d590c842ca92f064217152eac86421 [(194, .endScan 0x532a4c391885c3d4b290a186995261c8c42e1ea594850c34ca930e462170f52ca42861a6549872310b87a96521430d32a4c391885c3d4b290a186995261c8c42e1ea594850c2d28b4f0642170f52ac86421),
(193, .endScan 0x1a8d19c11b548da2030d2b38236a91b4406a16c1986d5236880c16ba304daa46d106978a452310ba7895621430b4a2d3c19085c3d4ab2190841c16ba306d523688),
(168, .endScan 0x14c8b2f0642170f52ac86421a6459783210b87a95643210d322cbc19085c3d4ab21908699165e0c842e1ea5590c8434c8b2f0642170f52ac86421),
(162, .endScan 0x14cf128a462174f12ac42861a6789452310ba7895621430d33c4a291885d3c4ab10a18699e25148c42e9e2558850c34cf128a462174f12ac42861),
(161, .endScan 0x31146c1d855523688614620bd2aaa46d10d850417745548da218612d0f12aa91b4430b4620bd15523688),
(148, .endScan 0xd7039ca11aa46d101ae042d633548da210eca95226416f5308642ca1),
(146, .endScan 0x6c30a1c2a9aa46d1003656e8433548da210eca95226416f5308624ca1),
(145, .endScan 0x188d2bc153548da2035c0e4c4a6a91b4400d56233b0d523688),
(140, .endScan 0x6181a16761aa46d10),
(138, .endScan 0x3ae016729aa46d10),
(137, .endScan 0x6b7021c2b5523688),
(133, .endScan 0x18d71184a8d523688),
(131, .endScan 0x6b7021cc55523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_304_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [304]) t_a584_324_304 = true := by
  simp only [t_a584_324_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_296 : Tree := .layer 0x0 0x32a4bc19085c54bab1a10859525e0c842e2a5d58d0842ca92f064217152eac68421 [(194, .endScan 0x2a534c391885c3cd32909a05529a61c8c42e1e699484d02a94d30e462170f34ca4268154a69872310b879a6521340aa534c391885c3cd32909a05529a61c8c42e1e699484d02d28b4f0642170f52ac68421),
(193, .endScan 0x170bb4051ad48da2030d2c38235a95b442e03513146b5236880c352b310daa46d108769a452310ba7985621430b4a2d3c19085c3d4ab1a10846a29da10ab523688),
(176, .endScan 0x14c8b2f0642170f52ac68421a6459783210b87a95634210d322cbc19085c3d4ab1a108699165e0c842e1ea558d08434c8b2f0642170f52ac68421),
(162, .endScan 0x10ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861),
(161, .endScan 0x30b85a468535236880d711a912a6a46d10c2d1853a14d48da2030b8e344a9a91b4430b41c29d13523688),
(148, .endScan 0xda91742156a46d101b522e811ad48da210eca95226416f5308642ca1),
(146, .endScan 0xd463ac08d6a46d10176a068552d48da210eca95226416f5308624ca1),
(145, .endScan 0x170bae0518d48da2030d4d584a5a91b4428d462352a3523688),
(140, .endScan 0xda91742156a46d10),
(138, .endScan 0x51a8d911296a46d10),
(137, .endScan 0x6ba917408b523688),
(133, .endScan 0x28d81b7408b523688),
(131, .endScan 0x28d46234a53523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_296_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [296]) t_a584_324_296 = true := by
  simp only [t_a584_324_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_289 : Tree := .layer 0x81048206ec2a044a73523688 0x219165c84c2e2a5c8594d030c8b2e42617152e42ca861 [(194, .endScan 0x5d82044b8d6a46d10d46440971ad48da202ed003aa35a91b4405c7403546b5236880bb4031a8d6a46d1054867a92310b789a6512340c32a3d491885bc54b2892186ec102253ab523688),
(193, .endScan 0x36a1580e35a91b4428c34a7046b523688617056118d6a46d10a30d2e211ad48da210ed348a462174f30ac42861188d29c13b14ada21810b523495a95b4430b823611ab523688),
(176, .endScan 0x31a86d2835a91b4430b463a046b523688038696e08d6a46d1087654a93120b7a984356120c3b2a5498905bd4c21ab10841d90b7112b523688),
(168, .endScan 0x310aed0535a91b4430d8536046b5236880c42bb0b0d6a46d1017642e221ad48da218513606a35a91b4405c163a036b523688),
(162, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186e06e025c53523688),
(148, .endScan 0x1461a5b8845a91b4428d703a054b52368843b2a5489905bd4c2190b2868c34b7108b523688),
(146, .endScan 0x36a29d4231a91b4430345da846352368843b2a5489905bd4c2189328751aa021b8b523688),
(145, .endScan 0xd46c2d0518d48da2035ab0d4131a91b442ec2a0453a3523688),
(140, .endScan 0x185166c6845a91b4430a2cd8d08b523688),
(138, .endScan 0x1a8d44c42a5a91b44351b0b6028b523688),
(137, .endScan 0x6d7522c08b523688),
(133, .endScan 0x351b0a6c08b523688),
(131, .endScan 0x2ec2a044a73523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_289_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [289]) t_a584_324_289 = true := by
  simp only [t_a584_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_273 : Tree := .layer 0x8104c206b1a8c46a54523688 0x10c8b2e42617152e42ca681 [(194, .endScan 0x5630c46a8d8a46d10af0070d51b148da202ed007aa34a91b4405cb019d26c5236885c28c43d152a46d1054867a92310b789a6512340c32a3d491885bc54b2892186b1862352ac523688),
(193, .endScan 0x36a2c4c634a91b4428c34af046952368851a8c5e0a52a46d10a305ae609b148da210ed348a462174f30ac428611a8d4ac23a548da21b00a90e694a95b4406d458531a9523688),
(176, .endScan 0x6ab119d94a91b4418d7118546c52368801aac46b1d2a46d1087654a93120b7a984356120c3b2a5498905bd4c21ab10840d56233b29523688),
(168, .endScan 0x28d4623529c52368851b036e08b8a46d101adc05c517148da2030b8e544aca91b4428d4623529c523688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a18453ae033a54523688),
(161, .endScan 0x2e228c2e45c5236880d7582b04aca46d10d46a803717148da21460b5ac13a291b442b1a8c452b4523688),
(148, .endScan 0x185d41af046291b4428c16b702cc52368843b2a5489905bd4c2190b2868c16b7304c523688),
(146, .endScan 0x2e031af236291b4406d6a029ccc52368843b2a5489905bd4c218932846d6a02b38c523688),
(140, .endScan 0x35d48a9887291b4406bac15304e523688),
(138, .endScan 0x1a8d8509ca4a91b442e228c1dc8c523688),
(137, .endScan 0x2b1a8c462ac523688),
(133, .endScan 0x2b1a8c46a8c523688),
(131, .endScan 0x2b1a8c46a54523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_273_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [273]) t_a584_324_273 = true := by
  simp only [t_a584_324_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_265 : Tree := .layer 0xa10882045c2a386a63523688 0x0 [(194, .endScan 0xb82386b0d6a46d10176803351b948da21760210ae35a91b4405cb01a526b5236885c28c41d156a46d1054867a92310b789a6512340c32a3d491885bc54b28921845c11c3532b523688),
(193, .endScan 0x29c3558435a91b442e016a2626b52368807a8bb408d2a46d10a305ae809ad48da210ed348a462174f30ac42861170c6ac23a548da21880b563494a95b4403d453b40a9523688),
(176, .endScan 0x6b7021c2ae52368801b236e80d6a46d1087654a93120b7a984356120c3b2a5498905bd4c21ab10846b7021c2ae523688),
(168, .endScan 0x35d48ba04ca91b442e181a345595236880d7522e0a32a46d101aea2e8116548da2036a45d02aca91b4406ba9174099523688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a18453ae034a53523688),
(161, .endScan 0x283ae0358535236880d7582e04a6a46d10d46a809716548da21460b5b0139a91b4405bae206313523688),
(148, .endScan 0x30ba835c08e52368843b2a5489905bd4c2190b2868c16b7404b523688),
(146, .endScan 0x30b85350c6352368843b2a5489905bd4c218932846d6a02c38b523688),
(145, .endScan 0xc2ea80a718d48da202e0aeb8131a91b4406d6a2053a3523688),
(140, .endScan 0x35d48ab085a91b4406bac15604b523688),
(138, .endScan 0x1a8d8508ca5a91b44283ae016b0b523688),
(133, .endScan 0x5c2a386b0b523688),
(131, .endScan 0x5c2a386a63523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_265_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [265]) t_a584_324_265 = true := by
  simp only [t_a584_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_259 : Tree := .layer 0x8104820453aac068e9523688 0x0 [(194, .endScan 0x5c11c3566c5236880a72c0695d2a46d101aac058f1a548da2029cb019d94a91b4405cb01a3a695236880a768067552a46d1054867a92310b789a6512340c32a3d491885bc54b28921845396034769523688),
(193, .endScan 0x1ea3547036291b442e016ae0c695236885070d566252a46d10a305ae8c1a548da210ed348a462174f30ac42861170c6ac43b148da200e0b5c1c94a95b4428382d74629523688),
(176, .endScan 0x30a1639c06d5236883c0637214d8a46d1087654a93120b7a984356120c3b2a5498905bd4c21ab10846350c34769523688),
(168, .endScan 0x30a29d9505c5236885c2e042d4b8a46d101adc02b897148da2036a45588ae291b4428d71016a5c523688),
(162, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a18453ae034751523688),
(161, .endScan 0x2bc2e00ea545236880d7582e60a2a46d1014eb80cec4548da21460b5b1838a91b44053ae806751523688),
(148, .endScan 0x28c16b740c952368843b2a5489905bd4c2190b2868c16b74609523688),
(146, .endScan 0x146a31c8332a91b44053ae016ae152368843b2a5489905bd4c2189328453ae016761523688),
(145, .endScan 0xc0dd404f1b148da202e0aeb9830a91b44053aac06761523688),
(140, .endScan 0x6bac156609523688),
(138, .endScan 0x1a8d8508ba6291b442bc2e011d4c523688),
(137, .endScan 0x53aac06959523688),
(133, .endScan 0x2ec3036a0cc523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_259_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [259]) t_a584_324_259 = true := by
  simp only [t_a584_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_194 : Tree := .layer 0x0 0xca8f3046216f152ca24861 [(168, .endScan 0x3b2a54499085bd4c2b1a0905d952a24c842dea6158d0482eca951264216f530ac68241),
(161, .endScan 0x76549a82130b7a981265340bb2a4d410985bd4c0932a186e14620bd15523688),
(148, .endScan 0xeca953042616f53024ca861),
(145, .endScan 0x3b2a4d410985bd4c09329a06ec04213b8d523688),
(140, .endScan 0x0),
(137, .endScan 0x2bc01c34a8d523688),
(133, .endScan 0x2b186234a8d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_194_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [194]) t_a584_324_194 = true := by
  simp only [t_a584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_193 : Tree := .layer 0x3d453b4215523688 0x3b44a291885d3cc2b10a184 [(176, .endScan 0x87654a93120b7a984356120c3b2a5498905bd4c21ab10841c16b8386552b688),
(168, .endScan 0x75486a93120b79a83456120baa435498905bcd41a2b10846a29da109d523688),
(148, .endScan 0x43b2a5489905bd4c2190b2868c16ba304d523688),
(146, .endScan 0x43b2a5489905bd4c218932870b82ae118d523688),
(140, .endScan 0x28c34ace08d523688),
(138, .endScan 0x6345ce0c8d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_193_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [193]) t_a584_324_193 = true := by
  simp only [t_a584_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_176 : Tree := .layer 0x0 0x1d95260c482dea610d58482eca93062416f53086ac421 [(137, .endScan 0x6a11d9c14d523688),
(133, .endScan 0x18d71184a8d523688),
(131, .endScan 0x6b7021cc55523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_176_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [176]) t_a584_324_176 = true := by
  simp only [t_a584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0xea94d3062416f35068ac421),
(146, .endScan 0xea94d3062416f35068ac241),
(145, .endScan 0x28d462352a3523688),
(133, .endScan 0x28d81b7408b523688),
(131, .endScan 0x28d46234a53523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_168_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [168]) t_a584_324_168 = true := by
  simp only [t_a584_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_162 : Tree := .layer 0x0 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_162_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [162]) t_a584_324_162 = true := by
  simp only [t_a584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_161 : Tree := .layer 0x2b1a8c44a56523688 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2868c16b6304e523688),
(146, .endScan 0x43b2a5489905bd4c2189328751aa021b8b523688),
(140, .endScan 0x6bac17304a523688),
(138, .endScan 0x2e228c25c8b523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_161_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [161]) t_a584_324_161 = true := by
  simp only [t_a584_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_148 : Tree := .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x28c16b74059523688),
(131, .endScan 0x30ba835cc11523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_148_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [148]) t_a584_324_148 = true := by
  simp only [t_a584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_146 : Tree := .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x6d6a02c399523688),
(133, .endScan 0x28d46358c8c523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_146_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [146]) t_a584_324_146 = true := by
  simp only [t_a584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_145 : Tree := .layer 0x2b1a8c46a54523688 0x0 [(140, .endScan 0x5c15d7304c523688),
(138, .endScan 0x28d6e01e28c523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_145_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [145]) t_a584_324_145 = true := by
  simp only [t_a584_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x6ba9156621523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_140_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [140]) t_a584_324_140 = true := by
  simp only [t_a584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x351b0a11729523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_138_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [138]) t_a584_324_138 = true := by
  simp only [t_a584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_137 : Tree := .layer 0x5c2a386a63523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_137_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [137]) t_a584_324_137 = true := by
  simp only [t_a584_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_133 : Tree := .layer 0x2b1a8c46951523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_133_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [133]) t_a584_324_133 = true := by
  simp only [t_a584_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324_131 : Tree := .layer 0x2b1a8c4694a523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_131_ok : valid 1 (((base ++ [584]) ++ [324]) ++ [131]) t_a584_324_131 = true := by
  simp only [t_a584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_324 : Tree := .layer 0x0 0x322c390985c54b90b29a04c8b0e42617152e42ca86133c2291885d44bab10a184 [(304, t_a584_324_304), (296, t_a584_324_296), (289, t_a584_324_289), (273, t_a584_324_273), (265, t_a584_324_265), (259, t_a584_324_259), (194, t_a584_324_194), (193, t_a584_324_193), (176, t_a584_324_176), (168, t_a584_324_168), (162, t_a584_324_162), (161, t_a584_324_161), (148, t_a584_324_148), (146, t_a584_324_146), (145, t_a584_324_145), (140, t_a584_324_140), (138, t_a584_324_138), (137, t_a584_324_137), (133, t_a584_324_133), (131, t_a584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_324_ok : valid 2 ((base ++ [584]) ++ [324]) t_a584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_324_304_ok, t_a584_324_296_ok, t_a584_324_289_ok, t_a584_324_273_ok, t_a584_324_265_ok, t_a584_324_259_ok, t_a584_324_194_ok, t_a584_324_193_ok, t_a584_324_176_ok, t_a584_324_168_ok, t_a584_324_162_ok, t_a584_324_161_ok, t_a584_324_148_ok, t_a584_324_146_ok, t_a584_324_145_ok, t_a584_324_140_ok, t_a584_324_138_ok, t_a584_324_137_ok, t_a584_324_133_ok, t_a584_324_131_ok, Bool.and_self]

private def t_a584_322_304 : Tree := .layer 0x0 0x3b44a291885d3c4ab10a1848796543210ba9786543210b2a4bc19085c54bab2189059525e0c842e2a5d590c482ca92f064217152eac86241 [(193, .endScan 0x35d58c61b144da21851ab23436289b4400d6ec1986c513688316e08684d8a66d109768a452310ba7895621430b4a2d3c19085c3d4ab2189068b8638332c513688),
(168, .endScan 0x14c8b2f0642170f52ac86241a6459783210b87a95643120d322cbc19085c3d4ab21890699165e0c842e1ea5590c4834c8b2f0642170f52ac86241),
(161, .endScan 0x28bb0b8185c5136885c05d7084b8a26d10c35a283317144da2185b850742e289b44051b523531c513688),
(148, .endScan 0xbb0b9d2218a26d10d40d7510b3144da210eca95226416f5308642ca1),
(146, .endScan 0xa36b9d2218a26d10d701750633144da210eca95226416f5308624ca1),
(145, .endScan 0x1a9c2bc253144da21b0148ae6a6289b442d18623394c513688),
(140, .endScan 0xd68d716218a26d10),
(138, .endScan 0xc2dd716218a26d10),
(137, .endScan 0x2d18623531c513688),
(133, .endScan 0x2d18623570c513688),
(131, .endScan 0x2d186235664513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_304_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [304]) t_a584_322_304 = true := by
  simp only [t_a584_322_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_296 : Tree := .layer 0x0 0x8796543210ba9786543210b2a4bc19085c54bab1a09059525e0c842e2a5d58d0482ca92f064217152eac68241 [(193, .endScan 0x25ba1c81ad4cda200697681135a95b4400d6ed0a06b5236886168ca0c4d6a46d106978a452310ba7895621430b4a2d3c19085c3d4ab1a09068386ba046b523688),
(176, .endScan 0x14c8b2f0642170f52ac68241a6459783210b87a95634120d322cbc19085c3d4ab1a090699165e0c842e1ea558d04834c8b2f0642170f52ac68241),
(162, .endScan 0x14cf128a462174f12ac42861a6789452310ba7895621430d33c4a291885d3c4ab10a18699e25148c42e9e2558850c34cf128a462174f12ac42861),
(161, .endScan 0x9b5b8185352b6885c06b6044e6a46d10b46c06a614d48da202ed40c5435a91b442d1b1035313523688),
(148, .endScan 0xbb502e2a16a46d10d80344ab18d4ada210eca95226416f5308642ca1),
(146, .endScan 0x6a30214b8d6a46d1000ed74a818d4ada210eca95226416f5308624ca1),
(145, .endScan 0x170d72a418d48da21701adc1131a91b44351a90153a3523688),
(140, .endScan 0x5c06b710a16a46d10),
(138, .endScan 0x5c28d711116a46d10),
(137, .endScan 0x5c29c3550b523688),
(133, .endScan 0x2d1b1016b0b523688),
(131, .endScan 0x2d1b1016a63523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_296_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [296]) t_a584_322_296 = true := by
  simp only [t_a584_322_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_289 : Tree := .layer 0x810882045b8438466e513688 0x43cb2a19085d4bc32a1908595225c84c2e2a5c4994d02ca912e42617152e24ca861 [(193, .endScan 0x17094623435a89b4426146a4686b51368850259b140d6a66d10c05974381ad44da210ed348a462174f30ac42861c261490b3b14ada2145d81c0c95a89b442517607032b513688),
(176, .endScan 0x1a8235d4431a89b4430d683a8863513688606dc28d0c6a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab108451b5235323513688),
(168, .endScan 0x184c29a42ce295b4430985348c9c52b6886130a6858b8a56d10c260690b5714ada21b012d1912e295b443098534859c52b688),
(162, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186ea0e025c63513688),
(148, .endScan 0x2dda018ca5a89b4405ba602c2ce51368843b2a5489905bd4c2190b2870ba0a2998b513688),
(146, .endScan 0x35c2915e32289b4405b84c21ace51368843b2a5489905bd4c218932845b84c2334e513688),
(145, .endScan 0x1ae12ea418d44da2176035a1131a91b4405b84383366513688),
(140, .endScan 0x176035a4285a91b4405bb400e94b513688),
(138, .endScan 0x12dc3007585a89b4425b8602e30b513688),
(137, .endScan 0x5b8438435e513688),
(133, .endScan 0x5b8438474e513688),
(131, .endScan 0x5b8438466e513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_289_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [289]) t_a584_322_289 = true := by
  simp only [t_a584_322_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_276 : Tree := .layer 0x0 0x21e5950c842ea5e1950c842ca930e42617152e24ca861 [(193, .endScan 0x185ba1781b144da20d28b4f0246170f524286ca1c05b983a1b144da210ed348a462174f30ac42861a30d7408ba548da2146d40ce194a89b4405065cf046c533688),
(176, .endScan 0x5c05d7070c2a26d10a36a330658544da2170175c2170a89b4421d952a4c482dea610d584830eca95262416f53086ac421),
(168, .endScan 0x5da81715195236880bb502e3132a46d10176a052a66548da20cae913426416f1528624ac1),
(162, .endScan 0x876a9452310ba7985621430c3b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861),
(161, .endScan 0x1750303742e289b441a5169e048c2e1ea4850d9422dd80c658ca89b4430ba0a29999513688),
(146, .endScan 0xb740356662a26d1016e806b0bc544da210eca95226416f5308624ca1),
(145, .endScan 0x5c35af206152368834a2d3c09185c3d490a1b2845ba6033869513688),
(140, .endScan 0x14c8b2f0246170f524286ca1),
(138, .endScan 0x4b46019d61ca26d10),
(137, .endScan 0x5ba6035859513688),
(133, .endScan 0x5ba6035661513688),
(131, .endScan 0x5ba6035709513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_276_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [276]) t_a584_322_276 = true := by
  simp only [t_a584_322_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_273 : Tree := .layer 0x810882045b8438666c513688 0x21e5950c842ea5e1950c842ca912e42617152e24ca681 [(193, .endScan 0x140d747a034a89b4406126a9e06952b6886029ba3c252a26d10cc614c0b4a54ada210ed348a462174f30ac4286102eb8e0a3a548da2005d71ce094a89b440518cbb3829513688),
(176, .endScan 0x17503119cb0a89b442e045c33961513688614dc28d1c2a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086d186233961513688),
(168, .endScan 0x351a901539c5236886a35202b8b8a46d10d46a02a717148da202ed40a542f291b44351a901539c523688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845a76033865513688),
(161, .endScan 0x25b8603185d5136880b7680694b2a26d1016e130669d144da2185d050662ea89b4405b84383374513688),
(148, .endScan 0x185d050ccc6a89b4405ba60342cd51368843b2a5489905bd4c2190b2845ba603384d513688),
(146, .endScan 0x35c2115e36289b4405b84c31acc51368843b2a5489905bd4c218932845b84c3334c513688),
(140, .endScan 0x145d850f284a91b4428ba0c33949513688),
(138, .endScan 0x12dc300f584a89b4425b8601e30d513688),
(137, .endScan 0x5b8438635c513688),
(133, .endScan 0x5b8438674c513688),
(131, .endScan 0x5b8438666c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_273_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [273]) t_a584_322_273 = true := by
  simp only [t_a584_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_268 : Tree := .layer 0x0 0x10f2ca86421752f0ca86421 [(193, .endScan 0x184ba1781b544da2180b728f034a91b441a5169e048c2e1ea484d19430ed348a462174f30ac42861034bb408ba54ada21461760e194a89b44051b50ce529523688),
(176, .endScan 0x28c2eb838615136885c05c3172c2a26d10b86a28d0b8544da210eca95262416f53086ac241),
(168, .endScan 0x5c06b7408b2a46d10b80d6e80a6548da21701adc142ca91b440ea90d5262416f31468ac421),
(162, .endScan 0x876a9452310ba7985621430c3b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861),
(161, .endScan 0x130a35234aca89b4405bb0074b1951368834a2d3c09185c3d4909a32845bb400e959513688),
(148, .endScan 0x5322cbc09185c3d4909a328699165e048c2e1ea484d19430eca95226416f5308642ca1),
(146, .endScan 0x6ba014bd295136880d7402999d2a26d10),
(145, .endScan 0x309354f0a4a95b4428ba0c33949513688),
(138, .endScan 0x5780d740552a46d10),
(137, .endScan 0x6ba5029999513688),
(133, .endScan 0x28ba0c31761513688),
(131, .endScan 0x28ba0c31729513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_268_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [268]) t_a584_322_268 = true := by
  simp only [t_a584_322_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_265 : Tree := .layer 0x810882045b8438686b513688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x170d6010e35a89b4420169cb406b5336884c0da18d352a26d10985b831a1a544da210ed348a462174f30ac42861035a76883a548da2005d8d7a094a89b442606dc18d29513688),
(176, .endScan 0x35206ba88635136886b80a7510c6a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086d186235323513688),
(168, .endScan 0x171035b828ca91b4405c29c358995236880d453ae4232a46d10170b86aa16548da2028a70d54cca91b4405c29c35519523688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845a76035863513688),
(161, .endScan 0x2eb00c0ea635136880d74a0198d6a26d1016e130869cd44da2185d051662ca89b4405b84384373513688),
(148, .endScan 0x5bb401e94951368843b2a5489905bd4c2190b2845ba603584b513688),
(146, .endScan 0x6b85225c6351368843b2a5489905bd4c218932845b84c3434b513688),
(145, .endScan 0x1b51754418d48da218512e17131a89b4405b84386363513688),
(140, .endScan 0x13503514e85a89b4406ba502998b513688),
(138, .endScan 0x135c0514e85a89b442eb00c21d4b513688),
(133, .endScan 0x5b8438694b513688),
(131, .endScan 0x5b8438686b513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_265_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [265]) t_a584_322_265 = true := by
  simp only [t_a584_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_261 : Tree := .layer 0x810882045b843868e9513688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x100d7563434a89b4403166a8e06c533688502599660d2a66d10ac518a1a4a54cda210ed348a462174f30ac42861a25072c23a54cda2145c31c1c94a89b442b128c50d29533688),
(176, .endScan 0x2e205d706645136885a30c46b1c2a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab1086d186235721513688),
(168, .endScan 0x2d1b1016b195236886a35202ba32a46d10b46c02d616548da2028c68574cca91b442d1b1016b19523688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845b81c34761513688),
(161, .endScan 0x2eb84025c595136885d8096e04b8a26d1016e1308e9c544da2145d811ac8ca89b4405b84384771513688),
(148, .endScan 0x145d81133b0a89b4430ba8225ce151368843b2a5489905bd4c2190b2870ba82257a1513688),
(146, .endScan 0x5b84c34ac951368843b2a5489905bd4c218932845b84c34749513688),
(145, .endScan 0x1b51754c18548da213603509936295b4405b84386761513688),
(140, .endScan 0x2eb3018ba6289b4428ba0c3174c513688),
(138, .endScan 0x6b84a2c789513688),
(137, .endScan 0x5b84386959513688),
(131, .endScan 0x5b843868e9513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_261_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [261]) t_a584_322_261 = true := by
  simp only [t_a584_322_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_193 : Tree := .layer 0x518ea19ca5523688 0x3b44a291885d3cc2b10a184 [(176, .endScan 0x87654a93120b7a984356120c3b2a5498905bd4c21ab10868b86383325513688),
(168, .endScan 0x75486a93120b79a83456120baa435498905bcd41a2b10868386ba045d523688),
(148, .endScan 0x43b2a5489905bd4c2190b287016cd03c4d513688),
(146, .endScan 0x43b2a5489905bd4c21893286818eae640d523688),
(140, .endScan 0x51b50ce50d523688),
(138, .endScan 0x612dd0bc0d513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_193_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [193]) t_a584_322_193 = true := by
  simp only [t_a584_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_176 : Tree := .layer 0x0 0x1d95260c482dea610d58482eca93062416f53086ac421 [(137, .endScan 0x2d18623531c513688),
(133, .endScan 0x2ea0637070c513688),
(131, .endScan 0x2e205d7070c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_176_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [176]) t_a584_322_176 = true := by
  simp only [t_a584_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0xea94d3062416f35068ac421),
(146, .endScan 0xea94d3062416f35068ac241),
(145, .endScan 0x351a90153a3523688),
(133, .endScan 0x2d1b1016b0b523688),
(131, .endScan 0x2d1b1016a63523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_168_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [168]) t_a584_322_168 = true := by
  simp only [t_a584_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_162 : Tree := .layer 0x0 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_162_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [162]) t_a584_322_162 = true := by
  simp only [t_a584_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_161 : Tree := .layer 0x5b8438466e513688 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2870ba0a2998b513688),
(146, .endScan 0x43b2a5489905bd4c218932845b84c2334e513688),
(140, .endScan 0x5bb400e94b513688),
(138, .endScan 0x25b8602e30b513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_161_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [161]) t_a584_322_161 = true := by
  simp only [t_a584_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_148 : Tree := .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x5ba6035859513688),
(131, .endScan 0x5bb401e329513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_148_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [148]) t_a584_322_148 = true := by
  simp only [t_a584_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_146 : Tree := .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x5b84c34359513688),
(133, .endScan 0x6b8522578c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_146_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [146]) t_a584_322_146 = true := by
  simp only [t_a584_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_145 : Tree := .layer 0x5b8438666c513688 0x0 [(140, .endScan 0x5bb101e54c523688),
(138, .endScan 0x6d45d5320c523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_145_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [145]) t_a584_322_145 = true := by
  simp only [t_a584_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x28bb0a19ca1523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_140_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [140]) t_a584_322_140 = true := by
  simp only [t_a584_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x25b86019d61513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_138_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [138]) t_a584_322_138 = true := by
  simp only [t_a584_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_137 : Tree := .layer 0x5b8438686b513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_137_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [137]) t_a584_322_137 = true := by
  simp only [t_a584_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_133 : Tree := .layer 0x5b843868e9513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_133_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [133]) t_a584_322_133 = true := by
  simp only [t_a584_322_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322_131 : Tree := .layer 0x5b843868cd513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_131_ok : valid 1 (((base ++ [584]) ++ [322]) ++ [131]) t_a584_322_131 = true := by
  simp only [t_a584_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_322 : Tree := .layer 0x0 0xf0ca86421752f0ca8642100 [(304, t_a584_322_304), (296, t_a584_322_296), (289, t_a584_322_289), (276, t_a584_322_276), (273, t_a584_322_273), (268, t_a584_322_268), (265, t_a584_322_265), (261, t_a584_322_261), (193, t_a584_322_193), (176, t_a584_322_176), (168, t_a584_322_168), (162, t_a584_322_162), (161, t_a584_322_161), (148, t_a584_322_148), (146, t_a584_322_146), (145, t_a584_322_145), (140, t_a584_322_140), (138, t_a584_322_138), (137, t_a584_322_137), (133, t_a584_322_133), (131, t_a584_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_322_ok : valid 2 ((base ++ [584]) ++ [322]) t_a584_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_322_304_ok, t_a584_322_296_ok, t_a584_322_289_ok, t_a584_322_276_ok, t_a584_322_273_ok, t_a584_322_268_ok, t_a584_322_265_ok, t_a584_322_261_ok, t_a584_322_193_ok, t_a584_322_176_ok, t_a584_322_168_ok, t_a584_322_162_ok, t_a584_322_161_ok, t_a584_322_148_ok, t_a584_322_146_ok, t_a584_322_145_ok, t_a584_322_140_ok, t_a584_322_138_ok, t_a584_322_137_ok, t_a584_322_133_ok, t_a584_322_131_ok, Bool.and_self]

private def t_a584_321_304 : Tree := .layer 0x410442070368c5d1a4513688 0x1da25148c42e9e2558850c28796543210ba9786543210c3cb2a19085d4bc32a19085d95260c482e2a5d0d58482eca93062417152e86ac421 [(168, .endScan 0x1851711718e289b4430a2e22e85c5136880d7520632b8a26d101adc28c617144da203518e14cae289b4430a2e22e31c513688),
(161, .endScan 0x36168d4185c5136886a30368d0b8a26d10c29d40ba17144da21a8c291742e289b4430368c68d1c513688),
(148, .endScan 0x35b8177086289b44351853468cc51368843b2a5489905bd4c2190b2868d85383b0c513688),
(146, .endScan 0x146346c1ca6289b4435c30b418cc51368843b2a5489905bd4c218932858bb518530c513688),
(145, .endScan 0x14ed46621b144da21a8c0d63436289b4436145c4332c513688),
(140, .endScan 0x3518db9886289b4430ba90c5d0c513688),
(138, .endScan 0x171146c1ca6289b4430d750e830c513688),
(137, .endScan 0x30368c68d1c513688),
(133, .endScan 0x30368c5d134513688),
(131, .endScan 0x30368c5d1a4513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_304_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [304]) t_a584_321_304 = true := by
  simp only [t_a584_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_296 : Tree := .layer 0x4104c2065c06a68c63513688 0x1da25148c42e9e2558850c28796543210ba9786543210c3cb2a19085d4bc32a1908551da60c482e269cd158482a8ed3062417134e68ac421 [(176, .endScan 0xeca81ac31a95b4428d81ba88635136880bb504632c6a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10870a2e22e323513688),
(161, .endScan 0xbb59a90635136880d6e83504c6a26d10026c8ea458d4ada2035ba0b8131a89b442e0689b0a63513688),
(148, .endScan 0x12814ec2999a89b4405da91a886351368843b2a5489905bd4c2190b287502cd05c4b513688),
(146, .endScan 0x12e031a3435a89b44003b2bac06352b68843b2a5489905bd4c218932865c0634632b513688),
(145, .endScan 0x170d2ea418d44da202ed28d4131a89b442dc0684694b513688),
(140, .endScan 0x2eca8c6885a91b4406a34b7084b513688),
(138, .endScan 0x2e1a5c6885a89b4420d751a830b513688),
(137, .endScan 0x289ae206b0b513688),
(133, .endScan 0x25c053b0b0b513688),
(131, .endScan 0x25c06a68c63513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_296_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [296]) t_a584_321_296 = true := by
  simp only [t_a584_321_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_276 : Tree := .layer 0x41054206ea04d44789513688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(176, .endScan 0xf00aec2c30a95b442e0352c696151368851b0a70b1c2a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10868d85383b21513688),
(168, .endScan 0xd40b341716544da202e135d418ca89b4435025c2e3195136883b2a44d09905bc54a1892b07502cd05c59513688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186ea06a23c61513688),
(161, .endScan 0x4d40b85d0b2a26d101aea46a217144da2135029174cca89b4426a05c45d19513688),
(146, .endScan 0x185c21a1e94a89b4433a05d0636151368843b2a5489905bd4c218932873a05d05c61513688),
(145, .endScan 0x146d2e7418544da2186a868c136295b442ea04d43c61513688),
(140, .endScan 0x35d487a886289b4406ba90f510c513688),
(138, .endScan 0x2e166d5884a89b4426a05c2bd09513688),
(137, .endScan 0x35a04b84c59513688),
(133, .endScan 0x5b8685e161513688),
(131, .endScan 0x2ea04d44789513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_276_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [276]) t_a584_321_276 = true := by
  simp only [t_a584_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_274 : Tree := .layer 0x4104c206bb80c60c6c513688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(176, .endScan 0x18635015cd0a95b441ea06b468615136883176a3032c2a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10858bb5185321513688),
(168, .endScan 0x97018d18c7544da212e02ec2c2ca89b442dc06234a5c5136883b2a44d09905bc54a190ab065c0634631d513688),
(162, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186bb80d81961513688),
(161, .endScan 0x6185aae20b8a46d10946b80d616544da219d02e17132289b4405b80c4e95c513688),
(148, .endScan 0x13502915e87289b4435a04c262cd51368843b2a5489905bd4c2190b2873a05d05c4c513688),
(145, .endScan 0xc28dac641b144da2140da5ce830a89b442bb80c4694c513688),
(140, .endScan 0x105c2ed5884a89b44251ae0c6b09513688),
(138, .endScan 0x35c3566886289b4430c2d4ee20c523688),
(137, .endScan 0x2bb80c60374513688),
(133, .endScan 0x23b80d68d09513688),
(131, .endScan 0x2bb80c60c6c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_274_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [274]) t_a584_321_274 = true := by
  simp only [t_a584_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_268 : Tree := .layer 0xa108820851ae81dd09513688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0xd805aba21854ada2170a0e784b0a89b44351a902e8e151368843b2a5498905bd4c21ab09070ba90c5d21513688),
(168, .endScan 0x351a5b842ca89b4406a34b703195136880d469688732a26d1075486a93120b798a3456120baa435498905bcc51a2b10846a34b70859513688),
(162, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186e1ac00bb91523688),
(161, .endScan 0x5d409a0c6b2a26d10946b80d616544da2035d28d418ca89b44051ae82e859513688),
(148, .endScan 0x2eb30d5830a89b4406ba51702e151368843b2a5489905bd4c2190b2846ba90f5121513688),
(146, .endScan 0x146b36ac42544da2170d5012e64a91b44251ae0c6b09513688),
(145, .endScan 0x175026631b0a89b44051ae81e869513688),
(138, .endScan 0x19e01417194a95b442ea04ce0c69513688),
(137, .endScan 0x2e1aa801b99523688),
(133, .endScan 0x51ae81dc61513688),
(131, .endScan 0x51ae81dd09513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_268_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [268]) t_a584_321_268 = true := by
  simp only [t_a584_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_266 : Tree := .layer 0x410542065b80d58c61513688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0xb48c80ce5854cda21ae185a1c30a89b4435c350298e151368843b2a5498905bd4c21ab10870d750e8321513688),
(168, .endScan 0x105d70b818ca89b4420d751a885951368841aea3032b2a26d1075486a93120b798a3456120baa435498905bcc51a2b10860d751a8319513688),
(162, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186eb00c0bd61513688),
(161, .endScan 0x5c25188d2b2a26d101ae1a9b046544da213502e1742ca89b4425b80d46319513688),
(148, .endScan 0x82ed46ac42544da217502613564a89b4426a05c2bd09513688),
(146, .endScan 0x1851b595830a89b4406d455710e152368843b2a5489905bd4c218932870c2d4ee221523688),
(145, .endScan 0x140d747a0a4a89b4406b00b9dd09513688),
(140, .endScan 0x118d7017194a89b440612cd4bc29513688),
(137, .endScan 0x2eb00981d59513688),
(133, .endScan 0x2bb80d20d49513688),
(131, .endScan 0x2ec45406761523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_266_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [266]) t_a584_321_266 = true := by
  simp only [t_a584_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_176 : Tree := .layer 0x30368c5d1a4513688 0x1d95260c482dea610d58482eca93062416f53086ac421 [(137, .endScan 0x30368c68d1c513688),
(133, .endScan 0x1ea06368d0c513688),
(131, .endScan 0x183aac30b0c52b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_176_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [176]) t_a584_321_176 = true := by
  simp only [t_a584_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_168 : Tree := .layer 0x25c06a68c63513688 0x0 [(148, .endScan 0x3aa534c18905bcd41a2b1087502cd05c4b513688),
(146, .endScan 0x3aa534c18905bcd41a2b09065c0634632b513688),
(145, .endScan 0x2dc0684694b513688),
(133, .endScan 0x25c053b0b0b513688),
(131, .endScan 0x25c06a68c63513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_168_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [168]) t_a584_321_168 = true := by
  simp only [t_a584_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_162 : Tree := .layer 0x6a40d6c78c513688 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_162_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [162]) t_a584_321_162 = true := by
  simp only [t_a584_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_161 : Tree := .layer 0x25b80d48c63513688 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2866a05c45d0b513688),
(146, .endScan 0x43b2a5489905bd4c218932845b80c4e963513688),
(140, .endScan 0x51ae82e84b513688),
(138, .endScan 0x25b80d4630b513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_161_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [161]) t_a584_321_161 = true := by
  simp only [t_a584_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_148 : Tree := .layer 0x2ea04d44789513688 0xeca93026416f5308642ca1 [(137, .endScan 0x35a04b84c59513688),
(131, .endScan 0x26a05c58ba1513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_148_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [148]) t_a584_321_148 = true := by
  simp only [t_a584_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_146 : Tree := .layer 0x2bb80c60c6c513688 0xeca93026416f5308624ca1 [(137, .endScan 0x2bb80c60374513688),
(133, .endScan 0x2bb80c60d4c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_146_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [146]) t_a584_321_146 = true := by
  simp only [t_a584_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_145 : Tree := .layer 0x6b00b8bba1513688 0x0 [(140, .endScan 0x6d44d6b04c513688),
(138, .endScan 0x61ae56b20c523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_145_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [145]) t_a584_321_145 = true := by
  simp only [t_a584_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_140 : Tree := .layer 0x51ae81dd09513688 0x0 [(131, .endScan 0x28b02d59c21533688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_140_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [140]) t_a584_321_140 = true := by
  simp only [t_a584_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_138 : Tree := .layer 0x25b80d58c61513688 0x0 [(133, .endScan 0x28075d1ea21513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_138_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [138]) t_a584_321_138 = true := by
  simp only [t_a584_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_137 : Tree := .layer 0x2eb009883ab513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_137_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [137]) t_a584_321_137 = true := by
  simp only [t_a584_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_133 : Tree := .layer 0x23b80c6d1a1513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_133_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [133]) t_a584_321_133 = true := by
  simp only [t_a584_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321_131 : Tree := .layer 0x25b80d4b18c513688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_131_ok : valid 1 (((base ++ [584]) ++ [321]) ++ [131]) t_a584_321_131 = true := by
  simp only [t_a584_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_321 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210833c2291885d44bab10a184 [(304, t_a584_321_304), (296, t_a584_321_296), (276, t_a584_321_276), (274, t_a584_321_274), (268, t_a584_321_268), (266, t_a584_321_266), (176, t_a584_321_176), (168, t_a584_321_168), (162, t_a584_321_162), (161, t_a584_321_161), (148, t_a584_321_148), (146, t_a584_321_146), (145, t_a584_321_145), (140, t_a584_321_140), (138, t_a584_321_138), (137, t_a584_321_137), (133, t_a584_321_133), (131, t_a584_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_321_ok : valid 2 ((base ++ [584]) ++ [321]) t_a584_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_321_304_ok, t_a584_321_296_ok, t_a584_321_276_ok, t_a584_321_274_ok, t_a584_321_268_ok, t_a584_321_266_ok, t_a584_321_176_ok, t_a584_321_168_ok, t_a584_321_162_ok, t_a584_321_161_ok, t_a584_321_148_ok, t_a584_321_146_ok, t_a584_321_145_ok, t_a584_321_140_ok, t_a584_321_138_ok, t_a584_321_137_ok, t_a584_321_133_ok, t_a584_321_131_ok, Bool.and_self]

private def t_a584_304_265 : Tree := .layer 0x81048206dc103b3129913688 0x10cf28a462174f12ac4286143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x35a0ed444cc89b4406b41da85199136885c053b08ab3226d1054876a93120b798a3456120aa43b5498905bcc51a2b10846b41da8899913688),
(161, .endScan 0x36a10344d5991368861952289ab3226d10da842d1316644da21465a8c2c2cc89b4430d75228899913688),
(148, .endScan 0x28d8537088b91368843b2a5489905bd4c2190b2868d8537088b913688),
(146, .endScan 0x18bb517050991368843b2a5489905bd4c218932870a70aa8d0b913688),
(145, .endScan 0x171586a252e44da21b0429166a5c89b4430a55c28d0b913688),
(140, .endScan 0x1a8d4842e85c89b44351a9085d0b913688),
(138, .endScan 0x186ba8a0a85c89b4436a1514630b913688),
(133, .endScan 0x2dc103b3161913688),
(131, .endScan 0x2dc103b3129913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_265_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [265]) t_a584_304_265 = true := by
  simp only [t_a584_304_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_261 : Tree := .layer 0x4104c205ea063551a1913688 0x10cf28a462174f12ac4286143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x28d81ab511991368851b035612b3226d10a36156a216644da2036a42c2cacc89b4428d81ab5119913688),
(161, .endScan 0x30d750a885991368861b505512b3226d10d70c0a1656644da21b0a3142cacc89b4430d75055119913688),
(148, .endScan 0xf018d54694c89b44361462a88e991368843b2a5489905bd4c2190b285e031aa8d29913688),
(146, .endScan 0x35c30aa88c991368843b2a5489905bd4c21893285ea06aa8d09913688),
(145, .endScan 0xc35546621a644da2168431cc4d4c89b4406155386729913688),
(140, .endScan 0x305711ab94c89b44060ae235729913688),
(138, .endScan 0x35c10ba8709913688),
(137, .endScan 0x35c30a55119913688),
(131, .endScan 0x1ea063551a1913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_261_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [261]) t_a584_304_261 = true := by
  simp only [t_a584_304_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_259 : Tree := .layer 0x8104420683b0a6bc22913688 0x10cf28a462174f12ac4286143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x176a4518c6a44da202ea31d442d489b441521daa4c482de628d15848235c0ea44ad489b4405da914631a913688),
(161, .endScan 0x36145d4885a913688617036e10b5226d10c35d450616a44da202e1a9c2c2d489b44283b0a6e11a913688),
(148, .endScan 0x35086ba88c991368843b2a5489905bd4c2190b2868d8537070a913688),
(146, .endScan 0x186ba8ac185489b4405c46ba88ca91368843b2a5489905bd4c218932870d7515830a913688),
(145, .endScan 0x14ed40ce1aa44da20f01a9a34a5489b442ea2e043d0a913688),
(140, .endScan 0x351a901eb0a913688),
(138, .endScan 0x1751700ce85489b442ea2e019d0a913688),
(137, .endScan 0x2ea28383d0a913688),
(133, .endScan 0x283b0a6bc22913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_259_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [259]) t_a584_304_259 = true := by
  simp only [t_a584_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_168 : Tree := .layer 0x0 0x0 [(148, .endScan 0x14a8ed3062416f31468ac421),
(146, .endScan 0x14a8ed3062416f31468ac241),
(145, .endScan 0x5d463a888b913688),
(133, .endScan 0x2e029d852a3913688),
(131, .endScan 0x2e029d85313913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_168_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [168]) t_a584_304_168 = true := by
  simp only [t_a584_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_161 : Tree := .layer 0x283b0a6e113913688 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2875185285d0b913688),
(146, .endScan 0x43b2a5489905bd4c218932870a75085d0b913688),
(140, .endScan 0x35181aa8d0b913688),
(138, .endScan 0x30d70b4888b913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_161_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [161]) t_a584_304_161 = true := by
  simp only [t_a584_304_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_148 : Tree := .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x35086ba8859913688),
(131, .endScan 0x28d85370711913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_148_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [148]) t_a584_304_148 = true := by
  simp only [t_a584_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_146 : Tree := .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x35c30aa8319913688),
(133, .endScan 0x18bb51702a1913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_146_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [146]) t_a584_304_146 = true := by
  simp only [t_a584_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_145 : Tree := .layer 0x36a15068731913688 0x0 [(140, .endScan 0x360853589a9913688),
(138, .endScan 0x6a5615e129913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_145_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [145]) t_a584_304_145 = true := by
  simp only [t_a584_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x351a901eb11913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_140_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [140]) t_a584_304_140 = true := by
  simp only [t_a584_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x35c35019aa1913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_138_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [138]) t_a584_304_138 = true := by
  simp only [t_a584_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_137 : Tree := .layer 0x2dc103b3129913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_137_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [137]) t_a584_304_137 = true := by
  simp only [t_a584_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_133 : Tree := .layer 0x283b0a6bc14913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_133_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [133]) t_a584_304_133 = true := by
  simp only [t_a584_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304_131 : Tree := .layer 0x283b0a6bc22913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_131_ok : valid 1 (((base ++ [584]) ++ [304]) ++ [131]) t_a584_304_131 = true := by
  simp only [t_a584_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_304 : Tree := .layer 0x0 0x19e1148c42e9e2558850c2786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84219521cc482e2a5d0d58482ca90e62417152e86ac421 [(265, t_a584_304_265), (261, t_a584_304_261), (259, t_a584_304_259), (168, t_a584_304_168), (161, t_a584_304_161), (148, t_a584_304_148), (146, t_a584_304_146), (145, t_a584_304_145), (140, t_a584_304_140), (138, t_a584_304_138), (137, t_a584_304_137), (133, t_a584_304_133), (131, t_a584_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_304_ok : valid 2 ((base ++ [584]) ++ [304]) t_a584_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_304_265_ok, t_a584_304_261_ok, t_a584_304_259_ok, t_a584_304_168_ok, t_a584_304_161_ok, t_a584_304_148_ok, t_a584_304_146_ok, t_a584_304_145_ok, t_a584_304_140_ok, t_a584_304_138_ok, t_a584_304_137_ok, t_a584_304_133_ok, t_a584_304_131_ok, Bool.and_self]

private def t_a584_296_276 : Tree := .layer 0x0 0x9546873120b89a73456210caa34398905c4d39a2b1086551a1cc482e269cd1588432a8d0e62417134e68ac4219546873120b89a73456210a19e5148c42e9e2558850c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432a8d0e62417134e68ac421 [(161, .endScan 0x134a8d0e62417134e68ac4219a546873120b89a73456210cd2a34398905c4d39a2b10868d84ab0a61713688),
(133, .endScan 0x28d660b0a61713688),
(131, .endScan 0x28d660b0b09713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_276_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [276]) t_a584_296_276 = true := by
  simp only [t_a584_296_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_274 : Tree := .layer 0x0 0x2551a1cc482e269cd1584829546873120b89a73456120caa34398905c4d39a2b0906551a1cc482e269cd1584832a8d0e62417134e68ac2419546873120b89a73456120a19e5148c42e9e2558850c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8432a8d0e62417134e68ac241 [(161, .endScan 0x134a8d0e62417134e68ac2419a546873120b89a73456120cd2a34398905c4d39a2b0906e828c352a1713688),
(133, .endScan 0x20d6e085d09713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_274_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [274]) t_a584_296_274 = true := by
  simp only [t_a584_296_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_273 : Tree := .layer 0x4104c2070bac210a74713688 0x10cf28a462174f12ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xd6e9814657136880d4695084dce26d10d60c08b9585c4da20311a5b82b0b89b4405986a750a1713688),
(148, .endScan 0x181b0654636389b4436081a2ac6c72368843b2a5489905bd4c2190b2870d610853ac713688),
(146, .endScan 0x144d7040ca7389b44023b417046c72b68843b2a5489905bd4c218932860d6e08630d713688),
(140, .endScan 0x146c25b8444b89b4406a34aa884e713688),
(138, .endScan 0x106b70d4284b89b4428d7417028c713688),
(137, .endScan 0x30374a28c8c713688),
(133, .endScan 0x30bac210b8c713688),
(131, .endScan 0x283ae810b0e713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_273_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [273]) t_a584_296_273 = true := by
  simp only [t_a584_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_261 : Tree := .layer 0x4104c20683acc1614c713688 0x10cf28a462174f12ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x28d741604717136880d4695604d8e26d101661aea1185c4da2186a21c2ab0b89b44351858750a1713688),
(148, .endScan 0x141ba05063ab89b4428d711a046571368843b2a5489905bd4c2190b2868d660b0a4c713688),
(146, .endScan 0x283ae1a046571368843b2a5489905bd4c218932860d6e085d09713688),
(145, .endScan 0xd8512aa3185c4da2185a86d4131391b4430bac210ba1713688),
(140, .endScan 0x146c25b8846389b4406a34aae04c713688),
(138, .endScan 0x28d74174089713688),
(137, .endScan 0x20d6e23508c713688),
(131, .endScan 0x283acc1614c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_261_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [261]) t_a584_296_261 = true := by
  simp only [t_a584_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_259 : Tree := .layer 0x4104c20683acc16161713688 0x10cf28a462174f12ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0xd6e9a82627136880d4695610d2e26d10c25d4518989c4da202e1a5d4831389b44289a8c70a62713688),
(148, .endScan 0x5c31ba506271368843b2a5489905bd4c2190b2868d660b0b09713688),
(146, .endScan 0x146370506b0b89b44283b0b7086271368843b2a5489905bd4c2189328683ae086b21713688),
(145, .endScan 0xd4612ea0989c4da2146585c8530b91b44283ae810b31713688),
(140, .endScan 0x6a34aae109713688),
(138, .endScan 0x106b70d4885389b4428d7417404a713688),
(137, .endScan 0x20d6e23510a713688),
(133, .endScan 0x283acc16161713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_259_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [259]) t_a584_296_259 = true := by
  simp only [t_a584_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_161 : Tree := .layer 0x289a8c70a54713688 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2845c34ba908c713688),
(146, .endScan 0x43b2a5489905bd4c21893286e806b4628c713688),
(140, .endScan 0x6a34ab084d713688),
(138, .endScan 0xd6e9a828c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_161_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [161]) t_a584_296_161 = true := by
  simp only [t_a584_296_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_148 : Tree := .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x5c31ba508c713688),
(131, .endScan 0x283740a0d4e713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_148_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [148]) t_a584_296_148 = true := by
  simp only [t_a584_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_146 : Tree := .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x283ae1a0a8c713688),
(133, .endScan 0x289ae086329713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_146_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [146]) t_a584_296_146 = true := by
  simp only [t_a584_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_145 : Tree := .layer 0x30bac210a74713688 0x0 [(140, .endScan 0x28cb0b90a4c723688),
(138, .endScan 0x36144aa838c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_145_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [145]) t_a584_296_145 = true := by
  simp only [t_a584_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_140 : Tree := .layer 0x0 0x0 [(131, .endScan 0x28d84b71111713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_140_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [140]) t_a584_296_140 = true := by
  simp only [t_a584_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_138 : Tree := .layer 0x0 0x0 [(133, .endScan 0x20d6e1a90a1713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_138_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [138]) t_a584_296_138 = true := by
  simp only [t_a584_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_137 : Tree := .layer 0x20d6e235111713688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_137_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [137]) t_a584_296_137 = true := by
  simp only [t_a584_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_133 : Tree := .layer 0x283acc1614c713688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_133_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [133]) t_a584_296_133 = true := by
  simp only [t_a584_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296_131 : Tree := .layer 0x283acc16161713688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_131_ok : valid 1 (((base ++ [584]) ++ [296]) ++ [131]) t_a584_296_131 = true := by
  simp only [t_a584_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_296 : Tree := .layer 0x0 0x19e1148c42e9e2558850c2f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, t_a584_296_276), (274, t_a584_296_274), (273, t_a584_296_273), (261, t_a584_296_261), (259, t_a584_296_259), (161, t_a584_296_161), (148, t_a584_296_148), (146, t_a584_296_146), (145, t_a584_296_145), (140, t_a584_296_140), (138, t_a584_296_138), (137, t_a584_296_137), (133, t_a584_296_133), (131, t_a584_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_296_ok : valid 2 ((base ++ [584]) ++ [296]) t_a584_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_296_276_ok, t_a584_296_274_ok, t_a584_296_273_ok, t_a584_296_261_ok, t_a584_296_259_ok, t_a584_296_161_ok, t_a584_296_148_ok, t_a584_296_146_ok, t_a584_296_145_ok, t_a584_296_140_ok, t_a584_296_138_ok, t_a584_296_137_ok, t_a584_296_133_ok, t_a584_296_131_ok, Bool.and_self]

private def t_a584_290 : Tree := .layer 0x0 0x433a291885d44bab10a18619d148c42ea25d58850c2433a291885d44bab10a184433a291885d44bab10a185e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a46217512eac42861867452310ba8975621430c33a291885d44bab10a18619d148c42ea25d58850c30ce8a46217512eac42861 [(148, .layer 0x0 0x4c33a291885d44bab10a184eca93026416f5308642ca1 [(137, .endScan 0x616e2acc19913688)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x35c0d084b99913688),
(133, .endScan 0x3014dd98aa1913688)]),
(145, .layer 0x612dc55781913688 0x112ce8a46217512eac42861 [(138, .endScan 0x2ea4601dc8c913688)]),
(138, .layer 0x0 0x130ce8a46217512eac42861 []),
(137, .layer 0x612dc55383913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_290_ok : valid 2 ((base ++ [584]) ++ [290]) t_a584_290 = true := by
  simp only [t_a584_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_276 : Tree := .layer 0x8108820851acc14749d13688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(146, .endScan 0x28d7058ca6389b442506e08598e71368843b2a5489905bd4c2189328451ae0b1b0c713688),
(145, .endScan 0xb85d0519185c4da202eb8858436389b44051acc13a61d13688),
(140, .endScan 0x18512ec6846389b4430a25d8d08c713688),
(138, .endScan 0x1ae14441ea4c89b4435c28883b89913688),
(137, .endScan 0x51acc14a59d13688),
(133, .endScan 0x51acc14669d13688),
(131, .endScan 0x2b06e810d4e913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_276_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [276]) t_a584_289_276 = true := by
  simp only [t_a584_289_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_274 : Tree := .layer 0x210882085135c16361713688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(148, .endScan 0x118b7043198d89b44051ae0b586171368843b2a5489905bd4c2190b28451ae0b1b21713688),
(145, .endScan 0x169c36111b1c4da21ae1601aa30b89b4405135c11b31713688),
(140, .endScan 0x2e97019d44c89b4405d2e033a89913688),
(138, .endScan 0x2ac2ec58a6291b443554600bd4c523688),
(137, .endScan 0x5135c16b09713688),
(133, .endScan 0x5135c16329713688),
(131, .endScan 0x5135c16361713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_274_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [274]) t_a584_289_274 = true := by
  simp only [t_a584_289_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_268 : Tree := .layer 0xa10482045b96835609913688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x185d0557030b89b4430aa8da82e191368843b2a5489905bd4c2190b2846ba90b5121713688),
(146, .endScan 0x174b80cd52644da202dcb0d4170c89b4405b961ab061913688),
(145, .endScan 0x198b84a32a4c89b4405b96833069913688),
(138, .endScan 0x176086b0154b91b4403d468b0869b13688),
(137, .endScan 0x5b96835059913688),
(133, .endScan 0x5d16a06669913688),
(131, .endScan 0x5b96835609913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_268_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [268]) t_a584_289_268 = true := by
  simp only [t_a584_289_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_266 : Tree := .layer 0x410442075c45110771913688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0xd70a220ee2644da21ae14442e64c89b4435c28883b89913688),
(146, .endScan 0x2dc3255830e91b4405b864a90e1d2368843b2a5489905bd4c218932845b864ab221d23688),
(145, .endScan 0x170da0a22a4b89b4435d02143b89913688),
(140, .endScan 0x170da0b0154b89b440612cda82a9713688),
(137, .endScan 0x35c45110b99913688),
(133, .endScan 0x35c451107a9913688),
(131, .endScan 0x35c45110771913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_266_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [266]) t_a584_289_266 = true := by
  simp only [t_a584_289_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_148 : Tree := .layer 0x51acc14749d13688 0xeca93026416f5308642ca1 [(137, .endScan 0x51acc14a59d13688),
(131, .endScan 0x506e815d0e713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_148_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [148]) t_a584_289_148 = true := by
  simp only [t_a584_289_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_146 : Tree := .layer 0x5135c16361713688 0xeca93026416f5308624ca1 [(137, .endScan 0x2518dc10b31713688),
(133, .endScan 0x5135c16329713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_146_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [146]) t_a584_289_146 = true := by
  simp only [t_a584_289_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_145 : Tree := .layer 0x507598274cd13688 0x0 [(140, .endScan 0x5b96a3304c523688),
(138, .endScan 0x2e06e828c8c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_145_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [145]) t_a584_289_145 = true := by
  simp only [t_a584_289_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_140 : Tree := .layer 0x5b96835609913688 0x0 [(131, .endScan 0x5d2e206751913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_140_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [140]) t_a584_289_140 = true := by
  simp only [t_a584_289_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_138 : Tree := .layer 0x35c45110771913688 0x0 [(133, .endScan 0x5c45d066a9913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_138_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [138]) t_a584_289_138 = true := by
  simp only [t_a584_289_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_137 : Tree := .layer 0x507598294bd13688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_137_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [137]) t_a584_289_137 = true := by
  simp only [t_a584_289_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_133 : Tree := .layer 0x50759828cdd13688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_133_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [133]) t_a584_289_133 = true := by
  simp only [t_a584_289_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289_131 : Tree := .layer 0x2b18dd021a9913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_131_ok : valid 1 (((base ++ [584]) ++ [289]) ++ [131]) t_a584_289_131 = true := by
  simp only [t_a584_289_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, t_a584_289_276), (274, t_a584_289_274), (268, t_a584_289_268), (266, t_a584_289_266), (148, t_a584_289_148), (146, t_a584_289_146), (145, t_a584_289_145), (140, t_a584_289_140), (138, t_a584_289_138), (137, t_a584_289_137), (133, t_a584_289_133), (131, t_a584_289_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_289_ok : valid 2 ((base ++ [584]) ++ [289]) t_a584_289 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_289_276_ok, t_a584_289_274_ok, t_a584_289_268_ok, t_a584_289_266_ok, t_a584_289_148_ok, t_a584_289_146_ok, t_a584_289_145_ok, t_a584_289_140_ok, t_a584_289_138_ok, t_a584_289_137_ok, t_a584_289_133_ok, t_a584_289_131_ok, Bool.and_self]

private def t_a584_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8642ca1 [(265, .layer 0x8108820851acc1694b313688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x2b1ae08694991368843b2a5489905bd4c21893286b1ae086b09913688),
(145, .endScan 0xa2e5864298cc8da2028a8ed1035c99b44051acc16a63313688),
(140, .endScan 0x35135d4845c89b4406ba50ae04b913688),
(138, .endScan 0x12d035c0a85e89b4435a34084d4b313688),
(133, .endScan 0x51acc1686b313688),
(131, .endScan 0x2b1ae810d0d313688)]),
(259, .layer 0xa1088208506e813ba1d13688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x1a8346503d0d89b4435068ca0ce1b1368843b2a5489905bd4c218932875068ca07a1b13688),
(145, .endScan 0xa35135cc188c4da2035d4811e35489b440506e813d29d13688),
(140, .endScan 0x30ba0a9dc09913688),
(138, .endScan 0x12d035c0b85689b4435a3408478d313688),
(137, .endScan 0x506e813b31d13688),
(133, .endScan 0x506e813ba1d13688)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x2b1ae086329913688),
(133, .endScan 0x2b1ae086329913688)]),
(145, .layer 0x51acc1674c313688 0x0 [(140, .endScan 0x5d7109e10d913688),
(138, .endScan 0x2ea3401dc8c313688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x6ba909ea21913688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x25a06b816a1d13688)]),
(137, .layer 0x51acc1694b313688 0x0 []),
(133, .layer 0x51acc168cd313688 0x0 []),
(131, .layer 0x2b1ae810d61313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_276_ok : valid 2 ((base ++ [584]) ++ [276]) t_a584_276 = true := by
  simp only [t_a584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8624ca1 [(265, .layer 0x4104c206b135c10c65313688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x169c36811ae44da202dcb0c8531991b44231adc1032e313688),
(140, .endScan 0x1ae160425c5989b4435c2c084b8b313688),
(138, .endScan 0x2dc3218d45c91b4405b864b520b923688),
(133, .endScan 0x2b135c10d0d313688),
(131, .endScan 0x2b135c10c65313688)]),
(261, .layer 0x41044206518dc131a5313688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x1b11508f1aa4ada2140d95b9831191b442b135c10335313688),
(140, .endScan 0x1ae160423c6989b4435c2c08478d313688),
(138, .endScan 0x5b864b5609923688),
(137, .endScan 0x2518dc13135313688),
(131, .endScan 0x2518dc131a5313688)]),
(145, .layer 0x231adc10c65313688 0x0 [(140, .endScan 0x35c2c01ea8c313688),
(138, .endScan 0x6a46aa3c0d913688)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x35c2c084771313688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x5b86431751923688)]),
(137, .layer 0x231adc10a66313688 0x0 []),
(133, .layer 0x231adc10ba1313688 0x0 []),
(131, .layer 0x231adc10b8c313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_274_ok : valid 2 ((base ++ [584]) ++ [274]) t_a584_274 = true := by
  simp only [t_a584_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x810542045b96a32609923688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x140d91b9854c91b442b196190a69923688),
(137, .endScan 0x5b96a32059923688),
(133, .endScan 0x5b96203d51923688),
(131, .endScan 0x5b96a32609923688)]),
(266, .layer 0xa1044206ea46803b91913688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x170da0ac154c89b442e1b41582a9913688),
(137, .endScan 0x28a72c32159923688),
(133, .endScan 0x2ec458107a9913688),
(131, .endScan 0x35d45803c51913688)]),
(140, .layer 0x35c2c210771913688 0x0 [(131, .endScan 0x35c2c210771913688)]),
(138, .layer 0x5b86956641913688 0x0 [(133, .endScan 0x25b80d706a1313688)]),
(137, .layer 0x5075982d4b913688 0x0 []),
(133, .layer 0x5075982ccd913688 0x0 []),
(131, .layer 0x518dd027a1b13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_273_ok : valid 2 ((base ++ [584]) ++ [273]) t_a584_273 = true := by
  simp only [t_a584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x410442075c2c2108ee313688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x186a21ac695189b4430d4435cc2a313688),
(137, .endScan 0x35c2c21095e313688),
(133, .endScan 0x35c2c2108ee313688)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2ec10d5c055323688)]),
(137, .layer 0x35c2c210973313688 0x0 []),
(133, .layer 0x35c2c2108f5313688 0x0 []),
(131, .layer 0x35c2c2108ee313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_268_ok : valid 2 ((base ++ [584]) ++ [268]) t_a584_268 = true := by
  simp only [t_a584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x810542065b80d702d4313688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x25b80d7029c313688),
(131, .endScan 0x25b80d702d4313688)]),
(137, .layer 0x5b86956843313688 0x0 []),
(133, .layer 0x5b869568c1313688 0x0 []),
(131, .layer 0x5b869468ca313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_266_ok : valid 2 ((base ++ [584]) ++ [266]) t_a584_266 = true := by
  simp only [t_a584_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x5075982d0d713688 0x0 []),
(131, .layer 0x2b075d021a1b13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_265_ok : valid 2 ((base ++ [584]) ++ [265]) t_a584_265 = true := by
  simp only [t_a584_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2b075d021a9913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_261_ok : valid 2 ((base ++ [584]) ++ [261]) t_a584_261 = true := by
  simp only [t_a584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_259_ok : valid 2 ((base ++ [584]) ++ [259]) t_a584_259 = true := by
  simp only [t_a584_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a584 : Tree := .layer 0x0 0xa8ec64217350eca68421 [(546, t_a584_546), (545, t_a584_545), (532, t_a584_532), (530, t_a584_530), (529, t_a584_529), (517, t_a584_517), (515, t_a584_515), (324, t_a584_324), (322, t_a584_322), (321, t_a584_321), (304, t_a584_304), (296, t_a584_296), (290, t_a584_290), (289, t_a584_289), (276, t_a584_276), (274, t_a584_274), (273, t_a584_273), (268, t_a584_268), (266, t_a584_266), (265, t_a584_265), (261, t_a584_261), (259, t_a584_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a584_ok : valid 3 (base ++ [584]) t_a584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a584_546_ok, t_a584_545_ok, t_a584_532_ok, t_a584_530_ok, t_a584_529_ok, t_a584_517_ok, t_a584_515_ok, t_a584_324_ok, t_a584_322_ok, t_a584_321_ok, t_a584_304_ok, t_a584_296_ok, t_a584_290_ok, t_a584_289_ok, t_a584_276_ok, t_a584_274_ok, t_a584_273_ok, t_a584_268_ok, t_a584_266_ok, t_a584_265_ok, t_a584_261_ok, t_a584_259_ok, Bool.and_self]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x32291885d4c3ab10a1859148c42ea61d58850c232291885d4c3ab10a18432291885d4c3ab10a1859148c42ea61d58850c2c8a46217530eac428616452310ba9875621430832291885d4c3ab10a184 = some (0, [1034, 1033, 584, 580, 578, 577, 532, 530, 529, 522, 521]) :=
  by decide +kernel

private theorem all_first (a : Nat) (ha : a ∈ [1034, 1033, 584, 580, 578, 577, 532, 530, 529, 522, 521]) (hge : 584 ≤ a) (hcond : a < 1033) :
    ∃ t, valid 3 (base ++ [a]) t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact ⟨_, t_a584_ok⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem finish : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro tail hs hm ⟨⟨hout, h2, h4, h5⟩, hcond⟩
  obtain ⟨ts, heq, ht⟩ := prefix_data hs hm hout h2 h4
  have hs' : Shape (base ++ ts) := heq ▸ hs
  have hm' : Maximal (base ++ ts) := heq ▸ hm
  have hlo := Shape.lo hs'
  have hhi := Shape.hi hs'
  simp only [base, List.length_append, List.length_cons, List.length_nil] at hlo hhi
  rcases ts with _ | ⟨a, bs⟩ <;> try simp at hlo
  have ha5 : 584 ≤ a := by
    have hget : ([3968,2144] ++ tail).getD 6 0 = tail.getD 4 0 := rfl
    rw [← hget, heq] at h5
    exact h5
  have hac : a < 1033 := by
    have hget : ([3968,2144] ++ tail).getD 6 0 = tail.getD 4 0 := rfl
    rw [← hget, heq] at hcond
    exact hcond
  have haq : a ∈ candidates base :=
    candidate_mem hs' hm' rfl (List.Subset.refl _) (ht a (by simp)) (by decide)
  have har := frontier_mem haq hm' top_frontier
  obtain ⟨t, hv⟩ := all_first a har ha5 hac
  have e₁ : base ++ a :: bs = (base ++ [a]) ++ bs := by simp
  have hs₁ : Shape ((base ++ [a]) ++ bs) := e₁ ▸ hs'
  have hm₁ : Maximal ((base ++ [a]) ++ bs) := e₁ ▸ hm'
  have hcert := valid_sound hs₁ hm₁ rfl
    (fun x hx => List.mem_append_left _ hx)
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht a (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968,2144] ++ tail).tail
  rw [heq, e₁]
  exact hcert

end E19InsideH3_2

open E19InsideH3_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := finish
