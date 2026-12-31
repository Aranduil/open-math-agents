import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH3_1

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

private def t_a1034_584_546 : Tree := .layer 0x0 0x9786452310ba9875621430cbc32291885d4c3ab10a18661c4c95182ae61cc5189432f0c8a46217530eac428614c38992a3055cc398a312852f0c8a46217530eac428619786452310ba9875621430cbc32291885d4c3ab10a1844bc32291885d4c3ab10a184 [(532, .endScan 0xa6549873210b9a876534120d4bc32291885d4c3ab10a186995261cc842e6a1d94d04834ca930e64217350eca68241a65413287909ba874236150d4c38992a3055cc398a31286a5e19148c42ea61d58850c34ca930e64217350eca68241a9786452310ba9875621430e082210236a2dcc445431b442995261cc842e6a1d94d0482),
(529, .endScan 0x2a61c4c95182ae61cc518943820a840eba8a03d1150c6d10a9871325460ab9873146250d4c38992a3055cc398a31286a61c4c95182ae61cc518943820a840eb8501e52950c6d10a1058206ec28d428ca86368854c38992a3055cc398a312868414081d8512b0b52a18da218209840e78514652950c6d10c105020461acd5a14a863688508241022dc35cc445431b4420881104c104c2073c28b4650a863688),
(324, .endScan 0x5035c3176250c6d10c2ea058f14a18da2170a3507469431b44140d70cec29431b440b851a91a34a18da200b70d8b12a50c6d101084410340d70c5d89431b4428412081b851a83a34a18da204211040d035c33b0a50c6d105082410370a3523469431b4410f52642ca815712ec8a4621),
(322, .endScan 0x2a5e048d1582ae61c4c9518352f02468ac15730e264a8c1a9781234560ab9871325460cd438992a3055cbc18a312870c2c4f116a86368854bc091a2b055cc38992a30436a3294875431b44134f0c8a4621752f0ac42861b86a1c072aa18da21350eca86421752f0ca86421a9781234560ab9871325460d4bc091a2b055cc38992a3066a1c4c95182ae61cc518943820a0408c359ab40d50c6d104082c10236a3294875431b44134f0c8a46217530eac42861),
(321, .endScan 0x17622819d89431b442eb808c5c528636886b88a04b9a50c6d109a871325460ab97831462508d7016b3a250c6d109a781234560ab97813254608da8b7310a50c6d10bb0a3406b4a18da2134f0c8a4621752f0ac428619a786452310ba9785621430cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350e264a8c15730e628c4a19a781234560ab9871325460e082210236a2dcc429431b44269e19148c42ea61d58850c334f0c8a46217530eac42861a1050206eb808c5392863688),
(276, .endScan 0xa9786452310ba9875621430d4bc32291885d4c3ab10a186a61c4c95182ae61cc51894352f0c8a46217530eac42861146d567442a18da21530e264a8c15730e628c4a19a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086a5e19148c42ea61d58850c3530e264a8c15730e628c4a1),
(273, .endScan 0x54c38992a3055cc398a312873c28b4688a86368854c38992a3055cc398a3128669e19148c42ea5e158850c3350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84334f0c8a46217530eac42861c104c2073c28b4650a863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_546_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [546]) t_a1034_584_546 = true := by
  simp only [t_a1034_584_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_545 : Tree := .layer 0x308411044105020755461017aa863688 0x21e4c495902ae61d18c5482 [(532, .endScan 0x104210811705a8cec2a18da2082108408b82d4672950c6d10a10442068d561708ca8636884082210330a36a22a5c29b4428411081b85d051942e14da214208840d170d858a170a6d10410842045c1519d98a86368820842102305a8ceca5431b4420411081a35c351142e14da208208840dc2e83095170a6d10410842046a2e15e88a863688208221022e1adcc445431b4420886108410842045c16a33b0a863688),
(324, .endScan 0x5c45184b9270c6d10ac6a309515a18da2141d701ac69431b4406c2ca58d528636885c45185ca270c6d10a06b86a544e18da202e1adcc429431b442e146a468938636886170b48d1a50c6d10c2e10666d4a18da201ea35384a9431b442e20612e553863688208261035e17007589431b4410411081a0eb80d634a18da210208840dc45185ca270c6d1087a94652130ba8972156340c3cd32291885d44bab10a1850413081c2e1691a34a18da210f52642ca815712ec8a462181044206e228c25c93863688),
(322, .endScan 0x12dc3017189c29b442eb00c0d9938536880d70b0539a50c6d10b841a91a54e14da217580617429c29b4406d45b991128636885d40c0dd2270a6d101ae174a444e14da2185d4580e69431b4428bb0b819138536885c25188d2a70a6d109a876543210ba9786543210d08241037580606cc9c29b44104240811ae160a734a18da214209040dc20d48d2a70a6d10a1048206eb00c2e853853688508241037503037489c29b4420413081c2ea2c0734a18da214209040d17617032270a6d10a1048206eb00c0dd13853688),
(321, .endScan 0x261aea283138536885c25a3113270a6d109a902e1a54e14da2170946234a9c29b442e12d1868538536880d70d4d82270a6d10985a351a14e14da2170d7080d89c29b4420bae1819538536886c2d1a832270a6d109a876543210ba9786543210cd43b2a19085d4bc32a190850415081b84a311a54e14da20820b0408d70d4d82270a6d10410442066168d468538536882082c10235c3594889c29b441041508182eb860654e14da20820b040ec2d1a832270a6d1041054206e12d188d13853688),
(304, .endScan 0x30d70b488a385368861ae1690a470a6d10d7042e0658e14da2186c2d222b1c29b4430d70b444638536886c2a17032c70a6d10a35c351118e14da2186a86a0cb1c29b4401d85b845638536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810582076145d488a38536883c54918b22855c4ba93209870412081d7042e0658e14da210f52ac862417512e86ca241810582070d70b488a3853688),
(296, .endScan 0x190b85a468d431b4430b95160c5a8636884546a0632b50e6d10980d560657614da2190b85a342d431b4432170a4695a8636886c150253ab50c6d1002e5b4a456a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8428209840e42e1691a350c6d108104c2070b95160c5a8636882082610390b85a342d431b4410413081c85c291a56a18da210209840ec150253ab50c6d104104c2072170b48d1a863688),
(290, .endScan 0xab017176650c6d101750a5cc1ca18da2182bb0a4475431b44061b5b015638536880ba852b23650c6d10c05d71a844e18da202e0a5cc8b9431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420a0408b7053560e50c6d104105820705761488ea86368843cd109a32855c4b9289b2050414081156166741ca18da2082108408b82a33b0e50c6d10a10502045d42973232863688),
(276, .endScan 0x35c10a23b8a8636886b821447a950c6d10a35585c232a18da2130a36a22a5c29b4435c10a1dd0a8636885170d858a170a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860411081d704288ee2a18da214208840d1aac2e11950c6d10810442075c10a23b8a863688),
(274, .endScan 0x170d70a4451c29b443554600bba28636880da856e21c50c6d10b86c291158e14da2032a35af031431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a0828103aaa3005dd1431b44304140811b50adc438a18da210f34a8c26417512e6824ca141050207554600bd62863688),
(273, .endScan 0x1aaa3081ea5431b4435546103b8a8636886a86c28b1950c6d10184b36055ae14da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430f34a8c26417512e6824ca1410502075546103d4a863688),
(268, .endScan 0xc259b505570a6d10184b36a11ae14da218696044676c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420b040dc3682c05570a6d10c1090204612cda82ab853688),
(265, .endScan 0xd50d8506c6a18da2176150c252d431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410582075436141b1a863688),
(261, .endScan 0x355461017728636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410502075546101772863688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214105020755461017aa863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_545_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [545]) t_a1034_584_545 = true := by
  simp only [t_a1034_584_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_532 : Tree := .layer 0x0 0x261c4c95182ae61cc5189429871325460ab9873146250cc38992a3055cc398a3128530e264a8c15730e628c4a1261c4c95182ae61cc518942130e264a8c15730e628c4a1 [(324, .endScan 0x170d6acc44618da2146b8059ca8c31b4405c35ab08d186368830ba8af051186368805c35b988918636880170d566254618da2087a94652130ba8972156340a08221022e1ad58468c31b4421ea4c859502ae25d9148c430f528ca42617512e42ac681810442068d70d284d186368843cd32291885d44bab10a1850f52642ca815712ec8a4621),
(322, .endScan 0x6b80b58ca230c6d101a8b82ae64618da203517057468c31b4426a1c4c95182ae5e0c5189422e1ad79088c31b44035170af448c31b4400c2dca3c2a30c6d109a876543210ba9786543210e08221023612d59888c35b44104210811a8b82ba34618da210f34a8c26417512e6824ca1810442045c35af2111863688508221032d030b9468c39b440),
(321, .endScan 0x105da8d5888c29b4405c2cdab1118536884d40b85d1a30a6d109a871325460ab97831462508a36973a2230a6d10170b9dd044614da212d0161a568c39b4425a06634a918736884d438992a3055cbc18a312868d85c1d9118536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350e264a8c15730e628c4a1879a3125640ab8974631520c3cd32291885d44bab10a1866a1c4c95182ae61cc5189428208840d1b0b83b2230a6d10810442065a02cc6951873688),
(304, .endScan 0xa3616e0e28614da2146c2dc1a90c29b4426a1c4c95182ae5e0c518943350e264a8c1572f0628c4a1176a067158614da20a35c351138614da209a871325460ab9783146250cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810442068d85b838a185368843d4918b22855c4ba93209861ea5590c482ea25d0d944830f52ac862417512e86ca241),
(290, .endScan 0x2a61c4c95182ae61cc518943ae14211eb0c29b442a61c4c95182ae61cc518943530e264a8c15730e628c4a1ba8c03b948614da21530e264a8c15730e628c4a1170b957068614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410442075c28423d6185368854c38992a3055cc398a312861e6884d1942ae25c944d90302088408a36ab3a2230c6d10),
(289, .endScan 0x170ba0cea8614da21ae14441eb0c29b4426a1c4c95182ae5e0c518943350e264a8c1572f0628c4a1b85d051946614da21350e264a8c1572f0628c4a19a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190861e6884d1942ae25c944d903350e264a8c15730e628c4a1410442075c28883ba1853688),
(273, .endScan 0x54c38992a3055cc398a3128451b2b730a186368854c38992a3055cc398a31286a61c4c95182ae61cc518943350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430f34a8c26417512e6824ca1a1044206ea3401dca1853688),
(261, .endScan 0xa9871325460ab9873146250cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410442075a34084771853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_532_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [532]) t_a1034_584_532 = true := by
  simp only [t_a1034_584_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_529 : Tree := .layer 0x30841104810542065b80d70711853688 0x130e264a8c15730e628c4a14c38992a3055cc398a3128661c4c95182ae61cc51894330e264a8c15730e628c4a1130e264a8c15730e628c4a10 [(324, .endScan 0x6176a2a62230c6d10d46c284e54618da2185da8a8468c31b4406c2ca98d5186368851a8d5e0a230c6d10c36a2a6254618da2185da8ac448c31b4405b86b988918636880b85d9511a30c6d106351b21654618da2036a2c4c6a8c31b442ec0409dd5186368843d4a3290985d44b90ab1a050416081c2ed454234618da210f528ca42617512e42ac681c10502070b859a84d186368843cd32291885d44bab10a1861ea519484c2ea25c8558d030f34ac862417512e86ca241410582070bb5153111863688),
(322, .endScan 0xb70d43ca230c6d10bac0307664614da217580613568c29b4426a1c4c95182ae5e0c5189438616d79088c31b4430d68af09118536885d60185d1a30a6d10a30bae7044614da2170a35c1468c31b442d18619cb118536880c25ba3c2a30a6d109a876543210ba9786543210d082410346166b9888c29b4420412081bac0309ab4614da210f34a8c26417512e6824ca1c10482070d68af0911853688508241037580617468c29b4428413081b851ae0a34618da210f34ac862417512e86ca241a1048206eb00c1dd11853688),
(321, .endScan 0x28d2dc1e1118536880ba8ba3c2230a6d101ae025b334614da21350e264a8c1572f0628c4a1a06b73d044614da2186a25ac688c29b4405b80d34ad1853688577010697230a6d109a871325460ab97831462508b3683316a30a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1c4c95182ae61cc5189430f34624ac815712e8c62a41410502070d44b58d1185368843cd32291885d44bab10a1866a1c4c95182ae61cc518942820a0408b3683316a30a6d104104c206bb80d06951853688),
(304, .endScan 0xda85450e68614da21ae1a80ea90c29b4426a1c4c95182ae5e0c518943350e264a8c1572f0628c4a1d8542b1358614da21b05450e6b0c29b4430d70b444e18536886d421439ac30a6d109a871325460ab9783146250cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181054206ea2e01e8a185368843d4918b22855c4ba93209861ea5590c482ea25d0d944830f52ac862417512e86ca241810482076a151439a1853688),
(290, .endScan 0x2a61c4c95182ae61cc518943ae82841eb0c29b442a61c4c95182ae61cc518943530e264a8c15730e628c4a1a9871325460ab9873146250e1ad0ab1a430a6d1016e1aa7068614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410502075d05083d6185368854c38992a3055cc398a312861ea59148c42ea25d58850c30f52c8a46217512eac42861410502075d05083ba1853688),
(289, .endScan 0x1ae810a1dd0c29b4435d02143d618536884d438992a3055cbc18a312866a1c4c95182ae5e0c518943350e264a8c1572f0628c4a1c3512a634a614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3cd109a32855c4b9289b2066a1c4c95182ae61cc518942820b040e176a1512330a6d10810482075d02143ba1853688),
(276, .endScan 0xa9871325460ab9873146250dd851846ac30a6d10a9871325460ab9873146250d4c38992a3055cc398a31286a61c4c95182ae61cc518943350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086a61c4c95182ae61cc518943530e264a8c15730e628c4a1410502070d44aab1a1853688),
(261, .endScan 0xa9871325460ab9873146250cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810542065b80d706a1853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_529_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [529]) t_a1034_584_529 = true := by
  simp only [t_a1034_584_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_517 : Tree := .layer 0x30844104410542045b869568c1853688 0x130e264a8c15730e628c4a19871325460ab9873146250cc38992a3055cc398a3128530e264a8c15730e628c4a1130e264a8c15730e628c4a10 [(324, .endScan 0xac6a30d2a4618da2185d5016668c31b442e146ce055186368851adc03ca230c6d10a351ab1944618da2030ab6b18a8c31b442b1a8c25591863688617502c79230c6d10170bae8134618da2185a36702a8c31b4403b85da05518636885630c34aaa30c6d1087a94652130ba8972156340c082410385d5016668c31b4421ea4c859502ae25d9148c430f528ca42617512e42ac68187a94652130ba8972156340c3cd32291885d44bab10a1861ea519484c2ea25c8558d030f34ac862417512e86ca2418104c206b1a8c34a91863688),
(322, .endScan 0x4b70c03ba230a6d101ae1609734614da21350e264a8c1572f0628c4a11ae128af44614da2036a2d59888c31b4406a25163d918536885d70804b9a30a6d10a30bae8c44614da2170a35c4469431b442ea06b839118536884035d58d2a30a6d109a876543210ba9786543210c084410235c2c12e68c29b4421e695184c82ea25cd04994302110408d709457a230a6d10810882046a25163d918536885082410375c2012e68c29b4428413081b851ae2234a18da210f34ac862417512e86ca241810882046b84a2c791853688),
(321, .endScan 0x25b80d58d118536880d70164b9a30a6d109a871325460ab9783146250e146cad62230c6d10c28dacac44614da21ad18563488c29b4405b005ae8d18736880b6019dd1230e6d109a871325460ab9783146250eb8616872230a6d109a876543210ba9786543210cd43b2a19085d4bc32a190861e695184c82ea25cd0499430f34624ac815712e8c62a41410542075a30ac691185368843cd32291885d44bab10a1866a1c4c95182ae61cc5189430f34ac862417512e86ca241410942085b0059dd11873688),
(304, .endScan 0x6b821750e430a6d109a871325460ab9783146250cd438992a3055cbc18a312870d551989618536886b821a872c30a6d10b821ae0e58614da2186ba854470c29b4430d50ce89618536884d438992a3055cbc18a312866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d082c10386b84b0354c29b4421ea5590c482ea25d0d944830f52ac862417512e86ca241c10482075c10ba8721853688),
(290, .endScan 0x2a61c4c95182ae61cc518943530e264a8c15730e628c4a1a9871325460ab9873146250eb60c1074cd0a6d10a9871325460ab9873146250eb4608474cd0a6d1016e1aa8c68614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a9871325460ab9873146250c3d4b2291885d44bab10a1850414081d741420f19614da210f52c8a46217512eac42861410502075b06081766853688),
(289, .endScan 0x1ae228883d2c29b4426a1c4c95182ae5e0c518943350e264a8c1572f0628c4a1d740850f19614da21350e264a8c1572f0628c4a1d70a220f19614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3cd109a32855c4b9289b2061e68c495902ae25d18c54828208840eb8511078cb0a6d10410442075c451107a5853688),
(276, .endScan 0xa9871325460ab9873146250d4c38992a3055cc398a31286a61c4c95182ae61cc5189422d1a559898c29b442a61c4c95182ae61cc518943350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086a61c4c95182ae61cc518943530e264a8c15730e628c4a1410542045a34ab4631853688),
(273, .endScan 0x1530e264a8c15730e628c4a1a9871325460ab9873146250d4c38992a3055cc398a312866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430f34a8c26417512e6824ca1410542045b86956621853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_517_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [517]) t_a1034_584_517 = true := by
  simp only [t_a1034_584_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_324 : Tree := .layer 0x0 0x9783216540ab897645231092f0642ca815712ec8a46219783216540ab8976452310cbc190b2a055c4bb229188407984652130ba8972156340bcc23290985d44b90ab1a05e6119484c2ea25c8558d02f308ca42617512e42ac6817984652130ba8972156340bc4b2291885d44bab10a185e6119484c2ea25c8558d02f12ac862417512e86ca241 [(194, .endScan 0xa9783216540ab8976452310d076016b1d50c6d10897a5461320ba7983412650d4bc190b2a055c4bb2291886a5e0c859502ae25d9148c435e1803ac55431b4410f34ac8624174f3086ca241),
(193, .endScan 0x225e95184c82e9e60d0499430f348ac246174f302468ac1a9783216540ab8976452310c3cd32291885d3cc2b10a1845c2ed014ea86368843cd2b218905d3cc21b289046345ce0caa863688),
(176, .endScan 0x87a95643120ba7984365120c3d4ab218905d3cc21b289061ea5590c482e9e610d944830f52ac8624174f3086ca241),
(168, .endScan 0xb85d7405350c6d10170bae8116a18da202e175c0a8d431b4421e6915848c2e9e6048d1582),
(162, .endScan 0x10f52c8a462174f30ac4286187a96452310ba7985621430c3d4b2291885d3cc2b10a1861ea59148c42e9e6158850c30f52c8a462174f30ac42861),
(161, .endScan 0x112f4a8c264174f306824ca1879a4561230ba7981234560cd3c190b2a055c4bb2291886e228c25c9a863688),
(140, .endScan 0x150f2a8c264174f306824ca1),
(137, .endScan 0x283ae016b1a863688),
(131, .endScan 0x2e228c1cb92863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_324_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [324]) t_a1034_584_324 = true := by
  simp only [t_a1034_584_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_322 : Tree := .layer 0x0 0x21e55184c82e9e60d0499420112eca86421752f0ca8642121e55184c82ea25cd0499420f12ac862417512e86ca241 [(296, .endScan 0x544b8992a3055cc398a31286e146b8889a863688544b8992a3055cc398a3128661e95184c82e9e60d04994370a35c142d431b442a25c4c95182ae61cc518942026d6e0626a1ada20012dd0e42b50e6d1098a76543210ba9786543210a084610204dad5842d435b4428413081b851ae0a16a18da20),
(289, .endScan 0x2ec28d4851a8636885d70804b8b50a6d101b5165c438a14da2130f4a8c264174f306824ca196e180c656a14da2036a2dcc891429b442ea0606e91a8536880d70ba522350a6d10c261690b38a1ada2145d85c0c8d429b442e128c4695a8536884c53b2a19085d4bc32a1908661e95184c82ea25cd0499434209040dd40c0dd2350a6d10a10482065b8602e31a853688),
(276, .endScan 0x12d18077199429b442ea060cd9a28536885d40c21d5c50a6d10987a5461320ba7983412650dd40c1dd0c50a6d10798a4561230ba7891234560dd40c0dd1c50a6d10030b742f0b1429b442629d950c842ea5e1950c8430209040dd40c21d5c50a6d10),
(273, .endScan 0x2dc350f285431b4406b84a2bc628536885d60184d5950a6d10987a5461320ba7983412650e185b5e42150c6d10ba8183ba42a14da212dc3018c75429b4428c2eb9c10a8536885c28d7051950c6d10b4618672c2a14da2140d747a0a5429b442629d950c842ea5e1950c84330f4a8c26417512e6824ca1a10482065b8601e32a853688),
(265, .endScan 0x1a91705746a18da2035c2c12e2d429b44261e95184c82e9e60d049943758061352d429b441e62915848c2e9e2448d1583750308758d429b442eb00c0eb1a8536883cc5091a2b055bc48992a3065c30c2995a8536886d4514632350a6d10b86b008756a14da21314eca86421752f0ca8642181048206eb00c21d5a853688),
(261, .endScan 0x975035c1c2a14da2035c2c12e65429b44261e95184c82e9e60d04994235c2515e85429b441e62915848c2e9e2448d158235128b1ec5429b442eb84025cca8536883cc5091a2b055bc48992a30409b5ab08ca86b6885b8601dd2150a6d10806bab1a52a14da21314eca86421752f0ca86421810882046b84a2c78a853688),
(193, .endScan 0x261e95184c82e9e60d049942f3148ac246174f122468ac1185ba1784aa14da210f34c8a462174f30ac4286189a71325460ab9783146250c3cd2b218905d3cc21b28904612dd0bc2a853688),
(176, .endScan 0x87a95643120ba7984365120c3d4ab218905d3cc21b289061ea5590c482e9e610d944830f52ac8624174f3086ca241),
(168, .endScan 0x1512e264a8c1572f0628c4a1a8971325460ab9783146250d44b8992a3055cbc18a31285e62915848c2e9e2448d1583512e264a8c1572f0628c4a1),
(162, .endScan 0x10f52c8a462174f30ac4286187a96452310ba7985621430c3d4b2291885d3cc2b10a1861ea59148c42e9e6158850c30f52c8a462174f30ac42861),
(161, .endScan 0x4c3d2a309905d3cc1a093285e62915848c2e9e2448d1583750303748d429b4425b8602e31a853688),
(148, .endScan 0x35c05ac650a8636885d40c21d5c50a6d10),
(146, .endScan 0x53c4a2b09185d3c4891a2b069e2515848c2e9e2448d158330f4a8c264174f306824ca1),
(145, .endScan 0x4c3d2a309905d3cc1a0932865b8601e32a853688),
(137, .endScan 0x2eb00c21d5a853688),
(133, .endScan 0x6b84a2c78a853688),
(131, .endScan 0x25b8601dc62853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_322_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [322]) t_a1034_584_322 = true := by
  simp only [t_a1034_584_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_321 : Tree := .layer 0x410542065b80d58c62853688 0x8795461320ba79834126508225c4c95182ae5e0c5189428976543210ba9786543210c4bb2a19085d4bc32a190861e55184c82ea25cd049942f128ac24617512e2468ac13c4b2291885d44bab10a18625c4c95182ae61cc518942f12ac862417512e86ca241 [(276, .endScan 0xc35a83b842a18da213502e15cc5429b442ea04c26aca8536884c3d2a309905d3cc1a093286ea04c1eb0a85368843cd1892b2055bc4a318a9066a05c2e8ca8536884d40c2bd2950a6d1098a71325460ab9783146250c3cd2b218905d3c4a1b28906629d950c842ea5e1950c843314eca86421752f0ca86421410442066a05c2bd0a853688),
(176, .endScan 0x21ea5590c482e9e610d944830f52ac8624174f3086ca24187a95643120ba7984365120c3d4ab218905d3cc21b289070d750e8322853688),
(162, .endScan 0x43d4b2291885d3cc2b10a1861ea59148c42e9e6158850c30f52c8a462174f30ac4286187a96452310ba7985621430c3d4b2291885d3cc2b10a186eb00c0bd62853688),
(161, .endScan 0x4c3d2a309905d3cc1a0932861e6915848c2e9e6048d15833502e1742d429b4425b80d4631a853688),
(148, .endScan 0x20bb51ab10a85368844d38992a3055cbc18a312866a05c2bd0a853688),
(146, .endScan 0x10f528ac246174f302468ac187a94561230ba7981234560cc3d2a309905d3cc1a0932870c2d4ee222863688),
(145, .endScan 0x4c3d2a309905d3cc1a0932846b00b9dd0a853688),
(137, .endScan 0x2eb00981d5a853688),
(133, .endScan 0x2bb80d20d4a853688),
(131, .endScan 0x2ec45406762863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_321_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [321]) t_a1034_584_321 = true := by
  simp only [t_a1034_584_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_304 : Tree := .layer 0x0 0x12f0ac862417512e86ca2414bc2b218905d44ba1b289065e1590c482ea25d0d944832f0ac862417512e86ca2419785643120ba8974365120cbc2b218905d44ba1b28905e608c59142ae1e549904c2f12c8a462174f12ac428617982316450ab8795264130c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864219785643120ba8974365120cbc2b218905d44ba1b289065e1590c482ea25d0d944832f0ac862417512e86ca241 [(133, .endScan 0x30d5519d10c853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_304_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [304]) t_a1034_584_304 = true := by
  simp only [t_a1034_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_290 : Tree := .layer 0x0 0x25e19148c42ea25d58850c32f0c8a46217512eac428619871325460ab9873146250cbc32291885d44bab10a184f128ac246174f122468ac14bc32291885d44bab10a18625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8432f0c8a46217512eac428619786452310ba8975621430cbc32291885d44bab10a1865e19148c42ea25d58850c32f0c8a46217512eac42861 [(148, .endScan 0x2a5e19148c42ea25d58850c3530e264a8c15730e628c4a1),
(145, .endScan 0x4d3c32291885d44bab10a1875b06083d4c853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_290_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [290]) t_a1034_584_290 = true := by
  simp only [t_a1034_584_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_289 : Tree := .layer 0x410442075c45110774853688 0x225c4c95182ae5e0c5189430f2a8c264174f306824ca143c9892b2055bcc2318a90512eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c3caa309905d44b9a093285e2515848c2ea25c48d1582 [(276, .endScan 0x35c28883b8c8536886b851107a990a6d1098a71325460ab9783146250cc3d2a309905d3cc1a0932875a3081e54c85368843cd22b09185d3c4891a2b06629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442075c28883b8c853688),
(148, .endScan 0x89a71325460ab9783146250cc538992a3055cbc18a312875c28883b8c853688),
(145, .endScan 0x4c3d2a309905d3cc1a0932875d02143b8c853688),
(133, .endScan 0x35c451107ac853688),
(131, .endScan 0x35c45110774853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_289_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [289]) t_a1034_584_289 = true := by
  simp only [t_a1034_584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_276 : Tree := .layer 0x0 0x4c38992a3055cc398a3128530e264a8c15730e628c4a18795461320ba79834126509e2515848c2e9e2448d158312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908661c4c95182ae61cc51894330e264a8c15730e628c4a1 [(145, .endScan 0x4c3d2a309905d3cc1a0932875a34083d61853688),
(133, .endScan 0x35a34084771853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_276_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [276]) t_a1034_584_276 = true := by
  simp only [t_a1034_584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_273 : Tree := .layer 0x410542045b86956644853688 0x261c4c95182ae61cc5189429871325460ab9873146250c3caa309905d3cc1a09328625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8430f2a8c26417512e6824ca1 [(133, .endScan 0x5b8695660c853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_273_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [273]) t_a1034_584_273 = true := by
  simp only [t_a1034_584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584_261 : Tree := .layer 0x410542045b869568c1853688 0x130e264a8c15730e628c4a18976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_261_ok : valid 1 (((base ++ [1034]) ++ [584]) ++ [261]) t_a1034_584_261 = true := by
  simp only [t_a1034_584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_584 : Tree := .layer 0x0 0x21c4c95182ae61cc518942871325460ab9873146250bc2a309905d44b9a093284f0624ac815712e8c62a4110e264a8c15730e628c4a10871325460ab98731462508f0624ac815730e8c62a410ca90e64217350eca68421 [(546, t_a1034_584_546), (545, t_a1034_584_545), (532, t_a1034_584_532), (529, t_a1034_584_529), (517, t_a1034_584_517), (324, t_a1034_584_324), (322, t_a1034_584_322), (321, t_a1034_584_321), (304, t_a1034_584_304), (290, t_a1034_584_290), (289, t_a1034_584_289), (276, t_a1034_584_276), (273, t_a1034_584_273), (261, t_a1034_584_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_584_ok : valid 2 ((base ++ [1034]) ++ [584]) t_a1034_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1034_584_546_ok, t_a1034_584_545_ok, t_a1034_584_532_ok, t_a1034_584_529_ok, t_a1034_584_517_ok, t_a1034_584_324_ok, t_a1034_584_322_ok, t_a1034_584_321_ok, t_a1034_584_304_ok, t_a1034_584_290_ok, t_a1034_584_289_ok, t_a1034_584_276_ok, t_a1034_584_273_ok, t_a1034_584_261_ok, Bool.and_self]

private def t_a1034_578 : Tree := .layer 0x0 0x21d15848c2ea61c48d15830e8ac24617530e2468ac1874561230ba9871234560bc2a309905d44b9a0932861cc859502ae61d9148c42f0ac862417512e86ca241784652130ba89721563409e19148c42ea25d58850c2786452310ba89756214309e1950c842ea25d950c842f0ca864217512eca86421874561230ba9871234560c3a2b09185d4c3891a2b05e15184c82ea61cd0499430e642ca815730ec8a4621784652130ba98721563408f0c8a46217530eac42861 [(552, .layer 0x0 0x9786452310ba9875621430cbc32291885d4c3ab10a1865e04c95182ae61cc5189432f0c8a46217530eac4286143cab218905d44ba1b289052f0c8a46217530eac428619786452310ba9875621430cbc32291885d4c3ab10a1850f2ca864217512eca864218796543210ba8976543210cbc32291885d4c3ab10a184 [(532, .endScan 0xa6459783210b9a875634120d4bc32291885d4c3ab10a18699165e0c842e6a1d58d04834c8b2f064217350eac68241a7895643120ba9874365120d3c4ab218905d4c3a1b2890699165e0c842e6a1d58d04834c8b2f064217350eac68241a6459783210b9a875634120d082410235136ac892a29b44261e9950c842ea25d950c84330f4ca864217512eca86421),
(529, .endScan 0x2a5e04c95182ae61cc51894382090408c35b2e62188a6d10a9781325460ab9873146250cc3d2a309905d44b9a09328661e9590c482ea25d0d944830209040e1a8b2b1a188a6d10a1048206e1a8944ccc4536884c3d32291885d44bab10a18661e99148c42ea25d58850c302090408ba0bb3a2188a6d10987a6543210ba8976543210cc3d32a19085d44bb2a190858841104a1048206e1a895898c453688),
(321, .endScan 0x146946c58b2229b4406b859ab0644536880ba8d2e21c88a6d10987a5461320ba79834126508ba0bb3a0c88a6d10987a5643120ba79843651208d45dab22488a6d10a28da6a439114da2134f0c8a4621752f0ac428619a786452310ba9785621430cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84330f4a8c26417512e6824ca1987a5643120ba8974365120c0824103308360cdb2a29b44269e19148c42ea61d58850c334f0c8a46217530eac42861c10482046b859ab224453688),
(276, .endScan 0xa9786452310ba9875621430d4bc32291885d4c3ab10a186a5e04c95182ae61cc51894352f0c8a46217530eac42861b8512b131d114da2130f4ac8624174f3086ca2419a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086a5e19148c42ea61d58850c352f0264a8c15730e628c4a1),
(273, .endScan 0x54bc0992a3055cc398a31286e1a8958d0c45368854bc0992a3055cc398a3128669e19148c42ea5e158850c3350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84334f0c8a46217530eac42861a1048206e1a895898c453688)]),
(545, .layer 0x18846104a1048206e105d2e843453688 0x8795461320ba8973412650a1e5590c482ea25d0d944828796452310ba8975621430a1e59148c42ea25d58850c28796543210ba8976543210c3cb2a19085d44bb2a190861e55184c82ea61cd0499430f28ca42617530e42ac681 [(321, .endScan 0x2e825c3036345368801b5966a0c68a6d10036b2cc458d14da2130f4a8c264174f306824ca1166835d418d14da2130f4ac8624174f3086ca2411a51aea448d14da2130f4c8a462174f30ac42861a28da6a448d14da2130f4c8a462174f30ac428619a876543210ba9786543210cd43b2a19085d4bc32a1908661e95184c82ea25cd04994330f4ac862417512e86ca241c10882076025829d634536884c3d32291885d44bab10a186041208198598606d8d14da2130f4c8a46217512eac42861c10482040dacb35223453688),
(296, .endScan 0x5c25c2e06468a6d10b84b84c298d14da217583018cb1a29b44261e95184c82e9e60d0499437097083531a29b44261e9590c482e9e610d9448370b84c0d91a29b44261e99148c42e9e6158850c3350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209040cc2cc2e06568a6d1078a92316450ab8975264130d082410370d44a2631a29b44261e9590c482ea25d0d944830f34ac862417512e86ca24181048206e12e130363453688),
(276, .endScan 0x2e82e170323453688612e170b0c68a6d10036b2dc448d14da2130f4a8c264174f306824ca1a36b058318d14da2130f4ac8624174f3086ca2419a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190861ea519484c2ea25c8558d030209040cba01b036568a6d10a10482068dac14c1a3453688),
(273, .endScan 0x41ae946a2168a6d10135c2cd442d14da202e9859a885a29b44261e95184c82e9e60d049943350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84330f4a8c26417512e6824ca1c10482044d70b3580b453688),
(265, .endScan 0x936a2818cad14da21a88359a831a29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1048206e105d2e223453688),
(261, .endScan 0x35826a3510b4536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10482075106b3580b453688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1048206e825c2e063453688)]),
(321, .layer 0xc10482046970b35644453688 0x261cc859502ae61d9148c428795461320ba7983412650cc3990b2a055cc3b22918861e5590c482e9e610d9448330e642ca815730ec8a462143cb2291885d3cc2b10a1850f2c8a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a190861e55184c82ea25cd0499430f2ac862417512e86ca2417895643120ba8974365120c3cb2291885d44bab10a185e259148c42ea25d58850c30f2c8a46217512eac42861 [(168, .endScan 0x43d4b2291885d3cc2b10a1861ea59148c42e9e6158850c30f52c8a462174f30ac4286187a96452310ba7985621430c3d4b2291885d3cc2b10a1846b859ab224453688),
(161, .endScan 0x130f4a8c264174f306824ca1987a5643120ba7984365120c3cd2b218905d3cc21b289040dacb3521c453688),
(137, .endScan 0x59a8d2e21c453688),
(131, .endScan 0x289a51b162c453688)]),
(296, .layer 0x0 0x25e19148c42ea25d58850c32f0c8a46217512eac428617985461320ba8793412650cbc32291885d44bab10a1850f2ac8624174f3086ca2414bc32291885d44bab10a1865e19148c42ea25d58850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8432f0c8a46217512eac428619786452310ba8975621430cbc32291885d44bab10a1865e19148c42ea25d58850c32f0c8a46217512eac42861 [(148, .endScan 0x2a5e19148c42ea25d58850c34f12ac8624174f1286ca241),
(145, .endScan 0x4d3c32291885d44bab10a186e1a895898c453688)]),
(289, .layer 0xa1048206e105d2e843453688 0x8974561230ba978123456090f2a8c264174f306824ca143cab218905d3cc21b289061e519484c2e9e608558d0312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c3caa309905d44b9a0932861e5590c482ea25d0d94482f12ac862417512e86ca241 [(145, .endScan 0x4c3d2a309905d3cc1a0932844d70b3580b453688),
(137, .endScan 0x2e105d2e223453688),
(133, .endScan 0x35106b3580b453688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_578_ok : valid 2 ((base ++ [1034]) ++ [578]) t_a1034_578 = true := by
  simp only [t_a1034_578, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034_577 : Tree := .layer 0x0 0x3c23290985d44b90ab1a04f0a8c26417512e6824ca1873216540ab9876452310bc2b218905d44ba1b28905e1590c482ea25d0d94482786452310ba8975621430bc32291885d44bab10a185e19148c42ea25d58850c2f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e15184c82ea61cd049942f0ac862417530e86ca241785643120ba9874365120bc32291885d4c3ab10a185e19148c42ea61d58850c2f0c8a46217530eac42861 [(289, .layer 0x410582075106d65843453688 0x9786452310ba8975621430cbc32291885d44bab10a1852f0c8a46217512eac4286143cab218905d3cc21b289061e5590c482e9e610d9448312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cbc32291885d44bab10a1865e19148c42ea25d58850c32f0c8a46217512eac42861 [(145, .endScan 0x4d3c32291885d44bab10a1844da8b3580b453688),
(137, .endScan 0x35106d65223453688)]),
(265, .layer 0x410582075106d64343453688 0xf30a8c2641750f26824ca144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x35106d2d80b453688)]),
(259, .layer 0x41054206512ed462c4453688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_577_ok : valid 2 ((base ++ [1034]) ++ [577]) t_a1034_577 = true := by
  simp only [t_a1034_577, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1034 : Tree := .layer 0x0 0x3b2291885d4c3ab10a185d9148c42ea61d58850c2eac862417530e86ca24176452310ba9875621430bab218905d4c3a1b28905d590c482ea61d0d94482eac862417530e86ca24176452310ba9875621430bb2291885d4c3ab10a185d9148c42ea61d58850c2ec8a46217530eac428611d19484c2ea61c8558d02 [(584, t_a1034_584), (578, t_a1034_578), (577, t_a1034_577)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1034_ok : valid 3 (base ++ [1034]) t_a1034 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1034_584_ok, t_a1034_578_ok, t_a1034_577_ok, Bool.and_self]

private def t_a1033_584_546 : Tree := .layer 0x18841104c1054206ec2d203ca2863688 0x20c865d5902a6e1d90c1486ca930e64217350eca68241 [(517, .endScan 0x299165e08c42e6a1d5848d034c8b2f046217350eac2468121098208619119d955863688408241022ac29d9895431b4430412081b9602e621aa18da20420b040dd80d5310d50c6d10a6459782310b9a875612340d322cbc11885cd43ab091a0699165e08c42e6a1d5848d02420b040dd881ab11550c6d102104c206b0760b096a8636881082410229da80f455431b441884210421058206ec40d5312a863688),
(324, .endScan 0xdad233a2250c6d1014ed407a54a18da203500d794b9431b4406d88ae05558636880b853b3a2250c6d1016ec2bc214a18da2146c2d78429431b4405bb11708d28636880bb115e12a50c6d101a83b382d4a18da202dd88784a9431b44252060f59528736886082410236b48ce889431b4408412081b881ab1a54a18da2102090408b853b3a2250c6d10a10482045bb0af0852863688508241022dd88b8469431b442841208117622bc254a18da210f52642ca815712ec8a4603a10482045bb115e112863688),
(322, .endScan 0x1761480f295431b442ec2901e8aa863688600e89d82e50d6d108c622e115d614da2032d48cc4b5431b442ec280f286a8636880ca919d13550c6d10bb0a40ca3aa18da2170a40794d5431b4430d48cc296a863688560ec30b1550c6d109a876543210ba97865432109082c102363700ec55431b4408426082186233aa55618da21020a840d0353b342550c6d10c104c2073188c2a92a86b6886082a1037614819475431b4430413081c2e2350a3aa18da204209840b07618552550d6d10c1054206ec2901e52a863688),
(321, .endScan 0x6c6dc1d1128636885d881ab12a50c6d101b500bca5aa18da2198988174aac29b4406c6dc189528636880d8da1d1a250c6d101b5b83a214a18da203636e14469431b44053b51708d28636880a7615e12a50c6d109a876543210ba9786543210cd43b2a19085d4bc32a190848416081bb10331654a18da20420b0408d8dc1d12a50c6d10210502046c6d0e8d128636881082c10236b7074429431b440841308114ed45c234a18da20420a8408a7615e12a50c6d10210582046c6dc1d112863688),
(304, .endScan 0x30d7115852a86368861ae22b11550c6d10d700730a5aa18da20c6c45c22b2c29b4400d69d9a12a8636886c2d01c58d50c6d10c2e8131a9aa18da2029c35c1475431b442e00ec22aea8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10582070d7115852a8636885082c10386b88ac455431b4408416081d881ab0a58a1ada210209040e1911589acb0a6d10210502070374098d6a863688),
(296, .endScan 0x185d48d428d431b44283b0b4689a8636886a3038552b50c6d1083622e1157614da2006b4ed508d431b442dc06c22a5a86368851b0b4650b50c6d10035a768856a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8438209840e1752350a350c6d1087321a94650a8b975230641c082610206b4ed508d431b4420413081b701b08a96a18da204209840d1b0b4650b50c6d108104c206dc01d8455a863688),
(289, .endScan 0x2e1ae22851a8636880d8db80b1350c6d101b500dca56a18da2198988a32b2c29b443017636a11a8636885d85a0650b50c6d10b85b860a16a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210982086d4037295a86368843990d4a328545cba901b20f0415081bb0b40ca16a18da20420a840dc2dc3050b50c6d10c1054206ec2d20651a863688),
(276, .endScan 0x351b515850a8636880dadc03b1150c6d101b006bca5aa18da2118c45c22bac29b4406a34a9e14a863688602dd9d42150c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848416081d46d456142a18da210eca95226417152e8642ca121054206e16e19850a863688),
(274, .endScan 0xd750356142a18da218616e0ec45431b4406d40af294a86368846361708a9b0a6d10c05dad6842a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848426081c30b707622a18da210eca95226417152e8624ca1c1054206ec2d01e50a863688),
(273, .endScan 0x35a36203562863688602ec6d61450c6d100e9c32c25aa18da2198988434b6c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860416081c05d8d6858a18da210209840e7852055ac50c6d1081058207017636b422863688),
(268, .endScan 0x463622e115b0a6d108c6c45c14b614da215e00d194d5431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430209840c63622e115b0a6d108104c20631b11708ad853688),
(266, .endScan 0x36a01af295431b4406d4035e8aa8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040dd881ab11550c6d10210982086d4035e52a863688),
(261, .endScan 0x2ec40d6b1128636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582046c6dc03b12863688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1058206e1ae22b0a2863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_546_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [546]) t_a1033_584_546 = true := by
  simp only [t_a1033_584_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_545 : Tree := .layer 0x308411048104c2063c2dc40d15853688 0x6430f2ca815370e8c4a603 [(530, .endScan 0x204130818f0b701a23614da210209840c635b860a1b0a6d104104c206b580d8594a863688408261031e1701a2a6c29b4420415081bb0b500b42e18da20820b040e1a8b9512170a6d108104c2063c2d03458d8536882082610215da8b8465431b4420412081da842d1342e14da2042110410a26b86b1170a6d1081054206eb80a22c8b8636884082c10236ba8b0245c31b44308411048104c2063c2dc0688d853688),
(324, .endScan 0xdaea4581270c6d10bb0c0d1154e18da215e031c2ca9431b4406da91605538636880daea450a270c6d101b5d458114e18da21461a5b8229c31b4405bb11708938636880b8636e11a50c6d10636068d654a18da2136011a26a9c35b440635602e953863688208261021ea29da889431b44204120819b008d1354e1ada210f52642ca815712ec8a4603810582046d7516045386368843b2a5491885c54bb290a1850413081170c6dc234a18da210f52642ca815712ec8a4603810582046d7522c093863688),
(322, .endScan 0xbb1035a144e18da2135206a2cc9c29b4426a40c2e95385368847862068adb0a6d101b1135a844e1ada2135205174c9c29b4426a06a2e8538536880da836e82270a6d1018dd45c234a18da2181b70a3489c29b442606dc069538536884d43b2a19085d4bc32a1908704120811ae10dd444e14da204209040cc0dc28d2a70a6d10210582046c44d6a11386b688108241033503517429c29b440841308118dd45c234a18da204209040e06dc28d2270a6d10210482066a40d45d13853688),
(321, .endScan 0x61a514ea2270a6d101ae1a1b444e14da201e2169a0b5435b4403d2e2309558536880d70d0d82a70a6d10144d70d614e14da2028d711ac89c29b442e06dc068938636880b3684616a70a6d10146d0dd054e14da21350eca86421752f0ca864219a876543210ba9786543210a082a10345986384a9c29b44104130810f4b88c255614da2042110410a26b86b0a70a6d102108820851ae2359138536882082c10235c31b6089c29b4410414081166d08c2d4e14da20820a8408a3686e82a70a6d10210882085135c46b13853688),
(304, .endScan 0x30d752288a385368861aea450a470a6d10788580d65aa18da20c6b88c22b2c29b44053961709638536886d4216898c70a6d10a32d461618e14da2186a88a26b1c29b4405cb1184b638536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810582070d752288a38536881082410341cb5184b1c29b442041308177018e1159614da210209040e1952289ac70a6d10810582070d752288a3853688),
(296, .endScan 0x16b711a88d431b442e21614695a8636885c42c06b2b50c6d10985c40d157614da2016b71184ad431b4402bb517085a8636880d56a2e10b50c6d10c85c40ba56a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842820984085adc46a2350c6d1087321a94650a8b975230641a082610216b71184ad431b44104130810aed45c216a18da2042098408d56a2e10b50c6d102104c2046356a2e11a863688),
(290, .endScan 0x23c2d2068b58536884635a460a6b0a6d10cf1080b358a1ada211e1481a2bac29b4433c2d202d158636884785a0688eb0a6d100f5b00d11d614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c20631ad230535853688408261031e1481a2bac29b4420416081c05d8da844e18da20420984087ad80688eb0a6d108104c2063c2d2068b5853688),
(276, .endScan 0x3d6e80688d85368807add00ca1b0a6d10af0580d652a18da201eba01a2a6c29b4406174a2e50b853688462dc3088eb0a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908484130810f5ba01a23614da210eca95226417152e8642ca12104c2043d6e80688d853688),
(274, .endScan 0x8f0b701a23614da2118d6e18286c29b442b580d8594a8636884785c068a9b0a6d10bb0b500b42e18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908604130818c6b70c143614da210eca95226417152e8624ca18104c2063c2dc0688d853688),
(273, .endScan 0x30c689750a3853688602ec8da1470c6d10af10b0165ca18da211e171022bac29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908604130810ee0b1c859618da21020984086b5c460acb0c6d108104c20435adc460a5863688),
(268, .endScan 0x4785c40d15b0a6d108c6b88c14b614da2140ca1c25d5c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430209840c785c40d15b0a6d108104c2063c2e2068ad853688),
(266, .endScan 0x15ac0638595431b442bc42c0696a8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420984087885a5c2550d6d102104c206bc42c06b2a863688),
(261, .endScan 0x231adc460a58536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c20631adc460a5853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c2063c2dc40d15853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_545_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [545]) t_a1033_584_545 = true := by
  simp only [t_a1033_584_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_532 : Tree := .layer 0x308441042104c207317582c191853688 0xca82652f013750e846c20b [(324, .endScan 0xa30d2d7824618da202eba00f2a8c31b442b026c255518736880dac15e0aa30c6d10c28b366154618da218517674288c31b4428c34b704d186368851b0b5e11230c6d101b2a2bc254618da2030d2d782a8c31b4428c34af05518636880bb401eaaa30c6d10210482070b50d9d111863688408241033008d626ab435b4421ea4c859502ae25d9148c070f52642ca815712ec8a4603210502068c34b704d186368843b2a5491885c54bb290a18484120811b2a2bc254618da210f52642ca815712ec8a4603210502068c34b5e091863688),
(322, .endScan 0xd701756144618da21350350ecc8c29b4426a060ee951853688662c160cae30a6d101b09ad684461ada2180b7675088c31b4426a06a2e8d18536880b85d5e82230a6d10940b85ca3461cda2185b8563488c29b442616e0c69518536884d43b2a19085d4bc32a1908484120811a89ae7444614da204209040cc2e158d2a30a6d10210582046c26b5a11186b688108241033503517468c29b4408413081940b85ca3461cda204209040e16e158d2230a6d10210482066a06a1dd11853688),
(321, .endScan 0x30bb215d1118636886780528ba230d6d10af00b61654618da2198d60832b4c29b44301b295c15186b688603655d82230d6d10ac6ab01664618da2158d70c2c48c31b4428d561858d18636880bb215e12a30c6d109a876543210ba9786543210cd43b2a19085d4bc32a190848416081bb00b31654618da20420b0408daac1d12a30c6d102105820701b2aec11186b6881082c1037603561454c31b4408413081a355861634618da20420a8408bb215e12a30c6d102104c206b1aac30b11863688),
(304, .endScan 0x28cb5198b218536885196a3312c30a6d10782c28ca5861ada20c6b05832b8c29b4432190a1e96186b68831b217052c30d6d10a32d461638614da2185585634b0c29b44065a8cc59618536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582076026b588a985368810824103465a8cc4b0c29b4420413081746046b159a14da204209040e0ae158d2c30a6d10210482068cb5198b21853688),
(296, .endScan 0xc2eb058326614da2035b301aa8cc29b442e0b0a3295986368861ac160cab30a6d100b6945c14661ada2146b8682a8cc29b4430bac1465198536886175144ca330a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2070bac160c9985368843990d4a328545cba918320c84130810b6945c14661ada204209840d1ae1a0aa330a6d102104c2070bac160c99853688),
(290, .endScan 0x198ba8a2650c29b4403d6e0355218536884740da852a30e6d10cc6a289958614da201ada8b8290c35b443016ecea111863688662e828ca530a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210908261021eb6017298c29b4408413081cc6a289958614da20420a0408d46953c2a30c6d102104c2073175144ca1853688),
(289, .endScan 0x662eb0519430a6d100f5ba0194a614da215e0b01aca8c31b44331ac1465618536880c2e945ca330a6d10ac6c2d114c614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210908261035e0b01aca8c31b4421cc86a51942a2e5d480d9064209040dd821689a330a6d102104c2073175828ca1853688),
(274, .endScan 0xc351756228614da2158d85b8290c29b4403a325741618736886635160cac30a6d100c6caad05861ada21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848414081c05ab67428618da210eca95226417152e8624ca12104c206b1b0b708a1853688),
(273, .endScan 0x30d44bab0a18536880d829ad61430d6d10ce8d00b958614da2198d28a32b0c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848413081ce8d00b958614da204209840e634a28cac30a6d102104c20435b4a2e0a186b688),
(268, .endScan 0x663582c19530a6d100f5980d54a614da2186b00762d4c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209840e63582c19530a6d102104c20731ac160ca9853688),
(266, .endScan 0x15e026b8454c29b442bc161468a98636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209840c746405d1530e6d102104c206bc16146529863688),
(261, .endScan 0x3d6cc06aa18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2043d6cc06aa1853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c207317582c191853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_532_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [532]) t_a1033_584_532 = true := by
  simp only [t_a1033_584_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_530 : Tree := .layer 0x308411048104c20631adc35111853688 0x0 [(517, .endScan 0x28c4a25d5182a6e1cc190947462512ea8c15370e60c84a3a3128975460a9b873064251d18944baa3054dc39832128e95904ca5e026ea1d04d8817462512ea8c15370e60c84a3210982070c2dc1d891863688518944baa3054dc39832128e95904ca5e026ea1d04d88174209840d63543612a30c6d108104c206bb80c34a91863688408261035e0861a5a8c31b44288411048104c206bb82186951863688),
(324, .endScan 0xdaea2b81230c6d10bb0c287154618da211e036162a8c35b4406da8ae05518636880daea2b0a230c6d100f6a2e8154618da2036ba8b0268c31b4405bb0af08918636880d7517409a30c6d106361469554618da2136015626a8c35b44351900e5d51863688208261021eb70ca888c31b44204120819b00ab135461ada210f52642ca815712ec8a4603810582046d751604d186368843b2a5491885c54bb290a1861ea4c859502ae25d9148c070f52642ca815712ec8a4603810582046d7515c091863688),
(322, .endScan 0x1aea06ac288c31b442eb80a1cc918636885d7001c5aa30c6d108c6c35115a614da218616ead088c31b4405bb0ce89118536885d7014459a30c6d101b516bd044614da202e170d5468c31b4430d68ac4d118536880c35a1c5aa30c6d109a876543210ba9786543210e082410235c25ce888c29b4408412081981a2b1a55a14da21020b040e185bab42230c6d10a10482045bb0ce89118536884082a10375c0511668c31b4408423081170b86aa34618da210209040e1ad1589a230a6d1081054206eb80a1c591863688),
(321, .endScan 0x30d28b9d1118536880d70d2ba2230a6d10af4030d654614da2118d70a22b8c29b4406b8695c15185368861a8b9d12230a6d10144d70d634614da201e968b84c8c29b44289ae0358d18536883136170b2a30a6d109a876543210ba9786543210cd43b2a19085d4bc32a190850413081af4030d654614da20820984087a5c2e12a30a6d10410582070d45ce89118536882082c10235c3576088c29b4410413081a26b80d634614da208209840b136170b2a30a6d104104c2043d2dc2e111853688),
(304, .endScan 0x1ea05d708a18536883d40bae0a430a6d107a81a8d158614da20c6b86a22b0c29b441e168c345618536883c05d708ac30a6d10da842d1338614da2186a85626b0c29b4406b46d444e18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810582070d751588a18536886082a103ae025cc294c29b4420412081da842b1358614da210209040e1951589ac30a6d108104c205ea05d708a1853688),
(296, .endScan 0x835b86a226614da21b0b6042e8cc29b4426a06a3455985368841ae1a88ab30a6d10d855450b46618da202e1ae9428cc29b4420d6e18455985368841ad1a88b330a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c2060d6e1a889985368843990d4a328545cba918320e0413081d855450b46618da2102098408b86ba50a330a6d108104c2060d6e1a8899853688),
(290, .endScan 0x231ad1a88b18536886785a10ba430a6d10cf50288b54618da2118d46a22b8c29b442ec2d01ad118636886170b9d0a430a6d108c6b46115c614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c20631ae1705298536885082610358d85c22b0c29b4420416081c05dad6844618da2182090408daa15e12530a6d108104c20631ad1a88b1853688),
(289, .endScan 0x4635b8611530a6d108c6b70c14a614da211dc06c22b4c29b44231ae1845698536885d85a805a330c6d10c35172a246614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a08261035ac06c2ca8c31b4421cc86a51942a2e5d480d906820b040e1a8b9512330a6d108104c20631adc308a9853688),
(276, .endScan 0xc351727448614da21ae1464c4b0c29b442bc06435961853688462e1a88ae30a6d100eed42c258614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190870414081c2e12e7428614da210eca95226417152e8642ca1410582070d45c9d121853688),
(273, .endScan 0x65aea2b0a1863688602ecad61430c6d10cf50150b58618da2118d70c22b4c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860413081cf5080ab58618da204209840e60e828cacb0a6d1081054206ec2d4035a1863688),
(268, .endScan 0x4635c3511530a6d108c6b86a14a614da2140d66622d4c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209840d63682e11530a6d108104c20631ae1a88a9853688),
(266, .endScan 0x11ea06a3454c29b4423d40d465298536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242118408770c86b1530c6d108104c2063d40d468a9853688),
(261, .endScan 0x33c2d810ba18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214104c2073c2d810ba1853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c20631adc35111853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_530_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [530]) t_a1033_584_530 = true := by
  simp only [t_a1033_584_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_517 : Tree := .layer 0x1884110481054206eb82068732863688 0x0 [(324, .endScan 0xbb040d0e6aa18da201e1911acb5431b44062ae01d9728636885d820687a550c6d10bb0428731aa18da201e5701ac35431b442ec10344cea8636880672c06b2d50c6d10b82068736aa18da20c6c881a5b5431b442ec023589aa8636885d8034399550c6d10a105820751b2203b2a8636884082c103761810e2aac31b4421ea4c859502ae25d9148c070f52642ca815712ec8a460387a93216540ab8976452301c3b2a5491885c54bb290a1861ea4c859502ae25d9148c070f52642ca815712ec8a460381054206ec103439aa863688),
(322, .endScan 0xbb1035ac44a18da2175c010e6a9431b44061a915cd528636886185a7562250c6d10bae0287314a18da201dd701ac29431b442eb80344cd28636880c35233b2a50c6d10b85c451a34a18da21b1035ac4a9431b44061ad21cd528636884d43b2a19085d4bc32a190848426082186a467654a18da21020b040e185a7562250c6d102104c2043bae0358528636884082a10375c01a2669431b4428413081b85c451a34a18da20420b040ec40d6b12a50c6d1081054206eb80343992863688),
(321, .endScan 0x5c35c8862550c6d10af10b01a5aa18da2170d910c4b5431b443017646b12a8636880c3554398d50c6d10ac540ec26aa18da2030d5522675431b44061aa21cd6a86368801aaa7681d50c6d1063540ec25aa18da21350eca86421752f0ca864219a876543210ba9786543210a08261035e806234aac29b4430415081b86a88625ca18da2042120410c3554398d50c6d10a104c206b1503b09aa8636881082610218396ba095435b442041308103554ed03aa18da20420b040ec421ab12550d6d102109020861aaa439aa863688),
(304, .endScan 0x186b9115895431b441d202d8596287368861aa23312d50c6d1014658dcc4aa18da20f0a861a535431b4436086b5886a8636880a705ae11d50c6d10c35c45622aa18da2035588c2575431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d082c10386b9115895431b44084130817885851a58a1ada210209840bc152289ae50c6d10a10582070d7222b12a863688),
(296, .endScan 0xc2ea88d446a18da202e1911acad431b4428d9117095a8636880b82c6ea2350c6d10b855851a16a18da2146c85a342d431b4406a1634695a8636885076168d1350c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c104c2070baa23511a863688408261022e0b1ba88d431b4428413081b855851a16a18da204209840d1b2168d0b50c6d102104c20683b2168d1a863688),
(290, .endScan 0x176206b5889431b4403b862359528636885c3622b12a50c6d10c05d8dac44a18da218616e0ec29431b4406d6e01d8528636880d8db80b1a50c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba97865432109082c102363700eca9431b4420416081c05d8dac44a18da20420b0408dadc03b0a50c6d10210582046c6dc03b12863688),
(289, .endScan 0xb86b911446a18da201dc163a0b5431b442e1b222895a863688602ec8da2350c6d10bae0851316a18da202dcb50342d431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c2043d02c6e16286b68843990d4a328545cba901b20e0415081bae0851316a18da20420a8408b72d40d0b50c6d1081054206eb8206899a863688),
(276, .endScan 0xd46ca8ac42a18da201d1911acb9431b440619515e94a863688617642872950c6d10c05ab67442a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848416081d46ca8ac42a18da210eca95226417152e8642ca12104c2043b95c06b0a863688),
(274, .endScan 0x1aea10d5885431b4403b8643594a8636885c3642b12950c6d10c05d95ac42a18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430eca95226417152e8624ca181054206eb8214398a863688),
(273, .endScan 0xd68d9101d8a18da201dc32234b5431b440619522bd628636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908604130810ee0b1d458a18da210209840d632c4616c50c6d1081058207017646d622863688),
(268, .endScan 0x170d9115895431b44031953741aa8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420b040dc3644562550c6d10a1058206e1b222b12a863688),
(266, .endScan 0x3b86446b2a8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212108c2043b86446b2a863688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1058206e1ae445622863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_517_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [517]) t_a1033_584_517 = true := by
  simp only [t_a1033_584_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_515 : Tree := .layer 0x18841104c1054206ec2d8407a2853688 0x0 [(324, .endScan 0x5d8606872a50c6d100ce135d054a1ada2036d48ae0a9431b4406d7522b1128636880daea2b80a50c6d10a30d2d7814a18da2036ba916069431b440637401dd528636880d6e23581a50c6d10d8606872d4a18da2019c26ba0a9435b44033a603595286b68843d4990b2a055c4bb229180e1ea4c859502ae25d9148c070f52642ca815712ec8a460387a93216540ab8976452301c3b2a5491885c54bb290a1861ea4c859502ae25d9148c070f52642ca815712ec8a4603810582046d7522b812863688),
(322, .endScan 0x17616101e95429b442b580234b72863688463623512d50a6d10bb0b080e6aa14da21761600f435429b4406d6601d86a8536885d85840d1d50a6d10bb0a407a4aa14da2170b080f4d5429b443616101e96a8536885c3584313550a6d109a876543210ba97865432109082c1023636601d95429b4430412081bb08407a55614da20420b040eb8883076550a6d10210582046d6601d86a8536886082a1037616103475429b440841308118d980d63aa14da210209840bc28386b2550a6d10c1054206ec2c203d2a853688),
(321, .endScan 0x5d8813562550a6d101b50217a5aa14da2118d71144b9429b4430c6897312a8536880da812bd0d50a6d101b010d7a5aa14da2036a0437475429b4406d4035e92a8536885c409ae11d50a6d10d88135625aa14da21350eca86421752f0ca864219a876543210ba9786543210e082a10375c042c4b9429b4410416081b86d086255614da2042130410da812bd0d50a6d1021058206ec04d5886a8536881084c10436a01af495429b4408413081b88135c23aa14da21020b040e1aea4312550a6d10210982086d4086bd2a853688),
(304, .endScan 0x186ba915891429b4436204d5896a85368831ae23512c50a6d10d70c0d0e58a14da2186ba8ac431429b4418d81b7096285368861aea4511c50a6d10746c40d658a14da2035a0ed4471429b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba97865432109082c103b1026b5895429b4420416081d70c087658a14da21020b040e1b522b12c50a6d10810582070d7522b122853688),
(296, .endScan 0x97018dd446a14da2171026b84ad429b4420d711a895a8536880a709aea2350a6d1018db00d666a14da2035b301ac2d429b440598637511a8536885076168d2350a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642187321a94650a8b9752306419082610229c26ba88d429b440841308118db00d666a14da2042098408d6cc06b0b50a6d102104c204636cc06b1a853688),
(290, .endScan 0x2ec40d6b1228536880da806bd2c50a6d108c6a46a25ca14da2186345d5891429b4430c2dc1d8628536880dadc03b0c50a6d101b1b701638a14da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582075c451839628536885082610358d88b84b1429b44084160811b1b700e58a14da20420b0408dadc03b0c50a6d10210582046c6dc03b22853688),
(289, .endScan 0xbb1026b446a14da2036a04374ad429b44231ae23096a853688618d12ea2350a6d10bb0b601a16a14da2036b6602c2d429b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210982086d4086e95a85368843990d4a328545cba901b20f0415081bb0b601a16a14da20420b0408dad980b0b50a6d10c1054206ec2d840d1a853688),
(276, .endScan 0x5d809ad62150a6d101b010d7a5aa14da2118b88d44b9429b4430d44bab10a8536880dad803b3150a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430eca95226417152e8642ca1210582046d6cc03b0a853688),
(274, .endScan 0x2ec4096b1328536880da812bd2950a6d108c6b86a252a14da2032d7515885431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868416081d75026ac42a14da210eca95226417152e8624ca1c1054206ec2d803d0a853688),
(273, .endScan 0xd71160c1d8a14da201a384d70b1435b44231ae23096a8536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908484130810d1c26b858a1ada204209840e60e9451ac50a6d10210582070c68975622853688),
(268, .endScan 0x8c6b88d44aa14da2186225ae0d5429b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218104c20631ae23512a853688),
(266, .endScan 0x5d8813562550a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040dd8813562550a6d10210982086d4086bd2a853688),
(261, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121058206ec409ad622853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_515_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [515]) t_a1033_584_515 = true := by
  simp only [t_a1033_584_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_324 : Tree := .layer 0x810582046d7522b812863688 0x9783216540ab897645230192f0642ca815712ec8a46039783216540ab8976452301cbc190b2a055c4bb229180c25e0c859502ae25d9148c069783216540ab8976452301cbc190b2a055c4bb229180e5e0c859502ae25d9148c072f0642ca815712ec8a46039783216540ab8976452301bb2a4c11885c54bb290a1865e0c859502ae25d9148c072f0642ca815712ec8a4603 [(194, .endScan 0x674c06aa550d6d101b522b815ca18da215e00e1aa95431b4406ab00ee86a8636880c6ac05d1d50c6d10a36202d63aa18da20f0070d6295435b440635601dd2a863688),
(176, .endScan 0xd8606872aaa18da2152f0642ca815712ec8a4603786046b159614da2008b36742b9431b4406a11d9c16a863688),
(168, .endScan 0xd7522e81350c6d1087321a94650a7b9852306418d7522e0a350c6d101aea2e8116a18da2036a45d02ad431b4406ba917409a863688),
(162, .endScan 0x14ed407a54a18da2031d45784a9431b4405c29d9d1128636884d3c190b2a055c4bb229180c5bb115e112863688),
(161, .endScan 0x2bc0638595286368843990d4a32853dcc2901b20c6d7516045a8636884d3c190b2a055c4bb229180c6d7522c09a863688),
(140, .endScan 0x36d48ae055431b4406da915c0aa863688),
(138, .endScan 0x11e031c2a95435b4423c063858aa86b688),
(131, .endScan 0x6d7522b812863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_324_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [324]) t_a1033_584_324 = true := by
  simp only [t_a1033_584_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_322 : Tree := .layer 0x210482066a40d43ba2853688 0x8976543210ba978654321080 [(304, .endScan 0x14ec2e7448a14da2028d8dce891429b44352060ee96285368831b11a88acb0a6d10d881a86a58a1ada2186b4562631429b4430b70ac6862853688606dc28d1c50a6d10c0dc2b1a58a14da200ed4662cb1429b443036e0c69628536884c53b2a19085d4bc32a19085cc862a59142a2e5d49180c6eca951264217152eac8624121048207036e158d22853688),
(296, .endScan 0x171035b828d431b4405c29c3589a8636880b863ac42b50c6d108362351157614da203514eb908d431b4405c2e1aa85a8636880a29c3553350c6d10170a70aa66a18da21b102d1168d435b4431035b8291a86b68801ad3b442b50c6d1098a76543210ba9786543210c3990d4a328545cba918320e04130811a8a75c846a18da20eca951264217152eac682412108c2045c29c3551a863688),
(289, .endScan 0xbb1035a146a18da2135206a2ccd429b4426a40c2e95a8536886625228cacd0a6d101b1135a846a1ada2135205174cd429b4426a06a2e85a8536880da836e82350a6d10da006d0b38a1ada2181b70a348d429b442606dc0695a8536884c53b2a19085d4bc32a190861cc86a51942a2e5d480d9064209040cd40d45d0b50a6d10210482066a40d45d1a853688),
(276, .endScan 0x35c05d5850a8636884d40d43b3150a6d109a8183ba52a14da2118c46a22bac29b4406c26b5a10a86b6884d40a1dd3150a6d109a81a8ba32a14da202e1757a085429b440514e1aa8f2863688616e158d2150a6d10985b831a52a14da21314eca86421752f0ca86421210482066a06a1dd0a853688),
(273, .endScan 0x6ba80706ac50c6d10c30b4eac28a18da21352060f4b5429b44330651465668536886185bab40c50c6d101b09ad6818a1ada2036226b5071435b4428076b9d1228536880d453ae41c50c6d1000e9ae7458a14da2036226ad0b1435b442629d950c842ea5e1950c8430209840d63623056c50c6d10210582046c44d6b42286b688),
(268, .endScan 0x2606e158d2a8536884c0dc2b13550a6d100c6a6e886aa18da2030d48ad695431b4426068ac69aa8536884c2e158d0d50a6d10981b851a3aa14da2130385634b5429b4420370c2a8ea873688606e158d2550a6d10981b831a5aa14da21314eca86421752f0ca8642121048206606e158d2a853688),
(261, .endScan 0x2b06cc321628736880d70873a2c50a6d108c6c46a159614da20183b4b90b1435b4406b84b9d0628536880d44d73a0c50a6d101ae10dd438a14da2035c0dce891429b4430ba1198b628536880a36373a2450a6d100f11a55858a1ada21314eca86421752f0ca86421c10482046b84373a22853688),
(193, .endScan 0x5146c5c42e50c6d100f4c45c255614da2130368634d5429b442616e0c686a8536880d88d5c42550d6d10035a76883aa18da21b103561495435b442606dc18d2a853688),
(176, .endScan 0x28bb11989628536885076a3312c50a6d10d881ab0a58a1ada2181b85634b1429b443036e158d22853688),
(168, .endScan 0x5c40d6e0a350c6d1087321a94650a7b9852306418d453ae42350c6d10170b86aa16a18da2028a70d54cd431b4405c29c3551a863688),
(162, .endScan 0x28076b9c16285368856311708acd0a6d10c04c6e6858a1ada202e1757a031429b4406d41b5e822853688),
(161, .endScan 0x9a9030ba56a14da210e643528ca14f730a406c839a9028ba66a14da21350351742d429b4426a40d45d1a853688),
(148, .endScan 0x35c05d5850a86368843b2a5489905bd4c2190b2866a06a1dd0a853688),
(146, .endScan 0x2eb80a1cc8a86368843b2a5489905bd4c218932866a40a1dd32853688),
(145, .endScan 0x1b11356858a1ada2198328a32b3429b4406c44d6b42286b688),
(140, .endScan 0x118d88d4456c29b44231b11a88ad853688),
(138, .endScan 0x1352060ecd5429b4426a40c1dd2a853688),
(133, .endScan 0x26a40d43b32853688),
(131, .endScan 0x2ec40d6b0a2863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_322_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [322]) t_a1033_584_322 = true := by
  simp only [t_a1033_584_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_321 : Tree := .layer 0x4104c2043d2dc45c22853688 0x112eca86421752f0ca864218976543210ba978654321080 [(304, .endScan 0x189b0370b2a85368861ae84316550a6d107a0188d65aa14da20c6b88a22b3429b44051b435c1aa8536883136170b0d50a6d1063606e164aa14da2028da1ba075429b44051b1af412a85368809b0370b1d50a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d9522a4c482e2a5d0d58482eca915262417152e86ac4214104c20589b0370b2a853688),
(296, .endScan 0x69453b511a8536880b8686ea2350a6d10ba0188d656a14da2106b88a22af429b4405c3437415a8536885135c06b0b50a6d10a35c40d646a14da2005da1ba0ad429b44283ae18589a86368809b0370b2b50a6d1098a76543210ba9786543210cc53b2a19085d4bc32a190850413081a26b80d616a14da20e643314ca815172e8c4a0634104c20689ae206b1a853688),
(290, .endScan 0x2e1ae2189628536880d70c6ba2450a6d100ee18eb058a14da2158d88c25b1429b4406b8635c1628536880d70d5d80c50a6d101a8c6bb848a14da2035c31b6071429b4400bb1b740e28536880a3635e82c50a6d1098a76543210ba9786543210cc53b2a19085d4bc32a190850416081b86c4312d8a14da20820b040eb8039896c50a6d10410582046b8635d822853688),
(276, .endScan 0x186a29ce891429b44351b4218b2a8536885780c46b2c50a6d10ac684612dca14da2180d94ae0a5435b4403d6e1708628536880a35c46b1c50a6d10ac6b861622a18da2146b881ac71429b4418d81b859628536884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14104c2043d6e22e122853688),
(274, .endScan 0x186945ce885429b4406b8695d10a85368857a0186b2950a6d108c6b851153a14da2035c34ae0a5429b4403d6e17090a8536880a26b86b1950a6d100f4b45c262a14da2144d701ac65429b44189b0b8594a8536884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14104c2043d2dc2e10a853688),
(268, .endScan 0xf4b88b84aa14da2170da10c595429b4430d052e89aa8536880d8d58312d50c6d100f4b85c21aa14da201eb88b8495429b4403d2e23096a8536880d8dc1d11550c6d101a5c45c23aa14da2181ab0634b5431b442629d950c842ea5e1950c843314eca86421752f0ca864214104c2043d2e22e12a853688),
(266, .endScan 0xaf40311acaa14da215e806234b5429b4428b062f09aa853688074e0b612d50c6d10af4030d61aa14da215e0311ac95429b4428b30c708ea8536885d88198b1550c6d10ba0188d63aa14da202cc31784b5429b442629d950c842ea5e1950c843314eca86421752f0ca864214104c206bd00c46b2a853688),
(176, .endScan 0x36202d58b2a86368861ae84316550a6d107a8188d159614da2186548626b2c29b44189b0370b2a853688),
(168, .endScan 0xd28a76a2350a6d1087321a94650a7b9852306418b8686e82b50a6d10a26b80d616a14da2146b881ac8d429b44289ae206b1a853688),
(162, .endScan 0x33c40945d1286b688563623096c50a6d101b1b706254a18da2158d70c2c29431b442b075c30b12863688),
(161, .endScan 0xee1a1b05ca14da210e643528ca14f730a406c83144d70d616a14da2028d711ac8d429b4405135c46b1a853688),
(148, .endScan 0x30bb215d10a86368843b2a5489905bd4c2190b2843d6e22e122853688),
(146, .endScan 0x6b8695d10a85368843b2a5489905bd4c218932843d2dc2e10a853688),
(145, .endScan 0xcf50110b59618da21983a5032b2c29b4406b8686b82a853688),
(140, .endScan 0x158da118456c29b44231ae2288ae853688),
(138, .endScan 0x1dc343a895429b442bd00c46b2a853688),
(133, .endScan 0x6b8686ba22853688),
(131, .endScan 0x30d28a73a22853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_321_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [321]) t_a1033_584_321 = true := by
  simp only [t_a1033_584_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_304 : Tree := .layer 0x810582070d7522b114853688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(268, .endScan 0x619522b13590a6d10c36a45614b214da20c6a0ea22d6429b44360a901cd6c853688619515898d90a6d10c15c2b1a1b214da2186548a2676429b4430c88ac4d6c8536880da917089d90a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843020b040e1b522b11590a6d10810482070ca91589ac853688),
(266, .endScan 0x3b86046b1590a6d10770c08d54b214da20e8c08ba2d6429b443223201e96c86b6886d4215898d90a6d10746046b16b214da20ee031c22b6429b4436206ac28ac86b6885c3023589d90a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842420b040ec42183b1590d6d108104c205dc302358ac853688),
(261, .endScan 0x28396a3312c8536883c42c28d2a90d6d10636845c159614da21b1086a1caa435b442839619896c8536885196a3310d90a6d10a0e5a8c23b214da2141ca8cc4d6429b4401cb519896c8536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482068396a3312c853688),
(259, .endScan 0x30d7522b1148536883546045d2a90e6d10635c46a255214da21ae181a1caa429b4430d7515885485368831b036e12a90a6d10c35d48a235214da20e8d881acaa429b4406b41da88d48536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070d7522b114853688),
(168, .endScan 0xd683b511390a6d1087321a94650a7b985230641dc053b08ab90a6d101ad1b51117214da2035c46a22ae429b4406b41da889c853688),
(162, .endScan 0x1d1b103552c85368831b11708acb0a6d10c88c287a5521ada218558563436429b4430d511589ac853688),
(161, .endScan 0x770c08b15d214da210e643528ca14f730a406c83da842d1317214da21465a8c2c2e429b4430d7522889c853688),
(148, .endScan 0x28cb5198b0c85368843b2a5489905bd4c2190b2868cb5198b0c853688),
(146, .endScan 0x1ea05d7050c85368843b2a5489905bd4c21893285ea05d7088c853688),
(145, .endScan 0xd48d007959614da21b0a880d6b2c31b440539617312c853688),
(140, .endScan 0xc6d48b8456429b4418d711a88ac853688),
(138, .endScan 0xee1811aa96429b441dc302358ac853688),
(133, .endScan 0x30d7522b0a4853688),
(131, .endScan 0x30d7522b114853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_304_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [304]) t_a1033_584_304 = true := by
  simp only [t_a1033_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_296 : Tree := .layer 0x8104c2060d6e235113853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427321984650a8b9752306418 [(276, .endScan 0x105b88d4459c29b4406b6603550b8536885c04d708a970a6d1082e235115ce14da2016d28b8285c35b4420b70d44473853688416e2308ae70a6d1082d235116ce14da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430209840c16e23511670a6d108104c2060b711a88b3853688),
(274, .endScan 0x106b70d4445c29b4420d6e1a850b8536884d40d468a970a6d10835c351152e14da21b0aa8a1685c31b4420b70d4458b85368841adc308a970a6d10835a351162e14da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8432e643508ca15172ea460c838104c2060d6e1a888b853688),
(273, .endScan 0x14e135d428e14da202e0b1ba851c31b4405c163aa16386368841ae2308ad70a6d10d855450b18e18da2016d28b8231c35b4405384d70563853688606ea28ca470a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2070374a28ca3853688),
(259, .endScan 0x835b88d444e14da2171026b84a9c29b4420d711a89538536880a709aea2270a6d10835b86a214e14da2105b88d44c9c29b4420d6e23095385368841ad23513270a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2060d6e235113853688),
(162, .endScan 0x20d7117052b85368851b11708ac70a6d10035a76a844e18da2145c45c22d1c29b4420d691a88b3853688),
(161, .endScan 0xb88580d654e18da210e643528ca14f730a406c83835b86111ae14da2105b88c22d5c29b4420d6e2308ab853688),
(148, .endScan 0x20b711a88b385368843b2a5489905bd4c2190b2860b711a88b3853688),
(146, .endScan 0x20d6e1a850b85368843b2a5489905bd4c218932860d6e1a888b853688),
(145, .endScan 0x17058ea858e18da2181d28a32b1c29b4430374a28ca3853688),
(140, .endScan 0x146d08b8455c29b4420d711a88ab853688),
(138, .endScan 0x2e1911ac55c31b442e204d708ab853688),
(133, .endScan 0x20d6e2350a3853688),
(131, .endScan 0x20d6e235113853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_296_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [296]) t_a1033_584_296 = true := by
  simp only [t_a1033_584_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_290 : Tree := .layer 0x8104c20631ad235116853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x2b1711708b485368807adc06aa190a6d108e81b50a52a1cda2158c45c22ba429b44035b517050c86b688562e17088e90a6d10ac5c45116d214da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206b1711708b4853688),
(273, .endScan 0x6b46c406ac50c6d10c05d8dac28a18da211d206c14b5439b44231a918456e853688602ed6b40c50c6d10cf006d0b58a18da2180bb1b5071431b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ec8a24731411752e462a80d81058207017636b422863688),
(268, .endScan 0x2b1b11708ac853688563622e0a590a6d10af0068ca6aa18da21983a8a3296429b442b1b0b8446c85368856311708b590a6d10ac6c45116b214da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206b1b11708ac853688),
(261, .endScan 0x231ae22e0a5853688578819612d50c6d108c6c45c159614da2186151d588ac31b44231ae170465853688462e22e0b4b0a6d108c6b88a169614da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c20631ae22e0a5853688),
(161, .endScan 0xcf400d0b58a1ada210e643528ca14f730a406c838c6b46111ba14da2118b48c22d7429b44231ad2308ae853688),
(148, .endScan 0x231691a88b685368843b2a5489905bd4c2190b28631691a88b6853688),
(146, .endScan 0x231ad1a850e85368843b2a5489905bd4c2189328631ad1a888e853688),
(145, .endScan 0xcf500d0b58a18da21983a8a32b2429b443306ea28ca4853688),
(140, .endScan 0x158d88b8456429b44231a91a88ae853688),
(138, .endScan 0x15e206b8455431b4423a40da852a873688),
(133, .endScan 0x231ad2350a6853688),
(131, .endScan 0x231ad235116853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_290_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [290]) t_a1033_584_290 = true := by
  simp only [t_a1033_584_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_289 : Tree := .layer 0x8104c20631adc46115853688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213990cc2328545cba901b20c [(276, .endScan 0x118b711845ac29b4403d6e80650d85368857809a88a9d0a6d108c5c46115d614da2030ba517285c29b442316e1844758536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca18104c206316e2308b5853688),
(274, .endScan 0x118d6e18446c29b44231adc3050d85368847701b08a9b0a6d108c6b861153614da217616a01685c31b442316e18458d8536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca18104c20631adc3088d853688),
(266, .endScan 0xad6031c2caa18da215e216034b5431b4430154344dab8536885788580b3550c6d10ad6036161aa18da215e0b01ac35431b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c206bc42c06b2a863688),
(148, .endScan 0x2316e2308b585368843b2a5489905bd4c2190b286316e2308b5853688),
(146, .endScan 0x231adc3050d85368843b2a5489905bd4c2189328631adc3088d853688),
(145, .endScan 0xee0b1c859618da201ad71182b2c31b44035adc460a5863688),
(140, .endScan 0x118d7118456c29b44231ae2308ad853688),
(138, .endScan 0x1dc163a056c31b442bc409a88ae853688),
(133, .endScan 0x231adc460a5853688),
(131, .endScan 0x231adc46115853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_289_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [289]) t_a1033_584_289 = true := by
  simp only [t_a1033_584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_276 : Tree := .layer 0x8104c206316e235116853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(259, .endScan 0x3d6cc06b1185368857809ae12a30a6d108c5c46a255a14da2186a25d5888c29b442316e1a88568536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c206316e235116853688),
(146, .endScan 0x3d6c03553185368843b2a5489905bd4c21893286316e1a888e853688),
(145, .endScan 0xce8d00b958614da2198d28a32b0c29b44035b4a2e0a186b688),
(140, .endScan 0x118b88d4457429b44231711a88ae853688),
(138, .endScan 0x1d1911ac57431b442bc04d708a9853688),
(133, .endScan 0x3d6cc06aa1853688),
(131, .endScan 0x2316e235116853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_276_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [276]) t_a1033_584_276 = true := by
  simp only [t_a1033_584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_274 : Tree := .layer 0x8104c20631adc35111853688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x8c6b70d428614da211ea06a32b0c29b44231ae1a8561853688602ecad62230c6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c20631adc350a1853688),
(145, .endScan 0xcf5080ab58618da21983a0a32b2c29b442ec2d4035a1863688),
(140, .endScan 0x158da0b8454c29b44231ae1a88a9853688),
(138, .endScan 0x1dc321ac54c31b4423d40d468a9853688),
(133, .endScan 0x231adc350a1853688),
(131, .endScan 0x231adc35111853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_274_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [274]) t_a1033_584_274 = true := by
  simp only [t_a1033_584_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_273 : Tree := .layer 0x2104c207306e945194853688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x33074a28cac8536885632c4615590c6d10a11b06616b21cda21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2073074a28cac853688),
(266, .endScan 0x34709ae0ac86b688077058ea1590c6d10a29136616b214da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2043b82c7542c863688),
(140, .endScan 0x118d7118456c29b44231ae2308ad853688),
(138, .endScan 0x1dc163a856431b4403b82c7542c863688),
(133, .endScan 0x3017646d614863688),
(131, .endScan 0x30c68975614853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_273_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [273]) t_a1033_584_273 = true := by
  simp only [t_a1033_584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_268 : Tree := .layer 0x8104c20631ae235115853688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xf1b301ac5614da2186225ae0cac29b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206b1b422e115853688),
(138, .endScan 0x18ca9ba05ac31b4428194398975853688),
(133, .endScan 0x231ae2350a5853688),
(131, .endScan 0x231ae235115853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_268_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [268]) t_a1033_584_268 = true := by
  simp only [t_a1033_584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_266 : Tree := .layer 0x2104c206bc409ae115853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x3b86446b158636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212108c2043b86446b15863688),
(133, .endScan 0x2bc409ae0a5853688),
(131, .endScan 0x2bc409ae115853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_266_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [266]) t_a1033_584_266 = true := by
  simp only [t_a1033_584_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_261 : Tree := .layer 0x8104c20631adc46a14853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x231adc46a14853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_261_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [261]) t_a1033_584_261 = true := by
  simp only [t_a1033_584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584_259 : Tree := .layer 0x8104c20631adc46a22853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_259_ok : valid 1 (((base ++ [1033]) ++ [584]) ++ [259]) t_a1033_584_259 = true := by
  simp only [t_a1033_584_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_584 : Tree := .layer 0x0 0xc861d5902a6e1d90c14860ca90e64217350eca68421 [(546, t_a1033_584_546), (545, t_a1033_584_545), (532, t_a1033_584_532), (530, t_a1033_584_530), (517, t_a1033_584_517), (515, t_a1033_584_515), (324, t_a1033_584_324), (322, t_a1033_584_322), (321, t_a1033_584_321), (304, t_a1033_584_304), (296, t_a1033_584_296), (290, t_a1033_584_290), (289, t_a1033_584_289), (276, t_a1033_584_276), (274, t_a1033_584_274), (273, t_a1033_584_273), (268, t_a1033_584_268), (266, t_a1033_584_266), (261, t_a1033_584_261), (259, t_a1033_584_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_584_ok : valid 2 ((base ++ [1033]) ++ [584]) t_a1033_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_584_546_ok, t_a1033_584_545_ok, t_a1033_584_532_ok, t_a1033_584_530_ok, t_a1033_584_517_ok, t_a1033_584_515_ok, t_a1033_584_324_ok, t_a1033_584_322_ok, t_a1033_584_321_ok, t_a1033_584_304_ok, t_a1033_584_296_ok, t_a1033_584_290_ok, t_a1033_584_289_ok, t_a1033_584_276_ok, t_a1033_584_274_ok, t_a1033_584_273_ok, t_a1033_584_268_ok, t_a1033_584_266_ok, t_a1033_584_261_ok, t_a1033_584_259_ok, Bool.and_self]

private def t_a1033_578_560 : Tree := .layer 0x28883108210482045a70d3312c453688 0x8796543210ba8976543210c3cb2a19085d44bb2a1908595261c8c42e6a1d94490c2ca92f064217350eac86241 [(321, .endScan 0x5a7611e1644536885184a73c2c88a6d10a01dabd449114da214614e7a892229b4430a2635e1644536885184b9ea0c88a6d10a06d63d419114da2146129da872229b4428c21cf51644536880d6039e16c88a6d109a876543210ba9786543210cd43b2a19085d4bc32a190860412081c2898bb859114da2042090408d8d11d1ac88a6d10810482068c25cf50644536881082410340dac7a832229b4420412081a30873d459114da2102090408d6039e16c88a6d10810482068c2539ea24453688),
(296, .endScan 0xa70d3312d88a6d1014e1a662cb114da2029c3662596229b4406a0eaf092c4536880ba03b312d88a6d1014e13312eb114da202e1a662536229b4405386984aec4536885c2101eb2e88a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84342090408d603abc2588a6d1087321a94650a8b975230641c082410225c31cc536289b4428412081d70103b31b114da2042090408d05d5e10d88a6d1021048204538699896c453688),
(290, .endScan 0xa26236741b144da2184d410ee36289b4406ba0cc886c55368861303591ad8a26d101ae80e621b154da2100d7676036229b4406d448e8c6c453688613506919d8a26d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181048204682e39d06c513688408241037418077136289b44304120811ae80e621b154da2042090408da891d18d88a6d108104820709a83591ac513688),
(289, .endScan 0x5a70d3095c4536880b4e1a616388a6d10169c3612c7114da202ea0eb848e229b4428836a7505c5136886a2cc28d0b88a6d101b51651317114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482045a70d84b1c45368843990d4a328545cba901b20e8412081d459851a17114da2042090408da8b2898b88a6d10210482045a70d3095c453688),
(276, .endScan 0x6d4595898c4536885035d33a2188a6d101b516b1343114da20351ae74486229b4406d68918d4c4536880da89589a988a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19084841208182ec2e7443114da210eca95226417152e8642ca1210482046d4595898c453688),
(274, .endScan 0x1ae82e7443114da2128bb0cc586229b4405a36cec10c4536886a2e158d2188a6d10168da67053114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860412081806b767443114da210eca95226417152e8624ca1a10482075166158d0c453688),
(273, .endScan 0x2897607314c5136885106d4e6298a26d10a20dae7413144da2184d41ac6a6289b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908484120811a83767043154da210209040e13506b1a98a26d10810482068836a73a0c513688),
(268, .endScan 0xba83abc2488a6d101691a662cd114da202ea0d784d2229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84302090408ba83a3c2c88a6d10a10482045d41d5e124453688),
(266, .endScan 0x2d386cc4b2229b4405a70d98b244536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209040eb481a317488a6d10210482045a70d98964453688),
(261, .endScan 0x5a70d331644536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482045a70d33164453688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482045a70d3312c453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_560_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [560]) t_a1033_578_560 = true := by
  simp only [t_a1033_578_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_552 : Tree := .layer 0x18841104c1048207612d22b1a4453688 0x10f2ca864217512eca864218796543210ba8976543210b990cc232854dc3a918320cca92f064217350eac68241 [(529, .endScan 0x299165e0c842e6a1d58d04824209040810ed6662ca8a6d10a6459783210b9a875634120d322cbc19085cd43ab1a09048412081129d0662e9514da2042090408974c3314ca8a6d10a6459783210b9a875634120d322cbc19085cd43ab1a090699165e0c842e6a1d58d04826434f12a8c15316e068ca43987a6543210ba8976543210cc3d32a19085d44bb2a190858844104210482044a74c33165453688),
(321, .endScan 0x6a6681e1654536884185a76a2270a6d10dac00b1ac9514da218522eb0299c29b44051a53b51138536880ba0b9ea0c88a6d10170b33d419114da202e829da872229b4404a760e0b354536886a0dc05c627226d109a876543210ba9786543210cd43b2a19085d4bc32a190870412081830b4bd04b914da2082098408a353b4a2270a6d10c10482068c24af5066453688108241022e1667a832229b4428412081135073d04b514da210f52642ca815712ec8a4603810482045d0539ea24453688),
(304, .endScan 0x3506e085c639136886a0dc10a747226d10185ba83118e64da21a8b8217131c89b4405c70ba846391368809a8da828c7626d10a36a351118e14da2029c35c22b1c29b443507042e3639136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214104c207506e085c639136885082610345c31d4231c89b4420423081146bb0a518e44da2042098408bb0ba908c7226d104104c207506e085c63913688),
(290, .endScan 0x129d867059514da20353300e5d2a29b4436b000cea655136880d4e01cd64a8a6d10129d8662c9514da2025386705d2a29b4404bb0ce0a65453688094ec3415ca8a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482040c65d1e16545368810824103b414066e32a89b442841208112e0767059514da204209040897619c14ca8a6d10210482044a7619c165453688),
(289, .endScan 0x3086d1b511c453688014ed2ea2388a6d10dac00c1ac7514da2005d8dd4291c29b442883637511c4536886c25a28d0b88a6d10d85a451a47114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10482076b00306b1d45368843990d4a328545cba901b20f0412081d84b451a17114da218209040ec2d228d2388a6d10c1048207612d228d1c453688),
(276, .endScan 0x30968d9d10c45368841a8bae0a170a6d10da80631ac9514da2185176b0285c29b4430d05d5850d8536886c2d158d0c88a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848412081c25a367443114da210eca95226417152e8642ca1c10482076169158d24453688),
(274, .endScan 0xc2cc2e7443114da2106346b8295c29b4436b008c6b0d4536886148dac0a570a6d10c3583262c3614da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850413081975032c2c2e14da210eca95226417152e8624ca1c1048207612d158d0c453688),
(273, .endScan 0xba63750a38536880b30a7662c88a6d10c25c0e62c9514da2005d8dd4291c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860412081a20d8e7459114da204209040d108d3316cc8a6d10a10582070d603ab0a5853688),
(268, .endScan 0x6148bb581470a6d10d411768158e14da2005d8eb02b1c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209840d188d6e81470a6d102104c2070a45dac0a3853688),
(266, .endScan 0x1b58018c6b2a29b4420a70d98b254536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242090408b08bb382cc8a6d10c10482076b00318d65453688),
(261, .endScan 0x20a70d750a38536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2060c68bae0a3853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121048207086d1b3a24453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_552_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [552]) t_a1033_578_552 = true := by
  simp only [t_a1033_578_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_545 : Tree := .layer 0x18841104810482064035a76b03453688 0x8796543210ba8976543210c3cb2a19085d44bb2a19085cc86611942a6e1d480d906 [(532, .endScan 0x2848d915e2426ae1c914184e6434f12c8a15316e4a8c063c1048207602d32e1234536885091b22bc484d5c39228309e848d915e2426ae1c914184eca9512e42617314e24ca861654a8972130b98a71265430e0824103b0b48a3491a29b44204110811a514d1942f44da204209040dc04d2ea2168a6d10987a6543210ba8976543210cc3d32a19085d44bb2a19087088310821048204097697580b453688),
(321, .endScan 0xd699a0c2c68a6d101a5c31b444e14da202ed053a891a29b4428d48970523c536885c0698da2270a6d10b80335d448d14da2170134ba831a29b4428d843751234536880ba0a76a2468a6d10d690341ac8d14da21350eca86421752f0ca864219a876543210ba9786543210e082410306c2d3a095a29b4410416081b80d8d9444e14da218209040d1b092ea0c68a6d1087a93216540ab8976452301e082410226d41ba095a29b4408412081829d84c2d8d14da210f52642ca815712ec8a460321048206e00cd2ea23453688),
(304, .endScan 0x35a40d20d634536886b481a417468a6d10d690341ac8d14da202dc0ed4491a29b4405976070463b13688502ed3094c68a6d101a514d1918f44da2184d41a46b1a89b4435206906b634536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482075a40d20d634536884084a10340bae38231c89b4430415081bb5140c518e44da20420b0408da8d6908c7226d10210482075a40d20d63453688),
(296, .endScan 0x184368da891a29b4428a70d705238536886d60060d6568a6d1002ec6e8147614da2034d6914691a29b443612d1468634536886c2d228d2468a6d10129d8682cad14da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209040cd44c40ba568a6d1087321a94650a8b975230641908241023532603595a29b4430412081d84b451a18d14da2042090408b35c3510c68a6d10c1048207612d228d23453688),
(290, .endScan 0x30b611b50635136885c2e80898c6aa6d1003696dc418d44da2170981a46b1a89b442d1311b0a635136886828d7580c68a6d10b46834c298d14da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482040b66c750635136886082410346d05b8131a89b4430412081174c29d418d44da204209040d1b416c18c68a6d10a1048206e1350691a3513688),
(276, .endScan 0x3092d1b510b45368861351750a170a6d10d80b4cb848d14da2146a2598285e29b4428da0d6850b853688012ed7582168a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848412081905d85d442d14da210eca95226417152e8642ca121048204097697580b453688),
(274, .endScan 0x12d9b0d442d14da21741ae14285c29b4436105b6610b45368851a91660a478a6d10c2eb0642c2e14da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850416081d66a0642c2e14da210eca95226417152e8624ca1a10482060b46d3580b453688),
(273, .endScan 0x28d8c1ad0a38536885c0698d42c70a6d10174c29d448d14da2035bb108591c29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860412081a241b1d458d14da204209040d1a11a616c68a6d10210582068d8c1ad0a3853688),
(268, .endScan 0x51a912cc1478a6d101703289958f14da2146a44982b1e29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040d1b11ad81470a6d10210542068d489660a3c53688),
(266, .endScan 0x1b5b00306b1a29b4420b46c751234536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242090408ba117682c68a6d10c10482076105a6cc23453688),
(261, .endScan 0x2e835c450a38536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1058206e835c450a3853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121048207090da36a23453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_545_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [545]) t_a1033_578_545 = true := by
  simp only [t_a1033_578_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_532 : Tree := .layer 0x30883108210482040976973b01453688 0x21e5950c842ea25d950c8430f2ca864217512eca86421 [(321, .endScan 0x20b7611e16145368861351730a530a6d10940dabd448514da2146a2578290e29b4428da0d585298536885c04d5ea2428a6d10b809a5d438514da2005d2e7a890a29b4405c2ccf51214536885d80b18ba428a6d109a876543210ba9786543210cd43b2a19085d4bc32a190848412081980babd04a514da204209040c170b9e12528a6d1087a93216540ab89764523019082410225c2e7a094a29b440841208182ec23c2d8514da210f52642ca815712ec8a460321048206e02695ea21453688),
(304, .endScan 0x6d459589a145368807a8bae0a430a6d101b516b1348514da20351ae74290c29b4406d68918d614536880da89589ac28a6d101a514d1938744da2036a24746b0a29b4428da8d444e18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482046d459589a1453688108241037602c8c6b0a29b442841108116ec33a118644da2042090408da891d1ac28a6d10210482046d459589a1453688),
(296, .endScan 0xc25a367448514da2186a2eac290c29b4436a018c6b2c4536886145dac0a330a6d10a341ad614c614da2005dae76090a29b44059ae1a88e1453688097619c16528a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482066131158d2d45368843990d4a328545cba918320c8413081c2c176a146614da2042090408d6611e16528a6d102104820459ae19d121453688),
(290, .endScan 0x185a46ce832289b4406b6601cba145368801b5b5e20c8a26d101adc039ac8514da2025bb0cc590a29b4400da5ae0c654536885a341a615c28a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d082410205bb1ce832289b4430412081a3616bc099144da218209040ea06a73a0c8a26d10210482044b7619c161453688),
(289, .endScan 0x6125a36a2328a6d10c26a2ea146614da202ec299a88e229b4428d44b30519c5368851b41ad0a330a6d10025daeb046514da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e0824103b01699708e229b4421cc86a51942a2e5d480d9064209040812ed7582328a6d10210482040976975819453688),
(274, .endScan 0x12dd867443114da2004bb5ce890a29b4405d858f510c4536885c06b1ea2428a6d10136b05634a514da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848416081c26a35614a614da210eca95226417152e8624ca1210482040976b9d821453688),
(273, .endScan 0x28da0d6b0a18536880166d6662c28a6d1002cdae7448514da2185b06cc590a29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848412081b00d367458514da204209040d1a0d3316c28a6d10210582068da0d6b0a1853688),
(268, .endScan 0x51a8963c1438a6d101709447958714da2146a24782b0e29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040d1b0d6b81430a6d10210542068d44b1e0a1c53688),
(266, .endScan 0x146d418f0b2229b4425035d9d1214536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242090408ba0bb382c28a6d10c10482045d8531ea24453688),
(261, .endScan 0x309a8bab0a18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212105820709a8bab0a1853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121048207092d1b3a21453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_532_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [532]) t_a1033_578_532 = true := by
  simp only [t_a1033_578_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_529 : Tree := .layer 0x18841104a1048206d034876744453688 0x43cb2a19085d44bb2a190861e5950c842ea25d950c842 [(524, .endScan 0x291961e448c2e6a1c84d194348cb0f224617350e4268ca1a4658791230b9a872134650d232c3c89185cd43909a328691961e448c2e6a1c84d19438209040d1a606615d88a6d10a10482046b71118d254536884082410344c0ecc596229b4420412081c26a0d634a544da206434f30a8c15316e068c4a3987a6543210ba8976543210cc3d32a19085d44bb2a190858841104c10482068d3033316c453688),
(321, .endScan 0xd26b4863588a6d101acc318c55294da21b01642f0b6229b443602c35e12c4536886c0592bc0d88a6d101ac1ac781b114da21b016437076229b443614435e1254536880d28c6bc2588a6d101b5235614a644da21350eca86421752f0ca864219a876543210ba9786543210e0824103b082d2f096229b4430412081d80b0d784b114da210f52642ca815712ec8a460387a93216540ab8976452301e0824103b0161af096229b4421ea4c859502ae25d9148c070f52642ca815712ec8a4603c1048207602c86bc2c453688),
(304, .endScan 0x6d48d6b0a19136885781170cac3226d10c26b456318544da201eb46b8230c89b442bc08c35561913688078d1ae0ac3226d10165d81c1386c4da2035d01cc4b0aa9b4405c70ba84e19136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582046d48d6b0a1913688108261035e045c32b0c89b4420412081c26b456318544da20420984087ad1ae08c3226d102104c2043d4d1ae0a1913688),
(296, .endScan 0xa26a0ecc59114da202cc29d98b2229b4430970398b2c4536886d44203d6588a6d10a20dae7419114da2004dacce836229b44288363750e4453688094ec3316588a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181048204597623316445368843990d4a328545cba918320e0412081a20dae7419114da2042090408136b33a0d88a6d108104820459853b3a24453688),
(290, .endScan 0x185b08d9832a89b4406b4cc03ba44536880ba6173a0c2a26d101ad3807ac9114da21681a6ce832229b4404b76198a644536885a2623615c2a26d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d082410205b3639832a89b4408412081a341ae7418544da204209040d806d73a0c88a6d10210482044b4ec33164453688),
(289, .endScan 0xa34d419857114da21681a43b0ae229b4405d30a7511c4536885a06876a2388a6d10d441acd417114da20059b59a82e229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10482045d30a7511c45368843990d4a328545cba901b20f0412081d441acd417114da2042090408166d66a0b88a6d10a1048206d034876a1c453688),
(276, .endScan 0xa34a34cc53114da20059b5998a6229b4400b36b9d10c4536886a04bb3a2188a6d1002cda67453114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848412081b44d84cc53114da210eca95226417152e8642ca1210482040b36b33a0c453688),
(274, .endScan 0x592ec3314c4536885a0693662988a6d10174c2e7443114da21681a6ce886229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868412081b761200f53114da210eca95226417152e8624ca1c10482075106b33a0c453688),
(268, .endScan 0x51a606662d88a6d10b98d084359294da21b0161af0b2229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209040e16983662c88a6d10a1048206d0343b3a24453688),
(266, .endScan 0x1469a8398b2229b442d0348731744536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242090408ba117662c88a6d10c10482045d30a73a24453688),
(261, .endScan 0x6b30c606aca536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1048206d03487662c453688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10482068d3506662c453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_529_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [529]) t_a1033_578_529 = true := by
  simp only [t_a1033_578_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_524 : Tree := .layer 0x18846104210482046b4e823c2c453688 0x21e5950c842ea25d950c8430f2ca864217512eca86421 [(321, .endScan 0x5dac21e1644536886a0197382e88a6d10035333b859114da21b0a21af0b2229b4428d84af50644536885c0695ea0c88a6d10a3610dd439114da2146c0d7a892229b4406a740f0b644536880ba839e12588a6d109a876543210ba9786543210cd43b2a19085d4bc32a190870412081a3610bd459114da210f52642ca815712ec8a460387a93216540ab8976452301c3d4990b2a055c4bb229180e1ea4c859502ae25d9148c070f52642ca815712ec8a4603c10482068d8435ea24453688),
(304, .endScan 0x2ea0eaf092229b4405c01d1e564a536880ba835e13488a6d100f5a35c118644da2036a2262630da9b4406a35ce88644536880ba83ae11c88a6d10c2606b2359544da21a8b8217170c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c08241022ea0e8f0b2229b44104130810f0a72d419644da2102090408d05d59c0caa26d10a10482045d41d5e124453688),
(296, .endScan 0x1b0b088c6b6229b442506e19897445368841a835e12e88a6d10da88407acb114da21b0b0463536229b4406b300e6a6c4536886c2c220d5d88a6d101a9c039acb114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209040cd46203ba588a6d1087321a94650a8b975230641e0824103b51080f596229b4430412081d858231a9b114da2042090408d6601cd4d88a6d10c10482076161118d6c453688),
(290, .endScan 0x185b06ce830a89b4400b8dd1e16445368801b4b5e20caa26d101ad3807ac9114da2146c2c7a832229b4406b700e6a644536885c2606919caa26d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e082410206d29af032a89b4408412081a341ae7418544da204209040ea05d9ca0c88a6d10210482046b4e01cd64453688),
(289, .endScan 0x41ae06ea2388a6d10d4032ed057114da2106b81d44ae229b442d0343b511c4536880d69c2616388a6d101add04c297114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e082410306b81d44ae229b44084120811ad384c2c7114da2042090408d6e82614b88a6d10210482046b4e82615c453688),
(276, .endScan 0x8351ae7443114da21a812ece0a6229b4420d46ce894c4536886a04bb3a2188a6d10b80d63d443114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908484120818351ae7443114da210eca95226417152e8642ca1210482046b7411e14c453688),
(274, .endScan 0x106b85ce886229b443500cd9c16c45368841ae19d12988a6d10b40d367443114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209040dc01d63c2c88a6d10210482046b4e11e164453688),
(273, .endScan 0x616983662c88a6d10b98d084359294da2106b81cc4b6229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8438209040ec0586bc2c88a6d10a1048206d0343b3a24453688),
(266, .endScan 0x106d41af096229b442e00e91e16c4536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8438209040ec0586b83588a6d10c10482060d7039d12c453688),
(261, .endScan 0x25c0dc3312c4536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121048207500cbb382c453688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10482060d70373a24453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_524_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [524]) t_a1033_578_524 = true := by
  simp only [t_a1033_578_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_517 : Tree := .layer 0x18841104810482064035a76744453688 0x21e5950c842ea25d950c8430f2ca864217512eca86421 [(321, .endScan 0x5986b0863588a6d10980375784b114da20260650f2b6629b4426035c63154a536884c01ba3c2d88a6d10b00da5781b114da213006eb3076229b4428d8435e12545368809a8873c2d88a6d10d6903462c9914da21350eca86421752f0ca864219a876543210ba9786543210e082410306c2d2f096229b4421ea4c859502ae25d9148c070f52642ca815712ec8a460387a93216540ab8976452301c3d4990b2a055c4bb229180e1ea4c859502ae25d9148c070f52642ca815712ec8a460321048206600dd63c2c453688),
(304, .endScan 0x1ad206918b3229b4435a40d18b264536880b48d3317488a6d10af022e1919644da215ea0658530c89b44281ae99d0644536886b481a415cc8a6d10c26a087758544da2028d71c2a70c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba978654321090824103ad206918b3229b4420426081c06bad6118644da204209840d780b8628cb226d10210482075a40d23166453688),
(296, .endScan 0xb06b08cc5d114da2105386cc596229b4434044da855ca53688097087662d88a6d1012e136741b114da2005da5ce832229b4400a769750e44536880d4cc03965c8a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121048206d07683316445368810824102053b4b98b2229b442841208112e136741b114da2042090408176973a0c88a6d10a10482044b843b3a2c453688),
(290, .endScan 0x1a810dd9832a89b4400b66d9d0615136880171ba3c24a8a6d101ad3300ec9914da2026b85ce832229b4406b6601ca664536885c2e80899c2aa6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d082410368d060f132a89b4430412081174c29cc19544da20420904089a8d73a0c88a6d10210482046b4cc03966453688),
(289, .endScan 0xb30d611857114da2105a363a88e229b4404c0ca2e55cc536884806b4ec2b88a6d10900d6ed417114da2004bb4ba82e229b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482060b46c7511c45368843990d4a328545cba901b20e0412081900d6ed417114da204209040812ed2ea0b88a6d10810482064035a76a1c453688),
(276, .endScan 0xb30b30cc53114da21281aece886229b4404c2515e54cc53688012ed2e62988a6d10025dae7443114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848412081b60da0cc53114da210eca95226417152e8642ca1210482040976973a0c453688),
(274, .endScan 0x1661ac198a6229b4420b46d9d10c453688098182bcad98a6d10900d6ecc53114da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430eca95226417152e8624ca1810482064035bb3a0c453688),
(273, .endScan 0x13636601ab294da21201ad398d6229b442603631316ca536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086841208182d1b1cc4b114da214209040c168c6663588a6d10810482064035a7662c453688),
(268, .endScan 0x2606515e56629b442600eb5e12c4536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b04089b198075594a6d10c10842084c0ca2bcacc53688),
(266, .endScan 0x2502ec731644536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482060b46c73a24453688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c1048206cc3584662c453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_517_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [517]) t_a1033_578_517 = true := by
  simp only [t_a1033_578_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_321 : Tree := .layer 0x21048206e00cd2bd44453688 0x4bc190b2a055c4bb229180c9783216540ab8976452301cbc190b2a055c4bb229180e5e0c859502ae25d9148c06112eca86421752f0ca864218976543210ba9786543210cbc190b2a055c4bb229180e5e0c859502ae25d9148c072f0642ca815712ec8a46039783216540ab8976452301cbc190b2a055c4bb229180e5e0c859502ae25d9148c072f0642ca815712ec8a4603 [(176, .endScan 0xd690346359114da2152f0642ca815712ec8a4603168dabc418a44da2146b4678131489b4435a40d18d64453688),
(168, .endScan 0x51a5073c2c88a6d1087321a94650a7b9852306418a34a76a2350a6d10174173d419114da202e1667a832229b4405d0539ea24453688),
(162, .endScan 0xa3610d7859114da2160c0e7a0b2a29b443614435e1644536884d3c190b2a055c4bb229180e8d8435ea24453688),
(161, .endScan 0x5da0a7511c45368843990d4a32853dcc2901b20ee00cd7511c4536884d3c190b2a055c4bb229180ee00cd2ea1c453688),
(140, .endScan 0x146c46ae052c29b4428d4895e0a4c53688),
(138, .endScan 0x359862e0b1529b4405da0a5ea24453688),
(131, .endScan 0x6b4cd03c2c453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_321_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [321]) t_a1033_578_321 = true := by
  simp only [t_a1033_578_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_304 : Tree := .layer 0x210482075a40d231ac453688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(268, .endScan 0x7ad1ae2119226d10af0170c553244da2036a0d782a6489b4403d68d7044c9136880d70b9d0899226d100f51ae2153244da2036a35a4266489b442e8300ee34c5136880bb0ba90999226d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ea8c26551211752e648a20d2104c2043d68d7108c913688),
(266, .endScan 0x6b70c03a519226d10c06bad6113244da201cd86a42a6589b44309ad158c4c51368866351702a99226d1016ec33a113244da2176a2818a66489b4433b801a954c9136880a35d852999226d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ea8c26551211752e628a40dc104c2073b8503528c913688),
(261, .endScan 0x301aea6b08c9136886035d6b0899226d100f0a72d453244da201e169cb0a6489b442bd40cb0a4c91368857803961699226d10a05d71c133244da2034171ce8a6289b4428b863a84cc9136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206bd4039614c913688),
(259, .endScan 0x35a40d231ac4536886b481a31a588a6d101750757845214da2036a46b582a489b4435166158c548536880da8b2b10e88a6d10d69034833b114da2144c46ce8a6289b443506e085ccc9136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482075a40d231ac453688),
(168, .endScan 0x6a0dc10b8b9226d1087321a94650a7b9852306418b8e17508b9226d101351b505172c4da2146d46a222e429b443506e085c5c913688),
(162, .endScan 0x682e39d06c5136885d0601dc4d8a26d100f5235c11b244da2036a2474636229b44309a83591ac513688),
(161, .endScan 0xd690341ac7114da210e643528ca14f730a406c83a05da61297114da2034a29a322e689b4435a40d20d5c453688),
(148, .endScan 0x6d4595898c45368843b2a5489905bd4c2190b2846d4595898c453688),
(146, .endScan 0x2bd40cb0b0c85368843b2a5489905bd4c21893286bd40cb034c913688),
(145, .endScan 0xcc53851953244da2184d41ac6a6289b4403d4d1ae08c913688),
(140, .endScan 0x2ea0eaf052429b4405b81d9d124453688),
(138, .endScan 0x2c386cc2b2529b4435a40d18d64453688),
(133, .endScan 0x35a40d23174453688),
(131, .endScan 0x35a40d231ac453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_304_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [304]) t_a1033_578_304 = true := by
  simp only [t_a1033_578_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_296 : Tree := .layer 0xc1048207612d22b1a4453688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427321984650a8b9752306418 [(276, .endScan 0x184b46ce886229b4430d45d5850c8536886d40318d64a8a6d10c28bb58142e14da2146835ac287429b4400bb5cec10c4536880b35c3511988a6d1012ec3382c3514da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8642ac12104820459ae19d10c453688),
(274, .endScan 0x185985ce886229b442e1ae15850c8536886d60118d61a8a6d10c291b5814ae14da2186b064c586c29b4430b85ce890c4536886c25a28d1988a6d10d05c3312c3514da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ac1c1048207612d158d0c453688),
(273, .endScan 0x2e98dd428e14da2168d31182b1c29b44309703a8523a5368801763750a470a6d1002e9aea118e14da218582ed4231c29b4400ba6370563853688094ec33164a8a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212108c2040ba63750a3853688),
(259, .endScan 0xb86b88ac45214da212ea010f497229b4430a45dac113853688518c1ad622d0a6d109a89807719514da2130988ac6b2a29b4426a26205ce54536880d61c03ba1aa26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482066a26203ba5453688),
(162, .endScan 0xc65d1e1654536886d05019b8caa26d1012e0767059514da2025d8670532a29b4404a7619c165453688),
(161, .endScan 0xdac00c1ac7514da210e643528ca14f730a406c83d84b451a17114da21b0b48a348e229b443612d228d1c453688),
(148, .endScan 0x30968d9d10c45368843b2a5489905bd4c2190b2876169158d24453688),
(146, .endScan 0x25d40cb0b0b85368843b2a5489905bd4c21893287612d158d0c453688),
(145, .endScan 0xa20d8e7459114da2144234cc5b3229b4428c60d6b0a6853688),
(140, .endScan 0x146235ba051c29b4430a45dac0a3853688),
(138, .endScan 0x2c22ece0b3229b4436b00318d65453688),
(133, .endScan 0x2e1ae22b0a4853688),
(131, .endScan 0x3086d1b3a24453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_296_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [296]) t_a1033_578_296 = true := by
  simp only [t_a1033_578_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_290 : Tree := .layer 0x210482044b4ec3382c453688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x30b60d9c14c45368809a8d73a2188a6d10a3682b8353114da21a817672886229b442c036b9d10c45368809b515c1a988a6d10a3682d8333114da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482068da0b5c18c453688),
(273, .endScan 0x51a6a0e6298a26d10174c29cc53144da202e985ce826289b4428d06b9d04c51368809ae0738298aa6d10d40d4e7443144da202e9853a866289b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ec8b31424617152e4268ac1c10482045d30a73a0c513688),
(268, .endScan 0x30b60d9d04c5136885a34183c698a26d10a3682bc0d3144da2146835ce826289b4436a20ac634c51368851b0b5e0618a26d10a3682dc0b3144da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10482068da0b5e04c513688),
(261, .endScan 0x2d026c7314c513688016cdb3a098a26d1003694d7853144da2005b36398a6289b4400da535e14c513688016ec73a218a26d1002d9b1d433144da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482040b66c73a0c513688),
(161, .endScan 0x3696dc417144da210e643528ca14f730a406c83d051aeb017114da2168d069852e229b442e13506919c513688),
(148, .endScan 0xd4eb9d06451368843b2a5489905bd4c2190b2844b7619c14c453688),
(146, .endScan 0x4d70b9d10c45368843b2a5489905bd4c218932844d70b9d80c453688),
(145, .endScan 0x2d9b6641b144da2035b888c696229b4404b4ec33164453688),
(140, .endScan 0x185a46ce0b2229b4406b4e01cd64453688),
(138, .endScan 0x2e985cc8a6289b4400da5b5e20c513688),
(133, .endScan 0x6b4cc03974453688),
(131, .endScan 0x30b611b3a0c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_290_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [290]) t_a1033_578_290 = true := by
  simp only [t_a1033_578_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_289 : Tree := .layer 0x810482064035a76b03453688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213990cc2328545cba901b20c [(276, .endScan 0x184968da885a29b44309a8ba850b8536886c05a65c2468a6d10a3512cc142f14da2146d06b4285c29b4400976bac10b4536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca121048204097697580b453688),
(274, .endScan 0x25b361a885a29b442e835c2850b8536886c20b6cc2168a6d10a3522cc148f14da2185d60c8585c29b4404b761a890b4536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a10482060b46d3580b453688),
(266, .endScan 0xdad8018358d14da2105a363a891a29b4420d08b70563c536880ba614ea2468a6d10d8416d9818d14da21b016997091a29b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10482076105a6cc23453688),
(148, .endScan 0x2417617510b45368843b2a5489905bd4c2190b284097697580b453688),
(146, .endScan 0x359a8190b0b85368843b2a5489905bd4c218932860b46d3580b453688),
(145, .endScan 0xa241b1d458d14da2146846985b1a29b4428d8c1ad0a3853688),
(140, .endScan 0x146c46b6051c29b4428d489660a3c53688),
(138, .endScan 0x2e845da0b1a29b4436105a6cc23453688),
(133, .endScan 0x2e835c450a3853688),
(131, .endScan 0x3090da36a23453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_289_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [289]) t_a1033_578_289 = true := by
  simp only [t_a1033_578_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_276 : Tree := .layer 0x210482040976973b01453688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(259, .endScan 0x309a8bab11185368851b5063c2588a6d10a3512c7844714da2146d06b5888c29b4424a36198b614536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482064176173a21453688),
(146, .endScan 0x309a8d5852985368843b2a5489905bd4c218932840976b9d821453688),
(145, .endScan 0xb00d367458514da2146834cc5b0a29b4428da0d6b0a1853688),
(140, .endScan 0x146c35ae050c29b4428d44b1e0a1c53688),
(138, .endScan 0x2e82ece0b0a29b4405d8531ea24453688),
(133, .endScan 0x309a8bab0a1853688),
(131, .endScan 0x3092d1b3a21453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_276_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [276]) t_a1033_578_276 = true := by
  simp only [t_a1033_578_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_274 : Tree := .layer 0xa10482060b46d33b01453688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0xba0d70ac28614da2105a36ce890a29b442600e95e16545368849b0b407ac28a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820759a8193161853688),
(145, .endScan 0xa241b67458514da2184c46ac2b2c29b4430bac193161853688),
(140, .endScan 0x185d46ae050c29b4428d48b1e0a4c53688),
(138, .endScan 0x1b58400e6b2a29b4420d85b5e821453688),
(133, .endScan 0x2e835c2b0a1853688),
(131, .endScan 0x4b66c33a21453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_274_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [274]) t_a1033_578_274 = true := by
  simp only [t_a1033_578_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_273 : Tree := .layer 0x210582068d8c1ad614853688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x28d08d3316c45368860e0872a3594a6d10a3423662cb114da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482068d08d3316c453688),
(266, .endScan 0x28d740730ac8536885120d8e62d88a6d10a35c0e614b214da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482068906c73a2c453688),
(140, .endScan 0x146c46b5852429b4406b76213164853688),
(138, .endScan 0x2e845d98b2229b4405d30a73a24453688),
(133, .endScan 0x2e034c6a62c853688),
(131, .endScan 0x28d8c1ad614853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_273_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [273]) t_a1033_578_273 = true := by
  simp only [t_a1033_578_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_268 : Tree := .layer 0x210542068d48963c14c53688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x9a8d888c55294da21b3a01166aa429b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210582068d88d6b814853688),
(138, .endScan 0x1b0161ae0d6229b4428d4891e0acc53688),
(133, .endScan 0x5c0ca23cacc53688),
(131, .endScan 0x28d48963c14c53688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_268_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [268]) t_a1033_578_268 = true := by
  simp only [t_a1033_578_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_266 : Tree := .layer 0xc10482060d85a6bd04453688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x2e7300468aca536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482045d08bb382c453688),
(133, .endScan 0x20b46c73a24453688),
(131, .endScan 0x28d3507382c453688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_266_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [266]) t_a1033_578_266 = true := by
  simp only [t_a1033_578_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_261 : Tree := .layer 0xa1058206e835c45614853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e835c45614853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_261_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [261]) t_a1033_578_261 = true := by
  simp only [t_a1033_578_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578_259 : Tree := .layer 0x21048207090da36744453688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_259_ok : valid 1 (((base ++ [1033]) ++ [578]) ++ [259]) t_a1033_578_259 = true := by
  simp only [t_a1033_578_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_578 : Tree := .layer 0x0 0xf0ca864217512eca86421786543210ba897654321080 [(560, t_a1033_578_560), (552, t_a1033_578_552), (545, t_a1033_578_545), (532, t_a1033_578_532), (529, t_a1033_578_529), (524, t_a1033_578_524), (517, t_a1033_578_517), (321, t_a1033_578_321), (304, t_a1033_578_304), (296, t_a1033_578_296), (290, t_a1033_578_290), (289, t_a1033_578_289), (276, t_a1033_578_276), (274, t_a1033_578_274), (273, t_a1033_578_273), (268, t_a1033_578_268), (266, t_a1033_578_266), (261, t_a1033_578_261), (259, t_a1033_578_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_578_ok : valid 2 ((base ++ [1033]) ++ [578]) t_a1033_578 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_578_560_ok, t_a1033_578_552_ok, t_a1033_578_545_ok, t_a1033_578_532_ok, t_a1033_578_529_ok, t_a1033_578_524_ok, t_a1033_578_517_ok, t_a1033_578_321_ok, t_a1033_578_304_ok, t_a1033_578_296_ok, t_a1033_578_290_ok, t_a1033_578_289_ok, t_a1033_578_276_ok, t_a1033_578_274_ok, t_a1033_578_273_ok, t_a1033_578_268_ok, t_a1033_578_266_ok, t_a1033_578_261_ok, t_a1033_578_259_ok, Bool.and_self]

private def t_a1033_560_524 : Tree := .layer 0x288441042104c2043d651ae211913688 0x130e642ca815730ec8a46034c3990b2a055cc3b229180e61cc859502ae61d9148c0730e642ca815730ec8a460310f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842a8d2f026417350e6842ac1 [(296, .endScan 0x2e82ed484cc89b442e105c315599136886160ca8c6b3226d10174176a116644da21709821a9acc89b4406946b885599136880ba0bb10ab3226d10a341b03556644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242098408ba0bb52133226d1087321a94650a8b975230641908261022e82ed422cc89b4410413081b84c10d4d6644da2042098408d28d710ab3226d102104c2045d05da9099913688),
(290, .endScan 0x5d84203d553226d10b86846615a644da2036a8478194ca9b442e83101e5699136885d8401ea8d3226d109a873216540ab9786452301e128d10c5d32a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a082210385c0c4c694ca9b44084120811b5424631a654da21350e642ca815730ec8a4603c1044206ec2101eaa9913688),
(289, .endScan 0xdac1ad2133226d10bb09700556644da2036b01b82acc89b4426a1cc859502ae5e19148c0744c2ed422cc89b4426a1cc859502ae5e19148c07350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e082210236b01b82acc89b4420411081a26176a116644da21350e642ca815730ec8a4603210582046d60d69099913688),
(266, .endScan 0x36b01af054c89b4406950d583a99136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84302090408d2a1ab0753226d10c10442046d6035e0a9913688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2043d651ae211913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_524_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [524]) t_a1033_560_524 = true := by
  simp only [t_a1033_560_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_522 : Tree := .layer 0x28844104c104c2073b84a06a51913688 0x10f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842a8d2f026417350e6824ac1 [(296, .endScan 0x25da8a314cc89b442cc06ba845991368809ae1a90ab3226d1012ea36a116644da2186b05c0aacc89b4404d70d4855991368858361462ab3226d1012ec28c556644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84302098408976a28c533226d1087321a94650a8b975230641c082610225d46d422cc89b4420413081b06c05c556644da21020984089ae1a90ab3226d108104c2044bb5146299913688),
(290, .endScan 0x33b840352a99136886770806a8d3226d101b182bc15a644da219dc2018ab4c89b4428832ccd1a99136880dac15e08d3226d10a25d80c53a644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181058206e98601d4699136882082810236b0264694ca9b44204130810e5d85c11a644da210208840dd0601dc8d3226d10c104c2073b840352a9913688),
(289, .endScan 0x5da8940c533226d101a6b85a116644da201cd70c42b4c89b44069aea284599136885d88806aab3226d1016e986a116644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3990d4a328545cba901b20e0411081161d85c156644da2142088408b74c3508b3226d10c1054206ed44a06299913688),
(276, .endScan 0xb74c33a113226d10a261ae6152644da2034a36742a4c89b4405ba61985499136880d2e158ca93226d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84342088408b74c33a113226d10a10442045ba619d089913688),
(274, .endScan 0x331ac1702a9913688663582e08d3226d10cc682e055a644da215c1b01aa34c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908604160811a6b85611a644da210eca95226417152e8624ca1c104c20731ac1702a9913688),
(273, .endScan 0xd35d456113226d10ba61a80d52644da201cd70d42a4c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843020b0408d36a2b0a93226d108105820469aea2b089913688),
(268, .endScan 0x1cda8b8854c89b4406c25c9d0699136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84382088408d8ca2bc153226d108104c20439ae1a90a9913688),
(261, .endScan 0x69ae16b0899136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218105820469ae16b089913688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c1054206ed44a03c51913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_522_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [522]) t_a1033_560_522 = true := by
  simp only [t_a1033_560_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_515 : Tree := .layer 0x18844104210482075a421a4635853688 0x130e642ca815730ec8a4603261cc859502ae61d9148c0730e642ca815730ec8a46039873216540ab987645230188796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(296, .endScan 0xd4197042e6644da2029da84348cca9b443512e085c599136880b8c176a0b5226d10c2cb84a316a14da21469a8d442d429b44053a0d7095a8536886a0cc10bab3226d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642187321a94650a8b975230641908261022e305da82d489b4420413081c2cb84a316a14da204209840d1a6a3510b50a6d104104c2075065c10b99913688),
(290, .endScan 0xac638442ca664da219d20658494ca9b4428990d9d069913688513143662d3226d10b85984631aa14da21350e642ca81572f0c8a4603c25234433a654da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181048206614ac331299536884082410344c86ce834c89b44304140811ae901cc1aa54da21350e642ca815730ec8a460381048206898a1b3a29913688),
(289, .endScan 0xd690869067614da21ad210d068ec29b4405d603ae11a8536884d43990b2a055cbc3229180e0d48d6885a9936884d43990b2a055cbc3229180e6a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210482075a421a0d1d85368843990d4a328545cba901b20e0411081835235a216a64da21350e642ca815730ec8a4603210482075a421a419d853688),
(268, .endScan 0x2a61cc859502ae61d9148c062eb01af0d1429b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10502045d603abc22853688),
(266, .endScan 0x6b48434634b0a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a0408b0ea3662c50a6d10210482075a421a31a5853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_515_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [515]) t_a1033_560_515 = true := by
  simp only [t_a1033_560_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_296 : Tree := .layer 0x2104c2045c651b0313953688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427321984650a8b9752306418 [(276, .endScan 0x51a6a3511170a6d10a8973216540ab98764523018ba0da88a970a6d101a8d26a152e14da21512e642ca815730ec8a4603a8973216540ab98764523018ba0d708a970a6d10a34c30b152e14da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8642ac12104c2068d351a888b853688),
(274, .endScan 0x26b46d4145c89b4404d68da844b91368861ad0a89a170a6d101351b50552e44da216602ec0aa5c89b443097094654b8536880a741708ae70a6d10b301b0a552e44da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ac18104c2044d68da828b913688),
(273, .endScan 0x17182ed422e44da2146328d82a5c89b4404ba8da844b9136880ba0bb50897226d10171836a152e44da2026d41b82a5c89b4405c60bb054b9136880b8c1b08a972a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2045c60bb508b913688),
(259, .endScan 0x171946c0c4e54da2025da8a3129c89b4405d28d818539536880b8c176a0a7226d10135a36a094e44da21469a8d4429c29b44053a0d709538536880b8c1b032a72a6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2045c651b0313953688),
(162, .endScan 0xb0618e151ae44da214683606a35c89b4405c60d8446b95368844d3990b2a055cbc3229180c5c60d818ab953688),
(161, .endScan 0x30368d0652b85368843990d4a32853dcc2901b20c4d68d8146b91368844d3990b2a055cbc3229180c53a0d708ab853688),
(148, .endScan 0xa8973216540ab9786452301c3b2a5489905bd4c2190b2868d351a888b853688),
(146, .endScan 0x20d68da850b85368843b2a5489905bd4c218932844d68da828b913688),
(145, .endScan 0xc299851952e44da2026b81d42a5c89b4405c60bb508b913688),
(140, .endScan 0x2e946c0c45ca9b4405d28d8188b953688),
(138, .endScan 0x1ae12840e85ca9b4404bb514628b913688),
(133, .endScan 0x5c651b02a3953688),
(131, .endScan 0x5c651b0313953688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_296_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [296]) t_a1033_560_296 = true := by
  simp only [t_a1033_560_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_290 : Tree := .layer 0x2104c2043b8c1b0315953688 0x44b990b2a055cbc3229180d12eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421112e642ca815730ec8a4603 [(273, .endScan 0x1cbb037046c89b442a25cc859502ae61d9148c061cbb0b8226c89b4403d60d7044d913688544b990b2a055cc3b229180ea25cc859502ae61d9148c0774a3023266c89b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ec8b31424617152e4268ac18104c204397606e08d913688),
(268, .endScan 0xbb08407aa3644da2170d08cc2a6c89b4406d508f030d9536885d06203ca9b226d10bb0803d513644da21314e642ca81572f0c8a4603c251a218b3654da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1044206ec2101ea8d913688),
(261, .endScan 0xba5031cc23644da2174c300ea26c89b4403c21cb514d9136885706c40ca9b226d10cc6b05c113644da21314e642ca81572f0c8a4603a25d811933644da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582046c2cc53a0d913688),
(161, .endScan 0x2897603145d91368843990d4a32853dcc2901b20e88368b505d8536884c53990b2a055cbc3229180e897604629d913688),
(146, .endScan 0x201aad9d10d85368843b2a5489905bd4c21893286614e098d0d953688),
(145, .endScan 0xa8973216540ab9786452301d44b990b2a055cbc3229180c397606e08d913688),
(140, .endScan 0x1dd06c0c46ca9b4403ba0d8188d953688),
(138, .endScan 0x174c300caa6c89b4433b8403528d913688),
(133, .endScan 0x3b8c1b02a5953688),
(131, .endScan 0x3b8c1b0315953688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_290_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [290]) t_a1033_560_290 = true := by
  simp only [t_a1033_560_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_289 : Tree := .layer 0x210482075a421a41ab853688 0x112e642ca81572f0c8a460344b990b2a055cbc3229180e25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213990cc2328545cba901b20d12e642ca815730ec8a4603 [(274, .endScan 0x502e5a612970a6d10a8973216540ab9876452301dda81509a170a6d101b5a221312e54da21512e642ca815730ec8a4603a8973216540ab9876452301cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1210882068172d3094b853688),
(266, .endScan 0xd690868358e14da21ad210d05d1c29b4405868da85a38536884c53990b2a055cbc3229180eed40a84c638536884c53990b2a055cbc3229180e629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482075a421a0d63853688),
(146, .endScan 0xa8973216540ab9786452301c3b2a5489905bd4c218932868172d3094b853688),
(140, .endScan 0x2eb01d7051c29b4405ba03b50a3853688),
(138, .endScan 0x2c3a8d82b1c29b4435a421a0d63853688),
(133, .endScan 0x35a421a4173853688),
(131, .endScan 0x35a421a41ab853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_289_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [289]) t_a1033_560_289 = true := by
  simp only [t_a1033_560_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_268 : Tree := .layer 0xa10502045ba03b3a14853688 0x130e642ca815730ec8a460344bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x2a61cc859502ae61d9148c062eb01af0ca429b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502045d603abc14853688),
(138, .endScan 0x2e1418f2ba429b4405ba039d0b4853688),
(131, .endScan 0x5ba03b3a14853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_268_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [268]) t_a1033_560_268 = true := by
  simp only [t_a1033_560_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_266 : Tree := .layer 0x210482075a421a31ac853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x58751b30ac8536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212105020458751b30ac853688),
(133, .endScan 0x35a421a3174853688),
(131, .endScan 0x35a421a31ac853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_266_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [266]) t_a1033_560_266 = true := by
  simp only [t_a1033_560_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560_259 : Tree := .layer 0x210482075a421a4635853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_259_ok : valid 1 (((base ++ [1033]) ++ [560]) ++ [259]) t_a1033_560_259 = true := by
  simp only [t_a1033_560_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_560 : Tree := .layer 0x0 0x10e642ca815730ec8a460321cc859502ae61d9148c070e642ca815730ec8a4603873216540ab98764523018786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca8642143990b2a055cc3b229180c [(524, t_a1033_560_524), (522, t_a1033_560_522), (515, t_a1033_560_515), (296, t_a1033_560_296), (290, t_a1033_560_290), (289, t_a1033_560_289), (268, t_a1033_560_268), (266, t_a1033_560_266), (259, t_a1033_560_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_560_ok : valid 2 ((base ++ [1033]) ++ [560]) t_a1033_560 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_560_524_ok, t_a1033_560_522_ok, t_a1033_560_515_ok, t_a1033_560_296_ok, t_a1033_560_290_ok, t_a1033_560_289_ok, t_a1033_560_268_ok, t_a1033_560_266_ok, t_a1033_560_259_ok, Bool.and_self]

private def t_a1033_552_532 : Tree := .layer 0x308851042104c2045986b35811653688 0x12f0642ca815730ec8a460325e0c859502ae61d9148c072f0642ca815730ec8a460321e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842ca92f026417350e8642ac1 [(290, .endScan 0x160d70c2550b29b442c1ae1845616536885d40c81d4c8e26d10b05c309568594da2160d70c2a90b29b4436a059464646536880970d740ac2ca6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a0826103b0b4854632389b4410413081170b95c0991c4da208209840e1ad05518c8e26d102104c206c1ae184aa1653688),
(289, .endScan 0x2cc2e9a850b29b442d196830b198536880b30bb50a42ca6d10c2ca36a148594da2134f0642ca81572f0c8a4603c25a36a148594da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e082610384d41d0296b29b4421cc86a51942a2e5d480d90702098408970d7508c8ca6d102104c2045985d350a1653688),
(268, .endScan 0x18582ed6050b29b442a5e0c859502ae61d9148c0785c24a32b0b29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242098408d44d66a142ca6d102104c2070b05dac0a1653688),
(266, .endScan 0x184d41d6052b29b44251b02b0b256536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a040cb06143cac38a6d10c104c20709a83ac0a5653688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2045986b35811653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_532_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [532]) t_a1033_552_532 = true := by
  simp only [t_a1033_552_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_530 : Tree := .layer 0x30881104a104c2045970d35811653688 0x21e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842ca92f026417350e8624ac1 [(290, .endScan 0x2c1ae1442a179368859701b088c2ea6d10105d95d058594da2170d4210e90ba9b44009adda85216536886d40b28ca42ca6d10129c2e8159994da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a104c2075940da84617136885082610360d85c22b0b29b4430413081da882c1958594da2042118408136b740ac2ca6d10a104c206cb80d842a1753688),
(289, .endScan 0xb0e166a14cca6d10d7510642c6614da2004d6ed4290b29b4400ba6ba85216536880d355451a330a6d10c25a36a119194da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e082610384ba8d0294b29b4421cc86a51942a2e5d480d90642098408970d7508c8ca6d102104c2045870b350a6653688),
(276, .endScan 0x12e1ae9428594da21a0b46d4286329b4400bb59a85216536880b85d350a18ca6d10c3483262ca694da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086041308112e1ae9428594da210eca95226417152e8642ca18104c2044b86ba50a1653688),
(273, .endScan 0x30d641ab0a1a536885b84830cac2ca6d10c25d46a148594da2005d35d4290b29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850413081a20da2d458594da20420b040e18c1ab0acb0a6d10410582070d64193161a53688),
(268, .endScan 0x614c1b5814aca6d10d418368159594da2005d36b02b0b29b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84382098408d70966a142ca6d102104c2070a60dac0a5653688),
(266, .endScan 0x184ba8d6050b29b44261ad0a8d216536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a040cb08c03cacb8a6d10c104c20709751ac0a1653688),
(261, .endScan 0x2e1acc2b0a18536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1058206e1acc2b0a1853688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a104c2045970d35811653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_530_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [530]) t_a1033_552_530 = true := by
  simp only [t_a1033_552_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_529 : Tree := .layer 0x30881104a104c2045970c66a14653688 0x10f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(290, .endScan 0x160c68d8450ba9b442c18d1b05217536880b2e1b508c2e26d10b06a3611185d4da2004d6ed4232329b442dc06305521793688094e1ae0ac8ca6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210e084610384169d8232b89b4408413081166176a1185c4da2042098408970d7508c8ca6d102104c206c18d1b08a1753688),
(289, .endScan 0x165c31982b194da20203acc32ae529b4405970c7052c6536880135c660ad8ca6d10165c34c11b194da202cc3598236329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c104c207097507052c65368843990d4a328545cba901b20e8413081165c34c11b194da210f34642ca815712ec8a4603a104c2045970c660ac653688),
(276, .endScan 0x1661acd423194da21a8928d82a6329b4405986ba850c6536886160bb50a18ca6d101661a6a153194da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a1908484130811661acd423194da210eca95226417152e8642ca12104c2045986b3508c653688),
(274, .endScan 0x5970d3508c6536885a349860a98ca6d10c25d46a143194da2005d35d4286329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868413081b709061953194da210eca95226417152e8624ca1a104c2045970d3508c653688),
(268, .endScan 0x174c6ea148ca6d1014694e5859194da2005d31d42b2329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242118408174c6ea148ca6d102108c2040ba63750a4653688),
(266, .endScan 0x184ba83a852329b4435064a305746536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242090408b0857662c98a6d10c104c20709750750a4653688),
(261, .endScan 0x6985c606aca536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a104c206d1a4c460ac653688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a104c2045970c66a14653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_529_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [529]) t_a1033_552_529 = true := by
  simp only [t_a1033_552_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_515 : Tree := .layer 0x30881104a104c2045970c66b02653688 0x10f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(290, .endScan 0x2c18d1b03227536886d0516838c4e26d10b06a3606189d4da2160c68d84313a9b442c1ae1442627936885835c3094c4ca6d10129c35d058994da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a104c20759403b5062713688108261022cc2ed4831389b4428413081165c31d4189c4da210f34642ca815712ec8a46032104c206c18d1b0322753688),
(289, .endScan 0xb86b311446a14da202c385da891329b4400ba6375122653688618d946a2350a6d10161c2cd468994da202cc2e9a831329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c104c207097507412a65368843990d4a328545cba901b20e041308112cc35d418994da210f34642ca815712ec8a46032104c2045870ba6a22653688),
(276, .endScan 0x683694562154a6d10c26a0eb04a994da218582ed6085329b44309b0b2b10aa536885835c341614ca6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430eca95226417152e8642ca12104c2045986b3580a653688),
(274, .endScan 0x2e1acc2b10a853688612ea358214ca6d10c29836b04a994da2186b20d5885529b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868416081d35026ac42a94da210eca95226417152e8624ca1a104c2045970d3580a653688),
(273, .endScan 0x1a617181d8a94da2184ba83a891329b4400ba63751226536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848413081129c26d458994da20420a840d10d1a662c58a6d10a10582070976065622a53688),
(268, .endScan 0xd4182ed058994da2005d31d60b1329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864212104c2070a60bb5822653688),
(266, .endScan 0x5d30a08d2c4ca6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84242130408d30b8872c54a6d10c104c2070975075822653688),
(261, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a1058206e1acc45622853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_515_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [515]) t_a1033_552_515 = true := by
  simp only [t_a1033_552_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_290 : Tree := .layer 0x2104c206c18d1b0314753688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210f12642ca815712ec8a4603 [(273, .endScan 0xb2e18ea118e26d10d60c29c1531c4da202cb86d4226389b4405985da844c7136880b311b50a98e26d10c35a0aa3431c4da202cb86382a6389b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ec8b31424617152e4268ac1a104c2045970c7508c713688),
(268, .endScan 0x5985da908c7136886b00bb02a98e26d10c2cc10b8d31c4da202cc2ed4226389b443513054634c7136880b85cae0618e26d10026a76815b194da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2045985da908c713688),
(261, .endScan 0x359403b508c7136886d601551898e26d10034b8ad4531c4da2184169d82a6389b4435940da844c7136886c2d2151a18e26d10d6500ec1531c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c20759403b508c713688),
(161, .endScan 0x5970d8846c71368843990d4a32853dcc2901b20c09adda046c65368843cd190b2a055bcc3229180c4a70d740ac653688),
(148, .endScan 0x87a93216540ab7986452301c3b2a5489905bd4c2190b286c1ae184a8c653688),
(146, .endScan 0x341751a850c65368843b2a5489905bd4c21893286cb80d8428c753688),
(145, .endScan 0xd84b42071b1c4da2168d8182a863c9b442c18d1b088c753688),
(140, .endScan 0x160d46c0c463a9b442c1a8d8188c753688),
(138, .endScan 0x1ac185c0aa6389b442d830d81a8c713688),
(133, .endScan 0x2c18d1b02a4753688),
(131, .endScan 0x2c18d1b0314753688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_290_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [290]) t_a1033_552_290 = true := by
  simp only [t_a1033_552_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_289 : Tree := .layer 0x2104c2045870ba6a14653688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213990cc2328545cba901b20cf12642ca815712ec8a4603 [(274, .endScan 0x25986ba846329b4428a741705338536880135bb50a18ca6d1002e9aea143194da2034d5514685c29b4404b86ba850c6536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca18104c2044b30d7508c653688),
(266, .endScan 0xc25d41d029594da2130d6828692b29b4436828226565653688612ea0e0a4aca6d10c25d468119594da2184d41d02b2b29b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c20709750740a5653688),
(148, .endScan 0x87a93216540ab7986452301c3b2a5489905bd4c2190b2845985d3508c653688),
(146, .endScan 0x35d44190b0b85368843b2a5489905bd4c218932845870b350b4653688),
(145, .endScan 0x129c26c159594da2144346982b1e29b44069aaa451a3853688),
(140, .endScan 0x5d31ba852329b4400ba63750a4653688),
(138, .endScan 0x12c230a32b1e29b4405870bb50a4653688),
(133, .endScan 0x28a741ae0a3853688),
(131, .endScan 0x5870ba6a14653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_289_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [289]) t_a1033_552_289 = true := by
  simp only [t_a1033_552_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_276 : Tree := .layer 0x2104c2045986b35811653688 0x25e0c859502ae25d9148c064bc190b2a055c4bb229180e5e0c859502ae25d9148c0712eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190865e0c859502ae25d9148c06eca93026417152e8642ca1 [(140, .endScan 0x351359a850b29b4430b05dac0a1653688),
(138, .endScan 0x12c1850f2b0e29b44309a83ac0a5653688),
(131, .endScan 0x5986b35811653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_276_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [276]) t_a1033_552_276 = true := by
  simp only [t_a1033_552_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_274 : Tree := .layer 0xa104c2045970d35811653688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0xd35026ac28694da2130d6854690b29b44260661465656536884985a30cac2ca6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075d44193161853688),
(145, .endScan 0xa20da2d458594da2186306ac2b2c29b4430d64193161a53688),
(140, .endScan 0x35c259a850b29b4430a60dac0a5653688),
(138, .endScan 0x12c2300f2b2e29b44309751ac0a1653688),
(133, .endScan 0x2e1acc2b0a1853688),
(131, .endScan 0x5970d35811653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_274_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [274]) t_a1033_552_274 = true := by
  simp only [t_a1033_552_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_273 : Tree := .layer 0xa10582070976065614a53688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x28868d330acc536886105872a358ca6d10026b8ea14b194da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210542068868d330acc53688),
(266, .endScan 0x4a709b50ac6536885d3010a1ad8ca6d1002e98ea14b194da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2068836856a2c653688),
(140, .endScan 0x5d31ba852329b4400ba63750a4653688),
(138, .endScan 0x2c215d98b2629b44309750750a4653688),
(133, .endScan 0x6985c6262ca53688),
(131, .endScan 0x30976065614a53688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_273_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [273]) t_a1033_552_273 = true := by
  simp only [t_a1033_552_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_268 : Tree := .layer 0x2104c2070a60bb5814653688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x986b888c55294da2146306ba0aa329b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2046b84366a14653688),
(138, .endScan 0x30b31560d6329b4400ba63ac0ac653688),
(133, .endScan 0x35060bb40ac653688),
(131, .endScan 0x30a60bb5814653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_268_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [268]) t_a1033_552_268 = true := by
  simp only [t_a1033_552_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_266 : Tree := .layer 0xc104c2070975075814653688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x6985c438aca536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210502065846143cacc53688),
(133, .endScan 0x261ad0551a4653688),
(131, .endScan 0x30975075814653688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_266_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [266]) t_a1033_552_266 = true := by
  simp only [t_a1033_552_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_261 : Tree := .layer 0xa1058206e1acc45614853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e1acc45614853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_261_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [261]) t_a1033_552_261 = true := by
  simp only [t_a1033_552_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552_259 : Tree := .layer 0xa104c2045970c66b02653688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_259_ok : valid 1 (((base ++ [1033]) ++ [552]) ++ [259]) t_a1033_552_259 = true := by
  simp only [t_a1033_552_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_552 : Tree := .layer 0x0 0x1e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842321874650a9b8752306418 [(532, t_a1033_552_532), (530, t_a1033_552_530), (529, t_a1033_552_529), (515, t_a1033_552_515), (290, t_a1033_552_290), (289, t_a1033_552_289), (276, t_a1033_552_276), (274, t_a1033_552_274), (273, t_a1033_552_273), (268, t_a1033_552_268), (266, t_a1033_552_266), (261, t_a1033_552_261), (259, t_a1033_552_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_552_ok : valid 2 ((base ++ [1033]) ++ [552]) t_a1033_552 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_552_532_ok, t_a1033_552_530_ok, t_a1033_552_529_ok, t_a1033_552_515_ok, t_a1033_552_290_ok, t_a1033_552_289_ok, t_a1033_552_276_ok, t_a1033_552_274_ok, t_a1033_552_273_ok, t_a1033_552_268_ok, t_a1033_552_266_ok, t_a1033_552_261_ok, t_a1033_552_259_ok, Bool.and_self]

private def t_a1033_546_529 : Tree := .layer 0x18841104a10582068d35c0d611913688 0x12f0642ca815730ec8a460325e0c859502ae61d9148c072f0642ca815730ec8a460343cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842c8b0f224617350e4268ac1 [(289, .endScan 0x28d35c0d0999136880ba61a942b3226d10a369684316644da21469b0b422cc89b4405da1405d599136884d3c190b2a055cbc3229180e6a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542068da5a10c5991368843990d4a328545cba901b20c84120811768501756644da2134f0642ca815730ec8a4603a10582068d35c0d099913688),
(268, .endScan 0x1469b0b5844c89b442a5e0c859502ae61d9148c07469b0ac2a4c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040d1a6c2d6113226d10210582068d3616b089913688),
(266, .endScan 0x1469ae15844c89b442dda0403d499136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209040dbb40807a93226d10410542068da5a13189913688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10582068d35c0d611913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_529_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [529]) t_a1033_546_529 = true := by
  simp only [t_a1033_546_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_524 : Tree := .layer 0x18845104210582068d3616b211913688 0x8793216540ab8976452301a1e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(289, .endScan 0x1469b0b484cc89b44351a0b9035991368851b442e06b3226d10a34d85a116644da20059aed422cc89b44261e8c859502ade619148c07350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a082a10370b06431acc89b442842108102cd76a116644da2130f4642ca815712ec8a4603210582068d36169099913688),
(274, .endScan 0x59aece844c89b442d130d9854991368851a0c9ea293226d1002cd766152644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434208840da261b30a93226d10a10842040b35d9d089913688),
(273, .endScan 0x51a6c2d6113226d10a340b5cc52644da2146816af0a4c89b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040d1a6c2b0a93226d10210582068d3616b089913688),
(266, .endScan 0x146d10af034c89b4428d0629e1699136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842820884081acc53a353226d10c10482068da215e069913688),
(261, .endScan 0x351a0b930699136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214105820751a0b93069913688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582068d3616b211913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_524_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [524]) t_a1033_546_524 = true := by
  simp only [t_a1033_546_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_517 : Tree := .layer 0x1884510441058206dda018a629913688 0x8793216540ab8976452301a1e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(289, .endScan 0x2dda018a1599136886d6c02a18b3226d100369715456644da2006d2dc50acc89b4436b60050d599136884c3d190b2a055bcc3229180e6a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542076b60150c5991368843990d4a328545cba901b20d0415081dad8014356644da2130f4642ca815712ec8a460341058206dda018a159913688),
(274, .endScan 0x173980b7044c89b442e73017054991368801b446bc2d3226d1001d9b55852644da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430eca95226417152e8624ca1c104c206e73016e089913688),
(273, .endScan 0x19cd69032a644da2006d2dc9834c89b4400da5c531699136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850413081d98968431a644da210f52642ca815712ec8a4603410582040da5b8a629913688),
(268, .endScan 0x183d28285d4c89b4400da5c9d0699136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8438211840e0e0a761553226d10410582040da5c53a29913688),
(266, .endScan 0x2dda01931499136884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542076b60153189913688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c104c206e73006dc11913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_517_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [517]) t_a1033_546_517 = true := by
  simp only [t_a1033_546_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_289 : Tree := .layer 0x41054206e135a0a233913688 0x43c990b2a055bcc3229180e25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213990cc2328545cba901b20d0f2642ca815712ec8a4603 [(274, .endScan 0x6945d4611170a6d10d2d1b01542e14da21a0176a22a5c29b4434a2e14458b8536886a3583216170a6d10987a3216540ab7986452301cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a10582074a2ec2888b853688),
(266, .endScan 0x36b28a01c8b9136886d6c02a1897226d10d80942a752e44da2146d2d08625c89b4406b3040dd4b9136884c3d190b2a055bcc3229180e629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1048206dda0401b8b913688),
(146, .endScan 0x34ba81a850b85368843b2a5489905bd4c218932874a2ec2888b853688),
(145, .endScan 0x87a93216540ab7986452301c3d4990b2a055bcc3229180ee13142d18b913688),
(140, .endScan 0x1709a8288d5c89b442e1350511ab913688),
(138, .endScan 0x16e840d82a5c89b442dda0401b8b913688),
(133, .endScan 0x2d026c0ad4b913688),
(131, .endScan 0x2e135a0a233913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_289_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [289]) t_a1033_546_289 = true := by
  simp only [t_a1033_546_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_274 : Tree := .layer 0xc1044206cd81a03d11953688 0x3c4990b2a055bc4b229180e25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x34ba81ab0a185368868f50151ac30a6d10d1e1421758614da212f14642ca8156f12c8a460398a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582074ba81ab0a1853688),
(140, .endScan 0x166c280f444ca9b442cd8501e889953688),
(138, .endScan 0x1a3d4054694c29b4404d7059d829853688),
(133, .endScan 0x2cd81a03ca1953688),
(131, .endScan 0x2cd81a03d11953688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_274_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [274]) t_a1033_546_274 = true := by
  simp only [t_a1033_546_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_273 : Tree := .layer 0x210482046b4c5807ac853688 0x25e0c859502ae25d9148c0644bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190865e0c859502ae25d9148c072f0642ca815712ec8a4603 [(140, .endScan 0x35a5601eb2429b4406b4ac03d64853688),
(138, .endScan 0x16ed0201ea4c89b4428da5a13189913688),
(131, .endScan 0x6b4c5807ac853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_273_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [273]) t_a1033_546_273 = true := by
  simp only [t_a1033_546_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_268 : Tree := .layer 0x210482046b4ac039ac853688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x1a8d484e5d214da21469b0ac82ac89b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482046b4ac039ac853688),
(138, .endScan 0x17012e4c8c6c89b442873617108d913688),
(133, .endScan 0x6a352139ac853688),
(131, .endScan 0x6b4ac039ac853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_268_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [268]) t_a1033_546_268 = true := by
  simp only [t_a1033_546_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_266 : Tree := .layer 0x4104c2068766c16229913688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x2dd30c032a99136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1044206dd081b30a9913688),
(133, .endScan 0x36b60153189913688),
(131, .endScan 0x36728a05391913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_266_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [266]) t_a1033_546_266 = true := by
  simp only [t_a1033_546_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_261 : Tree := .layer 0x210882086a34a42735853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x6a34a42735853688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_261_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [261]) t_a1033_546_261 = true := by
  simp only [t_a1033_546_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546_259 : Tree := .layer 0x210482046b4c580735853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_259_ok : valid 1 (((base ++ [1033]) ++ [546]) ++ [259]) t_a1033_546_259 = true := by
  simp only [t_a1033_546_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_546 : Tree := .layer 0x0 0x783216540ab89764523019e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca864210f0642ca815730ec8a4603 [(529, t_a1033_546_529), (524, t_a1033_546_524), (517, t_a1033_546_517), (289, t_a1033_546_289), (274, t_a1033_546_274), (273, t_a1033_546_273), (268, t_a1033_546_268), (266, t_a1033_546_266), (261, t_a1033_546_261), (259, t_a1033_546_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_546_ok : valid 2 ((base ++ [1033]) ++ [546]) t_a1033_546 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_546_529_ok, t_a1033_546_524_ok, t_a1033_546_517_ok, t_a1033_546_289_ok, t_a1033_546_274_ok, t_a1033_546_273_ok, t_a1033_546_268_ok, t_a1033_546_266_ok, t_a1033_546_261_ok, t_a1033_546_259_ok, Bool.and_self]

private def t_a1033_545 : Tree := .layer 0x0 0x1e0c859502ae25d9148c06783216540ab8976452301bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421190c3a32854dc3a901b20cf0642ca815730ec8a4603 [(530, .layer 0x18841104410582070bac832829653688 0x12f0642ca815730ec8a460325e0c859502ae61d9148c072f0642ca815730ec8a46038796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c842eca93026417350e8624ca1 [(268, .endScan 0x146a70b3052329b442a5e0c859502ae61d9148c0746a70982b2329b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843020b040cc2e1aca142ca6d10210542068d4e1660a4653688),
(266, .endScan 0x146d2d13050b29b4425da8150d216536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a040cba1180cacaca6d10c10542068da5a260a1653688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10582070bac835811653688)]),
(522, .layer 0x18841104c10482076b6040c1ac653688 0x21e4c859502ae25d9148c068793216540ab8976452301c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(274, .endScan 0xdaca281323194da212ed40a8686329b4420d0e17056c6536884c3d190b2a055bcc3229180e6a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850415081976a054343194da210eca95226417152e8624ca1c10482076b60420d4c653688),
(268, .endScan 0x106870b7056329b4426035c5512c6536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040c1b1a34a158ca6d10210502060d0e16e0ac653688),
(261, .endScan 0x26b7018a1646536884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410582066b7018a164653688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10542076b28a08994653688)]),
(274, .layer 0x410582070bac832829653688 0x25e0c859502ae25d9148c064bc190b2a055c4bb229180e25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190865e0c859502ae25d9148c06eca93026417152e8624ca1 [(140, .endScan 0x130b86b2850b29b4428d4e1660a4653688),
(138, .endScan 0x12e846032b2b29b4428da5a260a1653688),
(131, .endScan 0x30bac835811653688)]),
(268, .layer 0x210542068d4e12cc14653688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x9a8d711055194da2146c60d60aa329b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582066170c6ca14653688),
(138, .endScan 0x1b0154360d6329b4428d4e1260ac653688),
(133, .endScan 0x5c0e944cac653688),
(131, .endScan 0x28d4e12cc14653688)]),
(266, .layer 0xc10542068da5a0cc14653688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x6b30b888ac6536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210502065d08c28cac653688),
(133, .endScan 0x26b7018a164653688),
(131, .endScan 0x28da5a0cc14653688)]),
(261, .layer 0xa1058206e835988a14653688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e835988a14653688)]),
(259, .layer 0xa1058206e13518cb02653688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_545_ok : valid 2 ((base ++ [1033]) ++ [545]) t_a1033_545 = true := by
  simp only [t_a1033_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_524 : Tree := .layer 0x0 0x21cc859502ae61d9148c06786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842 [(515, .layer 0x18841104810582066170c6c742853688 0x130e642ca815730ec8a460343cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(266, .endScan 0x4c0598d63550a6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424212040cc0598d63550a6d10210582068d8c1ab82a853688)]),
(266, .layer 0x210542068d4e123c15853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x2602cc6b0b58536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048207602a86b835853688),
(133, .endScan 0x2e034c5382d853688),
(131, .endScan 0x28d4e123c15853688)]),
(259, .layer 0x210542068d4e12c782853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_524_ok : valid 2 ((base ++ [1033]) ++ [524]) t_a1033_524 = true := by
  simp only [t_a1033_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_522 : Tree := .layer 0x0 0xf0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842 [(517, .layer 0x18846104210502065d08c28795853688 0x8796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca864218796543210ba8976543210c3cb2a19085d44bb2a190861e5950c842ea25d950c8430f2ca864217512eca86421 [(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210982046b30b88715853688)]),
(261, .layer 0x410582066b7018a62c853688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x26b7018a62c853688)]),
(259, .layer 0xc10542068da5a0c782853688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_522_ok : valid 2 ((base ++ [1033]) ++ [522]) t_a1033_522 = true := by
  simp only [t_a1033_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033_515 : Tree := .layer 0x0 0x1e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_515_ok : valid 2 ((base ++ [1033]) ++ [515]) t_a1033_515 = true := by
  simp only [t_a1033_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_a1033 : Tree := .layer 0x0 0x1cc859502ae61d9148c063990b2a055cc3b229180dcc859502ae61d9148c06e642ca815730ec8a4603073216540ab98764523019cc859502ae61d9148c06 [(584, t_a1033_584), (578, t_a1033_578), (560, t_a1033_560), (552, t_a1033_552), (546, t_a1033_546), (545, t_a1033_545), (524, t_a1033_524), (522, t_a1033_522), (515, t_a1033_515)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_a1033_ok : valid 3 (base ++ [1033]) t_a1033 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_a1033_584_ok, t_a1033_578_ok, t_a1033_560_ok, t_a1033_552_ok, t_a1033_546_ok, t_a1033_545_ok, t_a1033_524_ok, t_a1033_522_ok, t_a1033_515_ok, Bool.and_self]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x32291885d4c3ab10a1859148c42ea61d58850c232291885d4c3ab10a18432291885d4c3ab10a1859148c42ea61d58850c2c8a46217530eac428616452310ba9875621430832291885d4c3ab10a184 = some (0, [1034, 1033, 584, 580, 578, 577, 532, 530, 529, 522, 521]) :=
  by decide +kernel

private theorem all_first (a : Nat) (ha : a ∈ [1034, 1033, 584, 580, 578, 577, 532, 530, 529, 522, 521]) (hge : 584 ≤ a) (hcond : 1033 ≤ a) :
    ∃ t, valid 3 (base ++ [a]) t = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t_a1034_ok⟩
  · exact ⟨_, t_a1033_ok⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private theorem finish : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hac : 1033 ≤ a := by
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

end E19InsideH3_1

open E19InsideH3_1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := finish
