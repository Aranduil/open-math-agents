import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH2_2

open private Shape Shape.lo Shape.hi Shape.bound Shape.size Shape.nodup Shape.linear
  Maximal PaintCertificate nextBlocks nextBlocks_mem eligible eligible_true smaller smaller_false
  maximal_prefix clearBit clearBit_zero_iff count12 pop pop_eq ordered_digits digit
  required missing Group verifies paint_of_verifies sameRows badRows readMask rowOrder better
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def base : List Nat := [3968,2144,2072,2054]

private def allowed : List Nat :=
  ((List.range 2054).reverse).filter fun a =>
    128 ≤ a && pop a == 3 && base.all (fun b => clearBit (b &&& a) == 0)

private def smallPool : List Nat := [1104, 1096, 1092, 1090, 1089, 1072, 1064, 1060, 1058, 1057, 1044, 1042, 1041, 1036, 1034, 1033, 1029, 1027, 592, 584, 580, 578, 577, 560, 552, 548, 546, 545, 532, 530, 529, 524, 522, 521, 517, 515, 336, 328, 324, 322, 321, 304, 296, 292, 290, 289, 276, 274, 273, 268, 266, 265, 261, 259, 208, 200, 196, 194, 193, 176, 168, 164, 162, 161, 148, 146, 145, 140, 138, 137, 133, 131]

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
    (hb : 128 ≤ b ∧ b < 2054 ∧ pop b = 3)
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
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 2054 ∧ pop b = 3)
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
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 2054 ∧ pop b = 3)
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

private theorem prefix_data {tail : List Nat} (hs : Shape ([3968,2144] ++ tail))
    (hm : Maximal ([3968,2144] ++ tail))
    (hc : outsideCount tail = 0) (h2 : tail.getD 1 0 = 2054) :
    ∃ ts, [3968,2144] ++ tail = base ++ ts ∧
      ∀ b ∈ ts, 128 ≤ b ∧ b < 2054 ∧ pop b = 3 := by
  have hlo := Shape.lo hs
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo
  have hpop := branch_triples hs hm
  have hin := inside_ge hc
  rcases tail with _ | ⟨a, _ | ⟨b, ts⟩⟩ <;> try simp at hlo
  have hb : b = 2054 := h2
  subst b
  have ham := nextBlocks_mem hs hm (by decide : ([3968,2144] : List Nat).head? = some 3968)
  have hab := triple_lt hs hm (hpop a (by simp)) (hpop 2054 (by simp)) (by simp)
  have ha : a ∈ [2072] := firstMask ▸ List.mem_filter.mpr ⟨ham, by simp [hab]⟩
  simp only [List.mem_singleton] at ha
  subst a
  refine ⟨ts, rfl, fun x hx => ⟨hin x (by simp [hx]), ?_, hpop x (by simp [hx])⟩⟩
  exact triple_lt (pre := [3968,2144,2072]) hs hm (by decide) (hpop x (by simp [hx])) hx

private def t_c1104_d1057_584_529_324 : Tree := .layer 0x2104c206b18dd00d52323688 0xeca93042617152e42ca6817654982130b8a972165430bb2a4c11885c54bb290a185d95224c842e2a5d58d0842eca91264217152eac86421 [(265, .endScan 0x946350c2c68ccda21851b4a688d189b442883558585a3336885c35500b8b4646d10ba614117468c4da2185c253468d189b443094d18689a32b6886176a0d1234626d10c2eb0113568c4da2186b502268d195b4406940b8e95a3136884a31430b2b4666d1021048206518d430b1a333688),
(259, .endScan 0xd60d8521d88c4da2184bb506871189b4430976a2b0623136885135c0e62c4626d100e6a31b8588c4da201ea2e37091189b4433946045d623136886176a0d6244626d101661a9d4388c4da20e6170235b1189b4430976a0b1623136885730c08d6c4626d10410582070976a0d622313688),
(194, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18906a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18906b18e806aaa323688),
(193, .endScan 0x39a8d7086a3136880770d2e08d4646d100ee235c14a8c8da2185c252c695189b4430b30a58d2a3136886176a0b1254626d10c2e161133a8c4da202e390ac495199b44039a8d4e12a313688),
(176, .endScan 0xf0b8523451195b4428c72a0396233368861ad40899c4656d1087654a93120b7a984356120c3b2a5498905bd4c21ab1085e170a468a232b688),
(168, .endScan 0x30b8586899a3136880b85d0ea234626d10854a9763120b97a83465120c2a54bb18905cbd41a3290870b8586899a313688),
(164, .endScan 0x28d468731623136886176a0d11c4626d1087654a92130b7a982156340c3b2a5490985bd4c10ab21870bb506b122313688),
(162, .endScan 0x3d4686e12a3136886129a30d1a4656d1087654a92130b7a981256340c3b2a5490985bd4c092b2187094d183d1232b688),
(148, .endScan 0x1ea2e37051191b4430b84a68ce231368843b2a5489905bd4c2190b2870b84a6b1a2313688),
(146, .endScan 0x158c6e032b1191b442e985045ce231368843b2a5489905bd4c218932873a0d185ca2323688),
(140, .endScan 0x158d7403545191b442b1ae806a8a323688),
(138, .endScan 0x1851b4b5885189b442bd05186a8a323688),
(137, .endScan 0x2518d430b1a333688),
(133, .endScan 0x30a3694d622313688),
(131, .endScan 0x2b18dd00d52323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_324_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [324]) t_c1104_d1057_584_529_324 = true := by
  simp only [t_c1104_d1057_584_529_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_321 : Tree := .layer 0x410582046ca8b3170232b688 0x225d950c842ea5e1950c8420 [(304, .endScan 0x150da52c4c8cada2034a6a18479195b440696a19887232b6880cad80b1a64656d10625c291a2c8cada2025350c3479195b442629d950c842ea5e1950c842eca951264217152eac8642121058204694d43313232b688),
(296, .endScan 0x6545d0e11a32b6880ca8ba18334656d1054a89763120b987a3465210ea0e428d234656d10c25c291a268cada2025350c34cd195b442629d950c842ea5e1950c842eca951264217152eac684212104c207510e428d1a32b688),
(292, .endScan 0x30d4d43312232b6886029aa66344656d10c35350c2388cada2036a42cc4b1195b4430d6a19886232b6880d71c8312c4656d10c31a8662588cada2186a68cc451195b4405c72a308e232b6880d4d4331344656d1098a76543210ba9786543120cc53b2a19085d4bc32a19085d952a248c42e2a5d5884d02eca951246217152eac42861210582070d4d43312232b688),
(276, .endScan 0x35872a1899195b4406c8598b12a32b6886015d29c1c4656d100f2a35c2188cada201dd9518431195b4403b8e43096232b6880771d461144656d100f51a9c2288cada21a8390a3471195b440656c058da232b6884c53b2a19085d4bc32a18906629d950c842ea5e1950c8430eca95226417152e8642ca12104c2043b8e54612232b688),
(268, .endScan 0x1acd950c428cada20305b4a5895195b4430d2d4308ca32b6880da50b31294656d100c6b95d0428cada201dd9518485195b44031ae97408a32b68861ad4331214656d10d44c851a328cada2034b50cc4c5195b442629d950c842ea5e1950c483314eca86421752f0ca864212104c20431ae52e80a32b688),
(176, .endScan 0xa86d296264656d1086754a93120b7a984356210c3b2a5498905bd4c21ab1084694d43313232b688),
(168, .endScan 0x6545d0e11a32b68842a54bb18905cbd41a329087510e428d1a32b688),
(164, .endScan 0x3d28d4e11232b6886146d2981a4656d1087654a92130b7a982156340c3b2a5490985bd4c10ab21870a3694b81232b688),
(148, .endScan 0x18686a19895195b44300ae94e0e232b68843b2a5489905bd4c2190b2843b8e54612232b688),
(140, .endScan 0x359b2a1885195b44031ae52e80a32b688),
(137, .endScan 0x30d29a8611a32b688),
(133, .endScan 0x6ca8b3162232b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_321_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [321]) t_c1104_d1057_584_529_321 = true := by
  simp only [t_c1104_d1057_584_529_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_304 : Tree := .layer 0x8104c205ac2d18e11432b688 0x112eca86421752f0ca864218976543210ba978654321099d5260c482e2a5d0d58842eca93062417152e86ac421 [(261, .endScan 0x3614d58071432b6886c29ab011a8656d10d463900e550cada21a8d9501c2a195b441dc0e40695432b6886c0d58072a8656d10d853700e250cada20e8395034ca195b4428c561708d432b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca8642121058207614d58071432b688),
(168, .endScan 0x28c5617089c32b68842a54bb18905cbd41a3290856168c7089c32b688),
(164, .endScan 0x5c5617311432b6886b8214899a8656d1087654a92130b7a982156340c3b2a5490985bd4c10ab21875c10a4399432b688),
(148, .endScan 0xc6350d8296195b4402c6a1b08ec32b68843b2a5489905bd4c2190b2858c6a1b052c32b688),
(140, .endScan 0x16a16b9886195b441d19617050c32b688),
(137, .endScan 0x2d485ae11c32b688),
(133, .endScan 0x3614d58071432b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [304]) t_c1104_d1057_584_529_304 = true := by
  simp only [t_c1104_d1057_584_529_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_296 : Tree := .layer 0x2104c207510e42a1a332b688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084a930ec62417314e68ca421 [(261, .endScan 0xd90a252868ccada2015c2e870b1989b4436128568c53323688654612d08e6646d10c8522ea14ccc8da2005cb53a889991b4436148950ca332b6886c2d10a1946656d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca864214104c207642894a1a332b688),
(164, .endScan 0x30970a50d1332b6880b8ad4612c6626d1087654a92130b7a982156340c3b2a5490985bd4c10ab21870970a50d1332b688),
(148, .endScan 0x2ac353a851991b4405c55c3096331368843b2a5489905bd4c2190b28761550685a3323688),
(140, .endScan 0x195184b4645991b4432a30968c8b323688),
(137, .endScan 0x32b06148d2b313688),
(133, .endScan 0x3642894a1a332b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [296]) t_c1104_d1057_584_529_296 = true := by
  simp only [t_c1104_d1057_584_529_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_292 : Tree := .layer 0x410582070576a0d624313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864211d9526084c2e2a5c8558d02eca93042617152e42ac861 [(265, .endScan 0x201adc0e89a32b68861855291a34656d10156174d4170c4da202dcb51842e189b4428a085b2b1e3236880b70d4e0a34646d10806aa9d0668cada21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca864218104820601aad4e81a32b688),
(259, .endScan 0x355461087ac3136885035d0151d4666d10d551840f1b0c4da202dcb419836189b440358dc351153236885172c0e6254646d1016e2a0cc6b0c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421210502045b8ad0662c313688),
(162, .endScan 0x2a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18904654686bc2c313688),
(148, .endScan 0x36a2e35851191b4405b86a704e232368843b2a5489905bd4c2190b2845b86a730a2323688),
(146, .endScan 0x19e06a02e52991b4428a085b2ae632368843b2a5489905bd4c218932868435c73a24313688),
(140, .endScan 0x2dcb519886189b4405b96a3310c313688),
(138, .endScan 0x2ac2e998a6189b4405585d33a0c313688),
(137, .endScan 0x201aad4e81a32b688),
(133, .endScan 0x3543614872c313688),
(131, .endScan 0x30576a0d624313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [292]) t_c1104_d1057_584_529_292 = true := by
  simp only [t_c1104_d1057_584_529_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_276 : Tree := .layer 0x210502068b8a83662c313688 0x225d950c842ea5e1950c48312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca862418976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x280b5c0ea9c323688602eca9a138646d10a02d70d5170c8da2036aa51462e189b44050b2c7515c3236884c53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca864212109020a80b5c0ea9c323688),
(259, .endScan 0x2ec851887543236880d95171a1a8646d101b2a2eac150c8da203642e358aa191b4403ca8c6e1543236884c53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421810582046ca8b8d614323688),
(146, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a189043d4ac2e12c313688),
(140, .endScan 0x1eab517086189b4403d56a2e10c313688),
(138, .endScan 0x180bb2b5846191b442e42e803d4c313688),
(137, .endScan 0x280b5c0ea9c323688),
(133, .endScan 0x3017654d614323688),
(131, .endScan 0x28b8a83662c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [276]) t_c1104_d1057_584_529_276 = true := by
  simp only [t_c1104_d1057_584_529_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_268 : Tree := .layer 0x210502045ba2986629313688 0x225d950c842ea5e1950c48312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c842 [(259, .endScan 0x51aa9867293136880b74530c1d2626d100f2a34b8544c8da21314eca86421752f0ca8624198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421210502045ba2986629313688),
(138, .endScan 0x544bb2a19085d4bc32a189073546128ca9323688),
(137, .endScan 0x5ba2986159313688),
(133, .endScan 0x51aa986761313688),
(131, .endScan 0x5ba2986629313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [268]) t_c1104_d1057_584_529_268 = true := by
  simp only [t_c1104_d1057_584_529_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_265 : Tree := .layer 0x410542068585b31d03313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x30d05aa119332b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [265]) t_c1104_d1057_584_529_265 = true := by
  simp only [t_c1104_d1057_584_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529_261 : Tree := .layer 0x210582070d4152eac4313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca86421 [(131, .endScan 0x35c295060ec313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) ++ [261]) t_c1104_d1057_584_529_261 = true := by
  simp only [t_c1104_d1057_584_529_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_529 : Tree := .layer 0x0 0x0 [(324, t_c1104_d1057_584_529_324), (321, t_c1104_d1057_584_529_321), (304, t_c1104_d1057_584_529_304), (296, t_c1104_d1057_584_529_296), (292, t_c1104_d1057_584_529_292), (276, t_c1104_d1057_584_529_276), (268, t_c1104_d1057_584_529_268), (265, t_c1104_d1057_584_529_265), (261, t_c1104_d1057_584_529_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_529_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [529]) t_c1104_d1057_584_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_529_324_ok, t_c1104_d1057_584_529_321_ok, t_c1104_d1057_584_529_304_ok, t_c1104_d1057_584_529_296_ok, t_c1104_d1057_584_529_292_ok, t_c1104_d1057_584_529_276_ok, t_c1104_d1057_584_529_268_ok, t_c1104_d1057_584_529_265_ok, t_c1104_d1057_584_529_261_ok, Bool.and_self]

private def t_c1104_d1057_584_517_324 : Tree := .layer 0x8108c2043b85d08b92323688 0x1d9526084c2e2a5c8594d027654982130b8a972165430bb2a4c11885c54bb290a185d95224c842e2a5d58d0842eca91264217152eac86421 [(273, .endScan 0x170d74203b1189b4430a3694d0e23136886146d2d60c4626d10ce0c2919588cada2035c34b5831189b440682ac7316232b6886146d4d6244626d101b0d0dac588c4da20351663a871189b441e174206b623136886146d2962c4626d100e6b8819588cada20eca913426417152e6824ca1410582070a3694d622313688),
(265, .endScan 0x828d5622c68ccda21051aac2c2d199b4428986870b5a3136886146d29a234626d101a6b5013168cada21a8c253468d189b4420c2d38689a32b6880b75c40d234626d10130ba1d4568c4da2186ba91448d189b4428830c6e95a3136884146588b2b4666d10810882060a35588b1a333688),
(259, .endScan 0x986ba914388c4da2135c30b4331189b44231ae0751623136884c35d410ec4626d10986ba8a1988c4da2198ba914691189b4423d40c68d623136885d8606d0e44626d1094618dd4388c4da2186ba914391189b44261aea407623136884635c40bac4626d104105820661aea450e2313688),
(194, .endScan 0x10519622c75199b4421d952a484c2dea604994d021cd7103295195b4421d952a484c2dea6049950c30eca95246216f530ca24861876549a3210b7a985634120c3b2a4d19085bd4c2b2189043b86845caa323688),
(193, .endScan 0x23b80d4686a313688674094c1b54626d10ae60351a1a8c4da21a8c2521e95189b4433a30a60d2a3136885780c68d254626d10d46129833a8c4da2186ba901c95189b4423b80d48d2a313688),
(176, .endScan 0xd30c0da1ca8c4da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10870d75228722313688),
(168, .endScan 0x35184a6c19a3136880d4598ea234626d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10875184a6c19a313688),
(164, .endScan 0x170b84233b1189b4405bae2068e231368843b2a5490985bd4c10ab1a046d7520396231368843b2a5490985bd4c10ab21843d6e205d22313688),
(162, .endScan 0x20c2d3868d232b68843b2a5490985bd4c092b1a046945c7311232b68843b2a5490985bd4c092b21860c2d38671232b688),
(148, .endScan 0x198ba914651191b4435184a68ce231368843b2a5489905bd4c2190b2875184a687a2313688),
(146, .endScan 0x69ad404cca32b68843b2a5489905bd4c2189328469ad40478a32b688),
(145, .endScan 0xc28da5ac188c4da219c185232b1195b4430a3694d622313688),
(140, .endScan 0x198829da855191b442b1b406c0aa333688),
(138, .endScan 0x3b85d05c8a323688),
(137, .endScan 0x20a35588b1a333688),
(131, .endScan 0x3b85d08b92323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_324_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [324]) t_c1104_d1057_584_517_324 = true := by
  simp only [t_c1104_d1057_584_517_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_322 : Tree := .layer 0x4108c2043ba0b88ba2313688 0x8976543210ba97865432109d9526084c2e2a5c4994d027654982130b8a971265430bb2a4c11885c54bb2892185d95224c842e2a5d58d0482eca91264217152eac86241 [(273, .endScan 0x7741711a54626d100ee82e226a8c4da201dd05c3435189b440317696e04a5236880774148d354626d100ee1711a4a8c4da2180b31b9895189b4403b05c469aa3136886b06a40b9c4626d107702351a4294ada20189aea70b1189b442629d950c842ea5e1950c842eca913426417152e6842ca14108c2043ba0b88d2a313688),
(265, .endScan 0x3ba0b88b323136880d56160b8b4646d100f59a8189a948da201dd05c44b9189b4403ba0a459b23136886b46808ba34626d101b580db8468c4da201d82e22cd9189b4400b363750ca5236883b811a83264a56d10a06961d8568c4da21314eca86421752f0ca864214108c2043ba0b88b32313688),
(193, .endScan 0x2b1a518686a313688062ed29c0d4a46d10a06966cc1a8c4da2158d4623495189b4406d6037312a3136885635c40d254626d10a34a0ec23a8c4da2172a0621c95199b442b1a5188d2a313688),
(176, .endScan 0x784b88a34a8c4da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab1085dc08d41d2252b688),
(168, .endScan 0x2dd00386b1a3136886b06a40ba34626d1087654a93120b7a983456120c3b2a5498905bd4c1a2b1086dd00386b1a313688),
(164, .endScan 0x1d82e22e99189b4405b04386af231368843b2a5490985bd4c10ab1a043b05c4697231368843b2a5490985bd4c10ab21843b05c45d32313688),
(162, .endScan 0x6d6036e0e231368843b2a5490985bd4c092b1a07016637316231368843b2a5490985bd4c092b21846d6036e622313688),
(148, .endScan 0x2dc21c33b1189b4435a34045ce231368843b2a5489905bd4c2190b2843b85c45d22313688),
(146, .endScan 0x5ba0986aca31368843b2a5489905bd4c218932843ba0a45d32313688),
(145, .endScan 0x1b4a2eac188c4da201dd2e03135291b4403ba0b88d2a313688),
(140, .endScan 0x15d1b400ea5291b442ba36801d4a523688),
(138, .endScan 0x3ba0b85d0a313688),
(137, .endScan 0x3ba0b88b32313688),
(131, .endScan 0x3ba0b88ba2313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_322_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [322]) t_c1104_d1057_584_517_322 = true := by
  simp only [t_c1104_d1057_584_517_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_321 : Tree := .layer 0x810582046d60ab1ac2323688 0x225d950c842ea5e1950c84312eca86421752f0ca8642100 [(304, .endScan 0x3612858876a3236886c250b115d4646d10d561840e9a8c8da21b081621db5191b4400d2d4731aa3236886c250887754646d10d850b10eca8c8da20e89b038555191b441e0689b02aab236880d2e440d5d4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d590c482eca951264217152eac8642181058207612858876a323688),
(296, .endScan 0x3513644076a3236880ca8ba1c2b4646d10195174d4168c8da2146990385ad191b4405586b0b1723236880ca8b8ea234646d10170ca9d4468c8da202e8353a84d191b4400bb587509a3236880d2e440d6b4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac684214104c2046545d0ea1a323688),
(292, .endScan 0x33135440baa3236880da008db9d4646d10cf4015171a8c8da219895102ed5191b4406d0558b16a3236880da00ad78d4646d101b008daf4a8c8da2036801b5e55191b440682a3b50ea3236883135440bb54646d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5884d02eca951246217152eac42861410902086d0046d7aa323688),
(290, .endScan 0x330a9d00a6ad236886150226a5d5a46d10182d74ac1a8c8da219d404d4135691b4433a8113036ad236886751030a655a46d10cea026149ab48da219d204c2955691b44354089a82ead236883a88130a755a46d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5848d02eca951246217152eac248614104c2073a88130a6ad23688),
(276, .endScan 0x176142c43b1191b443017646d0e23236880da8ab560c4646d10a06a8ecc588c8da2180bb2358b1191b443017656b062323688602ec6d6144646d101b008daf588c8da202e1953a871191b4436142c43b623236884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca181058207017646d622323688),
(274, .endScan 0x176128443b9191b4406d60a8d0f23236886150dad60c4646d10a06956cc528c8da2036b05458b9191b443017656b10a3236880dac14d6164646d10c28da9ac288c8da2032a2e3a871191b4436128443b723236884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1810582046d60a8d632323688),
(268, .endScan 0xbb081621da8c8da2140d2a3b075191b44030b5d2e06a3236880c16d6162d4646d10a06956cc1a8c8da2140d51d9895191b44281a53b30aa3236880635d0dc154646d10a34c81c2ba8c8da21b081621db5191b442629d950c842ea5e1950c843314eca86421752f0ca864218105420681a547662a323688),
(266, .endScan 0xd42bb081d28c8da2185436b2865191b44030b5d2e14a3236880dac1566294646d10c2a1b5ac428c8da2036a2ad5885191b4406d60bab08a3236886146d656114646d10195174d4328c8da21aac3081da5191b442629d950c842ea5e1950c843314eca86421752f0ca86421410582070a86d6560a323688),
(176, .endScan 0xc16384a19aac8da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab1087612858876a323688),
(168, .endScan 0x28d2e40e15a32368800b5ba1c2b4646d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10846545d0ea1a323688),
(164, .endScan 0x1a8bb0843a9191b4430a36b0d0d232368843b2a5490985bd4c10ab1a070a36b0b15232368843b2a5490985bd4c10ab21870a36b0d612323688),
(162, .endScan 0x6d60b8d0d232368843b2a5490985bd4c092b1a046d60b8b15232368843b2a5490985bd4c092b21846d60b8d612323688),
(148, .endScan 0x1ad1b2203b1191b443017646d0e232368843b2a5489905bd4c2190b287017646d622323688),
(146, .endScan 0x6d60a8d0f232368843b2a5489905bd4c218932846d60a8d632323688),
(145, .endScan 0xc2a1b58c1a8c8da2185435858d5191b4406d60ab162a323688),
(140, .endScan 0x19e12a068d5191b44281a547662a323688),
(138, .endScan 0x30a86d6560a323688),
(137, .endScan 0x6d60ab1a1a323688),
(131, .endScan 0x2ec250b10ea323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_321_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [321]) t_c1104_d1057_584_517_321 = true := by
  simp only [t_c1104_d1057_584_517_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_304 : Tree := .layer 0x410582072b8606d0e4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c18905c54ba1ab1085d95260c482e2a5d0d58482eca93062417152e86ac421 [(259, .endScan 0x3298606d0e53136886530c0d0eca626d10784588a3594c4da202c196343d2989b44329861686653136883c2ac451a4a626d10c8638511c36c4da20ee081d8592989b4428996230ae53136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207298606d0e5313688),
(168, .endScan 0x10d6e07511c31368821adc0e12b8626d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10850d6e07511c313688),
(164, .endScan 0x19618534396189b4432c30a688ec31368843b2a5490985bd4c10ab1a05a1ae2059ac31368843b2a5490985bd4c10ab21872c30a6872c313688),
(162, .endScan 0x1a1ae2289ac31368843b2a5490985bd4c092b1a05ad460459ac31368843b2a5490985bd4c092b2185a1a83b512c313688),
(148, .endScan 0xd602e34696189b442ac283b08ec31368843b2a5489905bd4c2190b285ac05c68d2c313688),
(146, .endScan 0x32b861688cc31368843b2a5489905bd4c218932872b8616870c313688),
(145, .endScan 0xc86ba80e1b0c4da20d5146384d6189b44321aea0872c313688),
(140, .endScan 0xd61a902e96189b441ac35205d2c313688),
(138, .endScan 0x32b8616870c313688),
(137, .endScan 0x32b8606d11c313688),
(131, .endScan 0x32b8606d0e4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [304]) t_c1104_d1057_584_517_304 = true := by
  simp only [t_c1104_d1057_584_517_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_296 : Tree := .layer 0xa104c206e12ac0dc23313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5cd158482eca93062417152e68ac421 [(273, .endScan 0x289aac0e16331368852a3b4c18905c4d39a2b1086951da60c482e269cd1588434a8ed3062417134e68ac421a5476983120b89a73456210d2a3b4c18905c4d39a2b10842d45c751233136880b82d4ea246626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2045982d4ea23313688),
(259, .endScan 0xb44cb1181ad48da21b4150b6039989b4405d02d7504b5236884435b81c2c6626d10d60c85d418cc4da2016a2e3a891989b4435132075163313688642d076a246626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20621adc0ea23313688),
(164, .endScan 0x146ab03a0b1989b4436810345c6b52368843b2a5490985bd4c10ab1a0721683b096331368843b2a5490985bd4c10ab2186e1503ae123313688),
(162, .endScan 0xd2d3b505352368843b2a5490985bd4c092b1a040972c7512b31368843b2a5490985bd4c092b21842d45c74a23313688),
(148, .endScan 0x184ca918595989b4400b9637506352368843b2a5489905bd4c2190b2842d45c75123313688),
(146, .endScan 0xa72d7506352368843b2a5489905bd4c21893286a83616e10b313688),
(145, .endScan 0x1660b5d418cc4da202e816b8135a91b4405982d4ea23313688),
(140, .endScan 0x16e084d88a5a91b4428d3216e04b523688),
(138, .endScan 0x3682a16c18b313688),
(137, .endScan 0xb32c6ea0b523688),
(131, .endScan 0x221adc0ea23313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [296]) t_c1104_d1057_584_517_296 = true := by
  simp only [t_c1104_d1057_584_517_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_292 : Tree := .layer 0x410982070c2aa70ae4313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8423b2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x618554e0e58626d10c30aa9c23b0c4da21aaa3081d26689b44061b296b04d523688618557070d8626d10195d480e6b0c4da2186151c1cb6189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6824ac1410982070c2aa7072c313688),
(265, .endScan 0x35d4207511c3136886aa8c2034b9a26d10186ca5a417548da2036a15c688e189b4430c2ab8585c3136880c86b0dc2b8626d101b50b1b0570c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410982070c2aa70b1c313688),
(259, .endScan 0x2ec2a1888ec3136880ba85a0ccd8626d10cc4ca8a313548da2176150c4396189b4435d4218466c3136886b820708ed8626d10a30aa119eb0c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181058206ec2a1888ec313688),
(162, .endScan 0x3017206ccec31368843b2a5490985bd4c092b1a046d42c6b12c31368843b2a5490985bd4c092b21846d42c6c62c313688),
(148, .endScan 0x1ae081d4396189b44354283b08ec31368843b2a5489905bd4c2190b284643586e62c313688),
(146, .endScan 0x30c2ab858cc31368843b2a5489905bd4c218932870c2ab8570c313688),
(145, .endScan 0x1b50aeac190c4da203695601936a91b4406d42b8d624313688),
(140, .endScan 0x3695102bc6a91b4403196969c0d523688),
(138, .endScan 0x3554610174cd13688),
(137, .endScan 0x30c2aa70b1c313688),
(131, .endScan 0x35d420750e4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [292]) t_c1104_d1057_584_517_292 = true := by
  simp only [t_c1104_d1057_584_517_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_290 : Tree := .layer 0x410582070546d4d8c4313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c10985c54b892b1a04eca93042617152e24ac861 [(273, .endScan 0x1ad132043d6189b443016646e0ec3136880b740b660d8626d10185da5ac12948da2180b32b9836189b443017237312c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6842ac1c1050207016646e62c313688),
(265, .endScan 0xb90d7102570c4da202ad06b702e189b4406d65c0525a52368860a8da9a238626d10195c35b0170c4da2180b91ba88e189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070546d4d81c313688),
(148, .endScan 0x1ad191183b2189b44301723750e431368843b2a5489905bd4c2190b2870172375624313688),
(146, .endScan 0x6570d6c0cc31368843b2a5489905bd4c218932846570d6c60c313688),
(145, .endScan 0xc151b5ac190c4da2036b2e01935291b4430546d4d624313688),
(140, .endScan 0x1751b400ba5291b4406d65c0564a523688),
(138, .endScan 0x55a0d6e60c313688),
(137, .endScan 0x30546d4d81c313688),
(131, .endScan 0x2e435c408ec313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [290]) t_c1104_d1057_584_517_290 = true := by
  simp only [t_c1104_d1057_584_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_276 : Tree := .layer 0xc104c2073d4214d1a4313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x35a3284615c3136886ba042898b3626d1016eca81897148da21ad194046ae189b442ec2a828c5c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206ec2a84519c313688),
(259, .endScan 0x35a328460ec3136886ba04288ce3626d10d700aea193148da2176154043d6189b4435a3283066c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502075a328460ec313688),
(146, .endScan 0x2ec2a828ccc31368843b2a5489905bd4c218932873c2aa28d0c313688),
(145, .endScan 0xd50da00e994c4da21ae150c1936291b4403b82b88d2c313688),
(140, .endScan 0x17519400ba7291b4403b95c05c4c523688),
(138, .endScan 0x35d02144789b13688),
(137, .endScan 0x2ec2a84519c313688),
(131, .endScan 0x33d4214d1a4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [276]) t_c1104_d1057_584_517_276 = true := by
  simp only [t_c1104_d1057_584_517_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_274 : Tree := .layer 0x410582066435d40ae1313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(265, .endScan 0x990d7514464c4da202dc464352e291b4428b8654625c5236880cae1a5a232626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582066435d40b19313688),
(145, .endScan 0x1b522a0f1b148da2186a2ac1936291b4406570d2d621313688),
(140, .endScan 0x1751b200ba6291b442ba32c01d4c523688),
(138, .endScan 0x5b88c8674c523688),
(137, .endScan 0x26435d40b19313688),
(131, .endScan 0x26435d450e1313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [274]) t_c1104_d1057_584_517_274 = true := by
  simp only [t_c1104_d1057_584_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_273 : Tree := .layer 0x810582046d28571ac4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x6d6558064d5236880dacab0059aa46d10cf508418d3548da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582046d6558064d523688),
(266, .endScan 0x3542ed0074c31368860a8da5a198626d10cf4085a3530c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070546d2d60c313688),
(140, .endScan 0x1751b2803a4a91b440617652d609523688),
(138, .endScan 0x35528c20749d13688),
(137, .endScan 0x6d28571a1c313688),
(131, .endScan 0x35d2840e0ec313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [273]) t_c1104_d1057_584_517_273 = true := by
  simp only [t_c1104_d1057_584_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_268 : Tree := .layer 0x2104c206ba32d003a9523688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xba8d9400ba548da21351b200bb0a95b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121058206ea365002e9523688),
(138, .endScan 0x6176529629523688),
(137, .endScan 0x5ba6540c59523688),
(131, .endScan 0x2ec205ad0c9523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [268]) t_c1104_d1057_584_517_268 = true := by
  simp only [t_c1104_d1057_584_517_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_266 : Tree := .layer 0x410502075528c202e9d13688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x35528c20359d13688),
(131, .endScan 0x35528c202e9d13688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [266]) t_c1104_d1057_584_517_266 = true := by
  simp only [t_c1104_d1057_584_517_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_265 : Tree := .layer 0x410582066435d41163313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x26435d48a23313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [265]) t_c1104_d1057_584_517_265 = true := by
  simp only [t_c1104_d1057_584_517_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517_259 : Tree := .layer 0x410582066435d48a1c313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) ++ [259]) t_c1104_d1057_584_517_259 = true := by
  simp only [t_c1104_d1057_584_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_517 : Tree := .layer 0x0 0x0 [(324, t_c1104_d1057_584_517_324), (322, t_c1104_d1057_584_517_322), (321, t_c1104_d1057_584_517_321), (304, t_c1104_d1057_584_517_304), (296, t_c1104_d1057_584_517_296), (292, t_c1104_d1057_584_517_292), (290, t_c1104_d1057_584_517_290), (276, t_c1104_d1057_584_517_276), (274, t_c1104_d1057_584_517_274), (273, t_c1104_d1057_584_517_273), (268, t_c1104_d1057_584_517_268), (266, t_c1104_d1057_584_517_266), (265, t_c1104_d1057_584_517_265), (259, t_c1104_d1057_584_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_517_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [517]) t_c1104_d1057_584_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_517_324_ok, t_c1104_d1057_584_517_322_ok, t_c1104_d1057_584_517_321_ok, t_c1104_d1057_584_517_304_ok, t_c1104_d1057_584_517_296_ok, t_c1104_d1057_584_517_292_ok, t_c1104_d1057_584_517_290_ok, t_c1104_d1057_584_517_276_ok, t_c1104_d1057_584_517_274_ok, t_c1104_d1057_584_517_273_ok, t_c1104_d1057_584_517_268_ok, t_c1104_d1057_584_517_266_ok, t_c1104_d1057_584_517_265_ok, t_c1104_d1057_584_517_259_ok, Bool.and_self]

private def t_c1104_d1057_584_324_273 : Tree := .layer 0x8104c20439adc40c5452b688 0xca8f1226417152e6824ca1 [(194, .endScan 0x1cd7103236295b4433a34204c6d51368843b2a5490985bd4c09329a061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a1890439ae2062ac52b688),
(193, .endScan 0x39a8d7086951368807a89ae04d8a26d101a6a29634a544da201ea2e38494a89b4403d48d7032c5136880d40b8bd252a26d101351a9c23a544da2035229cc497289b44039a8d4e129513688),
(176, .endScan 0x3c2e148d142a56d10c35d410e19544da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab1085e168c46325513688),
(168, .endScan 0x351ac20199d5136886a358403a3aa26d1087654a93120b7a983456120c3b2a5498905bd4c1a2b108751ac20199d513688),
(164, .endScan 0x65487a92130b78a92156430dc2d188d1c2a26d1087654a92130b7a982156340c3b2a5490985bd4c10ab2186e168c43d21513688),
(162, .endScan 0x6b0dc033955236880d61b80c5aaa46d1087654a92130b7a981256340c3b2a5490985bd4c092b21846b0dc03c55523688),
(148, .endScan 0x1a8d61019d6289b44351ac201cec51368843b2a5489905bd4c2190b28751ac2033ac513688),
(146, .endScan 0x170c6c01ea6289b44039adc0158c52b68843b2a5489905bd4c2189328439adc0628c52b688),
(140, .endScan 0x1eb6603444a95b4403bae80684d513688),
(138, .endScan 0x1851b4b5884a89b442bd05186a89523688),
(137, .endScan 0x39adc402b452b688),
(133, .endScan 0x39adc40c8c52b688),
(131, .endScan 0x39adc40c5452b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [273]) t_c1104_d1057_584_324_273 = true := by
  simp only [t_c1104_d1057_584_324_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_265 : Tree := .layer 0x8104c206b135c40c55523688 0x0 [(194, .endScan 0x4146588b0d6a66d1087a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a18906b1362062ad523688),
(193, .endScan 0x20a70d7086b5136885c209a8c4d6a26d100ecc35c21a544da201dc31b8494a89b442e108d4632b5136880d40b89d256a26d1014e135813a54cda2181a2e23495a89b4403b30c6e129513688),
(176, .endScan 0x30d6a0419a352b68861aea4510c6a26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10875228c45d23513688),
(168, .endScan 0x105d710344ca95b4405c2c3b51195136880970c6e0a32a56d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10860bae20689952b688),
(164, .endScan 0x65487a92130b78a92156340c3b2a5490985bd4c10ab1a070bb506886351368843b2a5490985bd4c10ab2186e168c41d23513688),
(162, .endScan 0x28d0d18635352368843b2a5490985bd4c092b1a046b0dc0635352368843b2a5490985bd4c092b21868d0d186a53523688),
(148, .endScan 0x2b1ae2062a552368843b2a5489905bd4c2190b28751ac2053a3513688),
(146, .endScan 0x23175c0650952b68843b2a5489905bd4c21893286b135c0628d523688),
(145, .endScan 0xc28da5a418d44da2035da514131a89b44039adc402a652b688),
(140, .endScan 0x170d5400dc5a91b4406b2ac05c4b523688),
(138, .endScan 0x1851b4b4885a89b4428875c06b0b513688),
(133, .endScan 0x2b135c40c8d523688),
(131, .endScan 0x2b135c40c55523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [265]) t_c1104_d1057_584_324_265 = true := by
  simp only [t_c1104_d1057_584_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_259 : Tree := .layer 0x4104c2043b8dd00ba1513688 0x0 [(194, .endScan 0xee3a0174a544da210f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189043b8e805d29513688),
(193, .endScan 0xe6a35381b144da2170826a1e34a89b442b188d469295136885130d2e60d2a26d10af10351a4a544da20ca9350e426170f5242ca861a0e1a5c23a544da20f502e23196289b442b188d28d29513688),
(176, .endScan 0xc35d48a199144da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab1085e168c45c64513688),
(168, .endScan 0x283ae806b195136886a45830ba32a26d1087654a93120b7a983456120c3b2a5498905bd4c1a2b108683ae806b19513688),
(164, .endScan 0x1952a61c84c2e1ea48594d02ca9530e426170f5242ca681654a9872130b87a92165430b2a54c390985c3d490b2a186e168c417a4513688),
(162, .endScan 0x1dc6c02e98a89b4405875806af151368843b2a5490985bd4c092b1a043b8d80697151368843b2a5490985bd4c092b21843b8d805d31513688),
(148, .endScan 0x59ae806ac951368843b2a5489905bd4c2190b2843a6e805d31513688),
(146, .endScan 0x2c3ae033b0a89b4435845185ce151368843b2a5489905bd4c218932843b8dc05d21513688),
(145, .endScan 0x986ba80c9b144da2035da515830a89b4403b8dd00d29513688),
(140, .endScan 0x3bae805d09513688),
(138, .endScan 0x1ac1b0a0ba6289b44231adc05c4c513688),
(137, .endScan 0x3b8dd00b31513688),
(133, .endScan 0x3b8dd00ba1513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [259]) t_c1104_d1057_584_324_259 = true := by
  simp only [t_c1104_d1057_584_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_194 : Tree := .layer 0x2b136206a55523688 0x9786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_194_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [194]) t_c1104_d1057_584_324_194 = true := by
  simp only [t_c1104_d1057_584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_193 : Tree := .layer 0x2b188d28d0d513688 0x0 [(176, .endScan 0x7654a893210b7a985643120bb2a54499085bd4c2b219085ea05c46325513688),
(168, .endScan 0x7654a893210b7a985634120bb2a54499085bd4c2b1a1086838697085d513688),
(164, .endScan 0x7654a892310b7a985621340bb2a54491885bd4c2b10a1846a05c4bd25513688),
(162, .endScan 0x7654a892310b7a985612340bb2a54491885bd4c2b092186bc40d46865513688),
(148, .endScan 0x43b2a5489905bd4c2190b286898697304d513688),
(146, .endScan 0x43b2a5489905bd4c21893286b980d4630d513688),
(140, .endScan 0x2e104d43c4d513688),
(138, .endScan 0x39a8d4e10d513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_193_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [193]) t_c1104_d1057_584_324_193 = true := by
  simp only [t_c1104_d1057_584_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_176 : Tree := .layer 0x1e168c45c64513688 0x3b2a4c18905bd4c21ab1085d95260c482dea610d58482eca93062416f53086ac421 [(133, .endScan 0x30d7522870c513688),
(131, .endScan 0x1e170a41d1452b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_176_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [176]) t_c1104_d1057_584_324_176 = true := by
  simp only [t_c1104_d1057_584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_168 : Tree := .layer 0x20bae20631352b688 0x1d95260c482dea60d158482eca93062416f53068ac421 [(145, .endScan 0x351ac2019ab513688),
(133, .endScan 0x20bae2062a352b688),
(131, .endScan 0x20bae20631352b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_168_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [168]) t_c1104_d1057_584_324_168 = true := by
  simp only [t_c1104_d1057_584_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_164 : Tree := .layer 0x2e168c417a4513688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b070bb506b10c513688),
(137, .endScan 0x2e168c41d1c513688),
(131, .endScan 0x2838696e60c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_164_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [164]) t_c1104_d1057_584_324_164 = true := by
  simp only [t_c1104_d1057_584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_162 : Tree := .layer 0x28d0d18674a523688 0x3b2a4c10985bd4c092b1a04eca93042616f53024ac861 [(145, .endScan 0x3b2a44d09905bd4c1a10ab046b0dc03c6a523688),
(137, .endScan 0x28d0d186a5a523688),
(133, .endScan 0x28d0d18666a523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_162_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [162]) t_c1104_d1057_584_324_162 = true := by
  simp only [t_c1104_d1057_584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_148 : Tree := .layer 0x351ac205674513688 0xeca93026416f5308642ca1 [(137, .endScan 0x351ac20539c513688),
(131, .endScan 0x2b1ae206a54523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [148]) t_c1104_d1057_584_324_148 = true := by
  simp only [t_c1104_d1057_584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_146 : Tree := .layer 0x2b135c06a51523688 0xeca93026416f5308624ca1 [(137, .endScan 0x35135805399513688),
(133, .endScan 0x23175c062a152b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_146_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [146]) t_c1104_d1057_584_324_146 = true := by
  simp only [t_c1104_d1057_584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_145 : Tree := .layer 0x39adc40c5452b688 0x0 [(140, .endScan 0x6bb4a2b04c513688),
(138, .endScan 0x30a3696b20c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [145]) t_c1104_d1057_584_324_145 = true := by
  simp only [t_c1104_d1057_584_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_140 : Tree := .layer 0x3bae805d09513688 0x0 [(131, .endScan 0x3d6cc01d1152b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [140]) t_c1104_d1057_584_324_140 = true := by
  simp only [t_c1104_d1057_584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_138 : Tree := .layer 0x2bd05181d51523688 0x0 [(133, .endScan 0x30a36969621513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_138_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [138]) t_c1104_d1057_584_324_138 = true := by
  simp only [t_c1104_d1057_584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_137 : Tree := .layer 0x2b135c40c55523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [137]) t_c1104_d1057_584_324_137 = true := by
  simp only [t_c1104_d1057_584_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_133 : Tree := .layer 0x2b135c40d51523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [133]) t_c1104_d1057_584_324_133 = true := by
  simp only [t_c1104_d1057_584_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324_131 : Tree := .layer 0x2b135c40d4a523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_131_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) ++ [131]) t_c1104_d1057_584_324_131 = true := by
  simp only [t_c1104_d1057_584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_324 : Tree := .layer 0x0 0x19521c84c2e2a5c8594d02654872130b8a972165430b2a4391885c54bb290a185951e0c842e2a5d58d0842ca8f064217152eac86421 [(273, t_c1104_d1057_584_324_273), (265, t_c1104_d1057_584_324_265), (259, t_c1104_d1057_584_324_259), (194, t_c1104_d1057_584_324_194), (193, t_c1104_d1057_584_324_193), (176, t_c1104_d1057_584_324_176), (168, t_c1104_d1057_584_324_168), (164, t_c1104_d1057_584_324_164), (162, t_c1104_d1057_584_324_162), (148, t_c1104_d1057_584_324_148), (146, t_c1104_d1057_584_324_146), (145, t_c1104_d1057_584_324_145), (140, t_c1104_d1057_584_324_140), (138, t_c1104_d1057_584_324_138), (137, t_c1104_d1057_584_324_137), (133, t_c1104_d1057_584_324_133), (131, t_c1104_d1057_584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_324_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [324]) t_c1104_d1057_584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_324_273_ok, t_c1104_d1057_584_324_265_ok, t_c1104_d1057_584_324_259_ok, t_c1104_d1057_584_324_194_ok, t_c1104_d1057_584_324_193_ok, t_c1104_d1057_584_324_176_ok, t_c1104_d1057_584_324_168_ok, t_c1104_d1057_584_324_164_ok, t_c1104_d1057_584_324_162_ok, t_c1104_d1057_584_324_148_ok, t_c1104_d1057_584_324_146_ok, t_c1104_d1057_584_324_145_ok, t_c1104_d1057_584_324_140_ok, t_c1104_d1057_584_324_138_ok, t_c1104_d1057_584_324_137_ok, t_c1104_d1057_584_324_133_ok, t_c1104_d1057_584_324_131_ok, Bool.and_self]

private def t_c1104_d1057_584_321_304 : Tree := .layer 0x41058207058e12874d523688 0x21e5950c842ea5e1950c842ca92f064217152eac86421 [(168, .endScan 0x14c8b2f0642170f52ac86421a6459783210b87a95643210d322cbc19085c3d4ab2190842c6e806a5d523688),
(164, .endScan 0xf0344d852aa91b4430d68841cd552368843b2a5490985bd4c10ab1a0583b094539552368843b2a5490985bd4c10ab2185e0689b0a55523688),
(148, .endScan 0x32a34398a6a91b4436428845ccd52368843b2a5489905bd4c2190b285e406946a4d523688),
(145, .endScan 0x2e990ac13aa91b4400d2d473235523688),
(140, .endScan 0x2e811d98a6a91b4405d3217304d523688),
(137, .endScan 0x3058e128a5d523688),
(133, .endScan 0x3612858874d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [304]) t_c1104_d1057_584_321_304 = true := by
  simp only [t_c1104_d1057_584_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_296 : Tree := .layer 0x8104c2045d08576a0b523688 0x21e5950c842ea5e1950c842ca92f064217152eac68421 [(176, .endScan 0x14c8b2f0642170f52ac68421a6459783210b87a95634210d322cbc19085c3d4ab1a10842c6e806a6b523688),
(164, .endScan 0x29dac1a829a91b4400bb587115352368843b2a5490985bd4c10ab1a045c3587115352368843b2a5490985bd4c10ab2186e0689b0a53523688),
(148, .endScan 0x2e3951a831a91b44055b583034b52368843b2a5489905bd4c2190b2875405985c4b523688),
(145, .endScan 0x2adac18135a91b44005add0e22b523688),
(140, .endScan 0x3237417035a91b440656e83504b523688),
(137, .endScan 0x6545d0e22b523688),
(133, .endScan 0x6545d0ea0b523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [296]) t_c1104_d1057_584_321_296 = true := by
  simp only [t_c1104_d1057_584_321_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_292 : Tree := .layer 0x8104c2073135440a75523688 0x8796543210ba9786543120c3cb2a19085d4bc32a190859525e08c42e2a5d5884d02ca92f046217152eac42861 [(176, .endScan 0xd0d43560eaa46d10626a88171d548da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab108589aa2053b5523688),
(168, .endScan 0x184d50341cea91b440682a3b505d52368861354083abaa46d1087654a93120b7a983456120c3b2a5498905bd4c1a2b108709aa06839d523688),
(162, .endScan 0x5322cbc11885c3d4ab10a18699165e08c42e1ea558850c34c8b2f0462170f52ac42861a6459782310b87a95621430d322cbc11885c3d4ab10a1873135205395523688),
(148, .endScan 0x198d51029d2a91b44301b23690e552368843b2a5489905bd4c2190b28731aa2053a5523688),
(146, .endScan 0x19e80222e36a91b44301365690cd52368843b2a5489905bd4c21893287313540538d523688),
(145, .endScan 0xcc4d50071b548da2186950cc136a91b443013646b22d523688),
(140, .endScan 0x36951158c6a91b4406d02d6b04d523688),
(138, .endScan 0x1809b235836a91b443313542838d523688),
(137, .endScan 0x3013646d21d523688),
(133, .endScan 0x6d0046d78d523688),
(131, .endScan 0x33135440a75523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [292]) t_c1104_d1057_584_321_292 = true := by
  simp only [t_c1104_d1057_584_321_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_276 : Tree := .layer 0x410442070ab0b0d631523688 0x43cb2a19085d4bc32a189061e5950c842ea5e1950c842eca93026417152e8642ca1 [(176, .endScan 0x608e12874dca46d10d850b10e9b148da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab1085e406946a69523688),
(168, .endScan 0x156d60d416548da202e1953a82e291b440656e83035952368843b2a5498905bd4c1a2b09075405985c59523688),
(164, .endScan 0x353ac1582b291b4435c289852d152368843b2a5490985bd4c10ab1a046d45858d5152368843b2a5490985bd4c10ab218731689a8c51523688),
(162, .endScan 0xc05d8dac15148da21ad18520e6a291b4421d952a484c2dea604958d0230a71af0aa291b4435a30a43394523688),
(146, .endScan 0xb70c8e60d8a46d1076548a91320b78a94312650c3b2a5489905bd4c218932870ab0a6b1a1523688),
(145, .endScan 0x1b5156641b148da2186b50cc136291b4403cadd06069523688),
(140, .endScan 0x32a3c5489185bc54909a32843b82d6e04c523688),
(138, .endScan 0x2e42e998a4a91b44030add2e20e523688),
(137, .endScan 0x30ab0b0d199523688),
(133, .endScan 0x3017646d60c523688),
(131, .endScan 0x6a8eb0560e523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [276]) t_c1104_d1057_584_321_276 = true := by
  simp only [t_c1104_d1057_584_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_268 : Tree := .layer 0x4104c2043ab0d2dc09523688 0x21e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(176, .endScan 0x305b0943a695236886c2058874daa46d1087654a93120b7a984356210c3b2a5498905bd4c21ab09045d32173069523688),
(168, .endScan 0xcadd06a0b2a46d10a34c85c0d6548da20ea90d5262416f31468ac42187654a93120b7a983456120c3b2a5498905bd4c1a2b1084656e835059523688),
(164, .endScan 0x35dac15828a91b4406bb58282d152368843b2a5490985bd4c10ab1a046bb581835152368843b2a5490985bd4c10ab21843b8696e051523688),
(162, .endScan 0xbb08350cd4548da2036b06b4168a91b4430d6519835152368843b2a5490985bd4c092b21846d60d6b051523688),
(148, .endScan 0x32a3c5489185bc5490a1b2845b82bb02e152368843b2a5489905bd4c2190b2843b82d6e061523688),
(146, .endScan 0xac2d7018d8548da202dd02d8174a91b4403ab0d6e061523688),
(145, .endScan 0x3aa344d09905bc4d1a0932870d65433069523688),
(138, .endScan 0x180b32358d4a91b4403ab0d2e069523688),
(137, .endScan 0x5ba0576059523688),
(133, .endScan 0x2b0b5d00c69523688),
(131, .endScan 0x30d65435609523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [268]) t_c1104_d1057_584_321_268 = true := by
  simp only [t_c1104_d1057_584_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_176 : Tree := .layer 0x3058e12874d523688 0x1d95260c482dea610d58842eca93062416f53086ac421 [(133, .endScan 0x3612858874d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_176_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [176]) t_c1104_d1057_584_321_176 = true := by
  simp only [t_c1104_d1057_584_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_168 : Tree := .layer 0x5d08576a0b523688 0xeca93062416f53068ac421 [(145, .endScan 0x5add0e22b523688),
(133, .endScan 0x6545d0ea0b523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_168_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [168]) t_c1104_d1057_584_321_168 = true := by
  simp only [t_c1104_d1057_584_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_164 : Tree := .layer 0x3514d13078a523688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b046c68b0b1aa523688),
(137, .endScan 0x35c45130a5a523688),
(131, .endScan 0x6b8eb0560a523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_164_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [164]) t_c1104_d1057_584_321_164 = true := by
  simp only [t_c1104_d1057_584_321_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_148 : Tree := .layer 0x30ab0b0d631523688 0xeca93026416f5308642ca1 [(137, .endScan 0x30ab0b0d199523688),
(131, .endScan 0x30d4d43560c523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [148]) t_c1104_d1057_584_321_148 = true := by
  simp only [t_c1104_d1057_584_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_145 : Tree := .layer 0x6d60ab1645523688 0x0 [(140, .endScan 0x30d6543304d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [145]) t_c1104_d1057_584_321_145 = true := by
  simp only [t_c1104_d1057_584_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_140 : Tree := .layer 0x3ab0d2dc09523688 0x0 [(131, .endScan 0x5ba6446629523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [140]) t_c1104_d1057_584_321_140 = true := by
  simp only [t_c1104_d1057_584_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_137 : Tree := .layer 0x3ab11a5a0e523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [137]) t_c1104_d1057_584_321_137 = true := by
  simp only [t_c1104_d1057_584_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321_133 : Tree := .layer 0x6d60ab1ac1523688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) ++ [133]) t_c1104_d1057_584_321_133 = true := by
  simp only [t_c1104_d1057_584_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_321 : Tree := .layer 0x0 0x1e1950c842ea5e1950c8420 [(304, t_c1104_d1057_584_321_304), (296, t_c1104_d1057_584_321_296), (292, t_c1104_d1057_584_321_292), (276, t_c1104_d1057_584_321_276), (268, t_c1104_d1057_584_321_268), (176, t_c1104_d1057_584_321_176), (168, t_c1104_d1057_584_321_168), (164, t_c1104_d1057_584_321_164), (148, t_c1104_d1057_584_321_148), (145, t_c1104_d1057_584_321_145), (140, t_c1104_d1057_584_321_140), (137, t_c1104_d1057_584_321_137), (133, t_c1104_d1057_584_321_133)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_321_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [321]) t_c1104_d1057_584_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_321_304_ok, t_c1104_d1057_584_321_296_ok, t_c1104_d1057_584_321_292_ok, t_c1104_d1057_584_321_276_ok, t_c1104_d1057_584_321_268_ok, t_c1104_d1057_584_321_176_ok, t_c1104_d1057_584_321_168_ok, t_c1104_d1057_584_321_164_ok, t_c1104_d1057_584_321_148_ok, t_c1104_d1057_584_321_145_ok, t_c1104_d1057_584_321_140_ok, t_c1104_d1057_584_321_137_ok, t_c1104_d1057_584_321_133_ok, Bool.and_self]

private def t_c1104_d1057_584_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba978654321099521cc482e2a5d0d58842ca90e62417152e86ac421 [(261, .layer 0x410582072b8606d0e1913688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(168, .endScan 0x10d6e07511991368821adc0e12b3226d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10850d6e075119913688),
(164, .endScan 0x19618534394c89b4432c30a688e991368843b2a5490985bd4c10ab1a05a1ae2059a991368843b2a5490985bd4c10ab21872c30a68729913688),
(162, .endScan 0x1a1ae2289a991368843b2a5490985bd4c092b1a05ad460459a991368843b2a5490985bd4c092b2185a1a83b5129913688),
(148, .endScan 0xd602e34694c89b442ac283b08e991368843b2a5489905bd4c2190b285ac05c68d29913688),
(146, .endScan 0x32b861688c991368843b2a5489905bd4c218932872b86168709913688),
(145, .endScan 0xc86ba80e1a644da20d5146384d4c89b44321aea08729913688),
(140, .endScan 0xd61a902e94c89b441ac35205d29913688),
(138, .endScan 0x32b86168709913688),
(137, .endScan 0x32b8606d119913688),
(131, .endScan 0x32b8606d0e1913688)]),
(168, .layer 0x35056a06b0b913688 0xeca93062416f53068ac421 [(145, .endScan 0x2e055c0686b913688),
(133, .endScan 0x16a35046b0b913688)]),
(164, .layer 0x1a1b0a46a65913688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b05a1ae205335913688),
(137, .endScan 0x1ac30345335913688),
(131, .endScan 0x18390d7510d913688)]),
(148, .layer 0x36155c28709913688 0xeca93026416f5308642ca1 [(137, .endScan 0x36155c28859913688),
(131, .endScan 0x2bae075621913688)]),
(145, .layer 0x3606ab8070d913688 0x0 [(140, .endScan 0x36a10d4384d913688)]),
(140, .layer 0x36a10d45709913688 0x0 [(131, .endScan 0x2d453ae621913688)]),
(137, .layer 0x3606ab80b0b913688 0x0 []),
(133, .layer 0x321aea08ae1913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_304_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [304]) t_c1104_d1057_584_304 = true := by
  simp only [t_c1104_d1057_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e62417152e68ac421 [(273, .layer 0x4104c2072b060683a5713688 0x4aa34398905c4d39a2b1086551a1cc482e269cd1588432a8d0e62417134e68ac42143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x1715a8d4191c4da2134a8d0e62417134e68ac4219a546873120b89a73456120c3b2a5490985bd4c10ab218751952053a4713688),
(133, .endScan 0x32a358403a5713688)]),
(261, .layer 0x4104c206ac2e840c6c713688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(164, .endScan 0x146ab03a0b0b89b4406356a0686272b68843b2a5490985bd4c10ab1a0721683b096171368843b2a5490985bd4c10ab2186e1503ae121713688),
(162, .endScan 0x289ae22885273368843b2a5490985bd4c092b1a042d45c7506471368843b2a5490985bd4c092b21842a76a06a64713688),
(148, .endScan 0x170ab4031a6389b4400b9637506272368843b2a5489905bd4c2190b286e15680634c713688),
(146, .endScan 0x2d072c30a6471368843b2a5489905bd4c21893286ac2e80634c713688),
(145, .endScan 0x1660b5d4185c4da2144cb0b8132b89b4432a358403ac713688),
(140, .endScan 0x195184b4847391b440654695604c72b688),
(138, .endScan 0xd2e55610972b688),
(137, .endScan 0x289ae44510a733688),
(131, .endScan 0x2ac2e840c6c713688)]),
(164, .layer 0x6a15386a64713688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b045c56a3510c713688),
(137, .endScan 0x20d6e23088a72b688),
(131, .endScan 0x5c56a34a0c713688)]),
(148, .layer 0x2e816146361713688 0xeca93026416f5308642ca1 [(137, .endScan 0x2ac283b0b0c713688),
(131, .endScan 0x2e816146361713688)]),
(145, .layer 0x32b060683a5713688 0x0 [(140, .endScan 0x5996a3504c713688)]),
(140, .layer 0x654695610972b688 0x0 [(131, .endScan 0x32a30969191723688)]),
(137, .layer 0x28c6a986129713688 0x0 []),
(133, .layer 0x2ac2e840c6c713688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_296_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [296]) t_c1104_d1057_584_296 = true := by
  simp only [t_c1104_d1057_584_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_273 : Tree := .layer 0x410582070576a0d621913688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c842ca8f1226417152e6824ac1 [(162, .endScan 0x30c2a38386d913688074e58610db226d1087654a92130b7a981256340c3d4b2a19085d4bc32a189043570c75129913688),
(148, .endScan 0x182da835894c89b44305b50688e991368843b2a5489905bd4c2190b28705b506b129913688),
(146, .endScan 0x2ac2e398b0c89b4405585c750e191368843b2a5489905bd4c218932845585c73a21913688),
(140, .endScan 0x2dcb119886c89b4405d5682b04e913688),
(138, .endScan 0x2ac2e998a4c89b4435546103d49913688),
(137, .endScan 0x30576a0d119913688),
(133, .endScan 0x35436148729913688),
(131, .endScan 0x30576a0d621913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [273]) t_c1104_d1057_584_292_273 = true := by
  simp only [t_c1104_d1057_584_292_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_265 : Tree := .layer 0x410982070c2aa70a63913688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(162, .endScan 0x1b50b1b01ae44da210f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189043a72c35129913688),
(148, .endScan 0x3b95c3510991368843b2a5489905bd4c2190b2846d55c2c04b913688),
(146, .endScan 0x30a32a7506391368843b2a5489905bd4c218932870c2ab8530b913688),
(145, .endScan 0x1b50aea418e44da2186aa8d4131c89b442ec2a188363913688),
(140, .endScan 0x2dcb11a885c89b4405d5682e04b913688),
(138, .endScan 0x2e216a34a5c89b4435546101d4b913688),
(133, .endScan 0x30c2aa70b0b913688),
(131, .endScan 0x30c2aa70a63913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [265]) t_c1104_d1057_584_292_265 = true := by
  simp only [t_c1104_d1057_584_292_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_259 : Tree := .layer 0x810582070d4aa358c1913688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(162, .endScan 0x3237402bd4c89b4421ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189046b8a835629913688),
(148, .endScan 0x6d55c2c0c991368843b2a5489905bd4c2190b2846d55c2c609913688),
(146, .endScan 0x1aa228d83b0c89b4430468bb50e191368843b2a5489905bd4c218932870468bb5621913688),
(145, .endScan 0xbb0a860c99644da2186aa8d5830c89b4430d4aa35621913688),
(140, .endScan 0x5b96835609913688),
(138, .endScan 0x1aaa3080bc6c89b4405d42d0664d913688),
(137, .endScan 0x30d4aa35819913688),
(133, .endScan 0x2ec421a88e9913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [259]) t_c1104_d1057_584_292_259 = true := by
  simp only [t_c1104_d1057_584_292_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_162 : Tree := .layer 0x3d42386a65913688 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_162_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [162]) t_c1104_d1057_584_292_162 = true := by
  simp only [t_c1104_d1057_584_292_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_148 : Tree := .layer 0x6d55c2c609913688 0xeca93026416f5308642ca1 [(137, .endScan 0x6d55c2c059913688),
(131, .endScan 0x3b95c35221913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [148]) t_c1104_d1057_584_292_148 = true := by
  simp only [t_c1104_d1057_584_292_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_146 : Tree := .layer 0x30c2ab85661913688 0xeca93026416f5308624ca1 [(137, .endScan 0x30c2ab85319913688),
(133, .endScan 0x30a32a7560c913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_146_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [146]) t_c1104_d1057_584_292_146 = true := by
  simp only [t_c1104_d1057_584_292_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_145 : Tree := .layer 0x2ec2a18866c913688 0x0 [(140, .endScan 0x30d551ab04c913688),
(138, .endScan 0x6d42bab20c913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [145]) t_c1104_d1057_584_292_145 = true := by
  simp only [t_c1104_d1057_584_292_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_140 : Tree := .layer 0x5d5682e609913688 0x0 [(131, .endScan 0x5b96235621913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [140]) t_c1104_d1057_584_292_140 = true := by
  simp only [t_c1104_d1057_584_292_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_138 : Tree := .layer 0x355461017a9913688 0x0 [(133, .endScan 0x5c42d46729913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_138_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [138]) t_c1104_d1057_584_292_138 = true := by
  simp only [t_c1104_d1057_584_292_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_137 : Tree := .layer 0x30c2aa70a63913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [137]) t_c1104_d1057_584_292_137 = true := by
  simp only [t_c1104_d1057_584_292_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_133 : Tree := .layer 0x30c2aa70ae1913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [133]) t_c1104_d1057_584_292_133 = true := by
  simp only [t_c1104_d1057_584_292_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292_131 : Tree := .layer 0x30c2aa70acc913688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_131_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) ++ [131]) t_c1104_d1057_584_292_131 = true := by
  simp only [t_c1104_d1057_584_292_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c84232a4390985c54b90ab1a04ca90e42617152e42ac861 [(273, t_c1104_d1057_584_292_273), (265, t_c1104_d1057_584_292_265), (259, t_c1104_d1057_584_292_259), (162, t_c1104_d1057_584_292_162), (148, t_c1104_d1057_584_292_148), (146, t_c1104_d1057_584_292_146), (145, t_c1104_d1057_584_292_145), (140, t_c1104_d1057_584_292_140), (138, t_c1104_d1057_584_292_138), (137, t_c1104_d1057_584_292_137), (133, t_c1104_d1057_584_292_133), (131, t_c1104_d1057_584_292_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_292_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [292]) t_c1104_d1057_584_292 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_292_273_ok, t_c1104_d1057_584_292_265_ok, t_c1104_d1057_584_292_259_ok, t_c1104_d1057_584_292_162_ok, t_c1104_d1057_584_292_148_ok, t_c1104_d1057_584_292_146_ok, t_c1104_d1057_584_292_145_ok, t_c1104_d1057_584_292_140_ok, t_c1104_d1057_584_292_138_ok, t_c1104_d1057_584_292_137_ok, t_c1104_d1057_584_292_133_ok, t_c1104_d1057_584_292_131_ok, Bool.and_self]

private def t_c1104_d1057_584_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba97865432108ca90e26417152e8642ca1 [(265, .layer 0xa10442075a32808b33313688 0x6549871320b87a94321650c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(145, .endScan 0x144cb5d418cc4da2028d51d9035c91b4435a328089ab313688),
(140, .endScan 0x2a433d489185bc4d109a32845cae206a8b923688),
(138, .endScan 0x2e816a34a5989b4435d02144b8b313688),
(133, .endScan 0x35a32808ba3313688),
(131, .endScan 0x35a32808b33313688)]),
(259, .layer 0x2104c206ba32d00c65313688 0x43cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(146, .endScan 0x4d815450e63626d1087a96543210ba9786543120c3d4b2a19085d4bc32a18906ba32c06325313688),
(145, .endScan 0x28b32c3306531368834aa54389185c3d490a1b286ba32d00335313688),
(140, .endScan 0x5cae20674a923688),
(138, .endScan 0x2e816a33a6189b4435d0214474e313688),
(137, .endScan 0x2ba32d00d0d313688),
(133, .endScan 0x2ba32d00c65313688)]),
(146, .layer 0x33a32a05334313688 0x4bc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(145, .layer 0x23b821a8d0d313688 0x0 [(140, .endScan 0x51aa3b340d923688),
(138, .endScan 0x5132d73a0c313688)]),
(140, .layer 0x5cae206751923688 0x0 [(131, .endScan 0x5cae206751923688)]),
(138, .layer 0x35d02144771313688 0x0 [(133, .endScan 0x5d02d46729313688)]),
(137, .layer 0x23b821a8b0e313688 0x0 []),
(133, .layer 0x23b821a8b8c313688 0x0 []),
(131, .layer 0x23b821a8ba1313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [276]) t_c1104_d1057_584_276 = true := by
  simp only [t_c1104_d1057_584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(268, .layer 0x810582070d2aa35609913688 0x19525e04c82e1ea4d0859430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(137, .endScan 0x30d2aa35059913688),
(133, .endScan 0x35d02170669913688),
(131, .endScan 0x30d2aa35609913688)]),
(140, .layer 0x3542e8407a9913688 0x0 [(131, .endScan 0x55ae840729d13688)]),
(137, .layer 0x3ba0571066b13688 0x0 []),
(133, .layer 0x3ba05711a1b13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [273]) t_c1104_d1057_584_273 = true := by
  simp only [t_c1104_d1057_584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842 [(259, .layer 0x4104420455ae840ce5313688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(138, .endScan 0x13543023395195b4428ca0c6e62a323688),
(137, .endScan 0x55ae840d1d313688),
(133, .endScan 0x55ae840ce5313688)]),
(138, .layer 0x3ca8d1610d32b688 0x12f0ca86421752f0ca86241 []),
(137, .layer 0x3542e8409ab313688 0x0 []),
(133, .layer 0x3542e8408ee313688 0x0 []),
(131, .layer 0x3542e8408f5313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [268]) t_c1104_d1057_584_268 = true := by
  simp only [t_c1104_d1057_584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x3ba0571161d13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [265]) t_c1104_d1057_584_265 = true := by
  simp only [t_c1104_d1057_584_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421 [(131, .layer 0x3ba0571174313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [584]) ++ [261]) t_c1104_d1057_584_261 = true := by
  simp only [t_c1104_d1057_584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_584 : Tree := .layer 0x0 0x2a3b18905cd439a32908551d8c842e6a1d94d0842a8ec64217350eca68421 [(529, t_c1104_d1057_584_529), (517, t_c1104_d1057_584_517), (324, t_c1104_d1057_584_324), (321, t_c1104_d1057_584_321), (304, t_c1104_d1057_584_304), (296, t_c1104_d1057_584_296), (292, t_c1104_d1057_584_292), (276, t_c1104_d1057_584_276), (273, t_c1104_d1057_584_273), (268, t_c1104_d1057_584_268), (265, t_c1104_d1057_584_265), (261, t_c1104_d1057_584_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_584_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [584]) t_c1104_d1057_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_529_ok, t_c1104_d1057_584_517_ok, t_c1104_d1057_584_324_ok, t_c1104_d1057_584_321_ok, t_c1104_d1057_584_304_ok, t_c1104_d1057_584_296_ok, t_c1104_d1057_584_292_ok, t_c1104_d1057_584_276_ok, t_c1104_d1057_584_273_ok, t_c1104_d1057_584_268_ok, t_c1104_d1057_584_265_ok, t_c1104_d1057_584_261_ok, Bool.and_self]

private def t_c1104_d1057_580_529_322 : Tree := .layer 0x4104c2045731d40d4c893688 0x8976543210ba97865432108eca93042617152e24ca6817698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(265, .endScan 0x6b31d4505c8936886ae500e1719126d100259b5a417324da21aba01c3586449b4406970d6905c8936886ae0070d699126d10a1e075d4488c4da21aba01c3586449b4435940386acc89368851a9a361234626d10a3096638474a4da21314eca86421752f0ca864214104c2075728070d4c893688),
(261, .endScan 0xba614621d3224da2034d45c6866449b4406b30d6b04c89368800eed4dc219126d101a5c35ac13224da202cc29d98a6449b441d952a6084c2e1ea449950c235c3535886449b4406d45c6b10c8936886a31c2076446a6d101ae8262c436a4da21314eca86421752f0ca864214105820469a8b8d60c893688),
(193, .endScan 0x735d31065a93688518498bc2ca526d101acc3464196a4da21859842c6b2949b44307019ae16235368860e680d1aca526d10a069a1d4394a4da218616e2e096149b4428634d0ea25293688),
(176, .endScan 0x6a29c207ac4626d10d708290f590a4da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10868d4d1b3122313688),
(168, .endScan 0x6b8ea2b0648936886b08a308739526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10875845184c5ca93688),
(164, .endScan 0x87546a92130b79a82156430eae8070d4c9126d1087654a92130b7a982156340c3b2a5490985bd4c10ab2184578ea06a64893688),
(162, .endScan 0x76548a92130b78a91256430d0c687622c52a6d1087654a92130b7a981256340c3b2a5490985bd4c092b21868781d74a22313688),
(148, .endScan 0x34c6e15836449b4405976a042ccc9368843b2a5489905bd4c2190b284570ea06a74893688),
(146, .endScan 0x1431a6b88a6449b4406970d690cc89368843b2a5489905bd4c218932846970d6b20c893688),
(140, .endScan 0x143c46b7032449b4405d2dc03c4c893688),
(138, .endScan 0x34b86b5886149b4400735d6e20c893688),
(137, .endScan 0x5731d40a74893688),
(133, .endScan 0x5731d40c6c893688),
(131, .endScan 0x6b31d4560c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_322_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [322]) t_c1104_d1057_580_529_322 = true := by
  simp only [t_c1104_d1057_580_529_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_321 : Tree := .layer 0x410582046b30ba1744293688 0x225d950c842ea5e1950c84312eca86421752f0ca8642100 [(304, .endScan 0xc3582e2c494a4da2186165c5892949b4430c2cb8c0e5293688618597380ca526d10c3097170594a4da2035d302c4b2949b4403d3507096529368807acc0e12ca526d101b4c2962594a4da20eca9512642170f52ac8642198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d590c482eca951264217152eac86421410582070c2cb8b825293688),
(296, .endScan 0x1b58262c5b0a4da21809b4a58b6149b4406945d0e15c2936885034ba6a0b8526d10a06ba1d4470a4da202cc353a88e149b4405c34a7511c2936880ba0d4ea238526d10170d61d4470a4da20eca9512642170f52ac6842198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac684214104c20681a5d0ea1c293688),
(292, .endScan 0xd44da02c5b0a4da2006d3435836549b4435136808aec2936886a26d0314d8526d10d44d0162eb0a4da202bd0638596149b44351b4058b2c2936883b2a54491885c3d4ab10a1845d06870aec293688660d1a0c659526d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5884d02eca951246217152eac4286141058207513680b16c293688),
(290, .endScan 0x9863468c1b2a4da2133068d01d6549b442618d1a02eca936884c31a330659526d1098623460db2a4da21ab808c3196549b44261a8d1826ca936883b2a54491885c3d4ab0921845d08d302eca93688660d1a0c659526d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5848d02eca951246217152eac2486141058206618d1a306ca93688),
(276, .endScan 0x35d04c58b6149b4405d06b0b1ac2936880d7413115d8526d101ae826629b0a4da2035c262c596149b4430b36058b2c2936880d7418b1658526d10c2ec2162cb0a4da20368262c5b6149b4405d28c5892e2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410582046ba098b16c293688),
(274, .endScan 0x1a8b30858d6149b4430a26d0b16c2936886144da1a1d8526d10c289b4741b0a4da21851342e8d6149b4430a3685d12c2936886144d8ba258526d101741a1785b0a4da21809b42e8b6149b4428a34c5c12e2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410582070a26d0ba2c293688),
(268, .endScan 0xb84c342c5b0a4da21a8835858ba149b442e130d08aec2936885c261a314d8526d10a34d8162cb0a4da2170c262c596149b442e1a0c58b2c29368851b610b1658526d10a26c2162eb0a4da2185c352c492949b442629d950c842ea5e1950c843314eca86421752f0ca8642141058206e130d0b16c293688),
(266, .endScan 0xb84d468c530a4da2035985d18a6149b4406b30ba50cc2936885c30b33a218526d10d441b574430a4da21851b4ae886149b4430a26d5d10c2936880bb0d63a218526d101a617474530a4da2186165ce086949b442629d950c842ea5e1950c843314eca86421752f0ca86421410582046b30ba3a0c293688),
(176, .endScan 0x517498162cc526d101469352c598a4da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10870c2cb8b825293688),
(168, .endScan 0x289ae10b1742936880b30d6162e8526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10846985d0ba2c293688),
(164, .endScan 0x87546a92130b79a821564308bb0d61a1c8526d1087654a92130b7a982156340c3b2a5490985bd4c10ab21845d86b0ba24293688),
(162, .endScan 0x30a26d4b1642936886144da9a1c8526d1087654a92130b7a981256340c3b2a5490985bd4c092b21870a26d4ba24293688),
(148, .endScan 0x1a8bb4058b2149b4430a3694d0e429368843b2a5489905bd4c2190b2870a3694ba24293688),
(146, .endScan 0x1a8836a58b2149b4435106d4d0e429368843b2a5489905bd4c218932875106d4ba24293688),
(140, .endScan 0x35d44c58b2149b442e18598ba24293688),
(138, .endScan 0x35985d18a6149b4406b30ba3a0c293688),
(137, .endScan 0x6b30ba1a1c293688),
(133, .endScan 0x6b30ba162c293688),
(131, .endScan 0x2e1351a162c293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_321_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [321]) t_c1104_d1057_580_529_321 = true := by
  simp only [t_c1104_d1057_580_529_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_304 : Tree := .layer 0x41058206e1a6a08764293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8423b2a4c18905c54ba1ab1085d95260c482e2a5d0d58482eca93062417152e86ac421 [(261, .endScan 0x35c2518872c2936885784c291358526d10af09851a1b0a4da215e18523496149b442bc2604696c2936885c26a087358526d10ac69811a5b0a4da217088621ca65c9b442e130a468ec2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206bc26148d2c293688),
(259, .endScan 0x3518ac2072c35368857709811358526d10aee1301a1b0a4da21a8b3021e96149b4435d440439ac2936885634c0e12d8526d10b863840e532a4da2158d06384b6149b442dc260468ec2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206bb84c08d2c293688),
(168, .endScan 0x6b28c7511c2936880a34d4ea238526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10868d35046b1c293688),
(164, .endScan 0x87546a92130b79a8215643087a614d1358526d1087654a92130b7a982156340c3b2a5490985bd4c10ab21843d30a6e12c293688),
(162, .endScan 0x3174c7512c29368806295a58358726d1087654a92130b7a981256340c3b2a5490985bd4c092b2186b1a6046b2c293688),
(148, .endScan 0x18682e35896149b4428c551b08ec31368843b2a5489905bd4c2190b2843d3506e12c293688),
(146, .endScan 0x18d6637096149b442ea260468ec29368843b2a5489905bd4c21893286bc26046b2c293688),
(140, .endScan 0x185cb0b5886189b442e1b5043b24293688),
(138, .endScan 0x186165d5886149b442e1a6a03b0c293688),
(137, .endScan 0x2e1a6a08b1c293688),
(133, .endScan 0x30c2cb8d624293688),
(131, .endScan 0x30d60b8d624293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [304]) t_c1104_d1057_580_529_304 = true := by
  simp only [t_c1104_d1057_580_529_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_296 : Tree := .layer 0x4104c2060a34d4eb03293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5cd158482eca93062417152e68ac421 [(261, .endScan 0x9b510621d94a4da21051a6a70b1949b4420a34d750632936885830d0e16c6526d1012e171d448ca4da2128d30385b1949b442c1ae046b232936880174b8ea217126d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2060a34d4ea23293688),
(259, .endScan 0xd20d8521d94a4da2025986a70b1949b4404b30d750632936880960d4ea346526d10d20d810ed94a4da2025c353a891949b4404d4dc3510b89368851ae10cc256526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2044b30d4ea23293688),
(164, .endScan 0x87546a92130b79a821564308b84a76a0c7126d1087654a92130b7a982156340c3b2a5490985bd4c10ab21868d70866163293688),
(162, .endScan 0x28c25c750638936885184a76a0c7126d1087654a92130b7a981256340c3b2a5490985bd4c092b2186c1ae046963293688),
(148, .endScan 0x146ba0330b1949b4430bb0a688e429368843b2a5489905bd4c2190b2845b84c74163293688),
(146, .endScan 0x2cc35318b3149b4430176a6c0e429368843b2a5489905bd4c218932845986a63a26293688),
(140, .endScan 0x3682e35896149b4420bae075123293688),
(138, .endScan 0x35c26b5886149b4420a34d7580b293688),
(137, .endScan 0x5984d4ea23293688),
(133, .endScan 0x6b84d4d624293688),
(131, .endScan 0x6d28b8d624293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [296]) t_c1104_d1057_580_529_296 = true := by
  simp only [t_c1104_d1057_580_529_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_292 : Tree := .layer 0x4104c20687ae10cc2c293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217546982130b89a721564309d9526084c2e2a5c8558d02eca93042617152e42ac861 [(265, .endScan 0x287ae10c17429368801b5d4ca0b9126d10a1eb84829d0a4da202eb2e1812e449b44287ae060b34293688617616504b9126d1015e10ed453224da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20687ae10c174293688),
(162, .endScan 0x5d44c7306c8936880af0876a0d9126d1087654a92130b7a981256340c3b2a5490985bd4c092b2184077632522cc93688),
(148, .endScan 0x2a43b5489185bcc510a1b2870bb0b282cc89368843b2a5489905bd4c2190b2870bb0b2b04c893688),
(146, .endScan 0x35c2635836449b44287ae060ba429368843b2a5489905bd4c2189328687ae066164293688),
(140, .endScan 0x25d7119886549b4405d65c3304c893688),
(138, .endScan 0x6d7535832449b44287ae12614c293688),
(137, .endScan 0x287ae10c174293688),
(133, .endScan 0xdaea6560c893688),
(131, .endScan 0x287ae10cc2c293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [292]) t_c1104_d1057_580_529_292 = true := by
  simp only [t_c1104_d1057_580_529_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_290 : Tree := .layer 0x4104c206c635c08d2c293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d9526084c2e2a5c4958d02eca93042617152e24ac861 [(265, .endScan 0xb86306b417224da21631ae0459a149b4406ba056105cd5368850c45aca0e8726d10d051b5a417224da2143056b289a1c9b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c20686215aca34393688),
(261, .endScan 0xb8611621d3254da21a0a36a6866449b4434146d6b04c89368801aed4d6219126d10d051b5ac13224da21a51b021da6449b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582074146d4d60c893688),
(148, .endScan 0x23c46b7036449b442860ad651a439368843b2a5489905bd4c2190b2868635c74a24293688),
(146, .endScan 0x143c25d88a6449b4434146d690cc89368843b2a5489905bd4c218932874146d6b20c893688),
(140, .endScan 0x170c46b5832449b442c63604696c293688),
(138, .endScan 0x1a0a36b5886149b4406ba056320cd53688),
(137, .endScan 0x2c635c08974293688),
(133, .endScan 0x2c635c08d64293688),
(131, .endScan 0x2e18c1ad60c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [290]) t_c1104_d1057_580_529_290 = true := by
  simp only [t_c1104_d1057_580_529_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_276 : Tree := .layer 0x410542045970d4e624293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x1a6a2e34470a4da21ac1b5044ae149b4435176820a5c2936885c3098c16b8526d107654a981320b87a94321650cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207517680c15c293688),
(259, .endScan 0x2951da6048c2e269c850d943a8bb406076149b442951da6048c2e269c850d9434a8ed3024617134e4286ca1a5476981230b89a72143650cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207517680c62c293688),
(146, .endScan 0xba8d0c6358526d1076548a91320b78a94312650c3b2a5489905bd4c218932845786866a2c293688),
(140, .endScan 0x3b2a45489185bc54909a32846784a6c1ac293688),
(138, .endScan 0x1631ae184a6149b4405970d7310c293688),
(137, .endScan 0x5970d4e11c293688),
(133, .endScan 0x2c635c0e12c293688),
(131, .endScan 0x69a8b8d624293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [276]) t_c1104_d1057_580_529_276 = true := by
  simp only [t_c1104_d1057_580_529_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_274 : Tree := .layer 0x410582075106d4c744293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xd651b022570a4da2184176a688e149b4435106d6505c2936886a20d4ca338526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075106d4ca1c293688),
(261, .endScan 0x34b06a087ac2936886a20da981d8526d107654a981230b87a91243650ea20d4c6358526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075106d4c62c293688),
(140, .endScan 0x1aba30306b2149b4435106a63a34293688),
(138, .endScan 0x3b2a45489185bc54891a32875106d63a0c293688),
(137, .endScan 0x35106d4ca1c293688),
(133, .endScan 0x3082ed4d624293688),
(131, .endScan 0x35946c0872c293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [274]) t_c1104_d1057_580_529_274 = true := by
  simp only [t_c1104_d1057_580_529_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_268 : Tree := .layer 0x4104c20467a8b0ca34293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x2c625c0e1662936880d34171a1ca526d101a682eac194a4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820469a0b8d625293688),
(138, .endScan 0x133c20b4686949b44067a8b2518c293688),
(137, .endScan 0x261a8b8d11c293688),
(133, .endScan 0x2678414d1a5293688),
(131, .endScan 0x26170d4d624293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [268]) t_c1104_d1057_580_529_268 = true := by
  simp only [t_c1104_d1057_580_529_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_266 : Tree := .layer 0x4105820469709ad701293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xba0d6601d84a4da2034b84d6870949b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820469709ad621293688),
(137, .endScan 0x69709ad819293688),
(133, .endScan 0x69709ad621293688),
(131, .endScan 0x261741ad621293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [266]) t_c1104_d1057_580_529_266 = true := by
  simp only [t_c1104_d1057_580_529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_265 : Tree := .layer 0x4105820469709a9b03293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x69709a9a23293688),
(131, .endScan 0x261741a9a23293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [265]) t_c1104_d1057_580_529_265 = true := by
  simp only [t_c1104_d1057_580_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_261 : Tree := .layer 0x4105820469709a9ac4293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e8359810ec293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [261]) t_c1104_d1057_580_529_261 = true := by
  simp only [t_c1104_d1057_580_529_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529_259 : Tree := .layer 0x4105820661741a9ac4293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) ++ [259]) t_c1104_d1057_580_529_259 = true := by
  simp only [t_c1104_d1057_580_529_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_529 : Tree := .layer 0x0 0x1da150c842ea25d950c842a8cf026417350e6824ca1 [(322, t_c1104_d1057_580_529_322), (321, t_c1104_d1057_580_529_321), (304, t_c1104_d1057_580_529_304), (296, t_c1104_d1057_580_529_296), (292, t_c1104_d1057_580_529_292), (290, t_c1104_d1057_580_529_290), (276, t_c1104_d1057_580_529_276), (274, t_c1104_d1057_580_529_274), (268, t_c1104_d1057_580_529_268), (266, t_c1104_d1057_580_529_266), (265, t_c1104_d1057_580_529_265), (261, t_c1104_d1057_580_529_261), (259, t_c1104_d1057_580_529_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_529_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [529]) t_c1104_d1057_580_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_529_322_ok, t_c1104_d1057_580_529_321_ok, t_c1104_d1057_580_529_304_ok, t_c1104_d1057_580_529_296_ok, t_c1104_d1057_580_529_292_ok, t_c1104_d1057_580_529_290_ok, t_c1104_d1057_580_529_276_ok, t_c1104_d1057_580_529_274_ok, t_c1104_d1057_580_529_268_ok, t_c1104_d1057_580_529_266_ok, t_c1104_d1057_580_529_265_ok, t_c1104_d1057_580_529_261_ok, t_c1104_d1057_580_529_259_ok, Bool.and_self]

private def t_c1104_d1057_580_521_322 : Tree := .layer 0x4104c2045731d4094cc93688 0x8976543210ba97865432109da6150c842ea25d950c482ed30a864217512eca862417698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(261, .endScan 0xba614622531a4da2035986b6026349b442614636e10c6936880d35171a218d26d101a5c35b0131a4da2004bb1ba886349b441d952a6084c2e1ea449950c235c3536086349b4406d45c6c10c69368857700761619126d101ae82634435a4da21314eca86421752f0ca864214105820469a8b8d80c693688),
(193, .endScan 0x735d29065c9368850f41a0a4cb926d101acc34a4195a4da21441b43a832b49b443060c9ae16235368800f4d0d22cb926d10a20d8cd4394a4da2018d7526096649b4428784989a25c93688),
(176, .endScan 0x2bc40b20a66c936885c2ca4418c4f26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10843a70d75064893688),
(168, .endScan 0x1283b50352e449b4425a36206b1c2936886b28070d638526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10865a3620695c293688),
(164, .endScan 0x87546a92130b79a82156430c3b2a5490985bd4c10ab1a045786a7506489368843b2a5490985bd4c10ab2184578ea04a64c93688),
(162, .endScan 0x76548a92130b78a91256430c3b2a5490985bd4c092b1a06cc31144c6275368843b2a5490985bd4c092b21875748184d62313688),
(148, .endScan 0x598dc3506469368843b2a5489905bd4c2190b284570ea04a74c93688),
(146, .endScan 0x20746d7510c29368843b2a5489905bd4c218932846970d6c20c693688),
(145, .endScan 0x1acc35a4191a4da202e96e03132349b4405731d40a64c93688),
(140, .endScan 0x42a3b5489185bcd4109a32845d2dc04c4c693688),
(138, .endScan 0x34b86b4886349b4400735d6c20cc93688),
(133, .endScan 0x5731d4086cc93688),
(131, .endScan 0x5731d4094cc93688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_322_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [322]) t_c1104_d1057_580_521_322 = true := by
  simp only [t_c1104_d1057_580_521_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_321 : Tree := .layer 0x4104c204576618cc2c293688 0x225d950c842ea5e1950c84312eca86421752f0ca8642100 [(304, .endScan 0x1ae38582195a4da2186b05c4432b49b4406b8e1443256936880d7616084cad26d10c30b2e30195a4da2185d06a0c32b49b4430d45d04265693688062ec6682ca526d10cc883518d9624da20eca9512642170f52ac8642198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d590c482eca951264217152eac86421410582046b8e160865693688),
(296, .endScan 0x16cc3198570a4da21441ae330ae149b4405d06a7511c293688518686ea238526d101ac17198570a4da21441ae9a82e149b44281ae33511c2936885184c6ea238526d10a06b8cd4470a4da20eca9512642170f52ac6842198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac684214104c2068835c66a1c293688),
(292, .endScan 0x986370941b1a4da2006d3436836349b442618dc2832c6936880ba694604d8d26d10d44da0229b1a4da21843b0b4196349b44309b096826c6936883b2a54491885c3d4ab10a1845986330aec2936880c0d1a5c658d26d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5884d02eca951246217152eac4286141058206618dc2506c693688),
(290, .endScan 0x95e206829b324da202cc409b1b6349b442578818532cc936884b851a0c4d8d26d1098634680db1a4da21a8948c3196349b4425780d0526cc936883b2a54491885c3d4ab0921866148d062eca9368866291a0c659526d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5848d02eca951246217152eac248614104c20657881a0a6cc93688),
(276, .endScan 0x1a89b512826349b4435836b0034c6936886a26d450618d26d101aeb30a0c31a4da21a89b5101a6349b443097616830c6936880d74b850618d26d10d46d44a0c31a4da2185d84b4186349b4430d45d2830c6936884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410582075136a2504c693688),
(274, .endScan 0x1709a8d01a6349b4406b30ba504c6936886a20dad2218d26d10830daca4531a4da2035985d08a6349b4405786b2910cc9368801ae9ad2218d26d10d40daca4431a4da2034c2e948a6349b44061aeb2910c6936884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410582046b30ba520c693688),
(268, .endScan 0x1ae96614131a4da217082e330a6349b4426175c2830c6936880d74b300698d26d10174da8a0c31a4da202eba518186349b4436160368d0c6936880baeb060618d26d101aeba0a0c31a4da2146ba898186349b442629d950c842ea5e1950c843314eca86421752f0ca86421410582046ba598504c693688),
(266, .endScan 0xb4438698531a4da21a8836b2826349b442e18598d10c6936880d66174a098d26d10c20375b8431a4da21441ae9a826349b4430a26d4d10c6936886a06d652218d26d10c01bacb8431a4da2030d1514e863a9b442629d950c842ea5e1950c843314eca86421752f0ca8642141044206880eba6a0c693688),
(176, .endScan 0x30b8dc250646936880c35d4ca0c8d26d1087654a93120b7a984356120c3b2a5498905bd4c21ab10875c451a0a64693688),
(168, .endScan 0x1853b096832349b4406b85d0d064693688612ea2118d8d26d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10845b30c6615c293688),
(164, .endScan 0x87546a92130b79a82156430c3b2a5490985bd4c10ab1a045d86b0d06469368843b2a5490985bd4c10ab21868c6d1a0c64693688),
(162, .endScan 0xd74c6d06469368843b2a5490985bd4c092b1a070a26d4d06469368843b2a5490985bd4c092b2186dc0c188d64693688),
(148, .endScan 0x6b8d98506469368843b2a5489905bd4c2190b2845770c66164293688),
(146, .endScan 0x35106d4d06469368843b2a5489905bd4c2189328457661a614c293688),
(145, .endScan 0xc1c175384b0a4da2170c2cc6886349b4406b30ba1a0c693688),
(140, .endScan 0x42a3b5489185bcd4109a328457a8876164293688),
(138, .endScan 0x1a8836a6832349b440576618e164293688),
(133, .endScan 0x6ba0b31a0c693688),
(131, .endScan 0x26171b84a0c693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_321_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [321]) t_c1104_d1057_580_521_321 = true := by
  simp only [t_c1104_d1057_580_521_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_304 : Tree := .layer 0x4104c206ba36060d2c293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5d0d58482eca93062417152e86ac421 [(261, .endScan 0x35d4218d10c7136880a2e58e1618e26d10175a0ec2431a4da2035110366a63c9b442e162a20c4c7936885c22a441a98f26d108c5c31c2532a4da20309463aca6349b44051a63750cc8936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181054206e162a4418c793688),
(259, .endScan 0x6b8e16510c6936885d48c2c1a18d26d101aec2ca2131a4da2030c55134a63a9b442bc46120b4cc9368857861641499926d10186284d6531d4da201e305d84a6549b4405c661750cc8936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206bc4616414cc93688),
(168, .endScan 0x168d81834ae149b44251b0a4685ca936880a34d4e80b9526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b1086d1b030695c293688),
(164, .endScan 0x87546a92130b79a82156430c3b2a5490985bd4c10ab1a046d30a6886c69368843b2a5490985bd4c10ab2186b1b030696c293688),
(162, .endScan 0x23170c7086ca9368843b2a5490985bd4c092b1a06e1a604586c69368843b2a5490985bd4c092b2186b18e10586cc93688),
(148, .endScan 0x3b9617510c31368843b2a5489905bd4c2190b2866a10a6898c793688),
(146, .endScan 0x3c2cbb510c29368843b2a5489905bd4c21893286614ea28d0c693688),
(145, .endScan 0xc282b5b8431c4da2186b2834686349b442e1a6a08b0c693688),
(140, .endScan 0x42a3b5489185bcd4109a32873a20d45c4c893688),
(138, .endScan 0x19dc2034636449b442ba36046964293688),
(133, .endScan 0x23a36148d0ca93688),
(131, .endScan 0x2ba36060d2c293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [304]) t_c1104_d1057_580_521_304 = true := by
  simp only [t_c1104_d1057_580_521_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_296 : Tree := .layer 0x4104c2060a34c6eb03293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8421d95260c482e2a5cd158482eca93062417152e68ac421 [(273, .endScan 0x165c319858ca4da2140d26370b1949b4428835c751232936885034c6ea246526d10a06935d418ca4da202cc31985b1949b442c1ae044b0bc9368851ae10c1617926d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20681a4c6ea23293688),
(261, .endScan 0x96e0319858ca4da2100d6e3a891949b442c1843b0b63293688414698dc2c6526d10828d35d418ca4da2128c31985b1949b442c18e14432bc936880b84a76a217126d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2060a34c6ea23293688),
(259, .endScan 0xb26031b858ca4da2166830235b1949b4420ba83b5123293688096618dc2c6526d1012cc35d418ca4da2025c31ba891949b4430b0d1b510b8936885836068d646526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2044b30c6ea23293688),
(164, .endScan 0x87546a92130b79a82156430c3b2a5490985bd4c10ab1a0681ae87506389368843b2a5490985bd4c10ab2186c1b0346b23293688),
(162, .endScan 0xd2dc7506389368843b2a5490985bd4c092b1a068135c7506389368843b2a5490985bd4c092b2186c18e144a63c93688),
(148, .endScan 0x498636e12b29368843b2a5489905bd4c2190b2844b86375123293688),
(146, .endScan 0x20a34d7510b29368843b2a5489905bd4c218932860a34d7580b293688),
(145, .endScan 0xa06931d458ca4da2144d01d85b1949b44281a4c6ea23293688),
(140, .endScan 0x42a3b5489185bcd4109a32845ba6234163293688),
(138, .endScan 0x1441ae3a0b1949b4405d06a66a23293688),
(133, .endScan 0x20a34c6ea23293688),
(131, .endScan 0x4b30c6ea23293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [296]) t_c1104_d1057_580_521_296 = true := by
  simp only [t_c1104_d1057_580_521_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_292 : Tree := .layer 0x4104c206c636068d64293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217546982130b89a72156430bb2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x682ed41a218d26d10d40dac30531a4da2025b8698526349b4404d85868d4c6936880bb0d4ca218d26d1012e1a1c2d31a4da202bc34328a6649b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6824ac1410502044b70d0e14c693688),
(162, .endScan 0x5d44c7406c69368843b2a5490985bd4c092b1a04578686506cc9368843b2a5490985bd4c092b2184077632622ca93688),
(148, .endScan 0x54876a91230b798a2143650c3b2a5489905bd4c2190b287077512c04cc93688),
(146, .endScan 0x35036a6506469368843b2a5489905bd4c21893286c636146b0c293688),
(145, .endScan 0xb9e10117590a4da2170d30b4132349b44287ae10c14cc93688),
(140, .endScan 0x42a3b5489185bcd4109a32845d65c3404c693688),
(138, .endScan 0x1a81b532832349b442c636046b2c293688),
(133, .endScan 0x28c2c18e94c693688),
(131, .endScan 0x2c636068d64293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [292]) t_c1104_d1057_580_521_292 = true := by
  simp only [t_c1104_d1057_580_521_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_290 : Tree := .layer 0x4104c206c631c2894cc93688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c10985c54b892b1a04eca93042617152e24ac861 [(273, .endScan 0x1a5176044a6349b4434146d4d10c6936886144daca098d26d10c289a994631a4da2185136328a6349b4430a36a6510c6936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6842ac1410582070a26d4ca0c693688),
(261, .endScan 0xb70d3110531a4da21a0a36b6026349b4400bad3a610c6936880d750b1a218e26d10b8611598131d4da2035c2e32886349b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582046ba858d80c713688),
(148, .endScan 0x6b8dc2506469368843b2a5489905bd4c2190b286c62a18694c393688),
(146, .endScan 0x4770bb510c29368843b2a5489905bd4c21893287614156cc0c713688),
(145, .endScan 0xd051b5a4191a4da21631b0225a6649b442c635c0894cc93688),
(140, .endScan 0x42a3b5489185bcd4109a3286c636144a4cc93688),
(138, .endScan 0x1a0a36b4886349b4405d7057420c713688),
(133, .endScan 0x2c631c2886cc93688),
(131, .endScan 0x5d7154680c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [290]) t_c1104_d1057_580_521_290 = true := by
  simp only [t_c1104_d1057_580_521_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_276 : Tree := .layer 0x41058207417682d809693688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(259, .endScan 0x2951da6048c2e269c850d9434a8ed3024617134e4286ca1a5476981230b89a72143650c82eb81c2c2d26d10a5476981230b89a72143650cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442064175c0ea21693688),
(146, .endScan 0x35836a2036169368843b2a5489905bd4c2189328689ad1b0861693688),
(145, .endScan 0x2cd35d4185a4da2034d2e141b0b49b443417682d061693688),
(140, .endScan 0x42a3b5489185bcd4109a3287077416c061c93688),
(138, .endScan 0x4bae9a884b49b4400975d35809693688),
(133, .endScan 0x3097612d061693688),
(131, .endScan 0x3417682d809693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [276]) t_c1104_d1057_580_521_276 = true := by
  simp only [t_c1104_d1057_580_521_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_274 : Tree := .layer 0x4105820469709ad841693688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x257701a61612936883b2a54c09185c3d48921b2840974d7506169368840e8d35c2c2526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20607469aea21293688),
(145, .endScan 0xd051b4a4585a4da21441a6ba830b49b44069709ad221693688),
(140, .endScan 0x42a3b5489185bcd4109a32840974d75809693688),
(138, .endScan 0x3b2a45489185bc54891a32875106d65221693688),
(133, .endScan 0x69709ad809693688),
(131, .endScan 0x261741ad061693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [274]) t_c1104_d1057_580_521_274 = true := by
  simp only [t_c1104_d1057_580_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_273 : Tree := .layer 0x4105820469709a9b01693688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x985c3534485a4da2170c2cc60b0b49b441d952a244c82e1ea4d085943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820661a8b8d121693688),
(266, .endScan 0xd28bb400d31a4da21a0a3696826349b441d952a244c82e1ea4d049943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582074146d2d20c693688),
(140, .endScan 0x42a3b5489185bcd4109a328661a8b8d121693688),
(138, .endScan 0x34b84d6884b49b44069709ad809693688),
(133, .endScan 0x69709a9a21693688),
(131, .endScan 0x261741a9a21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [273]) t_c1104_d1057_580_521_273 = true := by
  simp only [t_c1104_d1057_580_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_268 : Tree := .layer 0x410582046ba5984a09693688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842a8ed3024617134e4268ca1 [(138, .endScan 0x128c35330b0b49b4420bad1b0861693688),
(133, .endScan 0x26b851a0a61693688),
(131, .endScan 0x69acb85809693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [268]) t_c1104_d1057_580_521_268 = true := by
  simp only [t_c1104_d1057_580_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_266 : Tree := .layer 0x41044206880eba4d41693688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x2e8359803616936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820469709ad221693688),
(133, .endScan 0x34146d2d809693688),
(131, .endScan 0x2c10eb80d61693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [266]) t_c1104_d1057_580_521_266 = true := by
  simp only [t_c1104_d1057_580_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_261 : Tree := .layer 0x4105820469a8971b01693688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x261ac171a21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [261]) t_c1104_d1057_580_521_261 = true := by
  simp only [t_c1104_d1057_580_521_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521_259 : Tree := .layer 0x41058206e131985b01693688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) ++ [259]) t_c1104_d1057_580_521_259 = true := by
  simp only [t_c1104_d1057_580_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_521 : Tree := .layer 0x0 0xed0a864217512eca86421 [(322, t_c1104_d1057_580_521_322), (321, t_c1104_d1057_580_521_321), (304, t_c1104_d1057_580_521_304), (296, t_c1104_d1057_580_521_296), (292, t_c1104_d1057_580_521_292), (290, t_c1104_d1057_580_521_290), (276, t_c1104_d1057_580_521_276), (274, t_c1104_d1057_580_521_274), (273, t_c1104_d1057_580_521_273), (268, t_c1104_d1057_580_521_268), (266, t_c1104_d1057_580_521_266), (261, t_c1104_d1057_580_521_261), (259, t_c1104_d1057_580_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_521_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [521]) t_c1104_d1057_580_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_521_322_ok, t_c1104_d1057_580_521_321_ok, t_c1104_d1057_580_521_304_ok, t_c1104_d1057_580_521_296_ok, t_c1104_d1057_580_521_292_ok, t_c1104_d1057_580_521_290_ok, t_c1104_d1057_580_521_276_ok, t_c1104_d1057_580_521_274_ok, t_c1104_d1057_580_521_273_ok, t_c1104_d1057_580_521_268_ok, t_c1104_d1057_580_521_266_ok, t_c1104_d1057_580_521_261_ok, t_c1104_d1057_580_521_259_ok, Bool.and_self]

private def t_c1104_d1057_580_515_322 : Tree := .layer 0x4104c2045731d409ac293688 0x10a92ec426172f5042ca861112eca86421752f0ca864213b4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca862417698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(261, .endScan 0x6b31d408ec29368853b4c2a19085d44bb2a189046b36a0466c2936880d663a80e58526d10a7698543210ba8976543120dd301a88cd8526d10a7698543210ba8976543120cc2a53b10985cbd410b2a186e18e14472c29368857700761219526d10ba037401cd4a4da21314eca86421752f0ca86421410582046b31d408ec293688),
(193, .endScan 0xc28860af694a4da210a934ec426172f5042ca6819ae2040ee94a4da210a934ec426172f5042ca8611a6870ac588d4da2130a94ec426172f5042ca861a21d84d4394a4da21a8c7501c96149b4420771c25c25293688),
(176, .endScan 0xd708311599624da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10873a40d689a4293688),
(168, .endScan 0x2518d1b511c2936886129a36a238526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10865076a0695c293688),
(162, .endScan 0x3b2a45490985bc54892b21846ba9c2c0e231368842a4d3b10985cbd410b29a07460e17096235368842a4d3b10985cbd410b2a1846ba9c2c622313688),
(148, .endScan 0x5976a068cc29368843b2a5489905bd4c2190b284570ea04d74293688),
(146, .endScan 0x13518e14396149b4405731c04bac29368843b2a5489905bd4c218932845731c04d6c293688),
(145, .endScan 0xa203b0ced90a4da2034d6e15832149b4406b31d45624293688),
(140, .endScan 0x5736a04d4c293688),
(138, .endScan 0x130b8e02b96149b4428731c2cc2c293688),
(137, .endScan 0x5731d40974293688),
(133, .endScan 0x26a31d450e4293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_322_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [322]) t_c1104_d1057_580_515_322 = true := by
  simp only [t_c1104_d1057_580_515_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_321 : Tree := .layer 0x410582066171b84ac4293688 0x10a92ec426172f5042ca861225d950c842ea5e1950c84312eca86421752f0ca864212a44bb10985cc5390b29a04a912ec42617314e42ca86142a4bb10985cc5390b2a184 [(304, .endScan 0x6b8e1607252936880d71c2c11ca526d101ae3850e494a4da2035d8581c32949b4430ba0d4b0658936880d71c2072ca526d101a9c2c0e694a4da2198a66026b2949b44261529d884c2e5ea085950c2eca9512642170f52ac8642198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d590c482eca951264217152eac86421410582046b8e160725293688),
(296, .endScan 0x3087616076c29368841a9d44c2b8526d108353a8d4470a4da2106ba89a82e149b440698dd0316c2936880d29b86a238526d10831d44d4570a4da2146868da88e149b44261529d884c2e5ea085950c2eca9512642170f52ac6842198a76543210ba9786543210cc53b2a19085d4bc32a19085d952a24c842e2a5d58d0482eca951264217152eac684214104c2060d4ea26a1c293688),
(290, .endScan 0xd603b401db0a4da212bc40d05d6149b443510ec2b12c2936884b851a078d8526d100343568c5b0e4da2033c621a8961a9b4425780d06a6c2936883b2a54491885c3d4ab0921865c40d06aec293688078dc25c258526d1098a76543210ba9786543210cc53b2a19085d4bc32a19085d952a248c42e2a5d5848d02eca951246217152eac248614104c20657881a0d6c293688),
(274, .endScan 0x4d462340ed8526d109a8c4682bb0a4da218587601d96149b4426a30d03a6c2936884a29c346358526d109a82340eeb0a4da21ab10e03596149b44261529d884c2e5ea085950c330c4681db6149b4435188d03b2c2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410582066a311a076c293688),
(266, .endScan 0x28d31c2076c2936885c2623415d8526d10b9c034c29b0a4da2034b88d18b6149b4430941c2bd2c2936885cc41a614d8526d10a30870cecb0a4da2130a94ec426172f5042ca861ba0234c2bb0a4da201e310d70961a9b442629d950c842ea5e1950c843314eca86421752f0ca864214104c206e7011a616c293688),
(176, .endScan 0xd4623581d90a4da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10870b8dc25624293688),
(168, .endScan 0x35076b00764293688614ec2562c8526d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10870a7612d624293688),
(162, .endScan 0x170d08d43b2149b4406ba1b850e429368842a4d3b10985cbd410b29a046ba1b8316429368842a4d3b10985cbd410b2a1846ba1b85624293688),
(148, .endScan 0x35136a250cc29368843b2a5489905bd4c2190b2875136a2560c293688),
(146, .endScan 0x1ac076a03b2149b443094ec2d0e429368843b2a5489905bd4c21893287094ec2d624293688),
(145, .endScan 0xd443b50c4b0a4da2035d2cc1836149b4426171b8462c293688),
(140, .endScan 0x26175c2560c293688),
(138, .endScan 0x185876143b2149b443510ed45624293688),
(137, .endScan 0x26171b84a1c293688),
(133, .endScan 0x3580ed600ec293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_321_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [321]) t_c1104_d1057_580_515_321 = true := by
  simp only [t_c1104_d1057_580_515_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_304 : Tree := .layer 0x4104c2063a3606dc0c893688 0x10a92ec426172f5042ca86144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c18905c54ba1ab1085d95260c482e2a5d0d58482eca93062417152e86ac421 [(261, .endScan 0xc3582e3433224da2135c30b4326449b4435186a6870c8936886b844310e992a6d10c2e835a193224da2128d71183a6449b442b074c3096c2936884c2a53b10985cbd410b2a18651863750cc8936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070d60b8d0cc893688),
(168, .endScan 0x251a8c7505c8936880ba5c0ea0b9126d1087654a93120b7a983456120c3b2a5498905bd4c1a2b108651b036e05c893688),
(162, .endScan 0x158c60da896149b442b074c30b2c29368842a4d3b10985cbd410b29a06e1a6043a6c89368842a4d3b10985cbd410b2a186b18c1b512c293688),
(148, .endScan 0x76854a91320b7a894321650c3b2a5489905bd4c2190b286ea30b2078c293688),
(146, .endScan 0x56341760699126d1076854a91320b7a894312650c3b2a5489905bd4c218932870ba0d6864c893688),
(145, .endScan 0xa2e2b0cc432c4da2185c3535886449b4430ba0d4d60c893688),
(140, .endScan 0x33a28d2518c293688),
(138, .endScan 0x11d1b037036449b4423a3606e06c893688),
(137, .endScan 0x2ba36060d0ca93688),
(133, .endScan 0x23a3518ea0c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [304]) t_c1104_d1057_580_515_304 = true := by
  simp only [t_c1104_d1057_580_515_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_296 : Tree := .layer 0x4104c2060b8cc2eb03293688 0x10a92ec426172f5042ca8618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5cd158482eca93062417152e68ac421 [(273, .endScan 0x340769407652936885131b84c2c6526d10a26370d448ca4da2144d709a831949b4405c66806b632936886165836a0c6526d10135370d448ca4da2130a94ec426172f5042ca86198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206898dc26a23293688),
(261, .endScan 0x20d4d1a61632936884b81176a246526d10d28a26d418ca4da2130c6e103b2949b4404b88d75123293688682d836a0c6526d10129c35d448ca4da2130a94ec426172f5042ca86198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2044b88d2ea23293688),
(162, .endScan 0x160c68da0b1949b4434072a3096335368842a4d3b10985cbd410b29a07407217096335368842a4d3b10985cbd410b2a1846c6aa2e823313688),
(148, .endScan 0x309651b510b29368843b2a5489905bd4c2190b28709651b580b293688),
(146, .endScan 0x1a83b5103b2149b4428c6d1b08e429368843b2a5489905bd4c21893286898e160766293688),
(145, .endScan 0xd053a0a358ca4da2036b2e15832149b4406b8cd45624293688),
(140, .endScan 0x30b2c1b580b293688),
(138, .endScan 0x2cc46ba0b1949b4425076a26163293688),
(137, .endScan 0x20b8cc2ea23293688),
(133, .endScan 0x30a7612d0e4293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [296]) t_c1104_d1057_580_515_296 = true := by
  simp only [t_c1104_d1057_580_515_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_290 : Tree := .layer 0xc10542045d715468c4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8422a44bb10985cc5390b29a04a912ec42617314e42ca861 [(273, .endScan 0x1a0a7614396149b443074e42e12c31368868c1c8612d86a6d10d98285834b0d4da202ba721a0d6189b443463217086c3536884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6842ac1c104c207460e42e12c353688),
(265, .endScan 0xd283b514470a4da2170d0a130ae1a9b4436a0aa20d1c35368801a98b5a238726d10175c50d0570c4da21b51151062e1a9b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10542076a0c54419c353688),
(261, .endScan 0xb30c70a23b0a4da216618e023b6149b442cc3614466c2936885b818b00e58726d10d58390c25b0c4da2166070a23d6149b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058206cc31c288ec293688),
(148, .endScan 0x548a9762130b978a2165430c3b2a5489905bd4c2190b2845d4aa34634313688),
(146, .endScan 0x1a507614396149b4405d714340ec31368843b2a5489905bd4c218932845d7143462c313688),
(145, .endScan 0x28c31433b643136882a44d3b10985cbc510b29a040d4c5ad624393688),
(140, .endScan 0x5d72a3460c313688),
(138, .endScan 0x1a0a7602b96149b4428c3143476c313688),
(137, .endScan 0x5d7154681c313688),
(133, .endScan 0x34a0ed450e4293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [290]) t_c1104_d1057_580_515_290 = true := by
  simp only [t_c1104_d1057_580_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_276 : Tree := .layer 0x41058207417682d8c1293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(265, .endScan 0xa7654981320b8a974321650d3b2a4c09905c54ba190b2869d952604c82e2a5d0c859434eca93026417152e8642ca1a7654981320b8a974321650cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207417682d819293688),
(146, .endScan 0x6b06d440ec2526d1076854a91320b7a894312650c3b2a5489905bd4c2189328687a6160d61293688),
(145, .endScan 0x2c786806b612936882a44d3b10985cbc510b29a07417682d621293688),
(140, .endScan 0x2616616e621293688),
(138, .endScan 0x35806b33b0949b443072ea25c21293688),
(137, .endScan 0x3417682d819293688),
(133, .endScan 0x3097612d0e1293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [276]) t_c1104_d1057_580_515_276 = true := by
  simp only [t_c1104_d1057_580_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_274 : Tree := .layer 0x410582068d31c2c0ec293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x2e8311ad11c2936883b52a4c09905c53ca1893285da952604c82e29e50c49942ed4a9302641714f28624ca198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582068d31c2c15c293688),
(261, .endScan 0x3580ed440ec2936883b2a54c09185c3d48921b287580ea207ac2936880961d700f58526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207580ed440ec293688),
(145, .endScan 0x34741a309ac29368842a4d3b10985cbd410b29a04478dd40d2c293688),
(140, .endScan 0x28d3616074c293688),
(138, .endScan 0x3b2a45489185bc54891a32870941c257ac293688),
(137, .endScan 0x28d31c2c15c293688),
(133, .endScan 0x2e8311ad0e4293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [274]) t_c1104_d1057_580_515_274 = true := by
  simp only [t_c1104_d1057_580_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_273 : Tree := .layer 0x41058206e131985ac4293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084a912ec42617314e42ca681 [(266, .endScan 0xb30c7401db0a4da216618e80576149b441d952a244c82e1ea4d049943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058206cc31d0076c293688),
(140, .endScan 0x2e134c2d60c293688),
(138, .endScan 0x17098dc03b2149b4406b311ad624293688),
(137, .endScan 0x2e131985a1c293688),
(133, .endScan 0x3510ed440ec293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [273]) t_c1104_d1057_580_515_273 = true := by
  simp only [t_c1104_d1057_580_515_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_268 : Tree := .layer 0x4105820469acb858c1293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(138, .endScan 0x2b986ba0b0949b44207aea26a21293688),
(137, .endScan 0x69acb85819293688),
(133, .endScan 0x261a8ba50e1293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [268]) t_c1104_d1057_580_515_268 = true := by
  simp only [t_c1104_d1057_580_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_266 : Tree := .layer 0x4104c207070dd44b84293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x30b0ec2c0ec2936884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c20457311ae82c293688),
(137, .endScan 0x35129d4099c293688),
(133, .endScan 0x20d71c2d0e4293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [266]) t_c1104_d1057_580_515_266 = true := by
  simp only [t_c1104_d1057_580_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_265 : Tree := .layer 0x41058206e131985b03293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x2e8311a5a23293688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [265]) t_c1104_d1057_580_515_265 = true := by
  simp only [t_c1104_d1057_580_515_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515_261 : Tree := .layer 0x41058206e8311a5a1c293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) ++ [261]) t_c1104_d1057_580_515_261 = true := by
  simp only [t_c1104_d1057_580_515_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_515 : Tree := .layer 0x0 0x1521d884c2e629c85950c20ed0a864217512eca86421 [(322, t_c1104_d1057_580_515_322), (321, t_c1104_d1057_580_515_321), (304, t_c1104_d1057_580_515_304), (296, t_c1104_d1057_580_515_296), (290, t_c1104_d1057_580_515_290), (276, t_c1104_d1057_580_515_276), (274, t_c1104_d1057_580_515_274), (273, t_c1104_d1057_580_515_273), (268, t_c1104_d1057_580_515_268), (266, t_c1104_d1057_580_515_266), (265, t_c1104_d1057_580_515_265), (261, t_c1104_d1057_580_515_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_515_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [515]) t_c1104_d1057_580_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_515_322_ok, t_c1104_d1057_580_515_321_ok, t_c1104_d1057_580_515_304_ok, t_c1104_d1057_580_515_296_ok, t_c1104_d1057_580_515_290_ok, t_c1104_d1057_580_515_276_ok, t_c1104_d1057_580_515_274_ok, t_c1104_d1057_580_515_273_ok, t_c1104_d1057_580_515_268_ok, t_c1104_d1057_580_515_266_ok, t_c1104_d1057_580_515_265_ok, t_c1104_d1057_580_515_261_ok, Bool.and_self]

private def t_c1104_d1057_580_322 : Tree := .layer 0x0 0x219d50c842ea25d950c482433aa19085d44bb2a18904867543210ba8976543120a19d50c842ea25d950c4820f0ca86421752f0ca86421867543210ba8976543120c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241867543210ba8976543120c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241 [(193, .layer 0x28784989d44a93688 0x9867543210ba8976543120a619d50c842ea25d950c4829867543210ba89765431208 [(176, .endScan 0xa9867543210ba8976543120bb2a54499085bd4c2b21908431aea4e825893688),
(168, .endScan 0xa9867543210ba8976543120bb2a54499085bd4c2b1a10840d2cc6e21ca93688),
(164, .endScan 0x7654a892310b7a985621340bb2a54491885bd4c2b10a18407a686e22ca93688),
(148, .endScan 0x43b2a5489905bd4c2190b2868836873a0ca93688),
(140, .endScan 0x287a0d06a4ca93688)]),
(176, .layer 0x33a40d6898c893688 0x130cea864217512eca862413b2a4c18905bd4c21ab1086619d50c842ea25d950c482eca93062416f53086ac421 [(133, .endScan 0x2e16522078c593688)]),
(168, .layer 0x25076a0694b893688 0x130cea864217512eca862412619d50c842ea25d950c482eca93062416f53068ac421 [(145, .endScan 0x35845184c6b893688),
(133, .endScan 0x25076a0686b893688)]),
(164, .layer 0x578ea04d4c893688 0xea8d3042616f35042ac8613b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b045786a74a0c893688),
(137, .endScan 0x35740384d4c893688)]),
(148, .layer 0x570ea04d4e893688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x598dc3560c893688)]),
(145, .layer 0x5731d40d4c893688 0x2619d50c842ea25d950c482 [(140, .endScan 0x5d2dc03c4c893688)]),
(140, .layer 0x5d2dc04789893688 0x0 [(131, .endScan 0x2614e16e60c893688)]),
(137, .layer 0x5731d4094e893688 0x0 []),
(133, .layer 0x5731d4098d893688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_322_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [322]) t_c1104_d1057_580_322 = true := by
  simp only [t_c1104_d1057_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_304 : Tree := .layer 0x410582046b8e16070ca93688 0xca92f0642170f52ac864218796543210ba9786543210c3cb2a19085d4bc32a190859525e0c842e2a5d590c482ca92f064217152eac86421 [(164, .endScan 0x5322cbc19085c3d4ab21908699165e0c842e1ea5590c8434c8b2f0642170f52ac86421a6459783210b87a95643210d322cbc19085c3d4ab2190873220d44c6ca93688),
(162, .endScan 0x5322cbc19085c3d4ab21890699165e0c842e1ea5590c4834c8b2f0642170f52ac86241a6459783210b87a95643120d322cbc19085c3d4ab21890631ae20632ca93688),
(148, .endScan 0x41aea0e6219526d1087654a91320b7a984321650c3b2a5489905bd4c2190b2870d45d0384ca93688),
(146, .endScan 0x785d662219526d1087654a91320b7a984312650c3b2a5489905bd4c218932870ba0d4330ca93688),
(145, .endScan 0xc2e2b062532c4da2185c352c486549b4430c2cb8b80ca93688),
(140, .endScan 0x18622e81c36549b4406bb0b0384ca93688),
(138, .endScan 0x135c3021c36549b4406b8e143864a93688),
(137, .endScan 0x6b8e16085ca93688),
(133, .endScan 0x30d60b8870ca93688),
(131, .endScan 0x6b8e16070ca93688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [304]) t_c1104_d1057_580_321_304 = true := by
  simp only [t_c1104_d1057_580_321_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_296 : Tree := .layer 0x4104c2065070d6614b893688 0xca92f0642170f52ac684218796543210ba9786543210c3cb2a19085d4bc32a190859525e0c842e2a5d58d0482ca92f064217152eac68421 [(164, .endScan 0x5322cbc19085c3d4ab1a108699165e0c842e1ea558d08434c8b2f0642170f52ac68421a6459783210b87a95634210d322cbc19085c3d4ab1a1086e228d05c63893688),
(162, .endScan 0x5322cbc19085c3d4ab1a090699165e0c842e1ea558d04834c8b2f0642170f52ac68241a6459783210b87a95634120d322cbc19085c3d4ab1a09045d60c4e163893688),
(148, .endScan 0x518d836a0c7126d1087654a91320b7a984321650c3b2a5489905bd4c2190b2865186b30a4b893688),
(146, .endScan 0x1acd4ea0c7126d1087654a91320b7a984312650c3b2a5489905bd4c218932845c60bb0a63893688),
(145, .endScan 0x654789a1320b78a93412560b2a3c4d09905bc549a10ab0681a5d0ea0b893688),
(140, .endScan 0x353741a831c49b4405d04bb0a4b893688),
(138, .endScan 0x100bb53a831c49b442d830d3034b893688),
(137, .endScan 0x28835c66a0b893688),
(133, .endScan 0x6b05c66a0b893688),
(131, .endScan 0x20d4ea26a0b893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [296]) t_c1104_d1057_580_321_296 = true := by
  simp only [t_c1104_d1057_580_321_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_292 : Tree := .layer 0x41058206618dc2560d893688 0x32a4bc11885c3d4ab10a1848796543210ba9786543210c3cb2a19085d4bc32a190859525e08c42e2a5d5884d02ca92f046217152eac42861 [(176, .endScan 0x5322cbc11885c3d4ab10a18699165e08c42e1ea558850c34c8b2f0462170f52ac42861a6459782310b87a95621430d322cbc11885c3d4ab10a1873228d05c65893688),
(168, .endScan 0x3252cbc11885c3d4ab109a0592965e08c42e1ea55884d02c94b2f0462170f52ac4268164a59782310b87a95621340b252cbc11885c3d4ab109a04632e83505d893688),
(148, .endScan 0xea90d5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b28709b096b04d893688),
(146, .endScan 0x6cc4a0d18cb126d1087654a91320b7a984312650c3b2a5489905bd4c21893287087616b065893688),
(145, .endScan 0x1a6174641b624da202bc3438586c49b443513680b14d893688),
(140, .endScan 0x3aa435489185bcc5109a32845d34a3304d893688),
(138, .endScan 0x12ec3021d32c49b442618dc2b065893688),
(137, .endScan 0x2618dc2505d893688),
(133, .endScan 0xda686d60d893688),
(131, .endScan 0x2618dc2560d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [292]) t_c1104_d1057_580_321_292 = true := by
  simp only [t_c1104_d1057_580_321_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_290 : Tree := .layer 0x4104c20657881a0d4d893688 0x32a4bc11885c3d4ab092184c8b2f0462170f52ac248618796543210ba9786543210c3cb2a19085d4bc32a190859525e08c42e2a5d5848d02ca92f046217152eac24861 [(168, .endScan 0x5322cbc11885c3d4ab091a0699165e08c42e1ea55848d034c8b2f0462170f52ac24681a6459782310b87a95612340d322cbc11885c3d4ab091a065c40d06a5d893688),
(148, .endScan 0xaf11a5c0cb126d1087654a91320b7a984321650c3b2a5489905bd4c2190b2865780d06a4d893688),
(146, .endScan 0xca8f15224616f1522486ac187654a91320b7a984312650c3b2a5489905bd4c21893284578c1b0a65893688),
(145, .endScan 0x98634660cb624da202bd0698136c49b442618d1a306d893688),
(140, .endScan 0x130c4695836c49b4425c28d03c4d893688),
(138, .endScan 0x32a3c5489185bc54891a2b065788186a65893688),
(137, .endScan 0x257881a0a75893688),
(133, .endScan 0x257881a0c6d893688),
(131, .endScan 0x257881a0d4d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [290]) t_c1104_d1057_580_321_290 = true := by
  simp only [t_c1104_d1057_580_321_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_276 : Tree := .layer 0x410582075136a25609893688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(176, .endScan 0x61a8ba560c3126d10d70a340cd8624da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab10870d45d2b061893688),
(168, .endScan 0xc2ec25ac18624da21a8dac019b0c49b4430bb095836189368843b2a5498905bd4c1a2b09070bb096b061893688),
(164, .endScan 0x43aa35490985bcd410ab218751b51282e189368843b2a5490985bd4c10ab1a0751b511836189368843b2a5490985bd4c10ab218751b512b061893688),
(162, .endScan 0xb868350cd8624da2035d2e14170c49b4421d952a484c2dea604958d0235d2e0c1b0c49b4406ba5c2b061893688),
(146, .endScan 0x6b06d4066c3126d1087654a91320b7a984312650c3b2a5489905bd4c21893287097616b061893688),
(145, .endScan 0xd44da860ca624da2035d660c194c49b4435136a23069893688),
(140, .endScan 0x3aa435489185bcc5109a32846bacc2b061893688),
(138, .endScan 0x1859b0a19b0c49b4435136a2b061893688),
(137, .endScan 0x35136a25059893688),
(133, .endScan 0x35836b00669893688),
(131, .endScan 0x35136a25609893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [276]) t_c1104_d1057_580_321_276 = true := by
  simp only [t_c1104_d1057_580_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_274 : Tree := .layer 0x410582046b30ba5641893688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(176, .endScan 0x5d70c2066c3126d10186bacac18624da210eca95262416f53086ac42187654a93120b7a984356120c3b2a5498905bd4c21ab108461aeb2b221893688),
(168, .endScan 0xb469a00cdc624da2034c2e95834c49b4405986b1917189368843b2a5498905bd4c1a2b10846985d2b229893688),
(164, .endScan 0x21d51aa484c2de6a085590c3a81b594870c49b4421d952a484c2dea608558d03a81b58c8b0c49b4435036b2b221893688),
(162, .endScan 0x32a3c5490985bc54892b21840d74d690e189368843b2a5490985bd4c092b1a040d74d5916189368843b2a5490985bd4c092b21840d74d6b221893688),
(148, .endScan 0x6ae8c20c6c3126d1087654a91320b7a984321650c3b2a5489905bd4c2190b2845786b2e221893688),
(145, .endScan 0xd441b5644a624da2006bb4ac894c49b4406b30ba3229893688),
(140, .endScan 0x16e1b4019b0c49b4420c36b2b229893688),
(138, .endScan 0x3b2a45489185bc54891a32875106d6b221893688),
(137, .endScan 0x6b30ba5219893688),
(133, .endScan 0x6b30ba5609893688),
(131, .endScan 0x2e1351a0669893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [274]) t_c1104_d1057_580_321_274 = true := by
  simp only [t_c1104_d1057_580_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_268 : Tree := .layer 0x410582046ba5985609893688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x30bae12b0618936885186a6662c3126d1087654a93120b7a984356210c3b2a5498905bd4c21ab09068d75133061893688),
(168, .endScan 0xda598560d3126d10ba01a5c0d6624da20ca8f15262416f15268ac42187654a93120b7a983456120c3b2a5498905bd4c1a2b10846d2cc2b069893688),
(164, .endScan 0x43aa35490985bcd410ab21845d758302e189368843b2a5490985bd4c10ab1a045db581836189368843b2a5490985bd4c10ab21845d75833061893688),
(162, .endScan 0xa3098dcc58624da21b0b01b4670c49b4406ba5c1836189368843b2a5490985bd4c092b21845d66a33061893688),
(148, .endScan 0xea90d5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2845d74a33061893688),
(146, .endScan 0x2e105d3314989368843b2a5489905bd4c218932845d36a2b061893688),
(145, .endScan 0x3b2a44d09905bc549a0932846ba5983069893688),
(138, .endScan 0x128c35398b0c49b4426175c2b061893688),
(137, .endScan 0x6ba5985059893688),
(133, .endScan 0x2e105c66629893688),
(131, .endScan 0x6ba5985609893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [268]) t_c1104_d1057_580_321_268 = true := by
  simp only [t_c1104_d1057_580_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_266 : Tree := .layer 0x4104c2040735ba5c41893688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x331a2a283a1953688618457560c32a6d1087654a93120b7a984356210c3b2a5498905bd4c21ab108431a2c6e225953688),
(168, .endScan 0x5d051a606b3126d101661acac1c624da20ca8f15262416f15268ac24187654a93120b7a983456120c3b2a5498905bd4c1a2b10840975d35219893688),
(164, .endScan 0x21d51aa484c2de6a085590c3a81b594870c49b4405d86b1d06189368843b2a5490985bd4c10ab21840daeb2b221893688),
(162, .endScan 0x32a3c5490985bc54892b1a070a26d4d0e189368843b2a5490985bd4c092b1a070a26d5d06189368843b2a5490985bd4c092b21870a26d4ba21893688),
(148, .endScan 0x2e128d3314989368843b2a5489905bd4c2190b284072dd2e231893688),
(146, .endScan 0xeca915224616f1522486ca187654a91320b7a984312650c3b2a5489905bd4c218932840d35d6b221893688),
(145, .endScan 0x3b2a44d09905bc549a10b2846b30ba3a09893688),
(140, .endScan 0x16b186831b0c49b4428635d0ea21893688),
(137, .endScan 0x2880eba6a19893688),
(133, .endScan 0x35106d65609893688),
(131, .endScan 0x57741a1c29893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [266]) t_c1104_d1057_580_321_266 = true := by
  simp only [t_c1104_d1057_580_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_176 : Tree := .layer 0x35c451a074c893688 0x3b2a4c18905bd4c21ab1085d95260c482dea610d58482eca93062416f53086ac421 [(133, .endScan 0x61aea6560c893688),
(131, .endScan 0x30b8dc2560c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_176_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [176]) t_c1104_d1057_580_321_176 = true := by
  simp only [t_c1104_d1057_580_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_168 : Tree := .layer 0x25070d6614b893688 0x1d95260c482dea60d158482eca93062416f53068ac421 [(145, .endScan 0x6985d0ba0d893688),
(133, .endScan 0x6d0598d60d893688),
(131, .endScan 0x30a7612d60c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_168_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [168]) t_c1104_d1057_580_321_168 = true := by
  simp only [t_c1104_d1057_580_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_164 : Tree := .layer 0x28c6d1a078c893688 0xea8d3042616f35042ac8613b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b045d86b0ba0c893688),
(137, .endScan 0x28c6d1a0c5c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_164_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [164]) t_c1104_d1057_580_321_164 = true := by
  simp only [t_c1104_d1057_580_321_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_162 : Tree := .layer 0x2d7a0188c6c893688 0x3b2a4c10985bd4c092b1a04eca93042616f53024ac861 [(145, .endScan 0x3b2a44d09905bd4c1a10ab070a26d4ba0c893688),
(137, .endScan 0x2dc0c188d5c893688),
(133, .endScan 0xd74c6d60c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_162_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [162]) t_c1104_d1057_580_321_162 = true := by
  simp only [t_c1104_d1057_580_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_148 : Tree := .layer 0x25608d60d4e893688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x6b8d98560c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [148]) t_c1104_d1057_580_321_148 = true := by
  simp only [t_c1104_d1057_580_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_146 : Tree := .layer 0x256311a0d4d893688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x35106d4d60c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_146_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [146]) t_c1104_d1057_580_321_146 = true := by
  simp only [t_c1104_d1057_580_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_145 : Tree := .layer 0x6b30ba1741893688 0x0 [(140, .endScan 0x2e18598ba21893688),
(138, .endScan 0x35106d6320d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [145]) t_c1104_d1057_580_321_145 = true := by
  simp only [t_c1104_d1057_580_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_140 : Tree := .layer 0x25c28ba0789893688 0x0 [(131, .endScan 0x6b8d98560c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [140]) t_c1104_d1057_580_321_140 = true := by
  simp only [t_c1104_d1057_580_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_138 : Tree := .layer 0x57741a1c29893688 0x0 [(133, .endScan 0x35106d4d60c893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_138_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [138]) t_c1104_d1057_580_321_138 = true := by
  simp only [t_c1104_d1057_580_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_137 : Tree := .layer 0x576618cc29893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [137]) t_c1104_d1057_580_321_137 = true := by
  simp only [t_c1104_d1057_580_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_133 : Tree := .layer 0x6ba0b31ac1893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [133]) t_c1104_d1057_580_321_133 = true := by
  simp only [t_c1104_d1057_580_321_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321_131 : Tree := .layer 0x26171b84ac1893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_131_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) ++ [131]) t_c1104_d1057_580_321_131 = true := by
  simp only [t_c1104_d1057_580_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_321 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca8642100 [(304, t_c1104_d1057_580_321_304), (296, t_c1104_d1057_580_321_296), (292, t_c1104_d1057_580_321_292), (290, t_c1104_d1057_580_321_290), (276, t_c1104_d1057_580_321_276), (274, t_c1104_d1057_580_321_274), (268, t_c1104_d1057_580_321_268), (266, t_c1104_d1057_580_321_266), (176, t_c1104_d1057_580_321_176), (168, t_c1104_d1057_580_321_168), (164, t_c1104_d1057_580_321_164), (162, t_c1104_d1057_580_321_162), (148, t_c1104_d1057_580_321_148), (146, t_c1104_d1057_580_321_146), (145, t_c1104_d1057_580_321_145), (140, t_c1104_d1057_580_321_140), (138, t_c1104_d1057_580_321_138), (137, t_c1104_d1057_580_321_137), (133, t_c1104_d1057_580_321_133), (131, t_c1104_d1057_580_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_321_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [321]) t_c1104_d1057_580_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_321_304_ok, t_c1104_d1057_580_321_296_ok, t_c1104_d1057_580_321_292_ok, t_c1104_d1057_580_321_290_ok, t_c1104_d1057_580_321_276_ok, t_c1104_d1057_580_321_274_ok, t_c1104_d1057_580_321_268_ok, t_c1104_d1057_580_321_266_ok, t_c1104_d1057_580_321_176_ok, t_c1104_d1057_580_321_168_ok, t_c1104_d1057_580_321_164_ok, t_c1104_d1057_580_321_162_ok, t_c1104_d1057_580_321_148_ok, t_c1104_d1057_580_321_146_ok, t_c1104_d1057_580_321_145_ok, t_c1104_d1057_580_321_140_ok, t_c1104_d1057_580_321_138_ok, t_c1104_d1057_580_321_137_ok, t_c1104_d1057_580_321_133_ok, t_c1104_d1057_580_321_131_ok, Bool.and_self]

private def t_c1104_d1057_580_304_261 : Tree := .layer 0x81054206e162a440f1993688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x251863751198936880a34c6e82b3126d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10860bae230b19893688),
(164, .endScan 0x43aa35490985bcd410ab21846128c758e989368843b2a5490985bd4c10ab1a0631b03689a989368843b2a5490985bd4c10ab2186e110c45729993688),
(162, .endScan 0x31ac3b512989368843b2a5490985bd4c092b1a06e1a604386d89368843b2a5490985bd4c092b21863170c70b29893688),
(148, .endScan 0xea90d5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b286e1152207a9993688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286e162a20789993688),
(145, .endScan 0xa28cb1cc4a644da215d0b103494cc9b4406a2206c7a9993688),
(140, .endScan 0x3aa435489185bcc5109a32843d70368d21893688),
(138, .endScan 0x5172c70761913688),
(137, .endScan 0x2e162a44199993688),
(131, .endScan 0x35d4218d0e1913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [261]) t_c1104_d1057_580_304_261 = true := by
  simp only [t_c1104_d1057_580_304_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_259 : Tree := .layer 0x4104c206bc461641a9893688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x28c651b51198936880c6ea24c2b3126d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10845c70b28d19893688),
(164, .endScan 0x33a0d7512989368843b2a5490985bd4c10ab1a068d2607306d89368843b2a5490985bd4c10ab21843c60bb0b29893688),
(162, .endScan 0x170c7082b94c49b440618a1358e995368843b2a5490985bd4c092b1a04606a12b9a999368843b2a5490985bd4c092b2184618a135729953688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b286bc30b20d49893688),
(146, .endScan 0xd71c250e53126d1087654a91320b7a984312650c3b2a5489905bd4c21893286bc46120d69893688),
(145, .endScan 0x1862a8ce4a654da2170da881c34c49b440618aa26729953688),
(140, .endScan 0x6bb0b28709893688),
(138, .endScan 0x1a8c46b03b0c49b442bc46160d61893688),
(137, .endScan 0x2bc46164171893688),
(133, .endScan 0x6b8e1650e1893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [259]) t_c1104_d1057_580_304_259 = true := by
  simp only [t_c1104_d1057_580_304_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_168 : Tree := .layer 0x251b036e063893688 0x1d95260c482dea60d158482eca93062416f53068ac421 [(145, .endScan 0x28d35046b0b893688),
(133, .endScan 0x251a8c7510b893688),
(131, .endScan 0x251b036e063893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_168_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [168]) t_c1104_d1057_580_304_168 = true := by
  simp only [t_c1104_d1057_580_304_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_164 : Tree := .layer 0x231b036e065893688 0xea8d3042616f35042ac8613b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b046d30a6b10d893688),
(137, .endScan 0x3d283b510d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_164_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [164]) t_c1104_d1057_580_304_164 = true := by
  simp only [t_c1104_d1057_580_304_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_162 : Tree := .layer 0x2b18c1b510d893688 0x3b2a4c10985bd4c092b1a04eca93042616f53024ac861 [(145, .endScan 0x3b2a44d09905bd4c1a10ab06e1a6043b0d893688),
(137, .endScan 0x31ac3b580d893688),
(133, .endScan 0x23170c70b0d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_162_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [162]) t_c1104_d1057_580_304_162 = true := by
  simp only [t_c1104_d1057_580_304_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_148 : Tree := .layer 0x26a10a68731993688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x3b96175221913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [148]) t_c1104_d1057_580_304_148 = true := by
  simp only [t_c1104_d1057_580_304_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_146 : Tree := .layer 0x2614ea287a1893688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x3c2cbb5221893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_146_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [146]) t_c1104_d1057_580_304_146 = true := by
  simp only [t_c1104_d1057_580_304_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_145 : Tree := .layer 0x2e1a6a08761893688 0x0 [(140, .endScan 0x3d7506e121893688),
(138, .endScan 0x30a0ad6bc21913688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [145]) t_c1104_d1057_580_304_145 = true := by
  simp only [t_c1104_d1057_580_304_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_140 : Tree := .layer 0x33a28d25189893688 0x0 [(131, .endScan 0x23a28c75066893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [140]) t_c1104_d1057_580_304_140 = true := by
  simp only [t_c1104_d1057_580_304_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_138 : Tree := .layer 0x23a3606e065893688 0x0 [(133, .endScan 0x23a3606e10d893688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_138_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [138]) t_c1104_d1057_580_304_138 = true := by
  simp only [t_c1104_d1057_580_304_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_137 : Tree := .layer 0x2ba36060d29893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [137]) t_c1104_d1057_580_304_137 = true := by
  simp only [t_c1104_d1057_580_304_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_133 : Tree := .layer 0x23a3518ea21893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [133]) t_c1104_d1057_580_304_133 = true := by
  simp only [t_c1104_d1057_580_304_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304_131 : Tree := .layer 0x23a3606dc0c893688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_131_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) ++ [131]) t_c1104_d1057_580_304_131 = true := by
  simp only [t_c1104_d1057_580_304_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_304 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84232a4398905c54ba1ab10859521cc482e2a5d0d58482ca90e62417152e86ac421 [(261, t_c1104_d1057_580_304_261), (259, t_c1104_d1057_580_304_259), (168, t_c1104_d1057_580_304_168), (164, t_c1104_d1057_580_304_164), (162, t_c1104_d1057_580_304_162), (148, t_c1104_d1057_580_304_148), (146, t_c1104_d1057_580_304_146), (145, t_c1104_d1057_580_304_145), (140, t_c1104_d1057_580_304_140), (138, t_c1104_d1057_580_304_138), (137, t_c1104_d1057_580_304_137), (133, t_c1104_d1057_580_304_133), (131, t_c1104_d1057_580_304_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_304_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [304]) t_c1104_d1057_580_304 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_304_261_ok, t_c1104_d1057_580_304_259_ok, t_c1104_d1057_580_304_168_ok, t_c1104_d1057_580_304_164_ok, t_c1104_d1057_580_304_162_ok, t_c1104_d1057_580_304_148_ok, t_c1104_d1057_580_304_146_ok, t_c1104_d1057_580_304_145_ok, t_c1104_d1057_580_304_140_ok, t_c1104_d1057_580_304_138_ok, t_c1104_d1057_580_304_137_ok, t_c1104_d1057_580_304_133_ok, t_c1104_d1057_580_304_131_ok, Bool.and_self]

private def t_c1104_d1057_580_296_273 : Tree := .layer 0x4104c2060a34d4eb01693688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x87546a92130b79a821564308b84a76a0c8d26d106954a873120b87a93456120c3b2a5490985bd4c10ab21868d70866161693688),
(162, .endScan 0x30a32a750647136885184a76a0c8d26d106954a873120b87a93456210c3b2a5490985bd4c092b2186c1ae046961693688),
(148, .endScan 0x51ac18e82c2d26d1087654a91320b7a984321650b4aa54398905c3d49a2b09045b84c74161693688),
(146, .endScan 0x5106b8e82c2d26d1087654a91320b7a984312650b4aa54398905c3d49a2b10845986a66a21693688),
(140, .endScan 0x532a4c398905c3d49a2b10860bae075121693688),
(138, .endScan 0x532a4c398905c3d49a2b09060a34d75809693688),
(137, .endScan 0x5984d4ea21693688),
(133, .endScan 0x20a34d4ea21693688),
(131, .endScan 0x4b30d4ea21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [273]) t_c1104_d1057_580_296_273 = true := by
  simp only [t_c1104_d1057_580_296_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_261 : Tree := .layer 0x4104c2060a34c6eb01693688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x43aa35490985bcd410ab21874a283b096169368843b2a5490985bd4c10ab1a0741683b096169368843b2a5490985bd4c10ab2186d1a0c74161693688),
(162, .endScan 0x4b853b506469368843b2a5490985bd4c092b1a044d45c7506469368843b2a5490985bd4c092b2186c18d1b4065693688),
(148, .endScan 0xea90d5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b286c1ae230b21693688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932860a34d75809693688),
(145, .endScan 0x654879a1320b78a93412560b2a43cd09905bc549a10ab040ba4d4ea21693688),
(140, .endScan 0x3aa435489185bcc5109a3286dc30866161693688),
(138, .endScan 0x9add35809693688),
(137, .endScan 0x20a34c6ea21693688),
(131, .endScan 0x24a30c6ea21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [261]) t_c1104_d1057_580_296_261 = true := by
  simp only [t_c1104_d1057_580_296_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_259 : Tree := .layer 0x4104c2060b8cc2eb01693688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x4d453b506469368843b2a5490985bd4c10ab1a044b85c7506469368843b2a5490985bd4c10ab2186c1b036e064693688),
(162, .endScan 0x160c68da0b0b49b4434072a3096175368843b2a5490985bd4c092b1a07407217096175368843b2a5490985bd4c092b21846c6aa2e821713688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b28709651b5809693688),
(146, .endScan 0x6b0817612c2d26d1087654a91320b7a984312650c3b2a5489905bd4c21893286cc46168d21693688),
(145, .endScan 0x654879a1320b78a93412560b2a43cd09905bc549a10ab06898dc26a21693688),
(140, .endScan 0x30b2c1b5809693688),
(138, .endScan 0x2cc46ba0b0b49b4425076a26161693688),
(137, .endScan 0x20b8cc2ea21693688),
(133, .endScan 0x4b88d2ea21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [259]) t_c1104_d1057_580_296_259 = true := by
  simp only [t_c1104_d1057_580_296_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_164 : Tree := .layer 0x2c1b036e064693688 0xea8d3042616f35042ac8613b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x32a43cd09905bc549a092b045b8687414c693688),
(137, .endScan 0x28d603b414c693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_164_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [164]) t_c1104_d1057_580_296_164 = true := by
  simp only [t_c1104_d1057_580_296_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_162 : Tree := .layer 0x2c18d1b414c693688 0x3b2a4c10985bd4c092b1a04eca93042616f53024ac861 [(145, .endScan 0x32a43cd09905bc549a10ab045d06a66a0c693688),
(137, .endScan 0x28c26366a0c693688),
(133, .endScan 0x30a3237580c713688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_162_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [162]) t_c1104_d1057_580_296_162 = true := by
  simp only [t_c1104_d1057_580_296_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_148 : Tree := .layer 0x30b3416cc09693688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x30a6c1b580c693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_148_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [148]) t_c1104_d1057_580_296_148 = true := by
  simp only [t_c1104_d1057_580_296_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_146 : Tree := .layer 0x3082eb2cc41693688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x20a34d75221693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_146_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [146]) t_c1104_d1057_580_296_146 = true := by
  simp only [t_c1104_d1057_580_296_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_145 : Tree := .layer 0x20a34d4eb01693688 0x0 [(140, .endScan 0x20bae075121693688),
(138, .endScan 0xba4d7520c693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_145_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [145]) t_c1104_d1057_580_296_145 = true := by
  simp only [t_c1104_d1057_580_296_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_140 : Tree := .layer 0x28d3416e809693688 0x0 [(131, .endScan 0x30a6c1b4a0c693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_140_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [140]) t_c1104_d1057_580_296_140 = true := by
  simp only [t_c1104_d1057_580_296_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_138 : Tree := .layer 0x976b2e841693688 0x0 [(133, .endScan 0x20a34d71a21693688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_138_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [138]) t_c1104_d1057_580_296_138 = true := by
  simp only [t_c1104_d1057_580_296_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_137 : Tree := .layer 0x20a34c6eb01693688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_137_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [137]) t_c1104_d1057_580_296_137 = true := by
  simp only [t_c1104_d1057_580_296_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_133 : Tree := .layer 0x20a34c6eb01693688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_133_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [133]) t_c1104_d1057_580_296_133 = true := by
  simp only [t_c1104_d1057_580_296_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296_131 : Tree := .layer 0x20b8cc2eb01693688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_131_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) ++ [131]) t_c1104_d1057_580_296_131 = true := by
  simp only [t_c1104_d1057_580_296_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_296 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84219521cc482e2a5cd158482ca90e62417152e68ac421 [(273, t_c1104_d1057_580_296_273), (261, t_c1104_d1057_580_296_261), (259, t_c1104_d1057_580_296_259), (164, t_c1104_d1057_580_296_164), (162, t_c1104_d1057_580_296_162), (148, t_c1104_d1057_580_296_148), (146, t_c1104_d1057_580_296_146), (145, t_c1104_d1057_580_296_145), (140, t_c1104_d1057_580_296_140), (138, t_c1104_d1057_580_296_138), (137, t_c1104_d1057_580_296_137), (133, t_c1104_d1057_580_296_133), (131, t_c1104_d1057_580_296_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_296_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [296]) t_c1104_d1057_580_296 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_296_273_ok, t_c1104_d1057_580_296_261_ok, t_c1104_d1057_580_296_259_ok, t_c1104_d1057_580_296_164_ok, t_c1104_d1057_580_296_162_ok, t_c1104_d1057_580_296_148_ok, t_c1104_d1057_580_296_146_ok, t_c1104_d1057_580_296_145_ok, t_c1104_d1057_580_296_140_ok, t_c1104_d1057_580_296_138_ok, t_c1104_d1057_580_296_137_ok, t_c1104_d1057_580_296_133_ok, t_c1104_d1057_580_296_131_ok, Bool.and_self]

private def t_c1104_d1057_580_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842a8d0e42617134e42ac86132a4390985c54b90ab1a04ca90e42617152e42ac861 [(273, .layer 0x410502044b70d0e629893688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8f1226417152e6824ac1 [(162, .endScan 0x36028323c6d8936880ce898dc253126d1087654a92130b7a981256340c3b2a5490985bd4c092b21845786866a29893688),
(148, .endScan 0x10a8ed5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2844b86873169893688),
(146, .endScan 0xbb0d4c62c3126d1087654a91320b7a984312650c3b2a5489905bd4c218932845d86a63a21893688),
(140, .endScan 0x42a3b5489185bcc5109a32844d8586b1a9893688),
(138, .endScan 0x1601ae998a4c49b4404b70d33149893688),
(137, .endScan 0x4b70d0e159893688),
(133, .endScan 0x2c035d0e629893688),
(131, .endScan 0x34176a0d621893688)]),
(265, .layer 0x4104c206c785076161893688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x5d44c7406b89368843b2a5490985bd4c092b1a0457843b512989368843b2a5490985bd4c092b218457843b4a29893688),
(148, .endScan 0x85476a91230b798a2143650c3b2a5489905bd4c2190b287616506c18b893688),
(146, .endScan 0x35036a6506389368843b2a5489905bd4c21893286c636146b09893688),
(145, .endScan 0xb9e1011758624da2170d30b4131c49b44287ac076161893688),
(140, .endScan 0x42a3b5489185bcc5109a32845d65c3404b893688),
(138, .endScan 0x1a81b532831c49b442e785060ba1893688),
(133, .endScan 0x36b4506418b893688),
(131, .endScan 0x2c785076161893688)]),
(162, .layer 0x776326a45893688 0x3b2a4c10985bd4c092b1a04eca93042616f53024ac861 [(145, .endScan 0x3b2a44d09905bd4c1a10ab045786866a0d893688),
(137, .endScan 0x57843b4a0d893688),
(133, .endScan 0x5d44c7460d893688)]),
(148, .layer 0x3077512cc09893688 0x2a3b4c09185bcc510a1b285d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x2c63616e061893688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x35036a6560c893688)]),
(145, .layer 0x287ae10cc29893688 0x0 [(140, .endScan 0x2e1a616b04c893688),
(138, .endScan 0x2e784041bac893688)]),
(140, .layer 0x5d65c34609893688 0xa8ed3024616f3144268ca1 []),
(138, .layer 0x2c63606e065893688 0x0 [(133, .endScan 0x35036a6560c893688)]),
(137, .layer 0x2c636068d61893688 0x0 []),
(133, .layer 0x2d63418e829893688 0x0 []),
(131, .layer 0x2c63606dc0c893688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_292_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [292]) t_c1104_d1057_580_292 = true := by
  simp only [t_c1104_d1057_580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_290 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c84232a4390985c54b892b1a04ca90e42617152e24ac861 [(273, .layer 0x410582070a26d4c741893688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8f1226417152e6842ac1 [(148, .endScan 0x6a2ec0c62c3126d1087654a91320b7a984321650c3b2a5489905bd4c2190b2870a36a63a21893688),
(146, .endScan 0xa90cf5224616f1342486ac187654a91320b7a984312650c3b2a5489905bd4c218932870a26c63a29893688),
(140, .endScan 0x1ab170306b0c49b4430a26a63a31893688),
(138, .endScan 0x2a433d489185bc4d091a2b070a26d63a09893688),
(137, .endScan 0x30a26d4ca19893688),
(133, .endScan 0x34146d4d621893688),
(131, .endScan 0x34a2ec08729893688)]),
(265, .layer 0x4104c2068634a76941893688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x6b8dc2506389368843b2a5489905bd4c2190b286c62a186949993688),
(146, .endScan 0x54867a91230b789a1243560c3b2a5489905bd4c21893287614156cc0b913688),
(145, .endScan 0xd051b5a418e24da2173056035b0c89b4428634a76a21893688),
(140, .endScan 0x2a43b5489185bcc5109a328686353b4a21893688),
(138, .endScan 0x2a433d489185bc4d091a2b045d7057420b913688),
(133, .endScan 0x2c635076161893688),
(131, .endScan 0x36a0c54418b953688)]),
(261, .layer 0xa10582046ba858d8c1913688 0x2a34c390985c3cd092b1a045469872130b879a1256430a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0xa90ed5224616f3144286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2846b85c65621893688),
(145, .endScan 0x2551aa1c84c2e1e684958d0363c31035b0c49b4406ba858d621913688),
(140, .endScan 0x2a43b5489185bcc5109a32840bad3a6621893688),
(137, .endScan 0x6ba858d819913688),
(131, .endScan 0x2dc34c440e9893688)]),
(148, .layer 0x2c63616e109893688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x6b8dc2560c893688)]),
(146, .layer 0x67a856e841913688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x4770bb5221893688)]),
(145, .layer 0x2c635c08d29893688 0x0 [(140, .endScan 0x2c636046969893688),
(138, .endScan 0x34146d6b20c893688)]),
(140, .layer 0x2c6351b4149893688 0x0 [(131, .endScan 0x5d4ea2660c893688)]),
(138, .layer 0x5d70574641913688 0x0 [(133, .endScan 0x34146d69621893688)]),
(137, .layer 0x2c631c2894e893688 0x0 []),
(133, .layer 0x2c631a3680d893688 0x0 []),
(131, .layer 0x5d715468c1913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_290_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [290]) t_c1104_d1057_580_290 = true := by
  simp only [t_c1104_d1057_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(259, .layer 0x410442064175c0eac4293688 0x12a8d0e24617134e4286ca14aa34389185c4d390a1b286551a1c48c2e269c850d9429546871230b89a72143650c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xa9546871230b89a72143650d4aa34389185c4d390a1b2864175c0e62c293688),
(137, .endScan 0x24175c0ea1c293688)]),
(146, .layer 0x289ad1b070c293688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x35836a2066c293688)]),
(145, .layer 0x3417682d60c293688 0x0 [(140, .endScan 0x69a5c2b06c293688),
(138, .endScan 0xb34d73a0c293688)]),
(140, .layer 0x3077416cc0c293688 0xa8ed3024616f3144268ca1 []),
(138, .layer 0x975d35701293688 0x0 [(133, .endScan 0x975d35621293688)]),
(137, .layer 0x3417682d80b293688 0x0 []),
(133, .layer 0x3097612d0cc293688 0x0 []),
(131, .layer 0x3417682d8c1293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [276]) t_c1104_d1057_580_276 = true := by
  simp only [t_c1104_d1057_580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c49942ca90e26417152e8624ca1 [(261, .layer 0x4104c20607469aea44293688 0x32a4c389185c3d48921b2848796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x25952a1c48c2e1ea4490d94204ba6b9836149b44207469ae22c293688),
(140, .endScan 0x42a3b5489185bcc5109a32840974d7560c293688),
(137, .endScan 0x207469aea0c293688),
(131, .endScan 0x257701a606c293688)]),
(145, .layer 0x69709ad644293688 0x0 [(140, .endScan 0x28834d73a0c293688),
(138, .endScan 0x34146d2b22c293688)]),
(140, .layer 0x974d75701293688 0xa8ed3024616f3144268ca1 []),
(138, .layer 0x35106d65644293688 0xca8f3024616f1522468ca1 []),
(137, .layer 0x69709ad843293688 0x0 []),
(133, .layer 0x69709ad8c1293688 0x0 []),
(131, .layer 0x261741ad0cc293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_274_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [274]) t_c1104_d1057_580_274 = true := by
  simp only [t_c1104_d1057_580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x4104c20467a8b0ca34293688 0x19525e04c82e1ea4d0859430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x261a8b8d11c293688),
(133, .endScan 0x25786148d2c293688),
(131, .endScan 0x26170d4d624293688)]),
(266, .layer 0x410582074146d2d641893688 0x19525e04c82e1ea4d0499430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x34146d2d219893688),
(133, .endScan 0x34146d2d609893688),
(131, .endScan 0x34a2ed00669893688)]),
(140, .layer 0x67a8b0ca34293688 0x0 [(131, .endScan 0x69a0b8d625293688)]),
(138, .layer 0x69709ad701293688 0x0 [(133, .endScan 0x69709ad621293688)]),
(137, .layer 0x69709a9b03293688 0x0 []),
(133, .layer 0x69709a9ac4293688 0x0 []),
(131, .layer 0x261741a9ac4293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [273]) t_c1104_d1057_580_273 = true := by
  simp only [t_c1104_d1057_580_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x410442046960c6dcc4293688 0x12a8d0e24617134e4268ca19546871230b89a72134650caa34389185c4d3909a32861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(138, .layer 0x287a51a0d4c293688 0x0 [(133, .endScan 0x25186a6662c293688)]),
(137, .layer 0x6ba5984a0b293688 0x0 []),
(133, .layer 0x26b851a0acc293688 0x0 []),
(131, .layer 0x69acb858c1293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [268]) t_c1104_d1057_580_268 = true := by
  simp only [t_c1104_d1057_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x4105820469709ad2c4293688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x69709ad21c293688),
(131, .endScan 0x2e8359802ec293688)]),
(137, .layer 0x2880eba4d43293688 0x0 []),
(133, .layer 0x34146d2d8c1293688 0x0 []),
(131, .layer 0x24635b80b8c293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_266_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [266]) t_c1104_d1057_580_266 = true := by
  simp only [t_c1104_d1057_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x69a8971b01693688 0x0 []),
(131, .layer 0x2e131985b01693688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [265]) t_c1104_d1057_580_265 = true := by
  simp only [t_c1104_d1057_580_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x261ac171a1c293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [261]) t_c1104_d1057_580_261 = true := by
  simp only [t_c1104_d1057_580_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_259_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [580]) ++ [259]) t_c1104_d1057_580_259 = true := by
  simp only [t_c1104_d1057_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_580 : Tree := .layer 0x0 0xcea864217512eca86421151d884c2e6a1c8594d0254762130b9a872165430aa3b11885cd43b290a185519cc842e6a1d58d0842a8ce64217350eac86421 [(529, t_c1104_d1057_580_529), (521, t_c1104_d1057_580_521), (515, t_c1104_d1057_580_515), (322, t_c1104_d1057_580_322), (321, t_c1104_d1057_580_321), (304, t_c1104_d1057_580_304), (296, t_c1104_d1057_580_296), (292, t_c1104_d1057_580_292), (290, t_c1104_d1057_580_290), (276, t_c1104_d1057_580_276), (274, t_c1104_d1057_580_274), (273, t_c1104_d1057_580_273), (268, t_c1104_d1057_580_268), (266, t_c1104_d1057_580_266), (265, t_c1104_d1057_580_265), (261, t_c1104_d1057_580_261), (259, t_c1104_d1057_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_580_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [580]) t_c1104_d1057_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_580_529_ok, t_c1104_d1057_580_521_ok, t_c1104_d1057_580_515_ok, t_c1104_d1057_580_322_ok, t_c1104_d1057_580_321_ok, t_c1104_d1057_580_304_ok, t_c1104_d1057_580_296_ok, t_c1104_d1057_580_292_ok, t_c1104_d1057_580_290_ok, t_c1104_d1057_580_276_ok, t_c1104_d1057_580_274_ok, t_c1104_d1057_580_273_ok, t_c1104_d1057_580_268_ok, t_c1104_d1057_580_266_ok, t_c1104_d1057_580_265_ok, t_c1104_d1057_580_261_ok, t_c1104_d1057_580_259_ok, Bool.and_self]

private def t_c1104_d1057_577_560 : Tree := .layer 0x0 0x108ace64217350eac86421845673210b9a875643210bb42a19085d44bb2a19085da150c842ea25d950c84308ace64217350eac86421 [(276, .layer 0x810582066d421a8709953688 0x112eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864218976543210ba97865432109d952604c82e2a5d0c85942eca93026417152e8642ca1 [(259, .endScan 0x33162d403a195368807ac585c0c32a6d100f58b0c458654da20eca9530246170f524286ca1c1682e2c19654da201eb10d88b0ca9b442629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca864212104c2043d62c2e221953688),
(146, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a189063c2ac06869953688),
(145, .endScan 0xce02b01a53654da2182c2e2c486ca9b44035a6a0e10d953688),
(140, .endScan 0x3b2a45489185bc54909a32866c15c03869953688),
(138, .endScan 0x136a10c1994ca9b44305a8b83861953688),
(137, .endScan 0x26d421a8859953688),
(133, .endScan 0x26d421a8661953688),
(131, .endScan 0x26d421a8709953688)]),
(273, .layer 0x2105820701715ac701953688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(268, .endScan 0x305a8b8b12195368860b097162532a6d10c16a2e2238654da20eca9512264170f526842ca198a76543210ba9786543120cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca864214105820705a8b8b121953688),
(140, .endScan 0x184b9615884ca9b4430172d63809953688),
(137, .endScan 0x301715ac819953688),
(133, .endScan 0x301715ac621953688)]),
(268, .layer 0x410582046576160709953688 0x225d950c842ea5e1950c84312eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x26c0ab8070d9536884d81570119b2a6d10c1622e0e43654da21314eca86421752f0ca8642198a76543210ba9786543120cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca86421810582066c0ab8070d953688),
(138, .endScan 0x544bb2a19085d4bc32a189046576143861953688),
(137, .endScan 0x6576160859953688),
(133, .endScan 0x351aa18870c953688),
(131, .endScan 0x6576160709953688)]),
(265, .layer 0x410582046571c2c10b953688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x359a843110b953688)]),
(261, .layer 0xa105820759a84310e1953688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x359a84310e1953688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_560_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [560]) t_c1104_d1057_577_560 = true := by
  simp only [t_c1104_d1057_577_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_552 : Tree := .layer 0x0 0x108ace64217350eac68421845673210b9a875634210908ace64217350eac68421845673210b9a875634210bb42a19085d44bb2a19085da150c842ea25d950c84308ace64217350eac68421 [(276, .layer 0x2104c2068c22d2e341713688 0x112eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864218976543210ba97865432109d952604c82e2a5d0c85942eca93026417152e8642ca1 [(259, .endScan 0x2e18a82e14c7136885171506c298e26d10195235d4431c4da20eca9530246170f524286ca1c352a0b8531c4da21ae054035a6389b442629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca86421a104c2068b8a836a0c713688),
(146, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a189068c22d71a21713688),
(145, .endScan 0x89a45673210b9a785634120c4d22b399085cd3c2b1a1084558694ea0c713688),
(140, .endScan 0x544a2b399085cd3c2b1a10868c16971a21713688),
(138, .endScan 0x544a2b399085cd3c2b1a09068d2ac31161713688),
(137, .endScan 0x28c22d2ea09713688),
(133, .endScan 0x6b82a66a0c713688),
(131, .endScan 0x2058ea26a0d713688)]),
(273, .layer 0x2104c2068d015a5d41713688 0x44a2b399085cd3c2b1a108625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c843128ace64217350eac68421 [(137, .endScan 0x30b01566c29713688),
(133, .endScan 0x28d015a5c29713688)]),
(261, .layer 0x4104c20405acd61d41713688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x25c2c581c29713688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_552_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [552]) t_c1104_d1057_577_552 = true := by
  simp only [t_c1104_d1057_577_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_548 : Tree := .layer 0x0 0x845672310b9a875621430c22b391885cd43ab10a184845672310b9a8756214308845672310b9a875621430c22b391885cd43ab10a1861159c8c42e6a1d58850c2ed0a864217512eca86241768543210ba8976543210bb42a19085d44bb2a190861159c8c42e6a1d58850c308ace46217350eac42861 [(276, .layer 0xa105820751a2835609b13688 0x9845672310b9a875621430cc22b391885cd43ab10a1849845672310b9a875621430912eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc22b391885cd43ab10a185d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0xbb050e60d9626d1087654a91320b7a984312650c3b2a5489905bd4c2189328708b616b061b13688),
(145, .endScan 0x351a28183a9b136884d422b391885cd43ab10a18751a2833069b13688),
(138, .endScan 0x54c22b391885cd43ab10a1860da21ab069b13688),
(137, .endScan 0x351a2835059b13688)]),
(274, .layer 0x41058207088ec2d60cb13688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109d952604c82e2a5d0c49942eca93026417152e8624ca1 [(261, .endScan 0xd5e11034632c4da218443506e66589b441d952a6048c2e1ea4490d943abc1034686589b44068b0b8b14cb136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c207578440d18cb13688),
(145, .endScan 0x307a1428d0db1368844d22b391885cd3c2b10a18456b418e14cb13688),
(140, .endScan 0x544a2b391885cd3c2b10a1845ca6833149b13688),
(138, .endScan 0x3b2a45489185bc54891a3287088ec2b06cb13688),
(137, .endScan 0x3088ec2d05cb13688),
(133, .endScan 0xcb4d2d609b13688),
(131, .endScan 0x3088ec2d60cb13688)]),
(273, .layer 0x4105820750a6d01629b13688 0x44a2b391885cd3c2b10a18625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085128ace46217350eac42861 [(266, .endScan 0x351a1503171b136880bb40a6609b626d10d4685402bc6c4da213148ace4621734f0ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212105820751a1503171b13688),
(138, .endScan 0x44d22b391885cd3c2b10a18750a6d03149b13688),
(137, .endScan 0x350a6d01159b13688),
(133, .endScan 0xcb4d0d60db13688),
(131, .endScan 0x350a6d01629b13688)]),
(266, .layer 0x4105820660b1b8560cb13688 0x261159c8c42e6a1d58850c3308ace46217350eac4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c843308ace46217350eac42861 [(137, .endScan 0x260b1b8505cb13688)]),
(265, .layer 0x4105820660b1b84a0bb13688 0x8945672310b9a785621430c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x260b1b84a0bb13688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_548_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [548]) t_c1104_d1057_577_548 = true := by
  simp only [t_c1104_d1057_577_548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_304 : Tree := .layer 0x810582046d621ad60c313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8423b2a4c18905c54ba1ab1085d95260c482e2a5d0d58482eca93062417152e86ac421 [(261, .endScan 0x355851a066c3136886ab0a3405d8626d10d561460ccb0c4da21760ae01996189b4405c22d4b1ac3136885784580c6d8626d10af08b018db0c4da2172185819ba189b4432c28d0336c3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820755851a066c313688),
(259, .endScan 0x355851a074c3136880dac435a198626d10c16a2eac430c4da2036a86b5886189b4406d621ab14c3136885784580d698626d100d6b84b8530c4da217218581ea6189b4402bae1350cc3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582046d621ad60c313688),
(168, .endScan 0xaeb84d4170c4da21708b5031ae189b4402d7513035c31368843b2a5498905bd4c1a2b09042d7512e05c313688),
(164, .endScan 0x432a3d490985bcd410ab21866c10a44cec35368843b2a5490985bd4c10ab1a068586b183ac31368843b2a5490985bd4c10ab21866c10a439ac353688),
(162, .endScan 0xd0d8cd41b2c4da201a171948d6689b4421d952a484c2dea604958d0340c568e0365c9b442bc22c06a6c313688),
(146, .endScan 0x5ca8c206758626d1087654a91320b7a984312650c3b2a5489905bd4c21893286bc22c06a6c313688),
(145, .endScan 0xc16a2e60cb0c4da2036a86ac196189b4406d621ab06c313688),
(140, .endScan 0x432a3d489185bcd4109a32846d50d6b064313688),
(138, .endScan 0x1aac28c19b2189b44305a8bab064313688),
(137, .endScan 0x6d621ad05c313688),
(133, .endScan 0x355851a066c313688),
(131, .endScan 0x6d621ad60c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [304]) t_c1104_d1057_577_532_304 = true := by
  simp only [t_c1104_d1057_577_532_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_296 : Tree := .layer 0x41058207057612d60c313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210eca93062417152e68ac241 [(273, .endScan 0xc15d84ac1b0c4da2035816948d5989b44305761282ec3136883b2a54c18905c3d49a2b0905d952a60c482e1ea4d15884382bb0ac196189b4405d62c1832e31368860b612b06d8626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207057612b06c313688),
(261, .endScan 0xd50dac019b0c4da21aa1b580176189b442dd0218332e3136886b82b00c656626d10a308b4a46acc4da21aa1b501996189b443543680336c3136886b82160c656626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075436b0066c313688),
(259, .endScan 0xd50dac01d30c4da2182bb096866189b4428b32c3510b3136880d72b06a216626d10c15d84ac530c4da2182bb0b5886189b4406ba2a3510b3136885172c26a216626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058207057612d60c313688),
(164, .endScan 0x432a3d490985bcd410ab21845c159b506331368843b2a5490985bd4c10ab1a040d55d1836631368843b2a5490985bd4c10ab21870d5512e063313688),
(162, .endScan 0xc308ae0cd94c4da2028d15da831989b4421d952a484c2dea604958d0235d160c1b2989b4405d62c2e063313688),
(146, .endScan 0x6a86d4066c8626d1087654a91320b7a984312650c3b2a5489905bd4c21893287057616b064313688),
(145, .endScan 0x765489a1320b78a93412560bb2a44d09905bc549a10ab07057612b06c313688),
(140, .endScan 0x432a3d489185bcd4109a328455b582e063313688),
(138, .endScan 0x1829b0a19b2989b443057612b06c313688),
(137, .endScan 0x3057612d05c313688),
(133, .endScan 0x35436b0066c313688),
(131, .endScan 0x3057612d60c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [296]) t_c1104_d1057_577_532_296 = true := by
  simp only [t_c1104_d1057_577_532_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_292 : Tree := .layer 0x410982040daaba560c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3042617134e42ac8613b2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x1b557460d8626d1019d0b4a46b0c4da2006d55d0176189b4400daab9832c31368801b2ba306d8626d10c1dc85234b0c4da2006d568c1b6189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6824ac1410982040daaba306c313688),
(265, .endScan 0xdaaba505c3136885bb043406b8626d10036aaea0c70c4da2006cae941ae189b4400daaba035c31368860ee42d1a18626d10036ab4a0d70c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410982040daaba505c313688),
(162, .endScan 0x15e0acc45d0c4da2006d5694176189b4421d952a484c2dea604958d03a8d10cc1b2989b4400daad2b06c313688),
(146, .endScan 0x6ac65403ac8626d1087654a91320b7a984312650c3b2a5489905bd4c2189328707721691a4313688),
(145, .endScan 0xd42da860cb0c4da21a8ca0cc196989b4400daaba306c313688),
(140, .endScan 0x432a3d489185bcd4109a32840d95d2b06c313688),
(138, .endScan 0x1855b0a19b2189b4400daabab064313688),
(137, .endScan 0xdaaba505c313688),
(133, .endScan 0x2dd821a066c313688),
(131, .endScan 0xdaaba560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [292]) t_c1104_d1057_577_532_292 = true := by
  simp only [t_c1104_d1057_577_532_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_290 : Tree := .layer 0xa105820751ac43560c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d9526084c2e2a5c4958d02 [(273, .endScan 0x1a8d6219836189b440662c5a91ac3136886a3588605d8626d10036b1660db0c4da21a8d50cc196189b440662c54e1ac3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6842ac1a105820751ac43306c313688),
(265, .endScan 0xd46b10d4170c4da2185c22b81ae189b4406a3457505c3136886a354350638626d10d46b10c0d70c4da2185c22c29ae189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a105820751ac43505c313688),
(261, .endScan 0xc2e115c19b0c4da2185c22b8176189b441d952a6084c2e1ea44958d0385c15c1996189b44056345711ac3136883b2a54c10985c3d4892b2186629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410982070b8457066c313688),
(146, .endScan 0xeca915224616f1522486ac187654a91320b7a984312650c3b2a5489905bd4c218932870b84583a6c313688),
(145, .endScan 0xd429b060cb4c4da21a8d50cc196189b44351ac43306c313688),
(140, .endScan 0x432a3d489185bcd4109a328751aa1ab064313688),
(138, .endScan 0x3b2a45489185bc54891a2b046a34573a0c313688),
(137, .endScan 0x351ac43505c313688),
(133, .endScan 0x30b8457066c313688),
(131, .endScan 0x351ac43560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [290]) t_c1104_d1057_577_532_290 = true := by
  simp only [t_c1104_d1057_577_532_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_274 : Tree := .layer 0x4105820708aec2d60c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109d952604c82e2a5d0c49942eca93026417152e8624ca1 [(261, .endScan 0xd621b5019b0c4da21ac436a0176189b441d952a6048c2e1ea4490d943abc1503196189b44287845a91ac3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075886d4066c313688),
(145, .endScan 0xd80955781b0c4da202b5b518196189b44308aec2b06c313688),
(140, .endScan 0x432a3d489185bcd4109a328456b6a2e064313688),
(138, .endScan 0x3b2a45489185bc54891a32845da0573a0c313688),
(137, .endScan 0x308aec2d05c313688),
(133, .endScan 0x35886d4066c313688),
(131, .endScan 0x308aec2d60c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [274]) t_c1104_d1057_577_532_274 = true := by
  simp only [t_c1104_d1057_577_532_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_273 : Tree := .layer 0xa105820751ac50660d313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x351aa8330653136880cc55a5234a626d10d46aa0c0b94c4da20eca9512264170f526842ca198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a105820751aa833065313688),
(266, .endScan 0x350a6d430653136880cec0ae234a626d10d429b500b94c4da20eca9512264170f526824ca198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105820750a6d43065313688),
(140, .endScan 0x432a3d489185bcd4109a328751aa833065313688),
(138, .endScan 0x33b02b88d2989b44350a6d43065313688),
(137, .endScan 0x351ac50605d313688),
(133, .endScan 0x67605a5235313688),
(131, .endScan 0x351ac50660d313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [273]) t_c1104_d1057_577_532_273 = true := by
  simp only [t_c1104_d1057_577_532_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_268 : Tree := .layer 0xa105820751aa83560c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3024617134e4268ca1 [(138, .endScan 0x35194b98a6189b4406a32973a0c313688),
(137, .endScan 0x351aa83505c313688),
(133, .endScan 0x30b8297066c313688),
(131, .endScan 0x351aa83560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [268]) t_c1104_d1057_577_532_268 = true := by
  simp only [t_c1104_d1057_577_532_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_266 : Tree := .layer 0x4105820750a6d4560c313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xc2a9b0a19b0c4da218553614176189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070aa6c2866c313688),
(137, .endScan 0x350a6d4505c313688),
(133, .endScan 0x30aa6c2866c313688),
(131, .endScan 0x350a6d4560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [266]) t_c1104_d1057_577_532_266 = true := by
  simp only [t_c1104_d1057_577_532_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_265 : Tree := .layer 0xa105820751ac506a0b313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x35886d6006b313688),
(131, .endScan 0x351ac506a0b313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [265]) t_c1104_d1057_577_532_265 = true := by
  simp only [t_c1104_d1057_577_532_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_261 : Tree := .layer 0x410582075886d600cd313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x35886d600cd313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [261]) t_c1104_d1057_577_532_261 = true := by
  simp only [t_c1104_d1057_577_532_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532_259 : Tree := .layer 0xa105820751ac506ac1313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) ++ [259]) t_c1104_d1057_577_532_259 = true := by
  simp only [t_c1104_d1057_577_532_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_532 : Tree := .layer 0x0 0x768543210ba8976543120bb42a19085d44bb2a19085da150c842ea25d950c842ca90e26417350e8642ca1 [(304, t_c1104_d1057_577_532_304), (296, t_c1104_d1057_577_532_296), (292, t_c1104_d1057_577_532_292), (290, t_c1104_d1057_577_532_290), (274, t_c1104_d1057_577_532_274), (273, t_c1104_d1057_577_532_273), (268, t_c1104_d1057_577_532_268), (266, t_c1104_d1057_577_532_266), (265, t_c1104_d1057_577_532_265), (261, t_c1104_d1057_577_532_261), (259, t_c1104_d1057_577_532_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_532_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [532]) t_c1104_d1057_577_532 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_577_532_304_ok, t_c1104_d1057_577_532_296_ok, t_c1104_d1057_577_532_292_ok, t_c1104_d1057_577_532_290_ok, t_c1104_d1057_577_532_274_ok, t_c1104_d1057_577_532_273_ok, t_c1104_d1057_577_532_268_ok, t_c1104_d1057_577_532_266_ok, t_c1104_d1057_577_532_265_ok, t_c1104_d1057_577_532_261_ok, t_c1104_d1057_577_532_259_ok, Bool.and_self]

private def t_c1104_d1057_577_524_304 : Tree := .layer 0x4105420685aea2660c313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5d0d58842eca93062417152e86ac241 [(261, .endScan 0x35430d6066c31368850b0d4cc1d8626d10a161a9cc4b0c4da2142c35318d6189b4428586b3306c3136886a80d606758626d10cd0a3414dd0c4da2032d81a1ca64a9b442ac30b302ec3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442068586a6662c313688),
(259, .endScan 0x35430d6074c31368860aeb84a198626d10c15d70ac430c4da2182bae118a6189b4435430d03b4c31368850b6a266298626d100d6384b8532c4da219a146946a6189b4402d751350cc3136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070575c2560c313688),
(168, .endScan 0x5aea26a0b8626d10ab0c2cc0d70c4da210ca8f5262416f35068ac42187654a93120b7a983456120c3b2a5498905bd4c1a2b10842d7513505c313688),
(164, .endScan 0x432a3d490985bcd410ab1a0435b0b043ac35368843b2a5490985bd4c10ab1a0465b0a5886c95368843b2a5490985bd4c10ab21873428d28c6c313688),
(162, .endScan 0xd0d8cb81b2c4da201a1b1948d6589b44035ae07086c95368843b2a5490985bd4c092b21873428d05c6c313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b28685b513306c313688),
(146, .endScan 0x28586b3314c31368843b2a5489905bd4c218932868586b33a0c313688),
(145, .endScan 0x432a3cd09905bcd41a0932870575c2306c313688),
(138, .endScan 0x142c35398b2189b44285aea33064313688),
(137, .endScan 0x285aea2605c313688),
(133, .endScan 0x28586a6662c313688),
(131, .endScan 0x30575c2560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_304_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [304]) t_c1104_d1057_577_524_304 = true := by
  simp only [t_c1104_d1057_577_524_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_296 : Tree := .layer 0xa10582046ba298560d313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84232a3cc18905c4d39a2b1085d95260c482e2a5cd158482eca93062417152e68ac421 [(261, .endScan 0xb86886a19b0c4da21ae11520676189b442e500d3036b313688518453560dc626d10b94035c0cacc4da21421a1b9897189b442e5009703ab3136885c80d2e0656626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c206e500d2e06b313688),
(259, .endScan 0xc308a5c1d34c4da2035d15c2866189b44205aea3510b3136880d74530629a626d10154da8ac438c4da2035ca615886989b4406ba2a3510b3136880cadd06a216626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582046ba298560d313688),
(164, .endScan 0x432a3d490985bcd410ab1a04656e83036331368843b2a5490985bd4c10ab1a045196b3506331368843b2a5490985bd4c10ab2184656e835063313688),
(162, .endScan 0xa1098dcc598c4da2035d15181b1989b4428c22d7506331368843b2a5490985bd4c092b21846ba2a35063313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2845574a33066313688),
(146, .endScan 0x28c22d7314c31368843b2a5489905bd4c218932845536a2b066313688),
(145, .endScan 0x432a3cd09905bcd41a0932846132d63a0d313688),
(138, .endScan 0x16e116181b1989b44205aea35063313688),
(137, .endScan 0x30d6206d19c313688),
(133, .endScan 0x6132d6162d313688),
(131, .endScan 0x6ba298560d313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [296]) t_c1104_d1057_577_524_296 = true := by
  simp only [t_c1104_d1057_577_524_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_292 : Tree := .layer 0x210582070baa13162c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3042617134e42ac6813b2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x61754266298626d10d460accc530c4da21a8c159a866189b4406a32d5d10c3136885c065aba218626d10c2e42662d30c4da202e1568f0a6189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ca8f3426417134e6824ca1210582075182b33a0c313688),
(265, .endScan 0x5cb6b0505c3136886a3056622b8626d10d46aa823470c4da21a8c159a82e189b4430baa188b1c313688617213116b8626d10176aa0c0d70c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210582070baa13115c313688),
(162, .endScan 0x1a8cac2c5d0c4da21a8d5084676189b443518299d06c31368843b2a5490985bd4c092b21845daa83306c313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2870b9098b16c313688),
(146, .endScan 0x35182b8b16431368843b2a5489905bd4c218932870baa18b164313688),
(145, .endScan 0x432a3cd09905bcd41a0932875182b33a0c313688),
(138, .endScan 0x1abc10a46b2189b44351aaa0b1a4313688),
(137, .endScan 0x30baa13115c313688),
(133, .endScan 0x35182b3162c313688),
(131, .endScan 0x5cb6b0560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [292]) t_c1104_d1057_577_524_292 = true := by
  simp only [t_c1104_d1057_577_524_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_290 : Tree := .layer 0x410542045cacd4660c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210eca93042617152e24ac861 [(273, .endScan 0x176b160c530c4da2146c22d58a6189b4428d845ad0cc31368851b08b3a298626d10c2e11674530c4da2146c16ae886189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210582068d845aba0c313688),
(265, .endScan 0xd46b10d4170c4da21b5425206ae189b442e0b418535c31368851b08b5a0b8626d10a36115d4170c4da21b0541b468e189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104420760ac06d19c313688),
(261, .endScan 0xc2e115c19b0c4da21b542520676189b441d952a6084c2e1ea44958d0346c22d5836189b441d952a6084c2e1ea449590c346431b9896189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442068c84c6e62c313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2845caea33064313688),
(146, .endScan 0x76548a91230b78a91243560c3b2a5489905bd4c218932868d84573a0c313688),
(145, .endScan 0x432a3cd09905bcd41a0932868d845aba0c313688),
(138, .endScan 0x3b2a45489185bc54891a2b068d8458ba2c313688),
(137, .endScan 0x360ac06d19c313688),
(133, .endScan 0x28c84c6e62c313688),
(131, .endScan 0x351ac43560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [290]) t_c1104_d1057_577_524_290 = true := by
  simp only [t_c1104_d1057_577_524_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_276 : Tree := .layer 0x410542045cae94660c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210b2a3cc09185c4d390a1b285d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0x28d8297314c31368843b2a5489905bd4c218932868d82973a0c313688),
(145, .endScan 0x432a3cd09905bcd41a0932870b82973a0c313688),
(138, .endScan 0x1abc15046b2189b44307aa14d1a4313688),
(137, .endScan 0x5cae94605c313688),
(133, .endScan 0x28c8686e62c313688),
(131, .endScan 0x351aa83560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [276]) t_c1104_d1057_577_524_276 = true := by
  simp only [t_c1104_d1057_577_524_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_274 : Tree := .layer 0x410582045ca6d4560c313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x28ca6c2866c3136885a340b4c1d2626d107654a981230b87a91243650dc04cb560d8626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1044206d1a05a6629313688),
(145, .endScan 0x432a3cd09905bcd41a093286e0265aba0c313688),
(138, .endScan 0x3b2a45489185bc54891a328650b0d73a21313688),
(137, .endScan 0x5ca6d4505c313688),
(133, .endScan 0x2e0265a962c313688),
(131, .endScan 0x5ca6d4560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [274]) t_c1104_d1057_577_524_274 = true := by
  simp only [t_c1104_d1057_577_524_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_273 : Tree := .layer 0x210582046a265ac741313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f1226417134e6824ca1 [(138, .endScan 0x35132d58b0989b4406a265aba21313688),
(137, .endScan 0x6a265aca19313688),
(133, .endScan 0x6a265ac629313688),
(131, .endScan 0x6b665a0629313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [273]) t_c1104_d1057_577_524_273 = true := by
  simp only [t_c1104_d1057_577_524_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_266 : Tree := .layer 0x4105820660aeb8560c313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x9aa186a19b0c4da2035132d4876189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210582046a265a962c313688),
(137, .endScan 0x260aeb8505c313688),
(133, .endScan 0x6a265a962c313688),
(131, .endScan 0x260aeb8560c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [266]) t_c1104_d1057_577_524_266 = true := by
  simp only [t_c1104_d1057_577_524_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_265 : Tree := .layer 0xa105820751ac506a0b313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x6a265ac22b313688),
(131, .endScan 0x351ac506a0b313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [265]) t_c1104_d1057_577_524_265 = true := by
  simp only [t_c1104_d1057_577_524_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_261 : Tree := .layer 0x210582046a265ac2c5313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x30b8452e0cd313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_261_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [261]) t_c1104_d1057_577_524_261 = true := by
  simp only [t_c1104_d1057_577_524_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524_259 : Tree := .layer 0xa105820751ac506ac1313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) ++ [259]) t_c1104_d1057_577_524_259 = true := by
  simp only [t_c1104_d1057_577_524_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_524 : Tree := .layer 0x0 0x3b42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(304, t_c1104_d1057_577_524_304), (296, t_c1104_d1057_577_524_296), (292, t_c1104_d1057_577_524_292), (290, t_c1104_d1057_577_524_290), (276, t_c1104_d1057_577_524_276), (274, t_c1104_d1057_577_524_274), (273, t_c1104_d1057_577_524_273), (266, t_c1104_d1057_577_524_266), (265, t_c1104_d1057_577_524_265), (261, t_c1104_d1057_577_524_261), (259, t_c1104_d1057_577_524_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_524_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [524]) t_c1104_d1057_577_524 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_577_524_304_ok, t_c1104_d1057_577_524_296_ok, t_c1104_d1057_577_524_292_ok, t_c1104_d1057_577_524_290_ok, t_c1104_d1057_577_524_276_ok, t_c1104_d1057_577_524_274_ok, t_c1104_d1057_577_524_273_ok, t_c1104_d1057_577_524_266_ok, t_c1104_d1057_577_524_265_ok, t_c1104_d1057_577_524_261_ok, t_c1104_d1057_577_524_259_ok, Bool.and_self]

private def t_c1104_d1057_577_304 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba978654321099521cc482e2a5d0d58842ca90e62417152e86ac421 [(261, .layer 0x410582046435d4cac1913688 0x43cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x2e162c0e1599136880585d4cc2b3226d1087654a93120b7a983456120c3b2a5498905bd4c1a2b10842176a66a19913688),
(164, .endScan 0x32a3c5490985bc5490ab21846c2206dce991368843b2a5490985bd4c10ab1a068c22d4b1a991368843b2a5490985bd4c10ab21846c2206d7a9913688),
(162, .endScan 0x3435c651a991368843b2a5490985bd4c092b1a06858498b06d99368843b2a5490985bd4c092b2184342ec66a29913688),
(148, .endScan 0xca8f15224616f1524286ac187654a91320b7a984321650c3b2a5489905bd4c2190b28751a2188769913688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932846435d65609913688),
(145, .endScan 0x190d752c4a644da2180b9635894c89b4406435d4c629913688),
(140, .endScan 0x32a3c5489185bc54909a2b070172c6d621913688),
(138, .endScan 0x6435d4d621913688),
(137, .endScan 0x6435d4ca19913688),
(131, .endScan 0x2e570c0c0e9913688)]),
(168, .layer 0x2a76166a0b913688 0xeca93062416f53068ac421 [(145, .endScan 0x2c2ea6622b913688),
(133, .endScan 0x2176a66a0b913688)]),
(164, .layer 0x3476166a0d913688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x3b2a44d09905bd4c1a092b0465a614b10d953688),
(137, .endScan 0x3c621ad075913688),
(131, .endScan 0x3476166a0d913688)]),
(148, .layer 0x6d621ad609913688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x28d62c0e629913688)]),
(145, .layer 0x6435d4c645913688 0x0 [(140, .endScan 0x30575c2304d913688)]),
(140, .layer 0x335451a5189913688 0x0 [(131, .endScan 0x6d4a1ad60c913688)]),
(137, .layer 0x354ec2cc0d913688 0x0 []),
(133, .layer 0x6435d4cac1913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_304_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [304]) t_c1104_d1057_577_304 = true := by
  simp only [t_c1104_d1057_577_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e62417152e68ac421 [(273, .layer 0x410582070426d29741b13688 0x195261cc482e1ea4d15884243cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0xc15d842c586c4da20d2a950e624170f5268ac4219654a873120b87a93456120c3b2a5490985bd4c10ab21845586b0ea21713688),
(148, .endScan 0xd7153062c3626d106954a873120b87a93456210cb2a54398905c3d49a2b0907043694ba21b13688),
(137, .endScan 0x30426d29a19b13688),
(133, .endScan 0x30426d29629b13688)]),
(261, .layer 0x810582046ba0571ac1913688 0x8796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x32a3c5490985bc5490ab1a040576a6616171368843b2a5490985bd4c10ab1a046b82d0b161b1368843b2a5490985bd4c10ab21840576a66a21713688),
(162, .endScan 0x6ba054e16171368843b2a5490985bd4c092b1a046ba058b161b1368843b2a5490985bd4c092b21846ba054ea21713688),
(148, .endScan 0xca8f15224616f1524286ac187654a91320b7a984321650c3b2a5489905bd4c2190b2870c2aa75621913688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932846ba054d631913688),
(145, .endScan 0x865479a1320b78a93412560c32a3cd09905bc549a10ab046ba0571629913688),
(140, .endScan 0x32a3c5489185bc54909a2b0461aab0ea21713688),
(138, .endScan 0x6ba0575609913688),
(137, .endScan 0x6ba0571a19913688),
(131, .endScan 0x2eba04310e9913688)]),
(164, .layer 0x2dc421a0d4c713688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x432a3cd09905bc549a092b045586b0ea0c713688),
(137, .endScan 0x5c42b36a0c713688),
(131, .endScan 0x654dd06a0c713688)]),
(148, .layer 0x20ba21adc09713688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x6b8a98560cb13688)]),
(145, .layer 0x30426d29741b13688 0xca8f1226416f1526842ac1 []),
(140, .layer 0xba2976a09713688 0x0 [(131, .endScan 0x6b8ab06a0c713688)]),
(137, .layer 0x28b3158422e713688 0x0 []),
(133, .layer 0x6ba0571ac1913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_296_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [296]) t_c1104_d1057_577_296 = true := by
  simp only [t_c1104_d1057_577_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c84232a4390985c54b90ab1a04ca90e42617152e42ac861 [(273, .layer 0x410582045cb0d61741913688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543120c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8f1226417152e6824ac1 [(162, .endScan 0x35086d0b06d9136880ce90b4c0db226d1087654a92130b7a981256340c3d4b2a19085d4bc32a1890456b0d0ea29913688),
(148, .endScan 0x10ca8f5224616f1524286ac187654a91320b7a984321650c3b2a5489905bd4c2190b2870ab610b169913688),
(146, .endScan 0xb961a962c3226d1087654a91320b7a984312650c3b2a5489905bd4c218932845cb0d4ba21913688),
(140, .endScan 0x432a3d489185bc54909a2b075182b33a09913688),
(138, .endScan 0x2e586b18a4c89b4405cb0d63a09913688),
(137, .endScan 0x5cb0d61a19913688),
(133, .endScan 0x5cb0d61629913688),
(131, .endScan 0x28cb5c21629913688)]),
(265, .layer 0x2104c206878d426c29913688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0xd421b4341ae44da210f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189045788536a29913688),
(148, .endScan 0x86547a91230b78a92143560c3b2a5489905bd4c2190b2840daaba504b913688),
(146, .endScan 0x35086d4d06391368843b2a5489905bd4c21893286878d436161913688),
(145, .endScan 0x657489a1320b78a93412650b2ba44d09905bc549a10b2845cb0d61a0b913688),
(140, .endScan 0x432a3d489185bc54909a2b070baa13114b913688),
(138, .endScan 0x1a8436a6831c89b442e748430d61913688),
(133, .endScan 0x35086d61a0b913688),
(131, .endScan 0xd8d574a0b913688)]),
(259, .layer 0x410982040d8d574ac1913688 0x195261c84c2e1ea48558d0232a4c390985c3d490ab21850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x32a4d4390985c3d490ab21861ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189045cb1d05629913688),
(146, .endScan 0xca9350e426170f5242ac86187654a91320b7a984312650c3b2a5489905bd4c218932845cb1d45621913688),
(145, .endScan 0x3508ed431299136884b2a54390985c3d490ab1a040d8d574629913688),
(138, .endScan 0x32a4d4390985c3d490ab1a07508ed45621913688),
(137, .endScan 0xd8d574a19913688),
(133, .endScan 0x2dd884340e9913688)]),
(162, .layer 0x5788536345913688 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(148, .layer 0xdaaba5609913688 0x32a3cc09185bc5490a1ab05d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x2d6b0c20c69913688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x35086d4d60c913688)]),
(145, .layer 0x5cb0d61741913688 0x0 [(140, .endScan 0x28cb610b169913688),
(138, .endScan 0x6a315aba21913688)]),
(140, .layer 0x30baa131629913688 0xca8f3024616f1524268ac1 []),
(138, .layer 0x2d788430d4c913688 0x0 [(133, .endScan 0x35086d4d60c913688)]),
(137, .layer 0x2878d426c29913688 0x0 []),
(133, .layer 0x35086d61ac1913688 0x0 []),
(131, .layer 0xd8d574ac1913688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_292_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [292]) t_c1104_d1057_577_292 = true := by
  simp only [t_c1104_d1057_577_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(259, .layer 0xa105820751a9506ac1913688 0x195261c48c2e1ea4850d94243cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0xd2a950e246170f524286ca187a96543210ba9786543120c3d4b2a19085d4bc32a189070b81530769913688),
(145, .endScan 0x56b11761299136884b2a54389185c3d490a1b28751a9506629913688),
(138, .endScan 0x34aa54389185c3d490a1b28456b1175c21913688),
(137, .endScan 0x351a9506a19913688),
(133, .endScan 0x30b8152e0e9913688)]),
(146, .layer 0x3076642d234313688 0x4bc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(145, .layer 0x30a86d29741913688 0x0 [(140, .endScan 0x2e0b098b169913688),
(138, .endScan 0x5631576a21913688)]),
(140, .layer 0x207721adc0c313688 0xca8f3024616f1524268ca1 []),
(138, .layer 0x20774435c0d313688 0x0 [(133, .endScan 0x3078554dc0c913688)]),
(137, .layer 0x20774435a0e313688 0x0 []),
(133, .layer 0x3098554eac1913688 0x0 []),
(131, .layer 0x351ac506ac1313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [276]) t_c1104_d1057_577_276 = true := by
  simp only [t_c1104_d1057_577_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(268, .layer 0x41058206e0b0b31744313688 0x32a4bc09905c3d49a10b2859525e04c82e1ea4d0859430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(133, .endScan 0x2e0b0b3162c313688),
(131, .endScan 0x6ab513162c313688)]),
(140, .layer 0x6a265ac741313688 0x0 [(131, .endScan 0x6b665a0629313688)]),
(137, .layer 0x350a0dac343313688 0x0 []),
(133, .layer 0x350a0dac2c5313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [273]) t_c1104_d1057_577_273 = true := by
  simp only [t_c1104_d1057_577_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0xa105820751a9506ac1913688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x34aa54389185c3d4909a32860da9435629913688),
(137, .endScan 0x351a9506a19913688),
(133, .endScan 0x30b8152e0e9913688)]),
(138, .layer 0x774535c0d313688 0x12f0ca86421752f0ca86241 []),
(137, .layer 0x774535a0e313688 0x0 []),
(133, .layer 0x351a850eac1913688 0x0 []),
(131, .layer 0x260aeb84ac1313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [268]) t_c1104_d1057_577_268 = true := by
  simp only [t_c1104_d1057_577_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x350a0da9941713688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [265]) t_c1104_d1057_577_265 = true := by
  simp only [t_c1104_d1057_577_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2dc869a101d313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [577]) ++ [261]) t_c1104_d1057_577_261 = true := by
  simp only [t_c1104_d1057_577_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_577 : Tree := .layer 0x0 0x33aa19085d44bb2a190859d50c842ea25d950c8420 [(560, t_c1104_d1057_577_560), (552, t_c1104_d1057_577_552), (548, t_c1104_d1057_577_548), (532, t_c1104_d1057_577_532), (524, t_c1104_d1057_577_524), (304, t_c1104_d1057_577_304), (296, t_c1104_d1057_577_296), (292, t_c1104_d1057_577_292), (276, t_c1104_d1057_577_276), (273, t_c1104_d1057_577_273), (268, t_c1104_d1057_577_268), (265, t_c1104_d1057_577_265), (261, t_c1104_d1057_577_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_577_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [577]) t_c1104_d1057_577 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_577_560_ok, t_c1104_d1057_577_552_ok, t_c1104_d1057_577_548_ok, t_c1104_d1057_577_532_ok, t_c1104_d1057_577_524_ok, t_c1104_d1057_577_304_ok, t_c1104_d1057_577_296_ok, t_c1104_d1057_577_292_ok, t_c1104_d1057_577_276_ok, t_c1104_d1057_577_273_ok, t_c1104_d1057_577_268_ok, t_c1104_d1057_577_265_ok, t_c1104_d1057_577_261_ok, Bool.and_self]

private def t_c1104_d1057_560_517_296 : Tree := .layer 0x4104c2062175c46163313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211d95260c482e2a5cd158482eca93062417152e68ac421 [(273, .endScan 0x22a30c6e12b31368852a3b4c18905c4d39a2b1086951da60c482e269cd1588434a8ed3062417134e68ac421a5476983120b89a73456210d2a3b4c18905c4d39a2b1086a1a604696b31368851a207612d6626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2044a32c6e82b313688),
(259, .endScan 0x885d711858cc4da2145d161a831989b4428b960751233136886b844310eca626d108a8c35d418cc4da2110d71185b1989b4422170c70b63313688583218ea2c6626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2062a30c6ea23313688),
(164, .endScan 0x432a3d490985bcd410ab2186cc103b0b2b31368843b2a5490985bd4c10ab1a0621b03689ab31368843b2a5490985bd4c10ab2186c190c7512b313688),
(162, .endScan 0x41aa3b512b31368843b2a5490985bd4c092b1a06c18a1b086bb1368843b2a5490985bd4c092b21862170c70b2b313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b286e1152207ae313688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932862175c30b0b313688),
(145, .endScan 0x765489a1320b78a93412560bb2a44d09905bc549a10ab044a32c6e82b313688),
(140, .endScan 0x432a3d489185bcd4109a32868b96075123313688),
(138, .endScan 0x6162c68d2b313688),
(137, .endScan 0x4a32c6ea23313688),
(131, .endScan 0x22a30c6ea23313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_296_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [296]) t_c1104_d1057_560_517_296 = true := by
  simp only [t_c1104_d1057_560_517_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_292 : Tree := .layer 0xa1058206ec22188ae5313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3042617134e42ac8613b2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x5d844290e6a626d101b0881b63d4c4da211a1b0344ba989b4406c1036b9353136884686c2d10ea626d10a349810d5c8cada219a12902cda989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6824ac14104c206343606d135313688),
(265, .endScan 0x2ec22188b1d3136885d84430b0ba626d10196c29a2474c4da2176110c44ae989b4406c22165c5d3136885684076174a626d100f088d946d4c4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1058206ec22188b1d313688),
(162, .endScan 0x288323350f531368843b2a5490985bd4c092b1a0701a236317531368843b2a5490985bd4c092b21843c22365c35313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b28634283b0b35313688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932846c2216578d313688),
(145, .endScan 0xbb08860e1b4c4da217608621c96989b442ec2218872d313688),
(140, .endScan 0x432a3d489185bcd4109a3286ec10c45725313688),
(138, .endScan 0x2ec2218570d313688),
(137, .endScan 0x2ec22188b1d313688),
(131, .endScan 0x2ec22188ae5313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [292]) t_c1104_d1057_560_517_292 = true := by
  simp only [t_c1104_d1057_560_517_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_290 : Tree := .layer 0x4104c206342e18e165313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c10985c54b892b1a04eca93042617152e24ac861 [(273, .endScan 0x1721a604386d89b442e434c088cdb136885c86980709b626d10ae0c86c2136c4da2142c24398c6d89b442e42604398db136884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca913426417152e6842ac141058206e434c0870db13688),
(265, .endScan 0xce0d5114694c4da219c1aa02e32989b44038323b51653136880706a8ec2ca626d10bb0b1083174c4da201c151da8d2989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2043835476a25313688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2863430c70b2d313688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ec2c42078d313688),
(145, .endScan 0xad0d301a1b4c4da215a181d8496989b442b434c08d2d313688),
(140, .endScan 0x432a3d489185bcd4109a32843c2ac68d25313688),
(138, .endScan 0x2342e1b0b0d313688),
(137, .endScan 0x2342e18e12d313688),
(131, .endScan 0x2342e18e165313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [290]) t_c1104_d1057_560_517_290 = true := by
  simp only [t_c1104_d1057_560_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_276 : Tree := .layer 0x81054206ec22a440f5313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210b2a3cc09185c4d390a1b285d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ec22a2078d313688),
(145, .endScan 0xbb08a80e1d4c4da21760a821c9a989b442ec22a08735313688),
(140, .endScan 0x432a3d489185bcd4109a3286ec152207a5313688),
(138, .endScan 0x5832c70765313688),
(137, .endScan 0x2ec22a4419d313688),
(131, .endScan 0x2ec22a440f5313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [276]) t_c1104_d1057_560_517_276 = true := by
  simp only [t_c1104_d1057_560_517_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_274 : Tree := .layer 0x81054206ec2c5440f1313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c49942eca93026417152e8624ca1 [(145, .endScan 0x190d758c4a4c4da2036a10b1e94989b4406d4442c7a9313688),
(140, .endScan 0x432a3d489185bcd4109a3286ec2aa207a1313688),
(138, .endScan 0x6435d65621313688),
(137, .endScan 0x2ec2c544199313688),
(131, .endScan 0x26435d450e1313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [274]) t_c1104_d1057_560_517_274 = true := by
  simp only [t_c1104_d1057_560_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_273 : Tree := .layer 0x410902086d4440d8f5313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x2ed421887253136883b2a54489905c3d49a10b285d952a244c82e1ea4d085943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410902086d4206c7a5313688),
(266, .endScan 0x2e434d4070d3136883b2a54489905c3d49a093285d952a244c82e1ea4d049943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206894658e625313688),
(140, .endScan 0x432a3d489185bcd4109a32846d4206c7a5313688),
(138, .endScan 0x6d4440c7ad313688),
(137, .endScan 0x6d4440d99d313688),
(131, .endScan 0x2ed444310e5313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [273]) t_c1104_d1057_560_517_273 = true := by
  simp only [t_c1104_d1057_560_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_268 : Tree := .layer 0x81054206ec2aa440f4313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3024617134e4268ca1 [(138, .endScan 0x657616870c313688),
(137, .endScan 0x2ec2aa4419c313688),
(131, .endScan 0x351aa18d0e4313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [268]) t_c1104_d1057_560_517_268 = true := by
  simp only [t_c1104_d1057_560_517_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_266 : Tree := .layer 0x41090204582e58e0ec313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x582e58e15c313688),
(131, .endScan 0x26570c2d0e1313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [266]) t_c1104_d1057_560_517_266 = true := by
  simp only [t_c1104_d1057_560_517_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_265 : Tree := .layer 0x81054206ec2c548833313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x359a8431a23313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [265]) t_c1104_d1057_560_517_265 = true := by
  simp only [t_c1104_d1057_560_517_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517_259 : Tree := .layer 0xa105820759a8431a1c313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) ++ [259]) t_c1104_d1057_560_517_259 = true := by
  simp only [t_c1104_d1057_560_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_517 : Tree := .layer 0x0 0x768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(296, t_c1104_d1057_560_517_296), (292, t_c1104_d1057_560_517_292), (290, t_c1104_d1057_560_517_290), (276, t_c1104_d1057_560_517_276), (274, t_c1104_d1057_560_517_274), (273, t_c1104_d1057_560_517_273), (268, t_c1104_d1057_560_517_268), (266, t_c1104_d1057_560_517_266), (265, t_c1104_d1057_560_517_265), (259, t_c1104_d1057_560_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_517_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [517]) t_c1104_d1057_560_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_560_517_296_ok, t_c1104_d1057_560_517_292_ok, t_c1104_d1057_560_517_290_ok, t_c1104_d1057_560_517_276_ok, t_c1104_d1057_560_517_274_ok, t_c1104_d1057_560_517_273_ok, t_c1104_d1057_560_517_268_ok, t_c1104_d1057_560_517_266_ok, t_c1104_d1057_560_517_265_ok, t_c1104_d1057_560_517_259_ok, Bool.and_self]

private def t_c1104_d1057_560_296 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e62417152e68ac421 [(273, .layer 0x4104c206a1a6a08d61713688 0x4aa34398905c4d39a2b1086551a1cc482e269cd1588432a8d0e62417134e68ac42143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x13142ed44a5c4da2134a8d0e62417134e68ac4219a546873120b89a73456120c3b2a5490985bd4c10ab21844c50bb5129713688),
(133, .endScan 0x2a34d4ea21713688)]),
(261, .layer 0xa104c206ca3218ea21713688 0x8796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x3b2a45490985bc5490ab2186cc103b0b2971368843b2a5490985bd4c10ab1a06a1a0c70a6c71368843b2a5490985bd4c10ab2186c190c75129713688),
(162, .endScan 0x5072d3506c71368843b2a5490985bd4c092b1a06c18a1b086d71368843b2a5490985bd4c092b2186518a1b506c713688),
(148, .endScan 0xeca915224616f1524286ca187654a91320b7a984321650c3b2a5489905bd4c2190b2866156a28c4c713688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932862175c30b09713688),
(145, .endScan 0x865479a1320b78a93412560c32a3cd09905bc549a10ab042a34d4ea0c713688),
(140, .endScan 0x3b2a45489185bc54909a3286ea10c45d21713688),
(138, .endScan 0x2ca321b5109713688),
(137, .endScan 0x2ea22188b31713688),
(131, .endScan 0x2ca3218ea21713688)]),
(164, .layer 0x221b036e065713688 0x3b2a4c10985bd4c10ab1a04eca93042616f53042ac861 [(145, .endScan 0x432a3cd09905bc549a092b044c50bb510d713688),
(137, .endScan 0x4390d7510d713688),
(131, .endScan 0x20c50bb0b0d713688)]),
(148, .layer 0x25c10bb0b09713688 0x1d952604c82dea610c85942eca93026416f5308642ca1 [(131, .endScan 0x4b96175221713688)]),
(145, .layer 0x2a1a6a08d61713688 0xca8f1226416f1526842ac1 []),
(140, .layer 0x26a10b86b09713688 0x0 [(131, .endScan 0x2ea10d01d29713688)]),
(137, .layer 0x2aa36060d29713688 0x0 []),
(133, .layer 0x2ca3218ea21713688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_296_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [296]) t_c1104_d1057_560_296 = true := by
  simp only [t_c1104_d1057_560_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c84232a4390985c54b90ab1a04ca90e42617152e42ac861 [(273, .layer 0x4105820465a614d621b13688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543120c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca8f1226417152e6824ac1 [(162, .endScan 0x65487a92130b78a91256430e13142d11e3626d1087654a92130b7a981256340c3d4b2a19085d4bc32a18907098a16b131b13688),
(148, .endScan 0x10ca8f5224616f1524286ac187654a91320b7a984321650c3b2a5489905bd4c2190b287085616b131b13688),
(146, .endScan 0x60315a56253626d1087654a91320b7a984312650c3b2a5489905bd4c2189328465a606b129b13688),
(140, .endScan 0x432a3d489185bc54909a2b043990bb5109b13688),
(138, .endScan 0x15a1a0d8584d89b44065a616b109b13688),
(137, .endScan 0x65a614d119b13688),
(133, .endScan 0x2ec0a1a0761b13688),
(131, .endScan 0x65a614d621b13688)]),
(265, .layer 0x2104c20438721aea21b13688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x19521ea484c2de2a44958d030f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a1890681a2075333b13688),
(148, .endScan 0x86547a91230b78a92143560c3b2a5489905bd4c2190b2866c10a6898bb13688),
(146, .endScan 0x2b5841b0b09b1368843b2a5489905bd4c21893286b436106949b13688),
(145, .endScan 0x765489a1320b78a93412650bb2a44d09905bc549a10b28438721ae129b13688),
(140, .endScan 0x432a3d489185bc54909a2b0435a83b5121b13688),
(138, .endScan 0x19ac2034694d89b442b0721b0961b13688),
(133, .endScan 0x2b0721a6161b13688),
(131, .endScan 0x38721aea21b13688)]),
(259, .layer 0x8104c206318a176161b13688 0xca930e426170f5242ac861195261c84c2e1ea48558d0232a4c390985c3d490ab21850f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x32a54c390985c3d490ab21861ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a18906bc42105d31b13688),
(146, .endScan 0x12ca950e426170f5242ac86187654a91320b7a984312650c3b2a5489905bd4c21893286318a1b0b29b13688),
(145, .endScan 0x2b0721b0929b136884b2a54390985c3d490ab1a06b0721a6129b13688),
(138, .endScan 0x4b2a54390985c3d490ab2184358e168d21b13688),
(137, .endScan 0x2318a176129b13688)]),
(162, .layer 0x281a2075666b13688 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(148, .layer 0x26c10a68731b13688 0x32a3cc09185bc5490a1ab05d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x2343616e061b13688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x2b5841b0361b13688)]),
(145, .layer 0x398a176a21b13688 0x0 [(140, .endScan 0x35b0a6e121b13688),
(138, .endScan 0x3318a1689a1b13688)]),
(140, .layer 0x23c10b86b09b13688 0xca8f3024616f1524268ac1 []),
(138, .layer 0x2343606e065b13688 0x0 [(133, .endScan 0x2343606e10db13688)]),
(137, .layer 0x2b436060d29b13688 0x0 []),
(133, .layer 0x2b83218ea21b13688 0x0 []),
(131, .layer 0x2343606dc0cb13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_292_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [292]) t_c1104_d1057_560_292 = true := by
  simp only [t_c1104_d1057_560_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(259, .layer 0x2104c2043972c2ea44313688 0xca930e246170f524286ca1195261c48c2e1ea4850d94243cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x14ca930e246170f524286ca187a96543210ba9786543120c3d4b2a19085d4bc32a18906b832c3036c313688),
(145, .endScan 0x28972c3306c313688432a3cd09905bc549a10b2843972c2e22c313688),
(138, .endScan 0x4b2a54389185c3d490a1b2868972c3560c313688),
(137, .endScan 0x3972c2ea0c313688)]),
(146, .layer 0x26d42068735313688 0x4bc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(145, .layer 0x26c2aa08735313688 0xca8f1226416f1526842ca1 [(138, .endScan 0x26c2aa0398d313688)]),
(140, .layer 0x6d50d6560c313688 0xca8f3024616f1524268ca1 []),
(138, .layer 0x26d42168731313688 0x0 [(133, .endScan 0x201aabb5621313688)]),
(137, .layer 0x26d4214d133313688 0x0 []),
(133, .layer 0x26d421ad0cc313688 0x0 []),
(131, .layer 0x26d4214d0e6313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [276]) t_c1104_d1057_560_276 = true := by
  simp only [t_c1104_d1057_560_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(268, .layer 0x4104c20435aea0dc24313688 0x32a4bc09905c3d49a10b2859525e04c82e1ea4d0859430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(133, .endScan 0x2b586148d2c313688),
(131, .endScan 0x305a8b8d624313688)]),
(140, .layer 0x2e436a08764313688 0x0 [(131, .endScan 0x30972c2d621313688)]),
(137, .layer 0x2e434d41163313688 0x0 []),
(133, .layer 0x301715acac4313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [273]) t_c1104_d1057_560_273 = true := by
  simp only [t_c1104_d1057_560_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x2104c206bd421a03a5313688 0xca930e246170f524268ca121e5950c842ea5e1950c8430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x532a4c389185c3d4909a3286bd42181d25313688),
(137, .endScan 0x2bd421a0335313688)]),
(138, .layer 0x23d42146b0e313688 0x12f0ca86421752f0ca86241 []),
(137, .layer 0x23d42170d0d313688 0x0 []),
(133, .layer 0x23d42170d4c313688 0x0 []),
(131, .layer 0x23d42170d61313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [268]) t_c1104_d1057_560_268 = true := by
  simp only [t_c1104_d1057_560_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2bd44431161d13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [265]) t_c1104_d1057_560_265 = true := by
  simp only [t_c1104_d1057_560_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2b946431d44313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [560]) ++ [261]) t_c1104_d1057_560_261 = true := by
  simp only [t_c1104_d1057_560_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_560 : Tree := .layer 0x0 0x19d50c842ea25d950c842cea864217512eca8642167543210ba8976543210951d8c482e6a1d0d58842a8ec62417350e86ac421 [(517, t_c1104_d1057_560_517), (296, t_c1104_d1057_560_296), (292, t_c1104_d1057_560_292), (276, t_c1104_d1057_560_276), (273, t_c1104_d1057_560_273), (268, t_c1104_d1057_560_268), (265, t_c1104_d1057_560_265), (261, t_c1104_d1057_560_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_560_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [560]) t_c1104_d1057_560 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_560_517_ok, t_c1104_d1057_560_296_ok, t_c1104_d1057_560_292_ok, t_c1104_d1057_560_276_ok, t_c1104_d1057_560_273_ok, t_c1104_d1057_560_268_ok, t_c1104_d1057_560_265_ok, t_c1104_d1057_560_261_ok, Bool.and_self]

private def t_c1104_d1057_552_529 : Tree := .layer 0x0 0x854763120b9a873456210c2a3b18905cd439a2b1086151d8c482e6a1cd158842768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(292, .layer 0x2104c2068b8a13682c2d3688 0x44aa3b18905cd3c1a2b10862551d8c482e69e0d15848312a8ec6241734f068ac421112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca8642144aa3b18905cd439a2b10862551d8c482e6a1cd158482eca93042617152e42ac861 [(259, .endScan 0x1d952a6084c2e1ea485590c3314a8ec6241734f068ac42198a54763120b9a783456120cc52a3b18905cd3c1a2b10875c0a106b4c8d36883b2a54c10985c3d490ab2185d952a6084c2e1ea485590c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843314eca86421752f0ca864214104c207054ca36a0c8d3688),
(162, .endScan 0x2a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18904057632522ccd3688),
(148, .endScan 0x1512a8ec6241734f068ac421a8954763120b9a783456210d44aa3b18905cd3c1a2b10844d56a2e04c8d3688),
(146, .endScan 0x1512a8ec6241734f068ac241a8954763120b9a783456120d44aa3b18905cd3c1a2b09068b8a1b41642d3688),
(133, .endScan 0x30a32a66a0c8d3688),
(131, .endScan 0x28b8a13682c2d3688)]),
(261, .layer 0x2104c2060a315acd442d3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2c4351a1c2c2d3688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_529_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [529]) t_c1104_d1057_552_529 = true := by
  simp only [t_c1104_d1057_552_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_292 : Tree := .layer 0x8104c206ca3218e82c2d3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3042617134e42ac8613b2a4c10985c54b90ab1a04eca93042617152e42ac861 [(273, .endScan 0x6885a0ec2585a6d10c28cac384b0b4da21a5190384b6169b44344283b096c2d3688694642e10d85a6d1015094ed06b0b4da202ac21da0b6169b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ea8d3426417134e6824ac1c104c2074a3206e12c2d3688),
(265, .endScan 0x2cb8207612c2d368868a8a0e13585a6d10c2854cd06b0b4da218519533096169b44345451b086c2d3688688507612d85a6d1012e08ed05b0b4da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c207454507612c2d3688),
(162, .endScan 0x55843b512c2d368843b2a5490985bd4c092b1a044b823b512c2d368843b2a5490985bd4c092b21844172c74a2c2d3688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b284642636e82c2d3688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ca320741742d3688),
(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab070a32a66a242d3688),
(140, .endScan 0x432a3d489185bcd4109a3286e40686616c2d3688),
(138, .endScan 0x2ca321b414c2d3688),
(137, .endScan 0x30a32b0ea242d3688),
(131, .endScan 0x3442d076a242d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_292_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [292]) t_c1104_d1057_552_517_292 = true := by
  simp only [t_c1104_d1057_552_517_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_290 : Tree := .layer 0xa104c206d83143680cad3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c10985c54b892b1a04eca93042617152e24ac861 [(273, .endScan 0x162c28c70a6469b44045a8b8e14c8d368808b5176a0991a6d10105caed413234da202ad06330a6569b4434c0a168d4c8d36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ea8d3426417134e6842ac14104c20445a8b8ea0c8d3688),
(265, .endScan 0xb063561853234da2142c26330a6569b442c18ac30b4c8d368809710b5c2991a6d10115c2ed413234da2025c16ba826469b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2044b885aea0c8d3688),
(148, .endScan 0x10ca8f5224616f3504286ca187654a91320b7a984321650c3b2a5489905bd4c2190b286c43616e04c8d3688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893287094657580c2d3688),
(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab06ca3143614c8d3688),
(140, .endScan 0x432a3d489185bcd4109a3286d8321b404cad3688),
(138, .endScan 0x61a556e80c2d3688),
(137, .endScan 0x2c431c28874ad3688),
(131, .endScan 0x34a0e42ea0c8d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_290_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [290]) t_c1104_d1057_552_517_290 = true := by
  simp only [t_c1104_d1057_552_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_276 : Tree := .layer 0xa104c206ca32c461642d3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210b2a3cc09185c4d390a1b285d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ca32c30b0c2d3688),
(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab040574c6e82c2d3688),
(140, .endScan 0x432a3d489185bcd4109a3286e40632616c2d3688),
(138, .endScan 0x28c2ac60d642d3688),
(137, .endScan 0x30a3286ea242d3688),
(131, .endScan 0x45a8b8ea242d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_276_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [276]) t_c1104_d1057_552_517_276 = true := by
  simp only [t_c1104_d1057_552_517_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_274 : Tree := .layer 0xc104c207094652eb012d3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c49942eca93026417152e8624ca1 [(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab070b06566a212d3688),
(140, .endScan 0x432a3d489185bcd4109a32865d421a61612d3688),
(138, .endScan 0x30b06574a212d3688),
(137, .endScan 0x535b8ea242d3688),
(131, .endScan 0x34b0642ea212d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_274_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [274]) t_c1104_d1057_552_517_274 = true := by
  simp only [t_c1104_d1057_552_517_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_273 : Tree := .layer 0x4104c20405749a9d442d3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d51a244c82e269cd049582ea8d1226417134e6842ac1 [(140, .endScan 0x432a3d489185bcd4109a32840574d4ea242d3688),
(138, .endScan 0x5749aea0c2d3688),
(137, .endScan 0x5749a9c2c2d3688),
(131, .endScan 0x2c135581c2c2d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_273_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [273]) t_c1104_d1057_552_517_273 = true := by
  simp only [t_c1104_d1057_552_517_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_268 : Tree := .layer 0x8104c2065c2ac0cc2c2d3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ca8f3024617134e4268ca1 [(138, .endScan 0x25c2ac2614c2d3688),
(137, .endScan 0x5aeb0cc2c2d3688),
(131, .endScan 0x25172c0ea242d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_268_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [268]) t_c1104_d1057_552_517_268 = true := by
  simp only [t_c1104_d1057_552_517_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_266 : Tree := .layer 0xc104c2070b06566b012d3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x30b06566a212d3688),
(131, .endScan 0x34a26546a212d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_266_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [266]) t_c1104_d1057_552_517_266 = true := by
  simp only [t_c1104_d1057_552_517_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_265 : Tree := .layer 0x4104c2040535ba1d442d3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x288355a1c2c2d3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_265_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [265]) t_c1104_d1057_552_517_265 = true := by
  simp only [t_c1104_d1057_552_517_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517_259 : Tree := .layer 0x4104c2064435b81d442d3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_259_ok : valid 1 (((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) ++ [259]) t_c1104_d1057_552_517_259 = true := by
  simp only [t_c1104_d1057_552_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_517 : Tree := .layer 0x0 0xed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(292, t_c1104_d1057_552_517_292), (290, t_c1104_d1057_552_517_290), (276, t_c1104_d1057_552_517_276), (274, t_c1104_d1057_552_517_274), (273, t_c1104_d1057_552_517_273), (268, t_c1104_d1057_552_517_268), (266, t_c1104_d1057_552_517_266), (265, t_c1104_d1057_552_517_265), (259, t_c1104_d1057_552_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_517_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [517]) t_c1104_d1057_552_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_552_517_292_ok, t_c1104_d1057_552_517_290_ok, t_c1104_d1057_552_517_276_ok, t_c1104_d1057_552_517_274_ok, t_c1104_d1057_552_517_273_ok, t_c1104_d1057_552_517_268_ok, t_c1104_d1057_552_517_266_ok, t_c1104_d1057_552_517_265_ok, t_c1104_d1057_552_517_259_ok, Bool.and_self]

private def t_c1104_d1057_552_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c84232a4390985c54b90ab1a04ca90e42617152e42ac861 [(273, .layer 0x2104c2045d4ad04c298d3688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543120c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ea8d1226417134e6824ac1 [(162, .endScan 0x86547a92130b78a912564308a31536a2531a6d1087654a92130b7a981256340c3d4b2a19085d4bc32a18904518a9b4a298d3688),
(148, .endScan 0x10ca8f5224616f1524286ac187654a91320b7a984321650c3b2a5489905bd4c2190b2845c568261698d3688),
(146, .endScan 0xa3157682c31a6d1087654a91320b7a984312650c3b2a5489905bd4c21893284518abb4a218d3688),
(140, .endScan 0x432a3d489185bc54909a2b045d568261498d3688),
(138, .endScan 0x1ae050b06b0c69b4430d4aa251a18d3688),
(137, .endScan 0x518ab36a218d3688),
(133, .endScan 0x2cc0a1a8d298d3688),
(131, .endScan 0x4b8ad46a218d3688)]),
(265, .layer 0x2104c2068c6ac24c298d3688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0x21951ea484c2de2a449590c30f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189045072d34a298d3688),
(148, .endScan 0x86547a91230b78a92143560c3b2a5489905bd4c2190b2868d561261498d3688),
(146, .endScan 0x5c42ba61618d368843b2a5489905bd4c218932868c6a1a61618d3688),
(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab045072ba6a218d3688),
(140, .endScan 0x432a3d489185bc54909a2b068c561261698d3688),
(138, .endScan 0x28395da0b0c69b4405072bb4a218d3688),
(133, .endScan 0x2cc42c28d298d3688),
(131, .endScan 0x45adc46a218d3688)]),
(259, .layer 0x4104c207046ca36b018d3688 0xca930e426170f5242ac861195261c84c2e1ea48558d0232a4c390985c3d490ab218595261c84c2e1ea485590c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x12ca950e426170f5242ac86187654a91320b7a984312650c3b2a5489905bd4c21893287046d1b58218d3688),
(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab07054ca36a218d3688),
(138, .endScan 0x4b2a54390985c3d490ab21868b8ac34a218d3688),
(137, .endScan 0x3046ca36a218d3688)]),
(162, .layer 0x576326a458d3688 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(148, .layer 0x305651b58098d3688 0x32a3cc09185bc5490a1ab05d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x2c43616e0618d3688 0x1d952604c82dea610c49942eca93026416f5308624ca1 [(133, .endScan 0x30a32a7580c8d3688)]),
(145, .layer 0x28b8a1368298d3688 0x1d51a244c82de6a0d049582ea8d1226416f3506842ac1 []),
(140, .layer 0x654696e8098d3688 0xca8f3024616f1524268ac1 []),
(138, .layer 0x2c43606e0658d3688 0x0 [(133, .endScan 0x30a32a74a0c8d3688)]),
(137, .layer 0x2c436068d618d3688 0x0 []),
(133, .layer 0x2ca3218e8298d3688 0x0 []),
(131, .layer 0x2c43606dc0c8d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_292_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [292]) t_c1104_d1057_552_292 = true := by
  simp only [t_c1104_d1057_552_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(259, .layer 0x2104c2060972c2ea442d3688 0xca930e246170f524286ca1195261c48c2e1ea4850d9426549871230b87a92143650c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x875469a1320b79a83412560c3aa34d09905bcd41a10ab060972c2e22c2d3688),
(138, .endScan 0x532a4c389185c3d490a1b2860972c3522c2d3688),
(137, .endScan 0x20972c2ea0c2d3688)]),
(146, .layer 0x2c586168d0c2d3688 0x4bc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(145, .layer 0x30d6282dc0c2d3688 0x1d51a244c82de6a0d049582ea8d1226416f3506842ac1 []),
(140, .layer 0x3056c1b4a0c2d3688 0xca8f3024616f1524268ca1 []),
(138, .layer 0x261aaa2e10c2d3688 0x0 [(133, .endScan 0x4b829b52252d3688)]),
(137, .layer 0x4172d2eb012d3688 0x0 []),
(133, .layer 0x34d4212d18c2d3688 0x0 []),
(131, .layer 0x209aaa36b012d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [276]) t_c1104_d1057_552_276 = true := by
  simp only [t_c1104_d1057_552_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842a8cf026417134e6842ac1 [(140, .layer 0x20a32d66b012d3688 0x0 [(131, .endScan 0x4b32d46a212d3688)]),
(137, .layer 0x288315a5d442d3688 0x0 []),
(133, .layer 0x20a315acd442d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [273]) t_c1104_d1057_552_273 = true := by
  simp only [t_c1104_d1057_552_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x2104c2044b32d463442d3688 0xca930e246170f524268ca132a4c389185c3d4909a32861e5950c842ea5e1950c8430f2ca86421752f0ca862418796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x4b32d4622c2d3688)]),
(138, .layer 0x2dc22c2614c2d3688 0x12f0ca86421752f0ca86241 []),
(137, .layer 0x285a682dc0c2d3688 0x0 []),
(133, .layer 0x2c58612dc0c2d3688 0x0 []),
(131, .layer 0x30565836b012d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [268]) t_c1104_d1057_552_268 = true := by
  simp only [t_c1104_d1057_552_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x20435b8cd442d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [265]) t_c1104_d1057_552_265 = true := by
  simp only [t_c1104_d1057_552_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x24435b81d442d3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [552]) ++ [261]) t_c1104_d1057_552_261 = true := by
  simp only [t_c1104_d1057_552_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_552 : Tree := .layer 0x0 0x33aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba89765432108a8ec62417350e68ac421 [(529, t_c1104_d1057_552_529), (517, t_c1104_d1057_552_517), (292, t_c1104_d1057_552_292), (276, t_c1104_d1057_552_276), (273, t_c1104_d1057_552_273), (268, t_c1104_d1057_552_268), (265, t_c1104_d1057_552_265), (261, t_c1104_d1057_552_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_552_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [552]) t_c1104_d1057_552 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_552_529_ok, t_c1104_d1057_552_517_ok, t_c1104_d1057_552_292_ok, t_c1104_d1057_552_276_ok, t_c1104_d1057_552_273_ok, t_c1104_d1057_552_268_ok, t_c1104_d1057_552_265_ok, t_c1104_d1057_552_261_ok, Bool.and_self]

private def t_c1104_d1057_548_529 : Tree := .layer 0x0 0x3b42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543120bb42a19085d44bb2a19085da150c842ea25d950c842ac8f026417350e6824ca1 [(290, .layer 0x2104c2045631536945313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217546982130b89a712564309d9526084c2e2a5c4958d02ed30a864217512eca86241 [(265, .endScan 0x19ad4434694c4da202b18a9b0b2989b44066a89ae0653136880ac6536a0ca626d10158c56d4494c4da2033426370b2989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2045631536a25313688),
(148, .endScan 0x10ea8d5224616f3504286ac187654a91320b7a984321650c3b2a5489905bd4c2190b28446b0c7512d313688),
(146, .endScan 0xa90ed5224616f3142486ac187654a91320b7a984312650c3b2a5489905bd4c2189328456315b4a25313688),
(140, .endScan 0x43aa35489185bcd4109a2b0456329b4a0d313688),
(138, .endScan 0x3b2a45489185bc54891a2b0456b0d26a0d313688),
(137, .endScan 0x5631536a25313688),
(133, .endScan 0x563153682d313688),
(131, .endScan 0x46ae18ea25313688)]),
(276, .layer 0x210582070b8a13462d313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210baa34c09185c4d390a1ab05d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0xa90ed5224616f3142486ac187654a91320b7a984312650c3b2a5489905bd4c218932870ab6063165313688),
(140, .endScan 0x43aa35489185bcd4109a2b070b909a314d313688),
(138, .endScan 0x3b2a45489185bc54891a32870b8a123175313688),
(137, .endScan 0x30b8a13415d313688),
(133, .endScan 0x5c86b0c635313688),
(131, .endScan 0x30b8a13462d313688)]),
(274, .layer 0x410582045cb0d4c744313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109d952604c82e2a5d0c49942eca93026417152e8624ca1 [(261, .endScan 0x2951da6048c2e269c490d5822e586a6076189b442951da6048c2e269c490d5834a8ed3024617134e2486ac198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582045cb0d4c62c313688),
(140, .endScan 0x43aa35489185bcd4109a2b06e032d63a0c313688),
(138, .endScan 0x3b2a45489185bc54891a32845cb0d63a0c313688),
(137, .endScan 0x5cb0d4ca1c313688),
(133, .endScan 0x34b8143072d313688),
(131, .endScan 0x28cb5c0c62c313688)]),
(268, .layer 0x210582070baa134629313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ea8d3024617134e4268ac1 [(138, .endScan 0x3b2a45489185bc54891a32846a32d63a21313688),
(137, .endScan 0x30baa134159313688),
(133, .endScan 0x34b82170729313688),
(131, .endScan 0x341aaa35621313688)]),
(266, .layer 0x210582070ba942462e313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1d952a6048c2e1ea448d194385c0a16676189b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c207578142c1ac313688),
(137, .endScan 0x30ba942415e313688),
(133, .endScan 0x2cd8143072d313688),
(131, .endScan 0x340aed45621313688)]),
(265, .layer 0x210582070ba942682b313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x34b8142e12b313688),
(131, .endScan 0x340aed41a23313688)]),
(261, .layer 0x210582074b8142e0e5313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x34a86c290e5313688)]),
(259, .layer 0x4105820740aed41ac4313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_529_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [529]) t_c1104_d1057_548_529 = true := by
  simp only [t_c1104_d1057_548_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_521 : Tree := .layer 0x0 0x1da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(290, .layer 0x2104c204560e5a6945313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217546982130b89a71256430bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(148, .endScan 0x87546a91230b79a82143560c3b2a5489905bd4c2190b28457829a6a0d313688),
(146, .endScan 0x54876a91230b798a1243560c3b2a5489905bd4c2189328446aec2e10d313688),
(145, .endScan 0x865479a1320b79a83412650c32a3cd09905bcd41a10b284560e5a6a25313688),
(140, .endScan 0x43aa35489185bcd4109a2b0446b03b512d313688),
(138, .endScan 0x42a3b5489185bcd4091a2b04560e5b4a25313688),
(133, .endScan 0x560e5a682d313688),
(131, .endScan 0x474e586a25313688)]),
(276, .layer 0x4104420760aca0d831713688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d51a6048c2e269c850d582eca93026417152e8642ca1 [(146, .endScan 0x54876a91230b798a1243560c3b2a5489905bd4c2189328740a8bb5061713688),
(145, .endScan 0x865479a1320b79a83412650c32a3cd09905bcd41a10b28741aaa35061713688),
(140, .endScan 0x43aa35489185bcd4109a2b0760a506c1a9713688),
(138, .endScan 0x42a3b5489185bcd4091a2b0760aca2c189713688),
(133, .endScan 0x36a8510c1a9713688),
(131, .endScan 0x360aca0d831713688)]),
(274, .layer 0x4104c206c686c28d61313688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x2951da6048c2e269c490d5834a8ed3024617134e2486ac1a5476981230b89a71243560ea10da98298e26d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075086d4ca0c713688),
(145, .endScan 0x865479a1320b79a83412650c32a3cd09905bcd41a10b28686b5836161313688),
(140, .endScan 0x43aa35489185bcd4109a2b045caca3404e713688),
(138, .endScan 0x42a3b5489185bcd4091a2b06c686c06b29313688),
(133, .endScan 0x36aa8a24189713688),
(131, .endScan 0x2c686c28d61313688)]),
(273, .layer 0x2104c206874e434c2c313688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085951e244c82e269cd049942ca8f1226417134e6842ca1 [(140, .endScan 0x43aa35489185bcd4109a2b045cacb8604c713688),
(138, .endScan 0x42a3b5489185bcd4091a2b06874e436164313688),
(133, .endScan 0xcb5d4ca0c713688),
(131, .endScan 0x2874e434c2c313688)]),
(268, .layer 0x410542045cacb86809713688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ea8d3024617134e4268ac1 [(138, .endScan 0x42a3b5489185bcd4091a2b046aa8c66161713688),
(133, .endScan 0x28c851a6869713688),
(131, .endScan 0x5cacb86809713688)]),
(266, .layer 0x2104c206874e43682c313688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842a8ed3024617134e2468ac1 [(133, .endScan 0x36aa8a0c18c713688),
(131, .endScan 0x2874e43682c313688)]),
(261, .layer 0x410542076aa8a0c831713688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x34ba840ea21713688)]),
(259, .layer 0x2104c206c60e435c2c313688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_521_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [521]) t_c1104_d1057_548_521 = true := by
  simp only [t_c1104_d1057_548_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_515 : Tree := .layer 0x0 0x1521d884c2e629c85590c22a43b10985cc5390ab1a04548762130b98a72156430aa43b10985cc5390ab2185da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(274, .layer 0x410582045cb1d44ac4313688 0x8549762130b97a8215643090a92ec426172f5042ac68144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210aa4c3b10985cc5390ab2185d952604c82e2a5d0c49942eca93026417152e8624ca1 [(145, .endScan 0x768549a1320b7a893412650c3b2a4d09905bd4c1a10b2845cb1d4462c313688),
(138, .endScan 0x42a54bb10985cbd410ab1a0766294289ac313688),
(137, .endScan 0x5cb1d44a1c313688)]),
(273, .layer 0x41058206e0b1985ac4313688 0x42a4bb10985cbd410ab21848549762130b97a82156340c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca91226417152e6842ca1 [(266, .endScan 0xa6754891320b8a973412650d33aa4489905c54b9a09328699d52244c82e2a5cd049943314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c206c788580d6c313688),
(138, .endScan 0x42a54bb10985cbd410ab1a046ab11ad624313688),
(137, .endScan 0x2e0b1985a1c313688)]),
(266, .layer 0x410582046ab11ad8c4313688 0x21525d884c2e5ea085590c28976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842a930ec42617314e42ac681 [(137, .endScan 0x6ab11ad81c313688)]),
(265, .layer 0x41058206e0b1985b03313688 0x10a92ec426172f5042ac8618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_515_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [515]) t_c1104_d1057_548_515 = true := by
  simp only [t_c1104_d1057_548_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_290 : Tree := .layer 0x0 0x433aa19085d44bb2a18904867543210ba897654312090cea864217512eca862413c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430cea864217512eca86241867543210ba8976543120c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241 [(148, .layer 0x57829a6341b13688 0x3aa34c09185bcd410a1ab05d952604c82dea610c85942eca93026416f5308642ca1 []),
(145, .layer 0x6aec64a46b13688 0x2619d50c842ea25d950c482eca91226416f5306842ca1 []),
(140, .layer 0x7aa9a6a09b13688 0xea8d3024616f3504268ac1 []),
(137, .layer 0x6aec64c45b13688 0x0 []),
(133, .layer 0x462e58e941b13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_290_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [290]) t_c1104_d1057_548_290 = true := by
  simp only [t_c1104_d1057_548_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210aa34389185c4d390a1ab059521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(146, .layer 0x340a8bb560c313688 0x2a3b4c09185bcc50921ab05d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x341aaa3560c313688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x306b512cc0d313688 0xea8d3024616f3504268ac1 []),
(138, .layer 0x4ca8bb5621313688 0xa8ed3024616f3142468ac1 []),
(137, .layer 0x306aea2580e313688 0x0 []),
(133, .layer 0x3568616418d313688 0x0 []),
(131, .layer 0x306aea25981313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_276_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [276]) t_c1104_d1057_548_276 = true := by
  simp only [t_c1104_d1057_548_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba978654321099521c4c82e2a5d0c49942ca90e26417152e8624ca1 [(261, .layer 0x410582075086d4cac1913688 0x12a8d0e24617134e2486ac14aa34389185c4d38921ab06551a1c48c2e269c490d5828796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2875086d4c629913688),
(137, .endScan 0x35086d4ca19913688)]),
(145, .layer 0x2d6b0c20c6c313688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x5caca34609d13688 0xea8d3024616f3504268ac1 []),
(138, .layer 0x2c686c2e065313688 0xa8ed3024616f3142468ac1 []),
(137, .layer 0x2c686c28d61313688 0x0 []),
(133, .layer 0x28d854258f1313688 0x0 []),
(131, .layer 0x2c686c2dc0c313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_274_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [274]) t_c1104_d1057_548_274 = true := by
  simp only [t_c1104_d1057_548_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085951e04c82e2a5cd049942ca8f026417152e6842ca1 [(140, .layer 0x5cacb86609913688 0xea8d3024616f3504268ac1 []),
(138, .layer 0x286b5c24c29313688 0x0 [(133, .endScan 0xcb5d4d60c913688)]),
(137, .layer 0x28771426c2c313688 0x0 []),
(133, .layer 0xcb5d4cac1913688 0x0 []),
(131, .layer 0x28771426d05313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_273_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [273]) t_c1104_d1057_548_273 = true := by
  simp only [t_c1104_d1057_548_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842a8d0e24617134e4268ac1 [(138, .layer 0x6aa8c6662c313688 0xa8ed3024616f3142468ac1 []),
(137, .layer 0x5cacb8680b313688 0x0 []),
(133, .layer 0x28c851a68cd313688 0x0 []),
(131, .layer 0x5cacb868c1313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_268_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [268]) t_c1104_d1057_548_268 = true := by
  simp only [t_c1104_d1057_548_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xc10542045da854ccc1913688 0x12a8d0e24617134e2468ac19546871230b89a71234560c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(137, .layer 0x2c686c08d61b13688 0x0 []),
(133, .layer 0x2cd854308e9313688 0x0 []),
(131, .layer 0x2c686c0dc0cb13688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_266_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [266]) t_c1104_d1057_548_266 = true := by
  simp only [t_c1104_d1057_548_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x2cd85431129713688 0x0 []),
(131, .layer 0x2c686c0d1ac313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_265_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [265]) t_c1104_d1057_548_265 = true := by
  simp only [t_c1104_d1057_548_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x34ba840ea1c313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_261_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [261]) t_c1104_d1057_548_261 = true := by
  simp only [t_c1104_d1057_548_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_259_ok : valid 2 ((((base ++ [1104]) ++ [1057]) ++ [548]) ++ [259]) t_c1104_d1057_548_259 = true := by
  simp only [t_c1104_d1057_548_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_548 : Tree := .layer 0x0 0x33aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543120b3aa19085d44bb2a190859d50c842ea25d950c8422a3b10985cd4390ab1a04a8ec42617350e42ac861 [(529, t_c1104_d1057_548_529), (521, t_c1104_d1057_548_521), (515, t_c1104_d1057_548_515), (290, t_c1104_d1057_548_290), (276, t_c1104_d1057_548_276), (274, t_c1104_d1057_548_274), (273, t_c1104_d1057_548_273), (268, t_c1104_d1057_548_268), (266, t_c1104_d1057_548_266), (265, t_c1104_d1057_548_265), (261, t_c1104_d1057_548_261), (259, t_c1104_d1057_548_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_548_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [548]) t_c1104_d1057_548 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_548_529_ok, t_c1104_d1057_548_521_ok, t_c1104_d1057_548_515_ok, t_c1104_d1057_548_290_ok, t_c1104_d1057_548_276_ok, t_c1104_d1057_548_274_ok, t_c1104_d1057_548_273_ok, t_c1104_d1057_548_268_ok, t_c1104_d1057_548_266_ok, t_c1104_d1057_548_265_ok, t_c1104_d1057_548_261_ok, t_c1104_d1057_548_259_ok, Bool.and_self]

private def t_c1104_d1057_532 : Tree := .layer 0x0 0x33aa19085d44bb2a189059d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c482cea864217512eca8642167543210ba8976543210951d84c82e6a1d0c85942a8ec26417350e8642ca1 [(515, .layer 0x0 0x2151d848c2e6a1c850d942854761230b9a872143650c2a3b09185cd4390a1b2850a8ec24617350e4286ca1768543210ba8976543120bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 [(273, .layer 0x2104c206072e585c45853688 0x4c2a3b09185cd4390a1b28530a8ec24617350e4286ca19854761230b9a872143650c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952244c82e2a5cd049942eca91226417152e6842ca1 [(137, .endScan 0x2072e585c0d853688)]),
(265, .layer 0x2104c206072e585d41853688 0x130a8ec24617350e4286ca18976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]),
(274, .layer 0x0 0x10cea864217512eca86241219d50c842ea25d950c4823c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241 [(145, .layer 0xda554c635853688 0x2619d50c842ea25d950c482eca91226416f5306842ca1 []),
(140, .layer 0x56b6a25c0c853688 0xea8d3024616f3504268ca1 []),
(137, .layer 0x2dda040c173853688 0x0 []),
(133, .layer 0x308aec2d0cc853688 0x0 [])]),
(273, .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085951e04c82e2a5cd049942ca8f026417152e6842ca1 [(140, .layer 0xdaa9ad60c853688 0xea8d3024616f3504268ca1 []),
(138, .layer 0x28da543560c853688 0xea8d3024616f3502468ca1 []),
(137, .layer 0x340aed05a0b853688 0x0 []),
(133, .layer 0x350a6d440cd853688 0x0 []),
(131, .layer 0x340aed05ac1853688 0x0 [])]),
(268, .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842a8d0e24617134e4268ca1 [(138, .layer 0x20cad1b5621853688 0xea8d3024616f3502468ca1 []),
(137, .layer 0x306ae82d80e853688 0x0 []),
(133, .layer 0x35686b0418d853688 0x0 []),
(131, .layer 0x306ae82d981853688 0x0 [])]),
(266, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842a8d0e24617134e2468ca1 [(137, .layer 0x30946566b03253688 0x0 []),
(133, .layer 0x260b51750cc853688 0x0 []),
(131, .layer 0x34166546ac4253688 0x0 [])]),
(265, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x308aec25a0c653688 0x0 []),
(131, .layer 0x340aed05b01653688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x308aec25a19853688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_532_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [532]) t_c1104_d1057_532 = true := by
  simp only [t_c1104_d1057_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_529 : Tree := .layer 0x0 0x67543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842a8ce26417350e6842ca1 [(268, .layer 0x0 0x3c32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x21058204692e5a8ac4253688 0xca930e246170f524268ca132a4c389185c3d4909a32861e5950c842ea5e1950c4830f2ca86421752f0ca864218796543210ba9786543120c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x692e5a8a1c253688)]),
(138, .layer 0x662c5acb84253688 0x12f0ca86421752f0ca86241 []),
(137, .layer 0x2602e5acb03253688 0x0 []),
(133, .layer 0x2602e5acac4253688 0x0 []),
(131, .layer 0x340a5d41ac4c53688 0x0 [])]),
(265, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x30885dac344653688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x34a85da021d853688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_529_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [529]) t_c1104_d1057_529 = true := by
  simp only [t_c1104_d1057_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_524 : Tree := .layer 0x0 0x67543210ba8976543210b3aa19085d44bb2a189059d50c842ea25d950c842cea864217512eca8624167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543120b3aa19085d44bb2a190859d50c842ea25d950c842 [(515, .layer 0x0 0x2151d848c2e6a1c84d19430a8ec24617350e4268ca1854761230b9a872134650bb42a19085d44bb2a19085da150c842ea25d950c482ed0a864217512eca86421768543210ba8976543120bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a18905da150c842ea25d950c842ed0a864217512eca86421 []),
(266, .layer 0x0 0x433aa19085d44bb2a18904786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430cea864217512eca86241 [(137, .layer 0x36a2540c1ab853688 0x0 []),
(133, .layer 0x25da8430acc853688 0x0 [])]),
(265, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x359a842614c653688 0x0 []),
(131, .layer 0x341a5546b01653688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x30985566a19853688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_524_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [524]) t_c1104_d1057_524 = true := by
  simp only [t_c1104_d1057_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_521 : Tree := .layer 0x0 0xcea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca86421 [(261, .layer 0x0 0xf0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x24c86ba91442d3688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_521_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [521]) t_c1104_d1057_521 = true := by
  simp only [t_c1104_d1057_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057_517 : Tree := .layer 0x0 0x19d50c842ea25d950c842cea864217512eca8624167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c482cea864217512eca8642167543210ba8976543120b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a189059d50c842ea25d950c842cea864217512eca86421 [(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_517_ok : valid 3 (((base ++ [1104]) ++ [1057]) ++ [517]) t_c1104_d1057_517 = true := by
  simp only [t_c1104_d1057_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1057 : Tree := .layer 0x0 0xac862417530e86ca421 [(584, t_c1104_d1057_584), (580, t_c1104_d1057_580), (577, t_c1104_d1057_577), (560, t_c1104_d1057_560), (552, t_c1104_d1057_552), (548, t_c1104_d1057_548), (532, t_c1104_d1057_532), (529, t_c1104_d1057_529), (524, t_c1104_d1057_524), (521, t_c1104_d1057_521), (517, t_c1104_d1057_517)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1057_ok : valid 4 ((base ++ [1104]) ++ [1057]) t_c1104_d1057 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1057_584_ok, t_c1104_d1057_580_ok, t_c1104_d1057_577_ok, t_c1104_d1057_560_ok, t_c1104_d1057_552_ok, t_c1104_d1057_548_ok, t_c1104_d1057_532_ok, t_c1104_d1057_529_ok, t_c1104_d1057_524_ok, t_c1104_d1057_521_ok, t_c1104_d1057_517_ok, Bool.and_self]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1104 :
    ∃ ds w, frontier (base ++ [1104]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d = 1057) → ∃ t, valid 4 ((base ++ [1104]) ++ [d]) t = true := by
  refine ⟨[1064, 1060, 1057, 1029, 584, 580, 577, 552, 548, 545, 517], 0xa862417530e86ca421543120ba9874365210aa18905d4c3a1b2908550c482ea61d0d94842150c482ea61d0d948420a862417530e86ca421543120ba98743652108, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact ⟨_, t_c1104_d1057_ok⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1089 :
    ∃ ds w, frontier (base ++ [1089]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d = 1057) → ∃ t, valid 4 ((base ++ [1089]) ++ [d]) t = true := by
  refine ⟨[545, 529], 0x2a11885d4c3b290a1848a62417350e86ca4212299085cd43ab21908514c842e6a1d590c8428a64217350eca86421453210b9a876543210a298905d4c3a1b2908514c842ea61d590c8428a64217530eac86421, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · omega
  · omega

private theorem all_children : ∀ c ∈ [1104, 1089],
    ∃ ds w, frontier (base ++ [c]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d = 1057) → ∃ t, valid 4 ((base ++ [c]) ++ [d]) t = true := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact child_1104
  · exact child_1089

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x108c42ea61d94850c2862417530e86ca42143120ba9874365210908c42ea61d94850c2 = some (0, [1104, 1089]) :=
  by decide +kernel

private theorem finish : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro tail hs hm ⟨⟨hout, h2, hne⟩, hcond⟩
  obtain ⟨ts, heq, ht⟩ := prefix_data hs hm hout h2
  have hs' : Shape (base ++ ts) := heq ▸ hs
  have hm' : Maximal (base ++ ts) := heq ▸ hm
  have hlo := Shape.lo hs'
  have hhi := Shape.hi hs'
  simp only [base, List.length_append, List.length_cons, List.length_nil] at hlo hhi
  rcases ts with _ | ⟨c, _ | ⟨d, ds⟩⟩ <;> try simp at hlo
  have hne' : d ≠ 1060 := by
    have hget : ([3968,2144] ++ tail).getD 5 0 = tail.getD 3 0 := rfl
    rw [← hget, heq] at hne
    exact hne
  have hcond' : d = 1057 := by
    have hget : ([3968,2144] ++ tail).getD 5 0 = tail.getD 3 0 := rfl
    rw [← hget, heq] at hcond
    exact hcond
  have hcq : c ∈ candidates base :=
    candidate_mem hs' hm' rfl (List.Subset.refl _) (ht c (by simp)) (by decide)
  have hcr := frontier_mem hcq hm' top_frontier
  obtain ⟨ds', w, hf, hc⟩ := all_children c hcr
  have e₁ : base ++ c :: d :: ds = (base ++ [c]) ++ d :: ds := by simp
  have hs₁ : Shape ((base ++ [c]) ++ d :: ds) := e₁ ▸ hs'
  have hm₁ : Maximal ((base ++ [c]) ++ d :: ds) := e₁ ▸ hm'
  have hdq : d ∈ candidates (base ++ [c]) :=
    candidate_mem hs₁ hm₁ rfl (fun x hx => List.mem_append_left _ hx) (ht d (by simp))
      (by simpa using (ht c (by simp)).2.2)
  have hdr := frontier_mem hdq hm₁ hf
  obtain ⟨t, hv⟩ := hc d hdr hne' hcond'
  have e₂ : (base ++ [c]) ++ d :: ds = ((base ++ [c]) ++ [d]) ++ ds := by simp
  have hs₂ : Shape (((base ++ [c]) ++ [d]) ++ ds) := e₂ ▸ hs₁
  have hm₂ : Maximal (((base ++ [c]) ++ [d]) ++ ds) := e₂ ▸ hm₁
  have hcert := valid_sound hs₂ hm₂ rfl
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht d (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968,2144] ++ tail).tail
  rw [heq, e₁, e₂]
  exact hcert

end E19InsideH2_2

open E19InsideH2_2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := finish
