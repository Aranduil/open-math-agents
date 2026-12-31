import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH2_1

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

private def t_c1104_d1064_1029_584_560 : Tree := .layer 0x18841104c105020459a223306eaa3688 0x12f0c8a64217530eac684219786453210ba9875634210cbc32299085d4c3ab1a10865e1950c482ea61d0d948432f0ca862417530e86ca4219786543120ba9874365210cbc32299085d4c3ab1a10865e1914c842ea61d58d08432f0c8a64217530eac684219873216540ab98764532018 [(515, .endScan 0x2a5e1914c842ea61d58d084352f0c8a64217530eac68421a9786453210ba9875634210d4bc32a18905d4c3a1b2908699165e0c842e6a1d590c48352f0ca862417530e86ca421a9786453210ba9875634210d4bc32299085d4c3ab1a1086a5e1914c842ea61d58d0843530e642ca815730ec8a6403a6549873210b9a876534120a082c1020ed60883475b1b44088441044105820503b58220ceb63688),
(324, .endScan 0x210aecc88b5b1b442a61cc859502ae61d914c806a8d4205c335d1b4428ca082b256ba368854c3990b2a055cc3b229900ea61cc859502ae61d914c807530e642ca815730ec8a64031085762235ad8da20211766444b5b1b4406c294c88a6b6368854c3990b2a055cc3b229900c1ca80e1d16b6368810824102210aecc88b5b1b442a61cc859502ae61d914c806820a840aa3508170cd746d10a9873216540ab9876453201d4c3990b2a055cc3b229900c84120811085762235ad8da21420a040d18429d194d4c6d10210482044215d99116b63688),
(322, .endScan 0xca810c6355a98da2128c210ae6b531b4422a2840b876ba36884d43b2298905d4bc1a2b108669e0c499502ae5e118d48079500c6358b531b44269e1950c482ea5e10d9484328c21c456b551b4430a480e6aa6aa36884d3c32299085d4bc2b1a10872a042c6b16a636884d43b2a19085d4bc32a1908684140819461085735a98da21350ec8a62417530e68ac4219a783126540ab9874635201cd3c32a18905d4c3a1b29086041508116614c2335aa8da2134f0c8a64217530eac68421c10482072a04318d56a63688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c105020459a223306eaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_560_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [560]) t_c1104_d1064_1029_584_560 = true := by
  simp only [t_c1104_d1064_1029_584_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_548 : Tree := .layer 0x30845104810482044c16a758c2a63688 0x4c3989322855cc39aa3100e61cc499142ae61cd51880730e624c8a15730e6a8c4039873126450ab9873546201930e624c8a15730e6a8c4030261cc499142ae61cd518806 [(530, .endScan 0x28412081da840ca1e8a98da214209040ed4206519c54c6d1041050206cc30583a62a6368820822103b094211e255b1b4410414081130d4acc58a98da214209040ec103287ac54c6d10a10482076a10303d62a636884084a10205d8c782b1531b4410414081836053c2d8a98da214209040ed420687a454c6d10a10482076a01943ca2a636882082810370c0ac1d91531b4430844104a10482076a103287a2a63688),
(515, .endScan 0x2a61cc499142ae61cd518807530e624c8a15730e6a8c403a9873126450ab9873546201d4c3989322855cc39aa3100e84220811a0588b9d8a98da2142110408c15c46ae454c6d10a9873126450ab9873546201d084410204cb1ce8b1531b442841208183218e6458ad8da2142110410d00d4dcd454c6d10a10882046829c356a2a6368850824103a840ed4391531b4408886108a10882046815c46ae2a63688),
(324, .endScan 0x180d4eb1a8a98da20305a9d6071531b44060b5d63062a636880dac03168c56c6d10b82c0e0ec8a98da2170c0ac1d91531b443040ed43962a636880c16a7462c54c6d10170c738158a98da203218e705b1531b4430c2c2e8ca2a636880bb102e71454c6d10a109020860353ac6a2a6368840824102305a9d6071531b4420412081182d758c18a98da2142120408c358466ac54c6d108104820460b1d63162a6368840824102305a9d18b1531b4420415081170c738158a98da2102090408c8639c16c54c6d108104820460b53ac622a63688),
(322, .endScan 0x2cc30384752a63688598607095a54c6d10b30c308e94a98da21350e624c8a1572f06a8c403130d4eac44a98da202618eb18a9531b442c181c23b92a636886d408607aa54c6d1002e863c15ca98da210618e705a9531b442cc30223b92a636884d43b2a19085d4bc32a190860412081b30c0e12b4a98da21350e624c8a15730e6a8c403810482044c353ab112a636884082410360c0e11dc9531b4428412081da810c0f54a98da210209040c18639c16a54c6d1081048206cc30384752a63688),
(321, .endScan 0x2cc30870752a636884d43989322855cbc1aa3100f4230b43852ba36884d43989322855cbc1aa3100c4c35873152a636880986a7562254c6d10b0610e0ee4a98da21b508421eb1531b4400bb42f0562a636884190c5c16e54c6d109a876543210ba9786543210cd43b2a19085d4bc32a190850411081d08c2d0e14ae8da21350e624c8a15730e6a8c403410502044c353ab112a636882082810360c21c1dc9531b442042508102ed0bc158a98da210209040c190c5c16e54c6d1041050206cc30870752a63688),
(304, .endScan 0x83218e705aa98da21530e624c8a15730e6a8c403a9873126450ab9873546201d4c3989322855cc39aa3100ea61cc499142ae61cd51880706c0a78595531b4406831ce046ab6368854c3989322855cc39aa3100c6308c235aab636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10442041d8431e0aab6368854c3989322855cc39aa3100ea61cc499142ae61cd5188070f52642c8a15712ea6c8403810482060c8639c16aa63688),
(290, .endScan 0xbb431e0aaa636884d43989322855cbc1aa3100e6a1cc499142ae5e0d518807350e624c8a1572f06a8c40302ed0c616aa98da2005d8c78295531b4400d31ce852aa63688017686609d54c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a873126450ab9873546201cd43989322855cc39aa3100e041508112e18e614aa98da21421204081a639d0a554c6d10810942040bb431e0aaa63688),
(276, .endScan 0x806a758d654c6d10a9873126450ab9873546201d4c3989322855cc39aa3100ea61cc499142ae61cd518807530e624c8a15730e6a8c403b060560ecca98da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d0848104201a9d6359531b442a61cc499142ae61cd518807530e624c8a15730e6a8c4038104820440b53ac632a63688),
(274, .endScan 0x2cc302b0762a636884d43989322855cbc1aa3100e6a1cc499142ae5e0d518807350e624c8a1572f06a8c403130d4acc58a98da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1cc499142ae61cd518807350e624c8a15730e6a8c40341050206cc302b0762a63688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10902084c06a758d2a63688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_548_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [548]) t_c1104_d1064_1029_584_548 = true := by
  simp only [t_c1104_d1064_1029_584_548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_546 : Tree := .layer 0x3084510421050207610ca052f2aa3688 0x112ec8a62417530e68ac421 [(529, .endScan 0x28416081d05d8115c2aa8da21512e642ca815730ec8a6403810542076b00b03c4aaa368810828103b092815e25551b442a25cc859502ae61d914c807512e642ca815730ec8a6403810582070b36060acaaa36884082a102261a94f0b1531b442041108183107662d8aa8da21512e642ca815730ec8a640321050206e108c33b0aaa36885082c10385d8115c85551b4418841104810582070b3606314aaa3688),
(324, .endScan 0x5d06060cea54c6d10170d0cd434a98da21a902415e39551b442e130c23252b636880b8686662a54c6d10170c66ac44a98da2028d0cd58c9531b4406a263a3152a63688098639d12a54c6d10108393c25cad8da2144c31c1d89531b4405c0e1a3b12a636884082410374181833a9531b4428412081170d0cd434a98da214208840ea4090578e5546d10a10482045c34333152a63688508241022e18cd5889531b44284120811a898e8c54a98da210f34c8a64217512eac68421a10482045c34335612a63688),
(322, .endScan 0x1853a8c2331551b4430b31198a62aa36886d6008578c54c6d10d84a052f18aa8da2015c0e19d91531b4436a080e6a62aa36880541c3477454c6d10c2cc0aa338a98da203418a770b1531b4410c46ce0362b6368851a118665456c6d109a876543210ba9786543210e082810385988cc531551b4408414081d84a052f18aa8da20420a040dc2118674c5546d10810842046a311a3a62aa3688508281038598154671531b44284140811a0c53b858a98da214209040a188d9c06c56c6d10810882042b81c34762a63688),
(321, .endScan 0x36b04045792a636886d60808b9a54c6d10da9020af18aa8da2170930c19295b1b4436b04043d52a636880970c7462a54c6d10da8808af44a98da2026a34398a9531b44029862e8972a63688610839e12a56c6d109a876543210ba9786543210cd43b2a19085d4bc32a190868411081da9020af18aa8da21420a040dc24c3064a56c6d10810542044b863a3152a6368850828103b510115e89531b44284120810a618ba25ca98da214208840e10839e12a56c6d10a10502076b04045792a63688),
(304, .endScan 0x30841c9e12ab636884076803d4d5546d109881b08e9aaa8da2034c4419d35551b4420c41d98b2aaa36886108c9e10d56c6d10c083a3c2caaa8da218420e584755b1b4421031c23baaaa36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482050c60d9c06ab6368843d4990b22855c4ba9b2100e04110819881b08e9aaa8da210f52ca862417512e86ca421a10442070841c9e12ab63688),
(292, .endScan 0x14c31ce895531b44003a619ca6aaa36886c4090578d5546d101a4c06ac9aaa8da2014c31cc4b5531b44009b14f096aa63688058639d12554c6d100a618ea23aa98da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84342090408530c73a2554c6d108108420803a619ca6aaa368850822103b102415e35551b4420415081130d4a784aa98da214209040853039d13554c6d10a1048204298639d12aa63688),
(289, .endScan 0x2a13606615aa63688616684614b5546d100b51368c1aa98da2006b30d1935551b442a136060b9aa63688642607112b56c6d10a86c0cc2c6a98da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482042d44da306aa636884084a10406b30d1935551b4430412081c84c0e2256ad8da210209040d43606616354c6d1081048206a13606615aa63688),
(276, .endScan 0x6c0ca052f45546d1002e9867292aa8da21b502415e25551b443612814bc62aa36886c0ca0578c5546d10d818052f58aa8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba978654321090828103b032814bd1551b4420416081c2ec446298aa8da21020a840ed40b0178c5546d102105020760650297a2aa3688),
(274, .endScan 0xd85300b1e2aa8da21859a0cc525551b4436a4082bc62aa36886c2c02c7895546d10d85300af42aa8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860421082029d06729caa8da20420a040ec2402978d5546d10a1044207614c02c78aaa3688),
(273, .endScan 0x3610ca0578aaa3688014e98674c5546d10da90240f1aaa8da21b092815e25551b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860411081d291820e98ae8da214208840ec2c20578c5546d1021050207610ca0578aaa3688),
(268, .endScan 0x6c24a052f15546d10d84940a732aa8da21b5024741c5551b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a040d1a4c302e95546d1021050207612502978aaa3688),
(266, .endScan 0xda902415e2aa8da21b520482e65551b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10442076a4090578aaa3688),
(265, .endScan 0x30b3423314aaa36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421c10502070b3423314aaa3688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642121050207610ca052f2aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_546_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [546]) t_c1104_d1064_1029_584_546 = true := by
  simp only [t_c1104_d1064_1029_584_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_515 : Tree := .layer 0x8886108810942080d4c586b19aa3688 0x130ec8a62417530e68ac4219876453120ba9873456210cc3b2298905d4c39a2b108661d914c482ea61cd15884330ec8a62417530e68ac4219876453120ba9873456210cc3989322855cc39aa3100c4c3990b2a055cc3b229900c [(324, .endScan 0x1530e642ca815730ec8a64030b0d60d598a98da2035ca017330d51b442a61cc859502ae61d914c807530e642ca815730ec8a6403a9873216540ab98764532018d00b8ead294c6d101a0d48b9a5298da21a008ec2baa531b4406310d9c151b6368854c3990b2a055cc3b229900c6a2e21cd12a6368854c3990b2a055cc3b229900e84240810b0d60d598a98da21530e642ca815730ec8a6403a9873216540ab9876453201d084410234195233aa531b4410411081c2107641d52d8da210f34c8a64217512eac68421a10882086805c72ad4a63688),
(322, .endScan 0x680eb0641a36c6d101941a8b998a98da21350ec8a6241752f068ac421111d7019c46d8da21a03a8c8388db1b44341ac190651b63688680eb060d236c6d10014d8e7455298da2021d701a348db1b4426206390754b636885c81d00ce236c6d109a876543210ba9786543210e0828103a03ac19068db1b4426a1d914c482ea61cd1588430209040888eb80ce236c6d10c105020741ac190651b6368840824102223ae023c8db1b4430415081c2614e41d5298da210f34c8a64217512eac68421c105020740758320d1b63688),
(304, .endScan 0x54c3b2298905d4c39a2b1086a61d914c482ea61cd158843530ec8a62417530e68ac421a9876453120ba9873456210d4c3b2298905d4c39a2b1086a61d914c482ea61cd158843530e624c8a15730e6a8c403431836702a6d8da200ec218f0555b1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3d4b2299085d44bab1a10861ea5914c842ea25d58d08430f52c8a64217512eac68421a10502070862c160e9b63688),
(292, .endScan 0x26a1d914c482ea5e0d158843350ec8a6241752f068ac4219a876453120ba9783456210d4c3989322855cc39aa3100c4c35235712a636880806a758f254c6d10a9873126450ab98735462018176863c2a54c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876453120ba9873456210cd43b2298905d4c39a2b1086a61cc499142ae61cd51880742120408986a46ae254c6d10a10902084c06a758d2a63688),
(290, .endScan 0x26a1d914c482ea5e0d158843350ec8a6241752f068ac4219a876453120ba9783456210e14e9460e23546d10c29d0611d46a8da21350ec8a6241752f068ac421035330d1d46a8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876453120ba9873456210cd43b2298905d4c39a2b10870415081c29d28c1c46a8da21350ec8a62417530e68ac421c10542070a74a308d1aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_515_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [515]) t_c1104_d1064_1029_584_515 = true := by
  simp only [t_c1104_d1064_1029_584_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_324 : Tree := .layer 0x410542045c26a728c2a63688 0x9873216540ab9876453201930e642ca815730ec8a64039873216540ab9876453201cc3990b2a055cc3b229900c261cc859502ae61d914c8064c3990b2a055cc3b229900d30e642ca815730ec8a64039873216540ab98764532018f12c8a64217512eac68421 [(290, .endScan 0x30841d9072ab6368861083b211d56c6d101a8d22cc1aa98da2035d00b992a551b4430a60c1332aba3688613601570d54c6d10c083b20e4aad8da218420ec1c555b1b44051a18b31aaa6368803862b072a96c6d101a018bb94aa98da2185230519955d1b4410411081c21076423aad8da20820b040e13604270d56c6d10410442070841d9072ab63688),
(289, .endScan 0x6832a4672aa636880d4458e81d54c6d101a88b68c1aa98da2035ca019936551b4406a22c7312aa636880d445b460d54c6d1018654ccc4aa98da2035131d1855531b4430d8432855aa636880c621b406b56c6d101701a1b946a98da2185c8811e95531b44284120811a88b68c1aa98da2142090408d445b460d54c6d10a10482046a22c7462aa63688),
(266, .endScan 0xd60c8405d2ae8da202e135ca065531b44309a88e858aa636880b84d7262154c6d10170ca6ac42a98da20289ae518c5531b4405c26ba308aa636880b8693561154c6d10184d728c52a98da20b058611da6531b4405c329ab10aa636880b86b9462154c6d10410542045c26b9460aa63688),
(259, .endScan 0x2a61cc859502ae61d914c807ac18508b315d1b4406b9402e64caa368854c3990b2a055cc3b229900ea61cc859502ae61d914c807530e642ca815730ec8a6403ba0831c1aaa98da217418183355531b4434011d85762a636880c621b382956c6d10a9873216540ab98764532018b823868e554c6d10a10882086805c72ae2a63688),
(194, .endScan 0xb8238695c54c6d1089a76453120ba97834562108d05c43cac54c6d10c352028f58a98da217400e19d51531b4404d880b3b62a6368843cd32299085d3cc2b1a10845c11c34762a63688),
(176, .endScan 0x21ea5914c842e9e6158d08430f52c8a642174f30ac6842187a96453210ba7985634210c3d4b2299085d3cc2b1a10846310d9c06ab63688),
(164, .endScan 0x1a008ec2b95531b44061353940eaa636880c26b9460d54c6d10c341484f4aa98da2030c8cd5895531b440613539462aa63688),
(162, .endScan 0x5c343350d2a6368844d3b2298905d4bc1a2b10845c34333152a636884d43990b2a055cc3b229900c5c34335612a63688),
(161, .endScan 0x5c26ba3052a6368844d3b2298905d4bc1a2b10845c263a3152a636884d43990b2a055cc3b229900c5c26a74612a63688),
(140, .endScan 0x544bb2298905d4bc1a2b10846b9402e64caa3688),
(138, .endScan 0x5c26b9460aa63688),
(131, .endScan 0x6805c72ae2a63688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_324_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [324]) t_c1104_d1064_1029_584_324 = true := by
  simp only [t_c1104_d1064_1029_584_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_322 : Tree := .layer 0x810542074175203872aa3688 0x112ec8a6241752f068ac421008976543210ba9786543210a25d914c482ea61cd1588420f12c8a64217512eac68421 [(292, .endScan 0xd0610855eaa98da21a0c210ae75531b4436805883c6aa636884c53b2298905d4bc1a2b10874185213d2aa6368868302157a554c6d10c30863a31aaa8da21a0c2115e55531b4400988cab9aaa6368843cd32299085d3c4ab1a10876801c83b2aa636884c53b2a19085d4bc32a190868414081d06108573aa98da20420b040ec089a314d5546d10a105020741842157aaa63688),
(289, .endScan 0x2853606615aa63688682ea4610b5546d10d950240f1aa98da21314ec8a6241752f068ac421a14d8182e6a98da2002bb19858d531b44285b0330b1aa6368800a6c7512b54c6d10a26c0cc2a6a98da2110c31d05ad531b4400b8e82e31aaa36884c53b2a19085d4bc32a19086629d914c482ea61cd1588430209040d0b606616354c6d1081048206853606615aa63688),
(276, .endScan 0x985c43ba15546d10d06b007712aa8da202617651835531b442629d914c482ea5e0d158843660310f585551b4404c290ee98aaa36880985c45d195546d10016c73a258a98da2160c0e11d59531b4421e69950c482e9e250d948420637077191551b442629d950c842ea5e1950c84242128410176233b0c5546d10a10842044c2e21dd0aaa3688),
(273, .endScan 0x682ea406745546d10d05d480f18aa8da2025c35c9831531b442629d914c482ea5e0d158843a0ba80ce31551b442cc0621ea62aa3688682ea4039c5546d10014d8e625aa98da20261a9d5851531b441e268c499502ade2518d480605c740f585551b442629d950c842ea5e1950c843314ec8a62417530e68ac4218105420741752033a2aa3688),
(265, .endScan 0x3417523310aaa3688544b989322855cc39aa3100e629d914c482ea5e0d158843512e624c8a15730e6a8c403d05d466212aa8da21a0d600ee25551b442a25cc499142ae61cd51880622c0ece0a55b1b44009b119d94aaa36884c40c7212b56c6d10c15226a0c6ae8da21314eca86421752f0ca86421c1054207417523310aaa3688),
(193, .endScan 0x1134ec8a6241752f068ac42198a76453120ba9783456210d44b990b2a055cbc3229900ea25cc859502ae5e1914c807512e642ca81572f0c8a6403a8973216540ab9786453201c3cd32299085d3cc2b1a10840b8e81dc62aa3688),
(176, .endScan 0x21ea5914c842e9e6158d08430f52c8a642174f30ac6842187a96453210ba7985634210c3d4b2299085d3cc2b1a1086620639072ab63688),
(164, .endScan 0x166181c23a9531b442269cc499142ae5e0d518807134ec8a6241752f068ac421130d4eac44a98da202618eb18a9531b442cc30384752a63688),
(162, .endScan 0x2269cc499142ae5e0d518807314ec8a6241752f068ac421014d8e621aad8da2002d8e74495531b440053639d12aa63688),
(161, .endScan 0x2269d914c482ea5e0d158843314ec8a6241752f068ac421d05d408716aa8da20261711742d551b443417520439aaa3688),
(148, .endScan 0x985c43ba15546d1089a73126450ab9783546201c4d3b2298905d4bc1a2b10844c2e21dd0aaa3688),
(146, .endScan 0x89a73126450ab9783546201cc53b2298905d4bc1a2b1087417501c38aaa3688),
(145, .endScan 0x89a76453120ba9783456210cc53b2298905d4bc1a2b108741752033a2aa3688),
(138, .endScan 0x4d45d9460aa63688),
(137, .endScan 0x3417523310aaa3688),
(131, .endScan 0x34175203872aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [322]) t_c1104_d1064_1029_584_322 = true := by
  simp only [t_c1104_d1064_1029_584_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_304 : Tree := .layer 0xa10502070862c160cdb63688 0x9786453210ba8975634210cbc32299085d44bab1a10865e1914c842ea25d58d08432f0ca862417512e86ca4219786543120ba8974365210cbc32a18905d44ba1b290865e1914c842ea25d58d08432f0c8a64217512eac684219786453210ba8975634210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864219786453210ba8975634210cbc32299085d44bab1a10865e1914c842ea25d58d08432f0c8a64217512eac68421 [(131, .endScan 0x30862c160cdb63688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_304_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [304]) t_c1104_d1064_1029_584_304 = true := by
  simp only [t_c1104_d1064_1029_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_292 : Tree := .layer 0x810482044c16a758c2a63688 0x112ec8a6241752f068ac4218976453120ba9783456210c4bb2298905d4bc1a2b108661cc499142ae61cd5188064c3989322855cc39aa3100d12eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8428976453120ba9873456210c4bb2298905d4c39a2b108661cc499142ae61cd518806 [(274, .endScan 0x59860560ec54c6d1098a76453120ba9783456210cc53b2298905d4bc1a2b1086629d914c482ea5e0d158842261a9598b1531b442c181583ba2a636886d420607ac54c6d1002ec63c158a98da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac42141050206cc302b0762a63688),
(259, .endScan 0x2629d914c482ea5e0d158843314ec8a6241752f068ac42198a76453120ba9783456210d4c3989322855cc39aa3100ecc302b072aa6368858308560f554c6d10a9873126450ab98735462018132c73a2c54c6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206cc308560eaa63688),
(162, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b10844b8639852aa6368844d3b2298905d4bc1a2b10840bb431e0aaa63688),
(148, .endScan 0x1512ec8a6241752f068ac421a8976453120ba9783456210d44bb2298905d4bc1a2b108440b53ac632a63688),
(146, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b1086cc302b0762a63688),
(131, .endScan 0x4c06a758d2a63688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [292]) t_c1104_d1064_1029_584_292 = true := by
  simp only [t_c1104_d1064_1029_584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_290 : Tree := .layer 0x21050207610ca052f2aa3688 0x8976453120ba9783456210c4bb2298905d4bc1a2b108625d914c482ea5e0d15884244bb2298905d4bc1a2b108512eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976453120ba9873456210c4bb2298905d4c39a2b108512ec8a62417530e68ac421 [(273, .endScan 0x1b086502bc5551b442629d914c482ea5e0d158843314ec8a6241752f068ac42198a76453120ba9783456210d44b990b2a055cc3b229900e629d914c482ea5e0d158843509b030579531b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac42121050207610ca0578aaa3688),
(161, .endScan 0x2629d914c482ea5e0d158843314ec8a6241752f068ac42189a76453120ba9783456210cc53b2298905d4bc1a2b1086a13606615aa63688),
(146, .endScan 0xa8976453120ba9783456210d44bb2298905d4bc1a2b1087614c02c78aaa3688),
(145, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b1087610ca0578aaa3688),
(131, .endScan 0x3610ca052f2aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [290]) t_c1104_d1064_1029_584_290 = true := by
  simp only [t_c1104_d1064_1029_584_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584_259 : Tree := .layer 0x810442068d0e44419daa3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) ++ [259]) t_c1104_d1064_1029_584_259 = true := by
  simp only [t_c1104_d1064_1029_584_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_584 : Tree := .layer 0x0 0x10ec8a62417530e68ac421876453120ba9873456210c3b2298905d4c39a2b10861d914c482ea61cd1588430ec8a62417530e68ac421876453120ba9873456210c3989322855cc39aa3100c43990b2a055cc3b229900c43b2298905d4c39a2b10861d914c482ea61cd1588430ec8a62417530e68ac421873126450ab98735462018 [(560, t_c1104_d1064_1029_584_560), (548, t_c1104_d1064_1029_584_548), (546, t_c1104_d1064_1029_584_546), (515, t_c1104_d1064_1029_584_515), (324, t_c1104_d1064_1029_584_324), (322, t_c1104_d1064_1029_584_322), (304, t_c1104_d1064_1029_584_304), (292, t_c1104_d1064_1029_584_292), (290, t_c1104_d1064_1029_584_290), (259, t_c1104_d1064_1029_584_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_584_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [584]) t_c1104_d1064_1029_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_1029_584_560_ok, t_c1104_d1064_1029_584_548_ok, t_c1104_d1064_1029_584_546_ok, t_c1104_d1064_1029_584_515_ok, t_c1104_d1064_1029_584_324_ok, t_c1104_d1064_1029_584_322_ok, t_c1104_d1064_1029_584_304_ok, t_c1104_d1064_1029_584_292_ok, t_c1104_d1064_1029_584_290_ok, t_c1104_d1064_1029_584_259_ok, Bool.and_self]

private def t_c1104_d1064_1029_580_546 : Tree := .layer 0x8883108410902085d40c539aa863688 0x21e5914c842ea25d58d084243cb2a19085d44bb2a19084 [(529, .endScan 0x2995261c8c42e6a1d94850c3512e642ca815730ec8a6403210982046d45c2b84a8a3688532a4c391885cd43b290a186a25cc859502ae61d914c807512e642ca815730ec8a6403a1058206ec28c688ca8a3688532a4c391885cd43b290a18661e9914c842ea25d58d0843512e642ca815730ec8a6403a6549872310b9a876521430cc3d32a19085d44bb2a190860885108210582046d4dc0570a8a3688),
(521, .endScan 0x299165e08c42e6a1d5848d034c8b2f046217350eac24681210502076a04b41c5a8a36884082a103ad1852868d431b4428414081d68c0a1746a18da20420b0408dadc03b095146d10a6459782310b9a875612340d322cbc11885cd43ab091a0661e9914c842ea25d58d0843020b040eb46c4095350c6d10654a9872310b98a76521340cc3d32a19085d44bb2a190848882104810542075a30a5099a863688),
(322, .endScan 0x500ec560e552c6d10a30b8a706aa18da214617273035431b4428c314e616a8636885185c53c2550c6d10c05c550f4aa18da2180d0aa1eb5431b4428c2e2a60ea86368860342857ad50c6d10987a6453210ba7985634210d185c5cc1550c6d109a876543210ba9786543210a0848103851a142e75431b4408414081d858052f1aa28da21020a840d185c53c2550c6d108104420681b15a306a9636882084810380ba142e75431b4410426081c06350ae5ca18da2130f4c8a64217512eac68421810542068c2e29cc2a863688),
(321, .endScan 0xd45d88a1c4a18da21ad1b102569431b4405d40ce6a528636885d80c4476a50c6d10a30b717844a18da202ea01735c9431b4406c2e2e51528636885d8518c15a50c6d1000ed2bc45aa28da2130f4c8a642174f30ac684219a876543210ba9786543210cd43b2a19085d4bc32a1908504240821750339a94a18da21020b040dd80c4476a50c6d10410902085d402e6b928636884082c10236171728a9431b44104240821b014b9754a18da2130f4c8a64217512eac68421410902085d40c5cd52863688),
(292, .endScan 0x29c31ce895451b44053b501e86a8a36880a70d9d10d5146d10d809682f1aa28da2001da5ac8d5451b44003b5af112a8a36886a3021dd0d5146d1000ed2dc43aa28da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84342088408a70c73a255146d1078a93216450ab8975364201d0822103a918077435451b442041108114e18e62caa28da20420a0408a7601e3655146d102105020403b4b5e22a8a3688),
(289, .endScan 0x35a30a5419a8636880d8db80b0b5146d10bb0a328296a18da2176035b012d451b4435a30a50d1a8636886b460551a350c6d101b5b80a616a28da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181058206ec28ca0a5a8636884082c10376035b012d451b4428414081d68c0aa346a18da20420b0408dadc0530b5146d10810542075a30a5419a863688),
(276, .endScan 0xdadc03a615146d101b5b807612a28da2035170d5c25451b44301a9ae614a8a36880dadc056615146d10a06d6e0cc2a28da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba97865432109082c10376035ac185451b4420416081bb01ad10b2a28da20420b040dd80d583295146d10210582046d6e01d30a8a3688),
(274, .endScan 0x17500a735ca18da21ad18142e71431b4406d455730628636886c2d02c7895146d1017500a7acca18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868414081d68c0a1738a18da21820a0408d7503564c5146d10410902085d4029cd72863688),
(273, .endScan 0x5d40c53d628636886b4614a19c50c6d101750327a98a18da21b0b6015e25451b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860411081c01baaac18a68da21020b0408dadc0564c5146d10410902085d40c53d62863688),
(268, .endScan 0x6c2d8052f15146d10da812d0732a28da2176032701a54b1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b0408dadc052e15146d1021050207616c02978a8a3688),
(266, .endScan 0xc05d46a5c2a28da21b5205a2665451b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410902085d40c9cd4a863688),
(265, .endScan 0x35a30a5099a8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810542075a30a5099a863688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410902085d40c539aa863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_546_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [546]) t_c1104_d1064_1029_580_546 = true := by
  simp only [t_c1104_d1064_1029_580_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_545 : Tree := .layer 0x8886108810482040d2e54ccc5463688 0x21e5914c842ea25d58d084243cb2a19085d44bb2a19084 [(530, .endScan 0x20422081a06b9181d9918da21512e642ca815730ec8a6403a10582075a361284634636886082210376015b8425c51b442a25cc859502ae61d914c807512e642ca815730ec8a6403810542068136b3108baa36886084810580b81b3255c31b44261e9914c842ea25d58d0843512e642ca815730ec8a64038108820681aa303ba64636884c3d32a19085d44bb2a1908488861088108820681ae460766463688),
(522, .endScan 0x2842208117419519c3518da21020a840eb4642899950c6d10810482040d32b3314d463688508241022ea22d9886a31b4428412081175194cc43518da2102090408b86566621a8c6d10c1048206ec28930a8b46368820828103b0a2c54645c31b44261e9914c842ea25d58d084342090408ba8ca6621a8c6d10a10482045d42da310d4636884c3d32a19085d44bb2a190870844104a10482045d445b460d463688),
(322, .endScan 0x281aa86077646368801a554cc1ea8c6d101750b68c19518da21b5025a4629c51b4400d2aa631b546368801a546662ea8c6d1003554ccc4d518da21851a9d2851a31b4436145360c938636884c3d32299085d3cc2b1a10840d2aa731354636884d43b2a19085d4bc32a190860412081034aa9983d518da20420a040ed4096918a7146d104109020a8c28c73b128636884082410206aa99989aa31b4421e69914c842ea25d58d084330f4c8a64217512eac68421810482040d2aa66635463688),
(321, .endScan 0x140d72843b3231b4400d2e54e0e54636880ba8ca660ca8c6d10bb00b5809ae28da2006972a58d2a31b4400d2e47316546368801ae54e624a8c6d10b4420ec2a8f28da21b0a2c34649c31b44261e9914c842e9e6158d0843350eca86421752f0ca864219a876543210ba9786543210d08241022ea3299832a31b4420416081bb00b5809ae28da21020904081a5c8e62ca8c6d10879a3126540ab8974635201e082410236a2c3a851a31b44204160811b51a9812ae18da2130f4c8a64217512eac68421810482040d2e54e625463688),
(292, .endScan 0x1b0a2c2a8c9c31b442ec2e0445538636886c28b1518a70c6d10c050768d55618da2036a3534289c31b44361452a8d138636886a103b072ab0c6d1002e58e9454e18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430209040da3218e82a70c6d1087a93216450ab8975364201bc54990b22855c4ba9b2100e04160811b51a9a144e18da20820a040ec28a551a270c6d10410502076145855193863688),
(290, .endScan 0x2810d1a6a53ca36880d8db80b0a7146d10bb0a24c294d18da2176035b0129c51b4428134c75053aa36885026d6620a7546d10a05b34c414f28da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582046c6dc058538a36884082c10376035b0129c51b4428414081a04d31d414ea8da20420a840d02d9a620a7946d1081044206810d3a6a13ca3688),
(276, .endScan 0x502ac0ccec58c6d10035ca99839518da202e19599832a31b4436014b48c6b8a368801ae54c634a8c6d10035c8ccc59518da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a084810540ab0333b1631b4420412081035ca99839518da210f52ca862417512e86ca421810482040d72a66625463688),
(274, .endScan 0xa06b9181d9918da200697233076a31b4405d465330654636885d8056e1097146d10034b918c6b518da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860412081034b91983b518da210f34c8a62417512e68ac421810482040d2e46662d463688),
(273, .endScan 0x28c2a18e76286368801a5ca981ea8c6d10175116cc19518da2176016b4425c51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850424082a06b905a98e18da21020b040dc32c2d04c7146d10810482040d2e54c635463688),
(268, .endScan 0x5d805ad8097146d10d855600752e28da2140d94a58a7451b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420b040dc32c2d2217146d1081058206ec02d6c04b8a3688),
(266, .endScan 0x17419519c3518da21ad190a2665431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482045d445b460d463688),
(265, .endScan 0x281ae50c15e4636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810482040d2e54cc1d463688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218108820681ae50c0ee463688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_545_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [545]) t_c1104_d1064_1029_580_545 = true := by
  simp only [t_c1104_d1064_1029_580_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_522 : Tree := .layer 0x30844104410542045b84d728c1463688 0x8796453210ba897563421090f2ca864217512eca86421 [(322, .endScan 0x5ba01b20ec28c6d1016e1ae5038518da2140ca4c1db8a31b4405d45d931214636880da8b5662230c6d10168d728c68518da202dc35d1850a31b4406b85ba30a14636886a30a2c79230c6d10987a6453210ba79856342108b70d5463428c6d109a876543210ba9786543210a082a1022dc35ca070a31b4420422082a06c328ed8518da20820a0408ba0bb262c28c6d10879a6543120ba8974365210a082a1022dc35d1850a31b4421e69914c842ea25d58d084330f4c8a64217512eac68421410542045b86b94621463688),
(321, .endScan 0xb7419019d8518da202dc329a870a31b44281b2983b614636880b70ca662c28c6d1016e196ac48518da202d194d58d0a31b4405b8652b1a14636886b481057943946d10da8a250f24618da2130f4c8a642174f30ac684219a876543210ba9786543210cd43b2a19085d4bc32a190860422081a06ca60ed8518da21820a0408d70ab562230c6d10879a6543120ba8974365210e082410235c2cd5850a31b4421e69914c842ea25d58d084330f4c8a64217512eac68421a10482045b86535621463688),
(292, .endScan 0xbb0a2262e4618da2185da8a2268c31b4430185ae65518636886176a286a230c6d10c2ea331544618da21a8c22635a8c31b44361458a8cd18636880da889d1aa30c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181048206d190d9c15186368843d4b2299085d44bab1a10860416081c2ed450d44618da21820a040e175198aa230c6d1041050206ec28898b91863688),
(290, .endScan 0x3012d09dd11c636886d4816899a3146d10a06d260ed4518da21ad20481ea8e51b443006d8ee111ca36886b4090578a3946d10bb0a24c2b4518da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810442076a40b44cd18a368843cd32298905d44b9a2b10868411081d690240f54728da214208840eb4090578a3946d10a10442075a40905791ca3688),
(289, .endScan 0x6b60c282e22b46d10c28d449734518da2140d30d1da8a31b4405b84d731114636880b70ca562628c6d101689ae8c64518da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3cd32298905d44b9a2b1086841208116e194ac4c518da210f34624ca815712e8c6a403410542045b84d74611463688),
(276, .endScan 0xd68c2441d2568da202d135ca078a31b4400d2ecab1614636880b44d7262628c6d10bb00a0cec26a8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850411081d68c2441d2568da210f52ca862417512e86ca421410542045a26b94631463688),
(274, .endScan 0x30176b18aa14636880b70ca6a1c28c6d10a06ca60ed8518da2140d72b9830c51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a19086841208116e194d438518da210f34c8a62417512e68ac421a10482045b86535621463688),
(273, .endScan 0x6b60c840e92b46d1016e135c838518da2140d30c9db0a31b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430f34c8a62417512e68ac421410542045b84d72621463688),
(268, .endScan 0x140d94983b4a31b44281b2930ae94636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842820a840d1a51b20e528c6d108108820681b2930769463688),
(265, .endScan 0x35b064203595a36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542045b84d72819463688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810482075b064202e95a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_522_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [522]) t_c1104_d1064_1029_580_522 = true := by
  simp only [t_c1104_d1064_1029_580_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_515 : Tree := .layer 0x88861088108820681ae50cc1d463688 0x130e642ca815730ec8a6403261cc859502ae61d914c80730e642ca815730ec8a64039873216540ab987645320188796453210ba8975634210cc3990b2a055cc3b229900d0f2ca864217512eca86421 [(322, .endScan 0x503550cc1ea8c6d10b740364199518da202dda80e628c51b44281ae07272546368850354660e6a8c6d10a3518e41cb118da2140d703a352a31b442e1a90346a54636880dae2058d550c6d10987a6453210ba7985634210d03550e0e6a8c6d109a876543210ba9786543210c084410340d543307aa31b4421e69914c482ea25cd1588428212041518518e4e2b0c6d10879a6543120ba8974365210c084410540d703a352a31b4421e69914c842ea25d58d084330f4c8a64217512eac684218108820681aa8660f5463688),
(292, .endScan 0xc2ed41a234a18da203517417329431b4430141dac7528636880dadc40ae250c6d101b5b80b194a18da21a814ec23a9431b4406d46a6c0d28636880b70c7382a50c6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642187a96453210ba8975634210c3d4b2299085d44bab1a10861ea5914c842ea25d58d08430f52c8a64217512eac68421810582046d6e2058d2863688),
(290, .endScan 0xb86b480e15a28da2170946b832a231b4406d6e02c6518a36885c2518d60a8b46d10b44d807895158da21350e642ca81572f0c8a6403a043469ab4728da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642181054206e1ad2038568a368843cd32298905d44b9a2b10868412081b84a31ac15168da210f34ca862417512e86ca421a109020a810d1a3d51ca3688),
(289, .endScan 0xa06b303a35518da21ad830a0b2a2d1b442e19616c0598a36884d43990b2a055cbc3229900e81ae4607354636884d43990b2a055cbc3229900e6a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542075b061416545a368843cd32298905d44b9a2b10860422081a06b9181cd518da210f34ca862417512e86ca4218108820a81acc0e8d5463688),
(268, .endScan 0x2a61cc859502ae61d914c80746194a33a4c51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10502045d72805cc98a3688),
(266, .endScan 0x35b061422cc5a36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542075b061422cc5a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_515_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [515]) t_c1104_d1064_1029_580_515 = true := by
  simp only [t_c1104_d1064_1029_580_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_322 : Tree := .layer 0x8108820681aa8660ee463688 0x21e5914c842e9e6158d08428976543210ba97865432109e25914c482ea25cd1588427896543120ba89743652109e25914c842ea25d58d08430f2c8a64217512eac68421 [(289, .endScan 0x281ae0747544636885035c0e95a88c6d1016e1ae8c15118da21b5025a462d451b44281ae073b144636885185066762c8c6d10a3518e0ec5118da21851a9d284e231b4436145360c9a8636884c3d32299085d3cc2b1a108681ae063b944636884c53b2a19085d4bc32a190865e29914c482ea25cd1588432f14ca862417512e86ca4218108820a81ae074754463688),
(273, .endScan 0x518518e4ec50c6d10034b71c83b118da202e82ec9836231b4405d6e01e2628a368801a5a7263588c6d10789a3126540ab789463520181a5b8e61588c6d10d84340af232a8da2035171b9851431b44261e9914c842e9e6158d08420696e298d6231b442629d950c842ea5e1950c8432f14c8a62417512e68ac421410502040d2dc7262c463688),
(265, .endScan 0xa06aa19857918da202dc35ca02e231b443616c019c6a8a36885035c0e56388c6d10a06a8cc2c7918da2006b71ca88e231b44281ae074a9c463688602e37581388c6d10b85c451a26a18da2130f4c8a642174f30ac68421a06aa1c2c7918da21314eca86421752f0ca864218108820681aa86615e463688),
(193, .endScan 0x1512e642ca81572f0c8a6403879a6453120ba7983456210d44b990b2a055cbc3229900e1e69950c482e9e610d94843512e642ca81572f0c8a6403879a6453210ba7985634210cc3d32299085d3cc2b1a108681aa870766463688),
(164, .endScan 0x43d4b2299085d3cc2b1a10861ea5914c842e9e6158d08430f52c8a642174f30ac6842187a96453210ba7985634210c3d4b2299085d3cc2b1a10845bb102e712863688),
(162, .endScan 0x30171bac0d446368843cd32298905d3cc1a2b108681a9d7311446368843cd32a18905d3cc21b2908681a9d74614463688),
(161, .endScan 0x5b86ba305446368843cd32298905d3cc1a2b108681aa303b3646368843cd32a18905d3cc21b2908681ae074754463688),
(148, .endScan 0x10f52ca8624174f3086ca42187a96543120ba7984365210c3d4b2a18905d3cc21b290840d6e395624463688),
(146, .endScan 0x281aa330ae646368843cd32298905d3cc1a2b108681aa330766463688),
(145, .endScan 0x2e1aa033a6446368843cd32298905d3cc1a2b108681ae072764463688),
(140, .endScan 0x43d4b2298905d3cc1a2b10845d6e01cc4a8a3688),
(138, .endScan 0x5b86b9460c463688),
(137, .endScan 0x281aa86615e463688),
(131, .endScan 0x281aa8660ee463688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [322]) t_c1104_d1064_1029_580_322 = true := by
  simp only [t_c1104_d1064_1029_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_292 : Tree := .layer 0xa109020a81a8c73952863688 0x12f0c8a64217512eac684219786453210ba8975634210cbc32299085d44bab1a10844bc32299085d44bab1a10865e1914c842ea25d58d084312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8432f0c8a64217512eac684219786453210ba8975634210cbc32299085d44bab1a10865e1914c842ea25d58d08432f0c8a64217512eac68421 [(148, .endScan 0x10f52ca8624174f3086ca42187a96543120ba7984365210c3d4b2a18905d3cc21b290875081da872a863688),
(146, .endScan 0x35a05d844ca8636884d3c32299085d44bab1a108681a839cab2863688),
(145, .endScan 0x9a786453210ba8975634210cd3c32299085d44bab1a108681a8c73aa2863688),
(131, .endScan 0x281a8c73952863688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [292]) t_c1104_d1064_1029_580_292 = true := by
  simp only [t_c1104_d1064_1029_580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_290 : Tree := .layer 0x81044206810d3a3d42ca3688 0x44b990b2a055cbc3229900d12eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213c4b2298905d44b9a2b1084f12ca862417512e86ca421 [(273, .endScan 0x170946358852d1b442a25cc859502ae61d914c807ad20481e35651b443616c02bc4a8a3688544b990b2a055cc3b229900e1e69950c482e9e250d94843409a63a865551b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8432f14c8a62417512e68ac421a10502068134c73a0aaa3688),
(265, .endScan 0x2e1ad20398a8a36886d4816898b5146d10879a6453120ba7893456210dc35a407a15146d10b86b407312a28da21314e642ca81572f0c8a64031b1b701632a28da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181054206e1ad20398a8a3688),
(161, .endScan 0x2ec28930a5a46368843cd32298905d3cc1a2b10868136b3105aaa368843cd32a18905d3cc21b29086810d3a6a1aca3688),
(146, .endScan 0x2e18d01cd4a8a368843cd32298905d3cc1a2b10868136b1e20aaa3688),
(145, .endScan 0xa8973216540ab9786453201c3cd32298905d3cc1a2b10868134c73a0aaa3688),
(140, .endScan 0x43d4b2298905d3cc1a2b1087616c02978a8a3688),
(138, .endScan 0x35a4090578aca3688),
(137, .endScan 0x2e1ad20398a8a3688),
(131, .endScan 0x2810d1a3d4aca3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [290]) t_c1104_d1064_1029_580_290 = true := by
  simp only [t_c1104_d1064_1029_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_289 : Tree := .layer 0x8108820a81acc0e8ea463688 0x1e24c499142ade24d51880712e642ca81572f0c8a640344b990b2a055cbc3229900e25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213c4b2298905d44b9a2b1084f12ca862417512e86ca421 [(274, .endScan 0x140d72303b3231b442a25cc859502ae61d914c8062dc3295833231b4421e69914c482e9e24d158843512e642ca815730ec8a6403879a6543120ba7894365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8432f14c8a62417512e68ac4218108820681ae460766463688),
(266, .endScan 0x35b0614170a5a36886146a24b9948c6d10879a6453120ba7893456210cc53990b2a055cbc3229900c5b8652b10e46368843cd32a18905d3c4a1b29086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045b84d7460a463688),
(146, .endScan 0xa8973216540ab9786453201c3cd32298905d3cc1a2b108681ae460766463688),
(138, .endScan 0x5b84d7460a463688),
(137, .endScan 0x281acc0e95a463688),
(131, .endScan 0x281acc0e8ea463688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [289]) t_c1104_d1064_1029_580_289 = true := by
  simp only [t_c1104_d1064_1029_580_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_268 : Tree := .layer 0xa10502045d72805cc98a3688 0x12f0c8a62417512e68ac4219786453120ba8973456210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8432f0c8a62417512e68ac421 [(131, .endScan 0x5d72805cc98a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [268]) t_c1104_d1064_1029_580_268 = true := by
  simp only [t_c1104_d1064_1029_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_266 : Tree := .layer 0x410542045b84d728c1463688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x5b84d72819463688),
(131, .endScan 0x35b064202e95a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [266]) t_c1104_d1064_1029_580_266 = true := by
  simp only [t_c1104_d1064_1029_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580_259 : Tree := .layer 0x8108820681ae50cc1d463688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) ++ [259]) t_c1104_d1064_1029_580_259 = true := by
  simp only [t_c1104_d1064_1029_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_580 : Tree := .layer 0x0 0x10e642ca815730ec8a640321cc859502ae61d914c8070e642ca815730ec8a6403873216540ab98764532018786453210ba8975634210c3990b2a055cc3b229900cf0ca864217512eca8642143990b2a055cc3b229900d0e642ca815730ec8a6403873216540ab98764532018f0c8a64217530eac68421 [(546, t_c1104_d1064_1029_580_546), (545, t_c1104_d1064_1029_580_545), (522, t_c1104_d1064_1029_580_522), (515, t_c1104_d1064_1029_580_515), (322, t_c1104_d1064_1029_580_322), (292, t_c1104_d1064_1029_580_292), (290, t_c1104_d1064_1029_580_290), (289, t_c1104_d1064_1029_580_289), (268, t_c1104_d1064_1029_580_268), (266, t_c1104_d1064_1029_580_266), (259, t_c1104_d1064_1029_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_580_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [580]) t_c1104_d1064_1029_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_1029_580_546_ok, t_c1104_d1064_1029_580_545_ok, t_c1104_d1064_1029_580_522_ok, t_c1104_d1064_1029_580_515_ok, t_c1104_d1064_1029_580_322_ok, t_c1104_d1064_1029_580_292_ok, t_c1104_d1064_1029_580_290_ok, t_c1104_d1064_1029_580_289_ok, t_c1104_d1064_1029_580_268_ok, t_c1104_d1064_1029_580_266_ok, t_c1104_d1064_1029_580_259_ok, Bool.and_self]

private def t_c1104_d1064_1029_578 : Tree := .layer 0x0 0x1e1914c482ea25cd158842f0624ca815712e8c6a4033c32a18905d44ba1b29084786453210ba8975634210bc32299085d44bab1a1084f0ca864217512eca86421786543210ba89765432109e1914c482ea61cd158842f0624ca815730e8c6a403786543120ba98743652109e1914c842ea61d58d0842f0c8a64217530eac68421 [(545, .layer 0x88861088108820a8435c0e8ea863688 0x8796453120ba897345621090f2ca862417512e86ca42143cb2299085d44bab1a10861e5914c842ea25d58d08428796543210ba8976543210c3cb2a19085d44bb2a190861e5914c482ea61cd1588430f2ca862417530e86ca421 [(321, .endScan 0x5086b818ee50c6d10a10d7032bca18da202e54699832a31b44261e9914c482e9e60d158843421ae05d99431b4428585073b22c636884c3d32a18905d3cc21b290846ba0a750938636884c3d32299085d3cc2b1a108661e9914c842e9e6158d0843350eca86421752f0ca864219a876543210ba9786543210d08241022e54699832a31b44261e9914c482ea25cd15884302090408116b8c62ea8c6d10987a6543120ba89743652109082c1038606dd0855c51b44261e9914c842ea25d58d084330f4c8a64217512eac684218108820a8435c0c772863688),
(290, .endScan 0x61a9d6c0538a36886181b7580a7146d101ae82ad414e18da2130f4c8a624174f3068ac421a289b1d414e28da2185135d4829c51b44261e9950c482e9e610d94843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210582070c0dbac0538a36884c3d32298905d44b9a2b10868414081a289b1d414e28da2130f4ca862417512e86ca421a1048206d4311b4053963688),
(274, .endScan 0x28585066762c6368850b0a0cd5c58c6d10c20bae3418d28da2130f4c8a624174f3068ac421a161418ee8b18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190860422082a161419ab8b18da210f52ca862417512e86ca4218108820a8585066762c63688),
(273, .endScan 0xa10d7039d8a18da21421ae07571431b44058b0d730654636884c3d32298905d3cc1a2b10866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850424082a20d505a98f18da2130f4c8a62417512e68ac4218108820a8435c0e762863688),
(266, .endScan 0x17283519c3518da2032b86b6065431b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482075ca812078d463688),
(265, .endScan 0x28435c0e95a8636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218108820a8435c0e95a863688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218108820a8435c0e8ea863688)]),
(521, .layer 0x88861088109420a8c8518dd13863688 0x9783126450ab9873546201c3cb2298905d44b9a2b10865e0c499142ae61cd5188068796543120ba8974365210cbc189322855cc39aa3100d0f2c8a64217512eac684218796453210ba8975634210a1e5950c842ea25d950c8430f2ca864217512eca86421 [(321, .endScan 0x5190a31d2a70c6d1017282ed418d18da2130f4c8a624174f3068ac421c321453744e18da218642d22e91a31b44261e9950c482e9e610d948438612d06e51a31b4406ba036e0938636884c3d32299085d3cc2b1a108661e9914c842e9e6158d0843350eca86421752f0ca864219a876543210ba9786543210c08241022e505da831a31b44261e9914c482ea25cd1588430f34ca862417512e86ca421987a6543120ba8974365210c3cd32299085d44bab1a108661e9914c842ea25d58d084330f4c8a64217512eac684218108820a8c8518e953863688),
(290, .endScan 0x61a837510a7146d109a783126450ab9783546201cc3d32298905d3cc1a2b1086e40dc03b119a368861a836b80ad146d10987a6543120ba7984365210e181b7581a3146d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c3d4b2299085d44bab1a10848412081b903700ec4668da210f52c8a64217512eac68421a10502068c253abc118a3688),
(274, .endScan 0x18642d305d1a31b44269e0c499142ae5e0d51880730f4c8a624174f3068ac421c321698358d18da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430f52ca862417512e86ca421810882070c85a60ba3463688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218109420a8c8518dd13863688)]),
(321, .layer 0x8108820a8c8518e8ea863688 0x4bc190b2a055c4bb229900d0f2c8a624174f3068ac4219783216540ab8976453201cbc190b2a055c4bb229900e1e5950c482e9e610d9484243cb2299085d3cc2b1a10861e5914c842e9e6158d084312eca86421752f0ca864218976543210ba9786543210bc4b2298905d44b9a2b10861e5914c482ea25cd158842f12ca862417512e86ca4218796543120ba8974365210bc4b2299085d44bab1a10861e5914c842ea25d58d08430f2c8a64217512eac68421 [(162, .endScan 0x21ea5914c842e9e6158d08430f52c8a642174f30ac6842187a96453210ba7985634210c3d4b2299085d3cc2b1a10846ba036e612863688),
(161, .endScan 0x21e69914c482e9e60d15884330f4c8a624174f3068ac421879a6543120ba7984365210cc3d32a18905d3cc21b290870c25a0d794463688),
(138, .endScan 0x5ca0bb560c463688),
(131, .endScan 0x28c8518e8ea863688)]),
(290, .layer 0xa1048206d4311b380a963688 0x9786453210ba8975634210cbc32299085d44bab1a10865e1914c842ea25d58d084243cb2a18905d3cc21b290865e1914c842ea25d58d084312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864219786453210ba8975634210cbc32299085d44bab1a10865e1914c842ea25d58d08432f0c8a64217512eac68421 [(146, .endScan 0x87a96543120ba7984365210cd3c32299085d44bab1a10870d41b5cc0a8a3688),
(145, .endScan 0x9a786453210ba8975634210cd3c32299085d44bab1a10868a26c73a0a8a3688),
(131, .endScan 0x6b88d458ca8a3688)]),
(289, .layer 0x4109020b0c25a0caf2463688 0x7983216450ab8795364201bcc190b22855c3ca9b2100e1e5914c482e9e60d15884243cb2a18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217896453120ba8973456210c3cb2298905d44b9a2b1085e25950c482ea25d0d948430f2ca862417512e86ca421 [(146, .endScan 0x87a96543120ba7984365210c3d4b2a18905d3cc21b290868835c70762463688),
(145, .endScan 0x879a6453120ba7983456210cc3d32298905d3cc1a2b10870c25a0c7aa463688),
(131, .endScan 0x30c25a0caf2463688)]),
(274, .layer 0x810882070c85a60af4463688 0x25e1950c482ea25d0d948432f0ca862417512e86ca4219786543120ba8974365210cbc32a18905d44ba1b2908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190865e1950c482ea25d0d948432f0ca862417512e86ca421 [(131, .endScan 0x30c85a60af4463688)]),
(266, .layer 0x8105420459a8bb28c1463688 0x9786453120ba8973456210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2d9881b20e1563688)]),
(265, .layer 0x8109420a8c8518dd13863688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x28c8518dd13863688)]),
(259, .layer 0x8109420a8c8518dd1a863688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_578_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [578]) t_c1104_d1064_1029_578 = true := by
  simp only [t_c1104_d1064_1029_578, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029_515 : Tree := .layer 0x0 0x1e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421786543210ba8976543210bc32a19085d44bb2a19085e1950c842ea25d950c842f0ca864217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_515_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [1029]) ++ [515]) t_c1104_d1064_1029_515 = true := by
  simp only [t_c1104_d1064_1029_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_1029 : Tree := .layer 0x0 0x1d914c842ea61d58d0842ec8a64217530eac6842176453210ba9875634210bb2a18905d4c3a1b29085d950c482ea61d0d94842eca862417530e86ca42176453210ba9875634210bb2299085d4c3ab1a1085d914c842ea61d58d0842ec8a64217530eac6842173216540ab98764532018 [(584, t_c1104_d1064_1029_584), (580, t_c1104_d1064_1029_580), (578, t_c1104_d1064_1029_578), (515, t_c1104_d1064_1029_515)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_1029_ok : valid 3 (((base ++ [1104]) ++ [1064]) ++ [1029]) t_c1104_d1064_1029 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_1029_584_ok, t_c1104_d1064_1029_580_ok, t_c1104_d1064_1029_578_ok, t_c1104_d1064_1029_515_ok, Bool.and_self]

private def t_c1104_d1064_584_560 : Tree := .layer 0x0 0x10ce8a64217530eac68421867453210ba9875634210c33aa18905d4c3a1b2908619d50c482ea61d0d948430ce8a64217530eac68421867453210ba987563421090a8ec64217350eca68421 [(324, .layer 0x0 0x26151d8c842e6a1d94d084330a8ec64217350eca684219854763210b9a8765342108026151d8c842e6a1d94d084330a8ec64217350eca684210 [(290, .endScan 0xa8967453210ba9875634120d18429d18a9ac6d10a8967453210ba9875634120d44b3a299085d4c3ab1a0906a259d14c842ea61d58d04834610a60eaa6b1b442a25159cc842e6a1d590c482a8967453210ba9875634120d44b3a299085d4c3ab1a09068c21741c94d636882a259d14c842ea61d58d0482eca953046217152eca42861),
(289, .endScan 0x1485342356b58da20290a6845cd6b1b442a6151d8c842e6a1d94d0843530a8ec64217350eca68421a9854763210b9a8765342108a429a0d4b5ac6d101485a11ac6b58da200857622c8d6b1b440422ec4589ad636880d85288b139ac6d10a3050d0746b58da200e54086e8d6b1b442a6151d8c842e6a1d94d084242090408a42d08d635ac6d10210482045214d08d5ad63688),
(274, .endScan 0x544b3aa18905d4c3a1b2890452168c8ba2d63688544b3aa18905d4c3a1b28906a259d50c482ea61d0d94483512cea862417530e86ca241a8967543120ba9874365120d44b3aa18905d4c3a1b289045216846ae2d6368814608ba0e916b1b441512cea862417530e86ca241),
(273, .endScan 0x290a68c6a56b1b4405214d18b8ad6368803a2a03b8c5ac6d10546a107a13358da21445420e6276b1b44052168c6b0ad636880215d98b215ac6d101485341ab2b58da202117662c456b1b4406c294c588cd636880982a58ba15ac6d10072a033748b58da21350a8ec64217350eca68421210482045214d18d4ad63688),
(259, .endScan 0x5214d191aad6368854c2a3b19085cd43b29a1086a6151d8c842e6a1d94d0843530a8ec64217350eca68421148534631ab58da20290b4646956b1b44010aecc8b22d636880a429a119d5ac6d10108bb322a8b58da20461487354a6b1b4428c142e8332d63688039501c3665ac6d10210482045214d191aad63688),
(194, .endScan 0x544bb2a19085d4bc32a18906a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18906a25d950c842ea5e1950c483512eca86421752f0ca86241),
(193, .endScan 0xa9854763210b9a876534210d4c2a3b19085cd43b29a10862699d50c482ea5e10d94483134cea86241752f086ca42189a67453210ba9785634120c4d33a299085d4bc2b1a10868c142e83a2d63688),
(164, .endScan 0x1512ce8a6421752f0ac68421a8967453210ba9785634210d44b3a299085d4bc2b1a1086a259d14c842ea5e158d0843512ce8a6421752f0ac68421),
(162, .endScan 0x1512ce8a6421752f0ac68241a8967453210ba9785634120d44b3a299085d4bc2b1a0906a259d14c842ea5e158d0483512ce8a6421752f0ac68241),
(161, .endScan 0x2a6151d8c842e6a1d94d0843530a8ec64217350eca6842189a67543120ba9784365120c4d33aa18905d4bc21b290845214d08d5ad63688),
(148, .endScan 0x544b3aa18905d4bc21b29086a259d50c482ea5e10d94843512cea86241752f086ca421),
(146, .endScan 0x544b3aa18905d4bc21b28906a259d50c482ea5e10d94483350a8ec64217350eca68421),
(145, .endScan 0x9a854763210b9a876534210cd42a3b19085cd43b29a10845214d18d4ad63688),
(133, .endScan 0x5214d19172d63688),
(131, .endScan 0x5214d191aad63688)]),
(321, .layer 0x8105820651b220466ad63688 0x26151d8c842e6a1d94d084330a8ec64217350eca6842144b3aa18905d4bc21b2908512ce8a6421752f0ac684218976543210ba9786543210cc2a3b19085cd43b29a1086259d50c482ea61d0d9484312ce8a64217530eac68421 [(161, .endScan 0xa8967453210ba9785634210d44b3a299085d4bc2b1a108459a206839ad63688),
(145, .endScan 0x4d42a3b19085cd43b29a10842bb085894ad63688),
(133, .endScan 0x251b220474ad63688)]),
(261, .layer 0xc105020459a223306ad63688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca86421 [(131, .endScan 0x59a223306ad63688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_560_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [560]) t_c1104_d1064_584_560 = true := by
  simp only [t_c1104_d1064_584_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_530 : Tree := .layer 0x0 0x12f0c8a62417530e68ac2414bc32298905d4c39a2b09065e1914c482ea61cd1584832f0c8a62417530e68ac2419786453120ba9873456120cbc32298905d4c39a2b09040 [(324, .endScan 0x61951856642ac6d10c32a30ae18558da218654614c70ab1b440c32a306658558da20176a162238558da2051862333548ac6d104082c10386d4070d50ab1b4430412081c32a30a638558da20c10482070ca8c199615636882082a1022ed42c4470ab1b440),
(322, .endScan 0x6c0d0847742ac6d10d81a108f58558da21b034212e70ab1b44269e1914c482ea5e0d158482d81a107748558da20c2ea303138558da206c0d023b942ac6d109a876543210ba9786543210a0822103b034211eb0ab1b4410411081d81a109738558da2041044207606841cd6156368830415081c2ea303138558da20),
(321, .endScan 0x1b032811dc8ab1b4436065023d515636886c0ca04b9a2ac6d109a786453120ba9783456120cd3c32298905d4bc1a2b0907606501dd11563688607502bd222ac6d10c2e9403334558da2004d83c6ca8ab1b4420d81781b545636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c84334f0c8a62417530e68ac2419a786453120ba9873456120a082210381d40af488ab1b4408422082026c1e3654558da20820a040c1b02f036a8ac6d10410442076065023b91563688),
(304, .endScan 0x152f0c8a62417530e68ac241076063c15b158da2152f0c8a62417530e68ac241a9786453120ba9873456120d4bc32298905d4c39a2b0906a5e1914c482ea61cd15848352f0c8a62417530e68ac241076066153b158da209a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c84352f0c8a62417530e68ac241410502060d814f0a6c56368854bc32298905d4c39a2b0906a5e1914c482ea61cd15848352f0c8a62417530e68ac241),
(290, .endScan 0x4d8478d54ab1b44009b08f15695636884d3c32298905d4bc1a2b090669e1914c482ea5e0d15848334f0c8a6241752f068ac241026c23356a558da20026c26353a558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434210840818cd9d0a52ac6d109a786453120ba9873456120cd3c32298905d4c39a2b09060411081131c03d54a558da20),
(289, .endScan 0x185d28c0c4cab1b4430ba51815195636884d3c32298905d4bc1a2b090669e1914c482ea5e0d15848334f0c8a6241752f068ac241026d443566558da2134f0c8a6241752f068ac2419a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd3c32298905d4c39a2b090669e1914c482ea61cd15848334f0c8a62417530e68ac241c10542070ba5181899563688),
(261, .endScan 0x360650847a95636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214104420760650847a9563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_530_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [530]) t_c1104_d1064_584_548_530 = true := by
  simp only [t_c1104_d1064_584_548_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_529 : Tree := .layer 0x18841104410582070bb0853129563688 0x0 [(324, .endScan 0xb868756142ac6d10c0eb007958558da202e1a1d4270ab1b442e034c1d4615636880dac033a8c2ac6d10170c756148558da2030d0eac2b0ab1b4430d852858e15636880c44d98aac2ac6d10190c7306d9158da202e171cc450ab1b4428c3119d8a15636881082810231d6019d50ab1b4428414081170d0ea138558da21420a040dc06983a8c2ac6d10410582070d814c59615636882082c10386c2942c70ab1b44084140811889b31558558da2102090408c8639836c8ac6d10a10502045c343ab0a1563688),
(322, .endScan 0xba0188cec4558da217022619d88ab1b443606c105cd15636885986183b0a2ac6d10d858207714558da2005d8eae088ab1b4400d7199d11156368861489a0d5a2ac6d1002ec731158558da200e10c62abb2b1b44009ae39d1115636884d43b2a19085d4bc32a190848412081b81130cec4558da204209040ec0d820b9a2ac6d1021048207616081dc515636884082410206b8cce888ab1b4408412081c291341ab4558da2142088408384318aaecac6d10210482070a44d18d51563688),
(321, .endScan 0x6806a5eb115636886174a0b1a22ac6d10c26d411634558da20261acce828ab1b4430bac01e4615636880d40c5e9622ac6d10034b8e7444558da2185d8422568ab1b4400ba62c457156368841b085836acac6d109a876543210ba9786543210cd43b2a19085d4bc32a190850414081130d667414558da20420a840e175803c8c2ac6d10210882086a062f4b115636882082810206971ce888ab1b440842508102e98b115c558da20820a040c1b085836acac6d10410582070bb0858951563688),
(304, .endScan 0x3b0863155cac6d1007610c615b958da21884260e5372b1b4401d848c546e5636880d31183a8d8ac6d10986043d54a558da203418e62a362b1b4401d843054ee5636880c61183ab58ac6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420884083b0863155cac6d10810482060c86398a6c56368810824103884260e5372b1b4428411081076123151b958da2142088408d31183a8d8ac6d10a10442041d84318aae563688),
(290, .endScan 0x2e98e622a558da2005d31cc294ab1b44003a619d46c5636886d04083b8d2ac6d10c2e820791a558da202623662a94ab1b4400d31cc55295636880174c7089d2ac6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210942040ba63985295636884084210401d30cea362b1b4408415081c2e820791a558da20421204081a6398aa52ac6d10210942040ba63988a9563688),
(289, .endScan 0x30bb0850959563688617610a1632ac6d10d28c21193a558da21b50840e634ab1b4404cb519826c56368861760509632ac6d10c36a0c1546558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482076a1081cc6956368840824102265a8cc1362b1b4410416081c2ec0a12c6558da21020b040e1b5060aa32ac6d10410582070bb0850959563688),
(276, .endScan 0x60651b31542ac6d10c0ca366158558da2186d4182a70ab1b44341a841e86956368861ac103c8d2ac6d10c360631558558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c082c10386d418c550ab1b4420416081c36a0c1538558da20820a840e835083d0d2ac6d10210502070328d98aa1563688),
(274, .endScan 0x3522e99850ab1b4400bb52b31215636886c08ba0a9c2ac6d10b301b07518558da2185d440f230ab1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba978654321090828103a03a80f2b0ab1b4408416081d811741538558da20420a840e175103c8c2ac6d10410582070bb0298961563688),
(268, .endScan 0x185d6081e44ab1b4430bac1035895636886175820c992ac6d10c2a1231ae2558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842420a840e1758207912ac6d10210542070bac103c89563688),
(266, .endScan 0x5980d307512ac6d10b301a60d52558da2166034c2a64ab1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420a040d980d306a92ac6d10a1050206cc06983a89563688),
(265, .endScan 0xda094142e6558da2185d282868cab1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410502076825050b99563688),
(261, .endScan 0x30bb08531615636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542070ba50531a1563688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410582070bb0853129563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_529_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [529]) t_c1104_d1064_584_548_529 = true := by
  simp only [t_c1104_d1064_584_548_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_515 : Tree := .layer 0x88451044105820703b5810ae1563688 0x0 [(324, .endScan 0x395c068ec2ac6d10c0eb021738558da217058605d322b1b4430d6042bc6156368860758107ac2ac6d10c0ea10af48558da2036b02d5830ab1b44062b51a31615636880c7409dc2c2ac6d10190c7322d9158da20301a9675522b1b4401d701a3aa15636882082810381d6042e70ab1b4428412081b82c302e99158da20820a0408c7581662c2ac6d108104820462b0d6316156368840824102315a8d18b0ab1b4415219e688c42e269d5848d0342090408c8639916c8ac6d104105020703ac0857a1563688),
(322, .endScan 0x181d60c2b88ab1b44303ac1858d15636880d06a2e64a8ac6d10d05210af1d158da2181d60c1ca8ab1b44303a8c2b91156368861ac18570a2ac6d10131d468c54558da2006336744a8ab1b4420c31cc8b5456368860758057322ac6d109a876543210ba9786543210e082410381d60c2b88ab1b4430412081c0eb061634558da208208840e82908578e8ac6d10c104820703ac1839515636886082410386b0615c28ab1b4420412081131d468c54558da214209040c18639916a8ac6d10c104820703ac185711563688),
(321, .endScan 0x303b58057115636886076b00b1a2ac6d101a01ab3a95158da21a0d4815e2a2b1b44303b58039515636886076a057222ac6d10c36b00ae14558da20262b5118b8ab1b4400c54ce89715636884190c5916e8ac6d109a876543210ba9786543210cd43b2a19085d4bc32a1908484220821a01ab3a95158da208208840e83520578a8ac6d104105820703b502b9115636882082c10386d6015c28ab1b4428422081031533a25c558da214209040c190c5916e8ac6d104105820703b5805711563688),
(304, .endScan 0x20c8639916c5636884c103b314d8ac6d10982c302e9b158da2182d0419d34ab1b4420c86398a6c56368841903991758ac6d10190c7322cb158da2106431c45762b1b44302a0833ba95636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410582060d85299174563688508241033040ecc5362b1b4428412081982c302e9b158da214209040e0b410674d2ac6d10a10482060c8639916c563688),
(290, .endScan 0x62a6ce894ab1b440439619d06c563688613608174d8ac6d10d06210af1b158da20062a6cc4b4ab1b4400c56ce89295636880c44c9e12d2ac6d10031536a23a558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434211040818a9b3a252ac6d1021048204439619d06c56368820822103a0c4215e362b1b44104150811a9982784a558da2142110408054d9d1352ac6d10a10882040c54d9d129563688),
(289, .endScan 0x6a56806729563688098ad4681d2ac6d101a05a8cc9b158da20265a8d1834ab1b4404c56a331295636880d4ac266252ac6d10132d468c1a558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10882046816a3326c56368840824102265a8d1834ab1b44284120811a9584cc4a558da2102090408996a3460d2ac6d10810482044c56a34629563688),
(276, .endScan 0x30dac08570956368861b5810b192ac6d10d061550f13158da2186a4215e322b1b4430dac08394956368861b50857212ac6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850416081c36b021632558da20820a840e83508178d8ac6d10410582070dac085709563688),
(274, .endScan 0x181da842b90ab1b44303b50858e156368861360a864d8ac6d10d06a10af13158da2181da841cb0ab1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210a0828103a03a842bd0ab1b4410416081c0ed421638558da20820a040e83508578c2ac6d104105820703b5085721563688),
(273, .endScan 0x303b58107295636886076b0211d2ac6d10b305860e93158da21a0d4841e362b1b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190850416081c26d420c9b158da208208840ec2521074ccac6d104105820703b5810729563688),
(268, .endScan 0x341a908578c5636886835210b998ac6d10b82123c2e2558da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214104420741a908578c563688),
(266, .endScan 0x1660b0c0ba62b1b442cc16181acc5636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8434209040d982c302e98ac6d10a1048206cc1618174c563688),
(265, .endScan 0x303b5810b195636884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214105820703b5810b19563688),
(261, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864214105820703b5810ae1563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_515_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [515]) t_c1104_d1064_584_548_515 = true := by
  simp only [t_c1104_d1064_584_548_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_324 : Tree := .layer 0x0 0x0 [(304, .endScan 0xc8639c06d8ac6d10190c73829b158da214cf128a64217512eac68421a6789453210ba8975634210d33c4a299085d44bab1a10846431cc1b2c56368814cf128a64217512eac68421a6789453210ba89756342108d842f03558ac6d10533c4a299085d44bab1a108699e2514c842ea25d58d08434cf128a64217512eac68421),
(290, .endScan 0xa4567892310b89a75612340d22b3c491885c4d3ab091a045d884f086c563688522b3c491885c4d3ab091a042e18e60a962b1b440a4567892310b89a75612340d22b3c491885c4d3ab091a045c31c588ac5636881d952a608c42e2a5d9484d02eca953046217152eca42861),
(289, .endScan 0x30c2c2a839c563688618585518b8ac6d10176a42c217158da20305ae8c8362b1b44065a8d1826c56368861858503ab8ac6d10c30a550747158da218217606c2e2b1b4405c31d0155c5636880c863a036b8ac6d10c30b0d0727158da2146c40c6c4e2b1b4420412081182d74641b158da2102090408b961a114b8ac6d10410502070c2c2a839c563688),
(274, .endScan 0x186546159862b1b4430ca8c2b84c56368861951853198ac6d1030ca8c1994c56368805da85888cc56368803018b3ac562b1b440820b040e1b50853198ac6d10),
(273, .endScan 0x2e1a1d58462b1b44303ac01e54c5636880b868750998ac6d10b80d307513158da2186b020f1362b1b4405c31d5850c5636880c343ab0a98ac6d10c3614a1633158da203113662aa62b1b4406431cc594c5636880b85c731118ac6d10a30c467623158da20820a0408c358b320d8ac6d10a10502045c343ab08c563688),
(266, .endScan 0x180d758ca3158da20305aeb18262b1b44060b5d610cc5636882e0b0c19b0c5636880305ae8c8a62b1b440170bb16223158da20),
(265, .endScan 0x176a427843158da21865480e6a62b1b44060b5d6105c56368861ac085c4b8ac6d10176a426263158da202ed42784262b1b4406570ce884c5636880bb52161198ac6d10176213c253158da218207662ca62b1b4405c2e38889c56368851b101eb118ac6d10410542045da909e10c563688),
(259, .endScan 0x180d4eb195158da202e588ce0362b1b443518414bc5456368861ac0857898ac6d10072b80cec3158da200e540d1dc62b1b4430d410e6a5456368851b085605d8ac6d1018e813b853158da203218e701b62b1b4428c342332ac56368803ae0347518ac6d10810482041cae03474c563688),
(194, .endScan 0xbb102e70a8ac6d10a36203d615158da20c30a456745158da20a362063635158da20),
(193, .endScan 0x170bb16215158da2186b00af12a2b1b4430c29741d145636880c2e3ab10a8ac6d10170c716255158da203610bc0daa2b1b4405c2e38b114563688),
(176, .endScan 0xc863991658ac6d10190c73829b158da218207662c362b1b440),
(162, .endScan 0x6a01d8468d8ac6d10176213c21b158da201889b3151b158da20),
(161, .endScan 0x60b5d1906c5636880cb51a304d8ac6d10c30a550747158da218217606c2e2b1b4430c2c2a839c563688),
(148, .endScan 0x61a821cd518ac6d10c151b094b3158da20),
(146, .endScan 0x5c302b074c8ac6d10072a33a21d158da20),
(145, .endScan 0xb82c306699158da2186b020f1362b1b4430c8522b3a4563688),
(140, .endScan 0x61a90857a18ac6d10),
(138, .endScan 0x5c069816a98ac6d10),
(137, .endScan 0x5da909e10c563688),
(133, .endScan 0x60b53ac60c563688),
(131, .endScan 0x5cb102e664563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_324_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [324]) t_c1104_d1064_584_548_324 = true := by
  simp only [t_c1104_d1064_584_548_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_322 : Tree := .layer 0x0 0x8976543210ba978654321080 [(304, .endScan 0x14cf128a64217512eac68241070863c15b958da214cf128a64217512eac68241a6789453210ba8975634120d33c4a299085d44bab1a09041c218c55ae56368814cf128a64217512eac68241a6789453210ba8975634120c1842f0355cac6d1098a76543210ba9786543210d33c4a299085d44bab1a090699e2514c842ea25d58d04834cf128a64217512eac68241),
(289, .endScan 0xa26c0cc0d6958da2144d819852d2b1b44043ae1a885a5636886d4090338d4ac6d10136a34609a958da2144d8180dcd2b1b4400bb1981b1a56368851b03303634ac6d100319b510d6958da200e10cc2aaf2b1b4428c7403531a5636884c53b2a19085d4bc32a190860412081136a34609a958da210209040d1b03303634ac6d108104820689b033035a563688),
(276, .endScan 0x26b80d1d252b1b4404d701a334a56368809ae19d1094ac6d1004d7019d30a56368828d81981ae25636881411360e9992b1b442629d950c842ea5e1950c8438209040e1a9198b0c4ac6d10),
(273, .endScan 0x6830a456744ac6d10d06148af18958da2021d70cc4352b1b4404c35d590625636886c2908398d8ac6d10d060456758958da2026b80ce9312b1b44289b0301af2563688018cd9886d4ac6d10830c731652958da2006366ce8852b1b442629d950c842ea5e1950c8428208840ec2908398d8ac6d1081048207418522b3a2563688),
(268, .endScan 0xd852108ee3158da21b0a4211ea62b1b4436148425ccc5636883614841dd0c563688026d468c1a52b1b440d852047723158da21314eca86421752f0ca86421),
(265, .endScan 0x43ae19d10a56368850768331614ac6d10b30c308696958da21b0a4212e2e2b1b44043ae19894a5636886135198b094ac6d10135c33a212958da2021d70d44652b1b44003b0cec54c5636884c01d98b294ac6d10031b363446958da21314eca86421752f0ca864212104820443ae19d10a563688),
(261, .endScan 0x4bb102e70a563688507683314c4ac6d10b30c308e92958da21b0a4211e362b1b443418522bd0a563688097602e7094ac6d10136205ce52958da2144d81985652b1b4400c66ce8362563688038431e0adcac6d10a31d0318ca958da21314eca86421752f0ca86421a10482044bb102e70a563688),
(193, .endScan 0xb30c04669c958da21b0a408ee2a2b1b4430846a1e3625636886044cc8d6c4ac6d101a0c5dc458958da210610bc0dab2b1b4428c740c6a62563688),
(176, .endScan 0x38431e155cac6d10830c73829a958da213007662c352b1b440),
(162, .endScan 0x13639d10d4ac6d1000ec33b11b158da20026c73161a958da20),
(161, .endScan 0x36a04819c6a56368809b51a304d4ac6d1002ec6606c6958da2146c0cc0d8d2b1b44289b033035a563688),
(148, .endScan 0x9b501e3614ac6d10c352331618958da20),
(146, .endScan 0x683022c78d4ac6d10c0ea231718958da20),
(145, .endScan 0x130d756418958da21b0a420ee322b1b443418522b3a2563688),
(140, .endScan 0x6c290847718ac6d10),
(138, .endScan 0x59861817294ac6d10),
(137, .endScan 0x43ae19d10a563688),
(133, .endScan 0x4bb102e70a563688),
(131, .endScan 0x4bb102e662563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [322]) t_c1104_d1064_584_548_322 = true := by
  simp only [t_c1104_d1064_584_548_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_321 : Tree := .layer 0x410542046a65c3460a563688 0x8976543210ba9786543210c4bb2a19085d4bc32a190840 [(304, .endScan 0x20d842f036a56368841b085e14d4ac6d10982073161b958da2106c23c0d352b1b440698811d46e56368841b08583754ac6d1083605e06ca958da203610bc25352b1b4420d84381aea5636880c61023ab5cac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19085da2a550c482ea25d0d94482ed152a862417512e86ca421410502060d842f036a563688),
(290, .endScan 0x6a44cf086a5636880d4899e0654ac6d1000e983b11b958da21a51802f4352b1b443610811dc6a5636880d489988754ac6d1012ec1e221a958da2031133c21b52b1b4406a44d842ea5636886220c23a754ac6d1098a76543210ba9786543210cc53b2a19085d4bc32a190850411081d84204771a958da2082088408c262e6a0d4ac6d10410542046a44cf086a563688),
(276, .endScan 0x6970d1d252b1b4400d2e1ab30a56368861b5218b0c4ac6d10d061687a12958da2186a40af4312b1b4400d2e19d30a56368861a50c1b8c4ac6d10a34c0e06b8958da2031133c21b52b1b4406c21784b4a5636884c53b2a19085d4bc32a19086629d950c842ea5e1950c842eca915226417152e8642ca1810882080d2e1a3a4a563688),
(274, .endScan 0x185d2860cc52b1b4430ba50c1d0a5636880976a1e1094ac6d10130d756418958da21b09408ee252b1b4430ba5019d0a56368861a50c1ba14ac6d10c26809173a958da2025d83c44a52b1b4420d81781b625636884c53b2a19085d4bc32a19086629d950c842ea5e1950c842eca915226417152e8624ca1410542070ba50c198a563688),
(268, .endScan 0xd84a408ee2958da21b094811ea52b1b4436129025cca5636885c108f0a718ac6d10d84a407742958da21b09408ee252b1b4430d4815e90a5636880d568330698ac6d10d842047752958da2034c408eaa72b1b442629d950c842ea5e1950c843314eca86421752f0ca86421410442076129023b8a563688),
(266, .endScan 0xd28d402f42958da21a1185a1cc52b1b4434230b468ca56368851260f03714ac6d10130d667412958da20261aeac8852b1b4434185a1e84a5636886d421033a98ac6d10d28c017a52958da2106c23c0da52b1b442629d950c842ea5e1950c843314eca86421752f0ca86421410442074230b43d0a563688),
(176, .endScan 0xec21785562b1b4420c862e0a6e5636884c10398b0dcac6d1083611e069a958da2034c408ea372b1b4420d842f036a563688),
(162, .endScan 0x35131730352b1b44003a60ec46e5636886c21023b8d4ac6d101a898bd01a958da203098b9a8352b1b4406a44cf086a563688),
(161, .endScan 0x36a10819c6c5636880d5683304d8ac6d10c268091756958da2146981c0d8d2b1b44289a607035a563688),
(148, .endScan 0xc65c3560c4ac6d10c36a431618958da21a0d402f4352b1b4400d2e1a3a4a563688),
(146, .endScan 0x6174a183a14ac6d10d06d40a632958da2185d402f2322b1b4430ba50c198a563688),
(145, .endScan 0x130d66641a958da21b09480ee312b1b4406a65c33062563688),
(140, .endScan 0x1b094811dc52b1b4436129023b8a563688),
(138, .endScan 0x261acc58a52b1b4434230b43d0a563688),
(137, .endScan 0x4bb521e10a563688),
(133, .endScan 0x3a5c35662563688),
(131, .endScan 0x6a65c3460a563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [321]) t_c1104_d1064_584_548_321 = true := by
  simp only [t_c1104_d1064_584_548_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_304 : Tree := .layer 0x0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(268, .endScan 0xd31184751aac6d101a62308d53558da214ed30a862417512e86ca421a7698543120ba8974365210d3b4c2a18905d44ba1b290869da6150c482ea25d0d948434ed30a862417512e86ca4211a03b41533558da2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed30a862417512e86ca421),
(266, .endScan 0x14ed30a862417512e86ca241076123c153558da214ed30a862417512e86ca241a7698543120ba8974365120d3b4c2a18905d44ba1b289069da6150c482ea25d0d944834ed30a862417512e86ca2410761261533558da2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed30a862417512e86ca241),
(265, .endScan 0x26081d98b0d5636884c103b3129aac6d10982c303617558da2034c4612a2eab1b4431084c1cb8d5636884c10d98b09aac6d10c20383d543558da2026588c2c66ab1b4406308c2559d5636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482066081d98b0d563688),
(261, .endScan 0x20c8639c14d5636886210983d4caac6d108321b38293558da2032d0605d32ab1b4420c86398b0d56368841b029e161aac6d101b0853c299558da2106431d0566ab1b4420c88c23b8d5636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482060c8639c14d563688),
(259, .endScan 0x1d8431e1555636886820383d4aaac6d10076123c295558da2034c4611d2aab1b4401d84318b9556368803b031e162aac6d101a0c738295558da200ec219856aab1b4406308c23b955636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10442041d8431e155563688),
(162, .endScan 0x419118474eaac6d10132233161d558da2018a830729d558da20),
(161, .endScan 0x1d8498545d5636880d01da0a8baac6d100760661547558da203610ac252eab1b4401d84330a9d563688),
(148, .endScan 0xd8429e129aac6d10c20383d519558da20),
(146, .endScan 0x41b029e14caac6d10c42183d299558da20),
(145, .endScan 0x74c307519558da2034c460ea32ab1b4401d84318ab5563688),
(140, .endScan 0xd31184751aac6d10),
(138, .endScan 0x3b089e161aac6d10),
(137, .endScan 0x26081d98b0d563688),
(133, .endScan 0x1d8431e0ad563688),
(131, .endScan 0x1d8431e155563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_304_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [304]) t_c1104_d1064_584_548_304 = true := by
  simp only [t_c1104_d1064_584_548_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_290 : Tree := .layer 0x0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x1b431e151aac6d10036863c153558da2026d007aa26ab1b4400368631563558da200368661533558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842421204101b111ea8caac6d10),
(273, .endScan 0x5d31cc446ab1b4400ba639850d5636880074c33a8caac6d10da08107713558da2185d040f226ab1b4404c46cc550d56368801a6398aa1aac6d1002e98e1133558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8428208840ec21083b8caac6d10210942040ba639888d563688),
(268, .endScan 0x36108423b8d5636886c210847a9aac6d10d842109733558da20d842107743558da200d01d30a99aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xe9867623558da2001d30cea86ab1b4434a3040e85d5636886c21084b8baac6d1000e9867153558da2001d06762c6ab1b4400d30cec44d5636886174230899aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a108420803a619d88d563688),
(261, .endScan 0x2ed0c7823558da2001d30cea32ab1b4434a3040b8755636886c2108578caac6d1002ed0c6163558da2005d8c78286ab1b4400d31ce850d5636880176866099aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810942040bb431e08d563688),
(161, .endScan 0xbb498145d5636880d01d30a8baac6d10026c263517558da2006d0cc2a2eab1b4400bb433029d563688),
(148, .endScan 0x1b431e151aac6d10036223d519558da20),
(146, .endScan 0x13611e2a9aac6d101885a3d419558da20),
(145, .endScan 0xda88106719558da21b08420ee32ab1b4400bb43182b5563688),
(140, .endScan 0x6c21084771aac6d10),
(138, .endScan 0x6946081731aac6d10),
(137, .endScan 0x3a619d88d563688),
(133, .endScan 0xbb431e08d563688),
(131, .endScan 0xbb431e055563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [290]) t_c1104_d1064_584_548_290 = true := by
  simp only [t_c1104_d1064_584_548_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_289 : Tree := .layer 0x8105820709b5065053563688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x61a50751116ac6d10c34a0ea142d58da2006970d6225ab1b443610541cc4d5636880d350b304caac6d10c34a0e1152d58da200694ea22c5ab1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca915226417152e8642ac1c10442070d283a888b563688),
(274, .endScan 0x172c6606c6ac6d1002e58cc298d58da2185d28c2225ab1b4434a3005e4655636880d66033889aac6d10c2e40e1298d58da2146c0ac2531ab1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca915226417152e8624ac1810882040b96330363563688),
(268, .endScan 0x4cb51a304d5636880d56806661aac6d10132d4680b3558da2170424c29c5ab1b4404cb519830d5636880d56133061aac6d10116a3460e3558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482044cb51a304d563688),
(266, .endScan 0x34a3080bc8d56368869461016b1aac6d10c2ec240533558da2184d44a0ac5ab1b4436a1081cc4d563688694600bca1aac6d10d061017953558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502074a3080bc8d563688),
(148, .endScan 0x61a50751116ac6d10c36a441518d58da21b082a0ce32ab1b4430d283a888b563688),
(146, .endScan 0x176a6608c6ac6d1010ed40d518d58da2035584cc132ab1b4400b96330363563688),
(145, .endScan 0x1305ae6419558da20265a8cc132ab1b44309b50602ab563688),
(140, .endScan 0x3598819c46ab1b4404cb51a304d563688),
(138, .endScan 0x3113519a86ab1b4434a3080bc8d563688),
(137, .endScan 0x30ba523088b563688),
(133, .endScan 0x309b506508b563688),
(131, .endScan 0x309b5065053563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [289]) t_c1104_d1064_584_548_289 = true := by
  simp only [t_c1104_d1064_584_548_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_276 : Tree := .layer 0x0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108 [(266, .endScan 0xd06a102f43558da21a0d4205cc6ab1b44341a840e8cd563688341a841e84d5636882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xc36a4462a3158da2186d488c2a62b1b44341a842e85956368861a9105c8b8ac6d10036a447563158da2186d4462a262b1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070da9118a8c563688),
(259, .endScan 0xc0ea4415e5158da2006970cec28ab1b44341a842bc6156368861a910578a8ac6d10c0ea440f55158da2181d4415e2a2b1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104420703a9105794563688),
(146, .endScan 0x60751056b18ac6d10136a03d518558da20),
(145, .endScan 0xd061457918558da2186a440f2362b1b44303a9103cac563688),
(140, .endScan 0x61a91057918ac6d10),
(138, .endScan 0x58069816a9cac6d10),
(137, .endScan 0xd2e19d889563688),
(133, .endScan 0x303a91056b4563688),
(131, .endScan 0x303a9105794563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [276]) t_c1104_d1064_584_548_276 = true := by
  simp only [t_c1104_d1064_584_548_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_274 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108 [(268, .endScan 0xc2ea202f23158da2185d4405ac62b1b4430ba880e4cc56368830ba881e44c5636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0x43b501ea8c5636880074a33aa1cac6d10b30c160697158da21b094212e2cab1b44043b501d58c5636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212105020443b501ea8c563688),
(261, .endScan 0x360650847a95636880174c13d4c2ac6d10b30c160e93158da21b094211e34ab1b4436065083d295636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104420760650847a9563688),
(145, .endScan 0x130d56641b158da21b09420ee30ab1b4436065083ba1563688),
(140, .endScan 0x6c250847712ac6d10),
(138, .endScan 0x5980d816a98ac6d10),
(137, .endScan 0x30ba5198889563688),
(133, .endScan 0x360650847a9563688),
(131, .endScan 0x36065084771563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [274]) t_c1104_d1064_584_548_274 = true := by
  simp only [t_c1104_d1064_584_548_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_273 : Tree := .layer 0x410442076065210774563688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xd84a420ee3158da21b094841ea62b1b4436129085ccc5636885c10918a71cac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442076129083b8c563688),
(266, .endScan 0xd08c28af23158da21660b0c1d262b1b442cc16181acc56368861650983b18ac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181048206cc1618334c563688),
(140, .endScan 0x1b094841dc62b1b4436129083b8c563688),
(138, .endScan 0x166034c1aa4ab1b442cc1618334c563688),
(137, .endScan 0x3a5c3388d563688),
(133, .endScan 0x360652107ac563688),
(131, .endScan 0x36065210774563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [273]) t_c1104_d1064_584_548_273 = true := by
  simp only [t_c1104_d1064_584_548_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_268 : Tree := .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x361290847715636886c2521095e2ac6d10d0217322e8558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442076129084771563688),
(138, .endScan 0x6c0589d0662ac6d10),
(137, .endScan 0x36129084b99563688),
(133, .endScan 0x361290847a9563688),
(131, .endScan 0x36129084771563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [268]) t_c1104_d1064_584_548_268 = true := by
  simp only [t_c1104_d1064_584_548_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_266 : Tree := .layer 0x0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xb301a605aa558da2166034c0a74ab1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206cc069816a9563688),
(137, .endScan 0x4c16bac219563688),
(133, .endScan 0x4c16bac609563688),
(131, .endScan 0x4c06bac651563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [266]) t_c1104_d1064_584_548_266 = true := by
  simp only [t_c1104_d1064_584_548_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_265 : Tree := .layer 0xc10542070ba5233111563688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0xba6213d61563688),
(131, .endScan 0x30ba5233111563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [265]) t_c1104_d1064_584_548_265 = true := by
  simp only [t_c1104_d1064_584_548_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_261 : Tree := .layer 0x4104420760652108f5563688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x360652108f5563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [261]) t_c1104_d1064_584_548_261 = true := by
  simp only [t_c1104_d1064_584_548_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548_259 : Tree := .layer 0x4104420760652108ee563688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) ++ [259]) t_c1104_d1064_584_548_259 = true := by
  simp only [t_c1104_d1064_584_548_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_548 : Tree := .layer 0x0 0x0 [(530, t_c1104_d1064_584_548_530), (529, t_c1104_d1064_584_548_529), (515, t_c1104_d1064_584_548_515), (324, t_c1104_d1064_584_548_324), (322, t_c1104_d1064_584_548_322), (321, t_c1104_d1064_584_548_321), (304, t_c1104_d1064_584_548_304), (290, t_c1104_d1064_584_548_290), (289, t_c1104_d1064_584_548_289), (276, t_c1104_d1064_584_548_276), (274, t_c1104_d1064_584_548_274), (273, t_c1104_d1064_584_548_273), (268, t_c1104_d1064_584_548_268), (266, t_c1104_d1064_584_548_266), (265, t_c1104_d1064_584_548_265), (261, t_c1104_d1064_584_548_261), (259, t_c1104_d1064_584_548_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_548_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [548]) t_c1104_d1064_584_548 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_584_548_530_ok, t_c1104_d1064_584_548_529_ok, t_c1104_d1064_584_548_515_ok, t_c1104_d1064_584_548_324_ok, t_c1104_d1064_584_548_322_ok, t_c1104_d1064_584_548_321_ok, t_c1104_d1064_584_548_304_ok, t_c1104_d1064_584_548_290_ok, t_c1104_d1064_584_548_289_ok, t_c1104_d1064_584_548_276_ok, t_c1104_d1064_584_548_274_ok, t_c1104_d1064_584_548_273_ok, t_c1104_d1064_584_548_268_ok, t_c1104_d1064_584_548_266_ok, t_c1104_d1064_584_548_265_ok, t_c1104_d1064_584_548_261_ok, t_c1104_d1064_584_548_259_ok, Bool.and_self]

private def t_c1104_d1064_584_545_324 : Tree := .layer 0x4105420453a6a0670a563688 0xed128a64217512eac68421 [(290, .endScan 0x3087102bd2a563688610e2057354ac6d10c21c40ba3a958da20351a4cc8352b1b443098815e86a563688610e203d2d4ac6d10c2e430661b158da21810760ec952b1b44051a19991aa5636886206286b2a8ec6d1018813674ca958da2184240af4d52b1b441d952a608c42e2a5d9484d02eca953046217152eca4286141044207087102bd2a563688),
(274, .endScan 0x1a830611ea52b1b4435060c23b8a5636886a0c184d594ac6d10d48c207a98958da2184d40af4252b1b4435060c1eb0a56368851a60333614ac6d10c2e4306653158da2188c0c0f5b12b1b443118119cb625636880a70c731644ac6d10d411847ac2958da208208840ea0c184d594ac6d10410442075060c23d4a563688),
(273, .endScan 0x29d3501c392b1b44053a6a033325636880a74d4085e4ac6d10d48420731b958da2184d480f4352b1b4435060c1ea625636880ba6a0384e4ac6d10c21c407a5a958da2186c210e5a52b1b443118421cb725636880a70d0b1664ac6d1014ed4070cc958da214208840ea4210398dcac6d104105420453a6a03872563688),
(266, .endScan 0xd48c240f52958da21a908415e872b1b4435230906aca56368861351282b14ec6d10d484207353958da21a91840f5852b1b443508415cc4e5636880d469332294ac6d10c461207ad2958da2188c20ce5a52b1b4406a3599910a5636886a4082b991cac6d10410442075230903d4a563688),
(265, .endScan 0x14e9a81a16958da2029d350318d2b1b4435230906a5a5636886135205d0b4ac6d1014e9a810e6958da21a83061352d2b1b4405d3503425a563688610e205d2b4ac6d10c4610c1ad6958da2188c211a5ad2b1b4405386870b1a5636880a76a068634ac6d104105420453a6a0685a563688),
(259, .endScan 0x14e9a819c2958da2029d35034652b1b4435230903c6a563688613520578c4ac6d1014e9a80e62958da21a910611ea52b1b4405d3503384a563688610e2057ac4ac6d10c4610c0f5a958da2188c2119cb52b1b440538687312a5636880a76a067214ac6d104105420453a6a0670a563688),
(194, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18906a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a1890453b5033862563688),
(193, .endScan 0xd46b3320c4ac6d10c2eb007898958da202c0b1cc8b32b1b4405c34398a625636880c409b3a6c4ac6d10c461087ad8958da21a08310cdb92b1b4405386873162563688),
(176, .endScan 0x18842619d362b1b4434106383a6a563688623084695d4ac6d10876a9543120ba7984365120c3b54aa18905d3cc21b29087118423396a563688),
(164, .endScan 0x1a0c2905e952b1b4431184306aea5636886230903d4d4ac6d10c36108729a958da2181430af4362b1b4431184303d6a563688),
(162, .endScan 0x185226c19952b1b443087102e8ea563688613102bd0d4ac6d10c26c08761a958da2186d00ae1352b1b443087102bd2a563688),
(148, .endScan 0x606518578c4ac6d10174d40d0b2958da21a8c282f4312b1b4405d3503384a563688),
(146, .endScan 0x5c0c1867614ac6d10d418309ab2958da2035d40ce1312b1b4435060c23d4a563688),
(145, .endScan 0xd48420731b958da2184d480f4352b1b44053a6a03872563688),
(140, .endScan 0x34d4819d852b1b44309a902bd0a563688),
(138, .endScan 0x2e135c58852b1b4435230903d4a563688),
(137, .endScan 0x53a6a0685a563688),
(133, .endScan 0x53a6a06662563688),
(131, .endScan 0x53a6a0670a563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_324_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [324]) t_c1104_d1064_584_545_324 = true := by
  simp only [t_c1104_d1064_584_545_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_321 : Tree := .layer 0x41054207214eb0078c563688 0x112eca86421752f0ca864210 [(304, .endScan 0x26210c4396e563688533c4a299085d44bab1a108699e2514c842ea25d58d084301d9022cd53b1b441610621ca6e563688533c4a299085d44bab1a1086629d950c842ea5e1950c8434cf128a64217512eac68421a10442066210c43b2e563688),
(292, .endScan 0x32230843d6c5636886d0207074d8ac6d10c88c211abb158da21b40850ce362b1b44068b519826c5636880d0ad430758ac6d10c88c087acb158da2190c210f5362b1b44068551983ac56368803b0870aaa8ec6d1098a76543210ba9786543120cc53b2a19085d4bc32a190860415081da0428671b158da2102088408d0ac3314d8ac6d10410442072230843d6c563688),
(276, .endScan 0x1602cd9d262b1b44321b580334c5636880586b0ea198ac6d10ca8c207a93158da2016d60cc1362b1b4402b86858b8c5636880586a73a218ac6d10c86d0074d3158da20161a1cc5a62b1b4410c3421cb4e5636884c53b2a19085d4bc32a18906629d950c842ea5e1950c842eca915226417152e8642ca1410442042c35873a0c563688),
(268, .endScan 0xc85d600f13158da21b08a901ea62b1b44321758062cc5636885980530a714ec6d100b5d6060e3158da2190ba80f1862b1b4402dac19834c563688642e803c698ac6d101a2d4660d3158da20869880e5a72b1b442629d950c842ea5e1950c483314eca86421752f0ca86421410542072175803c4c563688),
(176, .endScan 0xb410621d372b1b4426210c458ee56368843b54aa18905d3cc21b290866210c43b2e563688),
(164, .endScan 0x342b5198362b1b4432230846aec5636886d0214338d8ac6d101a15a860eb158da21b40860cd362b1b4432230843d6c563688),
(148, .endScan 0x58eb0660d8ac6d100b1d60c0bb158da21b50850ce322b1b4402c7583306c563688),
(145, .endScan 0x16bac0c13a2b1b4402d46b0b234563688),
(140, .endScan 0x358b1198a62b1b4432175803c4c563688),
(137, .endScan 0x3214eb00c5c563688),
(133, .endScan 0x36b0214878c563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [321]) t_c1104_d1064_584_545_321 = true := by
  simp only [t_c1104_d1064_584_545_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_304 : Tree := .layer 0x41044205623084672d563688 0x112eca86421752f0ca864218976543210ba97865432108ed30a862417512e86ca421 [(265, .endScan 0x2c46108d63aac6d10a7698543120ba8974365210d3b4c2a18905d44ba1b290869da6150c482ea25d0d9484226588c2c46bb1b442629d950c842ea5e1950c843314eca86421752f0ca8642141044205623084695d563688),
(261, .endScan 0x16820c7074d5636882d0418e159aac6d105a08360e93558da2086988c1d32ab1b4416820383b8d5636882d041b0749aac6d1058418e0ec3558da210620ed054abb1b4420c863a0a8d7636884c53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421410502056820c7074d563688),
(164, .endScan 0x106c21581aabb1b4404cb118585576368803b0930a8aaec6d1007610c15655d8da200ec0cc2a8abb1b4401d84330a95763688),
(148, .endScan 0x2c20c70729aac6d1058418e12b3558da20b0c803ac32bb1b441610638394d563688),
(145, .endScan 0x106c880d532eb1b4416230843975563688),
(140, .endScan 0x106588c1d86ab1b4420cb1183b0d563688),
(137, .endScan 0x1623084695d563688),
(133, .endScan 0x16230846765563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_304_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [304]) t_c1104_d1064_584_545_304 = true := by
  simp only [t_c1104_d1064_584_545_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_292 : Tree := .layer 0xc1044207039087072d563688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c8420 [(274, .endScan 0x1b408615986ab1b4436810c2b84d5636886d02185319aac6d10c88c207a99558da2026586ac426ab1b4434050c1eb0d5636886c10c2b321aac6d101314356263558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843420b040ed02185319aac6d10a10582076810c2b30d563688),
(273, .endScan 0x190d8421ca6ab1b44321b0843b0d5636886436108959aac6d10ca0c287a13558da20345a88c13aab1b44321b021cb0d5636886430a43d21aac6d101a154460ed558da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a18906629d950c842ea5e1950c843020a8408982d7320caac6d104105820721b084394d563688),
(266, .endScan 0xc88c240f53558da21b108415e86ab1b4430390984acd56368861351282b14ec6d10d884207353558da21911840f586ab1b443608415cc4d56368809829ab231aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421410442072230903d4d563688),
(265, .endScan 0xc0e421c257558da2181c843858eab1b4430390984a5d5636880d16a2604baac6d10c86c211297558da2181c81c258eab1b4430c84384a5d5636880d0aa26073aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421c1044207039087095d563688),
(259, .endScan 0xc26429c199558da2184c8538172ab1b4406816a332655636880996835609aac6d10ca0c290f19558da2184c81c19b2ab1b443608422b875563688098a835631aac6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421c10542070990a70665563688),
(162, .endScan 0x544bb2a19085d4bc32a18906a25d950c842ea5e1950c483512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a189046855133075563688),
(148, .endScan 0x6190870729aac6d10c3210e12b3558da21b042c0ce32ab1b4430c8438394d563688),
(146, .endScan 0x683204578caac6d10c0e40e12b9558da2026586ac132ab1b4430390383965563688),
(145, .endScan 0xd88420731b558da20345a88c13aab1b44321b084394d563688),
(140, .endScan 0x265a8c5886ab1b44068b513304d563688),
(138, .endScan 0x310b419d86ab1b4432230903d4d563688),
(137, .endScan 0x3039087095d563688),
(133, .endScan 0x30390870765563688),
(131, .endScan 0x3039087072d563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [292]) t_c1104_d1064_584_545_292 = true := by
  simp only [t_c1104_d1064_584_545_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_276 : Tree := .layer 0x4104420720752057a4563688 0x112eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca862418976543210ba97865432108 [(266, .endScan 0xda842c0ce3158da21b508581e262b1b4436a10b01ccc56368860b51282b18ec6d101a85ac6463158da21b50840cea62b1b442629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421810542076a10b0338c563688),
(265, .endScan 0xc81d481747158da21903a902cce2b1b4436a1082cc595636886435205d0b8ac6d10c81d481a57158da21903a81742e2b1b442629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421410442072075205d1c563688),
(259, .endScan 0xd8156005cd558da21b02ac00c7aab1b4436a1082b8715636886c1522074e8ac6d10d815600e1d558da21b02a805c9aab1b442629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421210542076055801735563688),
(146, .endScan 0x1512eca86421752f0ca86241a8976543210ba9786543120d44bb2a19085d4bc32a18907207502bd0c563688),
(145, .endScan 0xda8420731a558da2190d480f4362b1b4432075203d2c563688),
(140, .endScan 0x16d4819d862b1b44321a902bd0c563688),
(138, .endScan 0x350b419d84ab1b4436a1082b989563688),
(137, .endScan 0x32075205d1c563688),
(133, .endScan 0x32075205734563688),
(131, .endScan 0x320752057a4563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [276]) t_c1104_d1064_584_545_276 = true := by
  simp only [t_c1104_d1064_584_545_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_273 : Tree := .layer 0x41044207210ea407a5563688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(268, .endScan 0xc84d480f43558da21909a901cc6ab1b44321352068cd5636886c84150a718ec6d1098a76543210ba9786543120cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421410442072135203d0d563688),
(140, .endScan 0x169a901d872b1b4432135203d0d563688),
(137, .endScan 0x3210ea40d1d563688),
(133, .endScan 0x3210ea40735563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [273]) t_c1104_d1064_584_545_273 = true := by
  simp only [t_c1104_d1064_584_545_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_268 : Tree := .layer 0x4104420721352057a1563688 0x225d950c842ea5e1950c84312eca86421752f0ca862418976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c842 [(259, .endScan 0x2d3520676156368805a6a40d5c2ac6d10d9016422e45d8da21314eca86421752f0ca8642198a76543210ba9786543120cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c483314eca86421752f0ca86421410442042d35206761563688),
(138, .endScan 0x544bb2a19085d4bc32a18906cc028b0a71763688),
(137, .endScan 0x32135205d19563688),
(133, .endScan 0x32135205731563688),
(131, .endScan 0x321352057a1563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [268]) t_c1104_d1064_584_545_268 = true := by
  simp only [t_c1104_d1064_584_545_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_265 : Tree := .layer 0x41044207210ea40ba3563688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x3210ea40b33563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [265]) t_c1104_d1064_584_545_265 = true := by
  simp only [t_c1104_d1064_584_545_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545_261 : Tree := .layer 0x41044207210ea40ae6563688 0x8976543210ba9786543210c4bb2a19085d4bc32a1890625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543120c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c48312eca86421752f0ca86421 [(131, .endScan 0x3210ea40ae6563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) ++ [261]) t_c1104_d1064_584_545_261 = true := by
  simp only [t_c1104_d1064_584_545_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_545 : Tree := .layer 0x0 0xf0c8a62417530e68ac421 [(324, t_c1104_d1064_584_545_324), (321, t_c1104_d1064_584_545_321), (304, t_c1104_d1064_584_545_304), (292, t_c1104_d1064_584_545_292), (276, t_c1104_d1064_584_545_276), (273, t_c1104_d1064_584_545_273), (268, t_c1104_d1064_584_545_268), (265, t_c1104_d1064_584_545_265), (261, t_c1104_d1064_584_545_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_545_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [545]) t_c1104_d1064_584_545 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_584_545_324_ok, t_c1104_d1064_584_545_321_ok, t_c1104_d1064_584_545_304_ok, t_c1104_d1064_584_545_292_ok, t_c1104_d1064_584_545_276_ok, t_c1104_d1064_584_545_273_ok, t_c1104_d1064_584_545_268_ok, t_c1104_d1064_584_545_265_ok, t_c1104_d1064_584_545_261_ok, Bool.and_self]

private def t_c1104_d1064_584_517_324 : Tree := .layer 0x410542045c26a728c2363688 0xed128a64217512eac68421 [(290, .endScan 0x30a44d9066a96368861489b205d52c6d101a8d22cc1a8d8da2035d00b992a2b1b4430a60c1332ad63688613601570d46c6d10c089b20cdaa58da2185226c19554b1b44051a18b31aa3636886044d8176a8ac6d101a018bb94a8d8da2185230519956b1b441d952a608c42e2a5d9484d02eca953046217152eca42861410542070a44d9066a963688),
(289, .endScan 0x6832a4672a3636880d4458e81d46c6d101a88b68c1a8d8da2035ca0199362b1b4406a22c7312a3636880d445b460d46c6d1018654ccc4a8d8da2035131d18551b1b4404c163a895a3636880c621b116b52c6d101701a1b9468d8da2185c8811e951b1b44284120811a88b68c1a8d8da2142090408d445b460d46c6d10a10482046a22c7462a363688),
(274, .endScan 0x34191173951b1b4405c323350e23636880b80d9174c52c6d101ae405ce13158da202e191998b11b1b44051919ab1a23636880b84c7461546c6d10170c66ac288d8da202608e744b91b1b4406216cc8b629636880b80c5dca446c6d101705868ec28d8da2142090408b86466a1c46c6d10a10482045c32335622363688),
(273, .endScan 0x3402e393951b1b4405c26a720e23636880b80d3274952c6d101ae500ac9d158da202e131c98b11b1b44051353931a23636880b84d4e61446c6d10170d0ccc2a8d8da20260b1cc4b51b1b4406310d98b4a9636880b80d0bca546c6d10170470cec88d8da20820a8408b84d7260c46c6d10410542045c26a72622363688),
(266, .endScan 0x1701a645d2a58da202e034c8d654b1b44309a88e858a3636880b80d3274952c6d101701b22ec2a58da20281a645dc54b1b4435230903a8ad636886b061017515ac6d10180d322ed2a58da20b0c22c1da61b1b4405c329ab10a3636880b86b9462146c6d10210882085c0699174a963688),
(265, .endScan 0x1a0171cac68d8da202e034c8d2d4b1b4406b9402e25c5636880b84d4e42346c6d10170c8cd4468d8da20289a9ca0cd1b1b4405c26a7409a3636880b86866a1346c6d101844767452a58da200e8b0cc5a54b1b4430982a68d1a3636880b8238696346c6d10410542045c26a7281a363688),
(259, .endScan 0x1a0171cab88d8da202e034c8b354b1b4406b9402e64c5636880d00b8e4ec46c6d101a0c88b9d88d8da2030171cab911b1b442e820c706aa3636885d06060cd546c6d1013058e74588d8da2031886cc8b54b1b44289b223072a3636880b823868e546c6d10a10882086805c72ae2363688),
(194, .endScan 0xb8238695c46c6d1089a76453120ba97834562108d05c43cac46c6d10c352028f588d8da217400e19d511b1b440608e1a3b6236368843b4d2299085d3cc2b1a09045c11c34762363688),
(193, .endScan 0xb8653560c46c6d1089a76453120ba97834562108b30c5e0ac46c6d10c30b0a0f588d8da2034031772b11b1b4430c142e8d6236368843b4d2299085d3cc2b1a10845c0685dca2363688),
(176, .endScan 0x14c436645ca58da210ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a10846310d9916a963688),
(164, .endScan 0x260b1ce8951b1b4406111d9d06a9636880c0699174d52c6d10188536629aa58da202608e744d51b1b4404c1639d12a363688),
(162, .endScan 0x170d0cd4348d8da21134ec8a6241752f068ac421170d0ccc548d8da2028d0cd58c91b1b4405c34335612363688),
(161, .endScan 0xd48c240e94b58da21134ec8a6241752f068ac42117098e8c548d8da20289a9d18c91b1b4405c26a74612363688),
(148, .endScan 0x5c20c720ec46c6d10144d4e503c8d8da21a8c8405d316b1b4405135394632363688),
(146, .endScan 0x5c323350e236368844d3b2298905d4bc1a2b10845c32335622363688),
(145, .endScan 0x5c26b9306236368844d3b2298905d4bc1a2b10845c26a72622363688),
(140, .endScan 0x544bb2298905d4bc1a2b10846b9402e64c563688),
(138, .endScan 0x5c0699174a963688),
(137, .endScan 0x5c26a7281a363688),
(131, .endScan 0x6805c72ae2363688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_324_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [324]) t_c1104_d1064_584_517_324 = true := by
  simp only [t_c1104_d1064_584_517_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_322 : Tree := .layer 0xa10882044585386ae2363688 0x112ec8a6241752f068ac421008976543210ba9786543210a25d914c482ea61cd1588420ed128a64217512eac68241 [(292, .endScan 0x3038439076a963688607087215d52c6d10d88102af1aa58da21314ec8a6241752f068ac421d061084f5a8d8da2181c0e41d954b1b4430c21c83a6a963688607087075552c6d10031832aceaa58da21a018a635aa1b1b4436801c83b2a3636884c53b2a19085d4bc32a19085d952a608c42e2a5d9448d02eca953046217152eca24861c1044207038439076a963688),
(289, .endScan 0x2853606615a363688682ea4610b4ac6d10d950240f1a8d8da21314ec8a6241752f068ac421c14d4183568d8da2002bb19858d1b1b44285b0330b1a36368800a6c7512b46c6d10a26c0cc2a68d8da2110c31d05ad1b1b4400b8e82e31a5636884c53b2a19085d4bc32a19086629d914c482ea61cd1588430209040d0b606616346c6d1081048206853606615a363688),
(276, .endScan 0x1a0d480a3d51b1b44341ac01dc4a5636880985d9460d46c6d1098a76453120ba9783456210e8352027a546c6d10d06a028f1a8d8da21a0d4811e551b1b44005b1ce8962363688583038475646c6d10980c439ad2958da2006370771912b1b442629d950c842ea5e1950c84242128410176233b0c4ac6d108105420741a90147aa363688),
(273, .endScan 0x22c29c33951b1b4434175203c625636880970d7260c46c6d1098a76453120ba978345621088b0b8670d46c6d10d06a404f588d8da2022c29c1cd51b1b440053639896a3636880986a7561446c6d10886188ced88d8da2005c740f5852b1b442629d950c842ea5e1950c843314ec8a62417530e68ac421a1088204458538672a363688),
(265, .endScan 0xd05d48cc42958da2026a2eca02d1b1b442629d914c482ea5e0d158843a0ba901e852b1b443417519884a5636886835803b894ac6d10d05d48c232958da20328318e8b91b1b44009b119d94a5636886500c6616b46c6d1002e3a074cc958da21314eca86421752f0ca86421c1054207417523310a563688),
(193, .endScan 0x1134ec8a6241752f068ac42198a76453120ba978345621081a1a1dc744ac6d10031b33c0d8958da2006a66781b12b1b4400c740ee36256368843b4d2299085d3cc2b1a10840b8e81dc62563688),
(176, .endScan 0x16614e41cc8d8da210ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a1087280633076a363688),
(164, .endScan 0x59860708ea46c6d10b30c0e12b48d8da21134ec8a6241752f068ac421130d4eac448d8da202618eb18a91b1b442cc30384752363688),
(162, .endScan 0x19418c746a8d8da21314ec8a6241752f068ac42113518e4c4a8d8da2002d8e744951b1b440053639d12a363688),
(161, .endScan 0x2269d914c482ea5e0d158843314ec8a6241752f068ac421116170ae1c8d8da21a0d4811ea91b1b4404585385732363688),
(148, .endScan 0x2614e0b3951b1b4400bb119d86256368844d3b2298905d4bc1a2b108741a90147aa363688),
(146, .endScan 0x3407501dc625636884c53b2298905d4bc1a2b10844585c3570a363688),
(145, .endScan 0x89a76453120ba9783456210cc53b2298905d4bc1a2b1084458538672a363688),
(138, .endScan 0x4d45d9460a363688),
(137, .endScan 0x3417523310a563688),
(131, .endScan 0x4585386ae2363688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [322]) t_c1104_d1064_584_517_322 = true := by
  simp only [t_c1104_d1064_584_517_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_321 : Tree := .layer 0xa10502044d4650dcc2363688 0x225d914c482ea5e0d15884312ec8a6241752f068ac4210112eca86421752f0ca864218976543210ba9786543210c4bb2298905d4c39a2b108625d914c482ea61cd1588420ed128a64217512eac68421 [(292, .endScan 0x9b2a5e12a3636880c44573c0d52c6d1098a76453120ba9783456210cc53b2298905d4bc1a2b108409b2a589aa363688013645e12d46c6d1003654bc24a8d8da2004d95384751b1b44009b52f08aa3636886810c7076a86c6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d914c482ea61cd158843420a040898645dc2546c6d104109420409b2a5e12a363688),
(290, .endScan 0x6500c5dd2a3636880ca8873c0d52c6d1098a76453120ba9783456210cc53b2298905d4bc1a2b10846544c5e12a36368808b0c5dc2546c6d1019098b985a8d8da2032a26330751b1b4406a262e60aa3636882130c7076a86c6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d914c482ea61cd158842820a0408c84c5dc2546c6d10410542046544c5cc2a363688),
(276, .endScan 0x162184383b91b1b4404c3286e0ea3636884c53b2298905d4bc1a2b1086629d914c482ea5e0d15884226194358d51b1b4404c3237312a3636886c841487ac46c6d10130d0dcc2a8d8da2020ca1b98d51b1b4432101d83b623636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac421a10502044c3286e62a363688),
(274, .endScan 0x162c30383b11b1b4404b864750e23636884c53b2298905d4bc1a2b1086629d914c482ea5e0d15884225c32398b11b1b4404c323731623636886ca08087ad46c6d1012e18eac288d8da20261a9d58511b1b4422c30383b623636884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac421a10502044b86475622363688),
(176, .endScan 0x82ec88a1cc8d8da210ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a1087282604676a363688),
(164, .endScan 0x166184383a91b1b442269d914c482ea5e0d158843314ec8a6241752f068ac421130d61cc548d8da20261a9d58891b1b4404a3286e632363688),
(162, .endScan 0x2269d914c482ea5e0d158843314ec8a6241752f068ac4211351a1ac648d8da20261a1b98a91b1b4404d4686e612363688),
(161, .endScan 0x2629d914c482ea5e0d158843314ec8a6241752f068ac421135191cc4a8d8da21b210521e951b1b44365041487aa363688),
(148, .endScan 0x588610e0ee46c6d1089a76453120ba9783456210cc53b2298905d4bc1a2b10844c3286e62a363688),
(146, .endScan 0x89a76453120ba9783456210cc53b2298905d4bc1a2b10844b86475622363688),
(145, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b10844d4650d632363688),
(137, .endScan 0x4d4650dc1a363688),
(131, .endScan 0x2c58610e0ea363688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [321]) t_c1104_d1064_584_517_321 = true := by
  simp only [t_c1104_d1064_584_517_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_304 : Tree := .layer 0x210502046862c302ed563688 0x9876453120ba9873456210cc3b2298905d4c39a2b108661d914c482ea61cd15884330ec8a62417530e68ac4219876453120ba9873456210cc3b2298905d4c39a2b108444bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2299085d44bab1a1085da6114c842ea25d58d0482ed308a64217512eac68421 [(259, .endScan 0xa7698453210ba8975634120d3b4c2299085d44bab1a09069da6114c842ea25d58d04834ed30a862417512e86ca241a7698543120ba8974365120d3b4c2a18905d44ba1b289069da6114c842ea25d58d04834ed308a64217512eac68241a7698453210ba8975634120cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104820503a2a350ce963688),
(164, .endScan 0x106431ce0aa9b1b4426a1d914c482ea61cd158843350ec8a62417530e68ac42183218e62c54d8da2106c0a7858a9b1b4420c8639c155363688),
(162, .endScan 0x9a876453120ba9873456210cd43b2298905d4c39a2b10860c41d98b155636884d43b2298905d4c39a2b10860c41d9c155563688),
(161, .endScan 0x26a1d914c482ea61cd158843350ec8a62417530e68ac4219a876453120ba9873456210cd43b2298905d4c39a2b10856820c70755363688),
(131, .endScan 0x6862c302ed563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_304_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [304]) t_c1104_d1064_584_517_304 = true := by
  simp only [t_c1104_d1064_584_517_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_292 : Tree := .layer 0x810482044c16a758c2363688 0x112ec8a6241752f068ac4218976453120ba9783456210c4bb2298905d4bc1a2b1084112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8428976453120ba9873456210c4bb2298905d4c39a2b1084 [(274, .endScan 0x59860560ec46c6d1098a76453120ba9783456210cc53b2298905d4bc1a2b1086629d914c482ea5e0d158842261a9598b11b1b442c181583ba23636886d420607ac46c6d1002ec63c1588d8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac42141050206cc302b0762363688),
(273, .endScan 0x5982c0e0ec46c6d1098a76453120ba9783456210cc53b2298905d4bc1a2b1086629d914c482ea5e0d158842260b1d58b11b1b442c0b0383ba23636880982d4e62c46c6d1002ed0c615c8d8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac42181048206cc16070762363688),
(259, .endScan 0x2629d914c482ea5e0d158843314ec8a6241752f068ac42198a76453120ba9783456210d982c0e0e546c6d10b30c0ac1ca8d8da2160c21583d51b1b4434a103b07623636880132c73a2c46c6d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206cc308560ea363688),
(162, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b10844b8639852a36368844d3b2298905d4bc1a2b10840bb431e0aa363688),
(161, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b10876a10303d2a36368844d3b2298905d4bc1a2b10876a108607aa363688),
(148, .endScan 0x1512ec8a6241752f068ac421a8976453120ba9783456210d44bb2298905d4bc1a2b108440b53ac632363688),
(146, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b1086cc302b0762363688),
(145, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b1086cc16070762363688),
(131, .endScan 0x4c06a758d2363688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [292]) t_c1104_d1064_584_517_292 = true := by
  simp only [t_c1104_d1064_584_517_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_290 : Tree := .layer 0x21050207610ca052f2563688 0x8976453120ba9783456210c4bb2298905d4bc1a2b108625d914c482ea5e0d15884244bb2298905d4bc1a2b108512eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976453120ba9873456210c4bb2298905d4c39a2b108512ec8a62417530e68ac421 [(273, .endScan 0x6c21940af14ac6d1098a76453120ba9783456210cc53b2298905d4bc1a2b1086629d914c482ea5e0d158843b086015ea52b1b442629d914c482ea5e0d158843509b0305791b1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314ec8a62417530e68ac42121050207610ca0578a563688),
(161, .endScan 0x2629d914c482ea5e0d158843314ec8a6241752f068ac42189a76453120ba9783456210cc53b2298905d4bc1a2b1086a13606615a363688),
(146, .endScan 0xa8976453120ba9783456210d44bb2298905d4bc1a2b1087614c02c78a563688),
(145, .endScan 0x98a76453120ba9783456210cc53b2298905d4bc1a2b1087610ca0578a563688),
(131, .endScan 0x3610ca052f2563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [290]) t_c1104_d1064_584_517_290 = true := by
  simp only [t_c1104_d1064_584_517_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_289 : Tree := .layer 0x810942080d4c5868cd563688 0x8976453120ba9783456210c4bb2298905d4bc1a2b108625d914c482ea5e0d1588428976453120ba9783456210c4bb2298905d4bc1a2b108625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976453120ba9873456210c4bb2298905d4c39a2b108625d914c482ea61cd15884312ec8a62417530e68ac421 [(145, .endScan 0xa8976453120ba9783456210d44bb2298905d4bc1a2b10840d4c586665563688),
(131, .endScan 0xd4c5868cd563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [289]) t_c1104_d1064_584_517_289 = true := by
  simp only [t_c1104_d1064_584_517_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517_259 : Tree := .layer 0x810442068d0e44419d563688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) ++ [259]) t_c1104_d1064_584_517_259 = true := by
  simp only [t_c1104_d1064_584_517_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_517 : Tree := .layer 0x0 0x10ec8a62417530e68ac421876453120ba9873456210c3b2298905d4c39a2b10861d914c482ea61cd1588430ec8a62417530e68ac421876453120ba987345621080 [(324, t_c1104_d1064_584_517_324), (322, t_c1104_d1064_584_517_322), (321, t_c1104_d1064_584_517_321), (304, t_c1104_d1064_584_517_304), (292, t_c1104_d1064_584_517_292), (290, t_c1104_d1064_584_517_290), (289, t_c1104_d1064_584_517_289), (259, t_c1104_d1064_584_517_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_517_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [517]) t_c1104_d1064_584_517 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_584_517_324_ok, t_c1104_d1064_584_517_322_ok, t_c1104_d1064_584_517_321_ok, t_c1104_d1064_584_517_304_ok, t_c1104_d1064_584_517_292_ok, t_c1104_d1064_584_517_290_ok, t_c1104_d1064_584_517_289_ok, t_c1104_d1064_584_517_259_ok, Bool.and_self]

private def t_c1104_d1064_584_324_290 : Tree := .layer 0x0 0x195261c8c42e2a5d9484d02ca930e46217152eca42861 [(194, .endScan 0xa6549872310b87a96521430d32a4c391885c3d4b290a186995261c8c42e1ea594850c34ca930e462170f52ca42861a6549872310b87a96521430d32a4c391885c3d4b290a186995261c8c42e1ea594850c30f52ca86421752f0ca86241),
(193, .endScan 0x1a8d166419558da2185d020f132ab1b44068707704655636886184283b8caac6d106945a782310b87a95612340b4bc52299085d3c4ab1a090468062ee2a5563688),
(176, .endScan 0x14cf128a642174f12ac68241a6789453210ba7895634120d33c4a299085d3c4ab1a090699e2514c842e9e2558d04834cf128a642174f12ac68241),
(164, .endScan 0x14c8b2f0462170f52ac24681a6459782310b87a95612340d322cbc11885c3d4ab091a0699165e08c42e1ea55848d034c8b2f0462170f52ac24681),
(161, .endScan 0x6a349990555636880d661a304aaac6d10c26c056615558da21810760ec8aab1b443087102bd15563688),
(148, .endScan 0x6060c1578caac6d10c083b21639558da20),
(146, .endScan 0x610e015731aac6d10c26c02a633558da20),
(145, .endScan 0x1a8d22641d558da20359864c132ab1b4430871013d2d563688),
(140, .endScan 0xd31016761aac6d10),
(138, .endScan 0xd44d91621aac6d10),
(137, .endScan 0x30871015d1d563688),
(133, .endScan 0x30871015735563688),
(131, .endScan 0x308710157a5563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [290]) t_c1104_d1064_584_324_290 = true := by
  simp only [t_c1104_d1064_584_324_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_289 : Tree := .layer 0x8105820709b5065053563688 0x0 [(274, .endScan 0xd46c0ca0a8d58da21a8d8194231ab1b44351a202cc4b5636880d4653320caac6d101ac434609d558da21a8d8180ab1ab1b4405c3198152b5636886a303283946ac6d10130475065cd58da20310b6225b1ab1b4405c063715235636886a320299a16ac6d10a105820751b03282a3563688),
(266, .endScan 0x1a0ca8ccc3558da2035116d1826ab1b4406a22da10cd56368861351282b16ac6d101a88b66443558da20351168c8c6ab1b440619599910d5636880d44da3211aac6d101445b46463558da21884360eca54b1b4406a3299910d5636880d42da3221aac6d10a10482046a22da320d563688),
(194, .endScan 0x51362062ac6ac6d10d46440b318d58da20355868c132ab1b4435801c0e5635636880bb503188c6ac6d1087a96543210ba9786543120c3d4b2a19085d4bc32a1890751910299a3563688),
(193, .endScan 0x35194cc832ab1b4406b941982655636880b30c702ac6ac6d10140d0dc568d58da2034031b8ab1ab1b4430c14341d6356368843b4d2299085d3cc2b1a10845c0686e2a3563688),
(176, .endScan 0x43b54a299085d3cc2b1a09061daa514c842e9e6158d08430ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a10846310d8896b563688),
(164, .endScan 0x310a6d4435ab1b4404d91130a6b5636880a22da320eaac6d10188536129ad58da2026c84c4535ab1b4404c163a832b563688),
(162, .endScan 0x144d8198529ab1b44351a102cc535636880d661a304aaac6d10a26c0c06e4d58da2146c0cc0d89ab1b44289b0330353563688),
(148, .endScan 0x186d4194151ab1b4405d311a846356368843cd32298905d4bc1a2b09070da83282a3563688),
(146, .endScan 0x1a8d8194231ab1b44053a61a046b56368843cd32298905d4bc1a2b108751b03282a3563688),
(145, .endScan 0x1a88b66419558da20358b0cc132ab1b44309b50602ab563688),
(140, .endScan 0x184ca805e86ab1b4406b161a304d563688),
(138, .endScan 0x35116c5886ab1b4406a22da320d563688),
(137, .endScan 0x351a220598b563688),
(133, .endScan 0x309b506508b563688),
(131, .endScan 0x309b5065053563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [289]) t_c1104_d1064_584_324_289 = true := by
  simp only [t_c1104_d1064_584_324_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_274 : Tree := .layer 0x0 0x0 [(265, .endScan 0x53a619c08d5636886076a03aa18ac6d101701b23297158da202e9865052cab1b44053a619850d5636880ba619c089aac6d1014e9868133558da2181d0072e46ab1b4401d908f0b4c56368834bc52a18905d3c4a1b289070982341d1d56368861350153a32ac6d102105420453a619c08d563688),
(194, .endScan 0x28c700e65615636880b8e01d8b42ac6d106b00c19cac2ac6d1043d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca86241),
(193, .endScan 0x5c32d590645636880bb21ab04c8ac6d10140c5dc569158da203400bb8ab32b1b4404c11c58b6656368843b4d2299085d3cc2b1a10845c062ee2a4563688),
(176, .endScan 0x10ed528a642174f30ac68241876a9453210ba7985634210c3b54a299085d3cc2b1a10861daa514c842e9e6158d04830ed528a642174f30ac68421),
(164, .endScan 0x6216ce886c56368809b211e14d2ac6d100c42d9894d8ac6d10),
(162, .endScan 0xb84c3474a2ac6d10c2e8331294558da2017098666c4558da20),
(161, .endScan 0x6a46103d4a8ac6d10174c346095558da2029980ba2ccab1b4405c6602e899563688),
(148, .endScan 0xa6601dd162ac6d10174c33a118558da210f34c8a6241752f068ac241),
(145, .endScan 0x879a6453120ba9783456120c3cd32298905d4bc1a2b10868c6601eaa1563688),
(140, .endScan 0xba61946292ac6d10),
(138, .endScan 0xb864317618ac6d10),
(137, .endScan 0x351a201d989563688),
(133, .endScan 0x5c6601dca1563688),
(131, .endScan 0x5c6601dd11563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [274]) t_c1104_d1064_584_324_274 = true := by
  simp only [t_c1104_d1064_584_324_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_273 : Tree := .layer 0xa104820751a2203335563688 0xf12c8a62417530e68ac241 [(194, .endScan 0xb8238674c8ac6d10d464407319558da21705860e530ab1b4421ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a1890751910199a5563688),
(193, .endScan 0x2e194cc832ab1b4405d941982655636886130458bac2ac6d10140d0bc569558da20340317aab0ab1b4404c16398b6156368843b4d2299085d3cc2b1a10846805c5eaa1563688),
(176, .endScan 0x43b54a299085d3cc2b1a09061daa514c842e9e6158d08430ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a10846310d98969563688),
(164, .endScan 0x188536621b558da2026c888c5372b1b4421e69914c482ea5e0d15848226c84645372b1b4404c1639832d563688),
(162, .endScan 0xc29830ace5158da2029d30cc52a2b1b4421e69914c482ea5e0d15884381830af1aa2b1b4430a60c2bc54563688),
(161, .endScan 0x35830a1e8515636880ba6a3304a8ac6d10a31980d517158da202e9a80622f2b1b44351a220199d563688),
(148, .endScan 0x2e9a80cc472b1b4405d3119846556368843cd32298905d4bc1a2b09045d3501988e563688),
(146, .endScan 0x1463300f2a62b1b44053a619846c56368843cd32298905d4bc1a2b10868c6601ea8c563688),
(140, .endScan 0x1708b0c1ca4ab1b442e116183949563688),
(138, .endScan 0x2e19419d84ab1b4405c06993949563688),
(137, .endScan 0x351a220398d563688),
(133, .endScan 0x351a22033a5563688),
(131, .endScan 0x351a2203335563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [273]) t_c1104_d1064_584_324_273 = true := by
  simp only [t_c1104_d1064_584_324_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_266 : Tree := .layer 0x0 0x12f0c8a62417530e68ac2414bc32298905d4c39a2b09065e1914c482ea61cd1584832f0c8a62417530e68ac2419786453120ba9873456120cbc32298905d4c39a2b09040 [(194, .endScan 0x170d728c18558da202e1ae50870ab1b4410f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca86241),
(193, .endScan 0x9a786453120ba98734561208d0657322c2ac6d10d461107a98558da20351a5cc850ab1b4406194d5916156368843b4d2299085d3cc2b1a10845c329ab221563688),
(176, .endScan 0x876a9453210ba7985634120c3b54a299085d3cc2b1a10861daa514c842e9e6158d08430ed528a642174f30ac68421),
(164, .endScan 0xd061422f4a558da2134f0c8a62417530e68ac241180d32729a558da20),
(162, .endScan 0x1ac18405dc8ab1b44269e1914c482ea61cd15848334f0c8a62417530e68ac241d60c207a94558da20),
(161, .endScan 0x134f0c8a62417530e68ac2419a786453120ba9873456120cd3c32298905d4c39a2b09075230903d51563688),
(133, .endScan 0x5c06991761563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [266]) t_c1104_d1064_584_324_266 = true := by
  simp only [t_c1104_d1064_584_324_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_265 : Tree := .layer 0xa104820751a2203b31563688 0x0 [(194, .endScan 0x5136203cac2ac6d1087a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a18907519101d9a1563688),
(193, .endScan 0x2e194d4831ab1b4405d941a826356368861304683ac6ac6d10170d0ac298d58da2184c29a0e51ab1b4404c16388b6356368843b4d2299085d3cc2b1a10870982a683a3563688),
(176, .endScan 0x21daa514c842e9e6158d04830ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a10841d16198969563688),
(164, .endScan 0x18e504741b958da210f34c8a6241752f068ac24107458662ca558da2026c8478534ab1b4404d9111e169563688),
(162, .endScan 0xc0ed00754a558da210f34c8a6241752f068ac421d468407354558da202e9407a238ab1b44351a101d991563688),
(161, .endScan 0x21e69914c482ea5e0d1584830f34c8a6241752f068ac421d46880b316558da202e9a81a22cab1b44351a2205999563688),
(148, .endScan 0x5d3501e88956368843cd32298905d4bc1a2b09045d3501e889563688),
(146, .endScan 0x351a201dd0956368843cd32298905d4bc1a2b108751a201d989563688),
(145, .endScan 0x879a6453120ba9783456120c3cd32298905d4bc1a2b108751a22039a9563688),
(140, .endScan 0x2e988ca0a5ab1b4405d3519404b563688),
(138, .endScan 0x2e19418d85ab1b4405c0699194b563688),
(133, .endScan 0x303b5803aa1563688),
(131, .endScan 0x351a2203b31563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [265]) t_c1104_d1064_584_324_265 = true := by
  simp only [t_c1104_d1064_584_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_259 : Tree := .layer 0x4105420453a6a02ce1563688 0x0 [(194, .endScan 0xa0e580d1d8558da210f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189061ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a1890453b5016721563688),
(193, .endScan 0x10f34c8a6241752f068ac241879a6453120ba9783456210d130470674aac6d10170d0acc19558da2144c31c1952ab1b4401c342b316556368843b4d2299085d3cc2b1a10845386856625563688),
(176, .endScan 0x21daa514c842e9e6158d08430ed528a642174f30ac68421876a9453210ba7985634120c3b54a299085d3cc2b1a10846310d9912d563688),
(164, .endScan 0x136444781b558da210f34c8a6241752f068ac241188536621b558da2026c8478836ab1b4404c1639d06c563688),
(162, .endScan 0xc44b85ce22ac6d1014e9867015558da210f34c8a6241752f068ac421c29830af44558da2030970b9c28ab1b4406225c2e711563688),
(161, .endScan 0x21e69914c482ea5e0d1584830f34c8a6241752f068ac421d488308f54558da202e9a819c28ab1b44053a6a06711563688),
(148, .endScan 0x5d9111e06556368843cd32298905d4bc1a2b09045d35016709563688),
(146, .endScan 0x29d300b394ab1b44053a219c07556368843cd32298905d4bc1a2b10875220c147a9563688),
(145, .endScan 0x879a6453120ba9783456120c3cd32298905d4bc1a2b108453a6a02731563688),
(140, .endScan 0x5d35194609563688),
(138, .endScan 0x2e19418b86ab1b4405c0699170d563688),
(137, .endScan 0x53a2c3380d563688),
(133, .endScan 0x53a6a02ce1563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [259]) t_c1104_d1064_584_324_259 = true := by
  simp only [t_c1104_d1064_584_324_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_194 : Tree := .layer 0x0 0x9786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_194_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [194]) t_c1104_d1064_584_324_194 = true := by
  simp only [t_c1104_d1064_584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_193 : Tree := .layer 0x5c0685dc54563688 0x3c4b2298905d4bc1a2b0905e25914c482ea5e0d1588420ed128a642174f30ac68421 [(164, .endScan 0x25e29914c482ea5e0d15848226c83c45362b1b4404c1638b16c563688),
(162, .endScan 0x25e29914c482ea5e0d1588422e10acc53a2b1b44068062ee2ac563688),
(148, .endScan 0x4bc532298905d4bc1a2b090450342ee2b4563688),
(146, .endScan 0x4bc532298905d4bc1a2b108459862f02ac563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_193_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [193]) t_c1104_d1064_584_324_193 = true := by
  simp only [t_c1104_d1064_584_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_176 : Tree := .layer 0x0 0xed308a642174f30ac682417698453210ba7985634210bb4c2299085d3cc2b1a1085da6114c842e9e6158d0482ed308a642174f30ac68421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_176_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [176]) t_c1104_d1064_584_324_176 = true := by
  simp only [t_c1104_d1064_584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_164 : Tree := .layer 0x0 0x3c4b2298905d4bc1a2b0904 [(146, .endScan 0x3b211e14caac6d10),
(145, .endScan 0x4bc532298905d4bc1a2b09046214d9894d563688),
(137, .endScan 0x4d9111e14d563688),
(131, .endScan 0x6214d9d10d563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_164_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [164]) t_c1104_d1064_584_324_164 = true := by
  simp only [t_c1104_d1064_584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_162 : Tree := .layer 0x0 0x3c4b2298905d4bc1a2b1084 [(148, .endScan 0xbb111e14c4ac6d10),
(145, .endScan 0x4bc532298905d4bc1a2b10870a60c2bc62563688),
(137, .endScan 0x53a619c14a563688),
(133, .endScan 0x6225c2e662563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_162_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [162]) t_c1104_d1064_584_324_162 = true := by
  simp only [t_c1104_d1064_584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_161 : Tree := .layer 0x351a2205333563688 0x7896453120ba9783456120bc4b2298905d4bc1a2b1084 [(148, .endScan 0x4bc532298905d4bc1a2b09045d3503188b563688),
(146, .endScan 0x4bc532298905d4bc1a2b10845c6602e88b563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_161_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [161]) t_c1104_d1064_584_324_161 = true := by
  simp only [t_c1104_d1064_584_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_148 : Tree := .layer 0x0 0xf12c8a6241752f068ac241 [(137, .endScan 0x5d3119d08c563688),
(131, .endScan 0x5d3501e311563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_148_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [148]) t_c1104_d1064_584_324_148 = true := by
  simp only [t_c1104_d1064_584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_146 : Tree := .layer 0x0 0xf12c8a6241752f068ac421 [(137, .endScan 0x53a619c08d563688),
(133, .endScan 0x5c6601dca1563688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_146_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [146]) t_c1104_d1064_584_324_146 = true := by
  simp only [t_c1104_d1064_584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_145 : Tree := .layer 0x351a2203335563688 0x1e25914c482ea5e0d158482f12c8a6241752f068ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_145_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [145]) t_c1104_d1064_584_324_145 = true := by
  simp only [t_c1104_d1064_584_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_140 : Tree := .layer 0x0 0x12f0c8a6241752f068ac421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_140_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [140]) t_c1104_d1064_584_324_140 = true := by
  simp only [t_c1104_d1064_584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_138 : Tree := .layer 0x0 0x12f0c8a6241752f068ac241 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_138_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [138]) t_c1104_d1064_584_324_138 = true := by
  simp only [t_c1104_d1064_584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_137 : Tree := .layer 0x351a2203b31563688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_137_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [137]) t_c1104_d1064_584_324_137 = true := by
  simp only [t_c1104_d1064_584_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_133 : Tree := .layer 0x351a2203a74563688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_133_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [133]) t_c1104_d1064_584_324_133 = true := by
  simp only [t_c1104_d1064_584_324_133, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324_131 : Tree := .layer 0x351a2203a66563688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_131_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) ++ [131]) t_c1104_d1064_584_324_131 = true := by
  simp only [t_c1104_d1064_584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_324 : Tree := .layer 0x0 0xcf08a64217512eac68421 [(290, t_c1104_d1064_584_324_290), (289, t_c1104_d1064_584_324_289), (274, t_c1104_d1064_584_324_274), (273, t_c1104_d1064_584_324_273), (266, t_c1104_d1064_584_324_266), (265, t_c1104_d1064_584_324_265), (259, t_c1104_d1064_584_324_259), (194, t_c1104_d1064_584_324_194), (193, t_c1104_d1064_584_324_193), (176, t_c1104_d1064_584_324_176), (164, t_c1104_d1064_584_324_164), (162, t_c1104_d1064_584_324_162), (161, t_c1104_d1064_584_324_161), (148, t_c1104_d1064_584_324_148), (146, t_c1104_d1064_584_324_146), (145, t_c1104_d1064_584_324_145), (140, t_c1104_d1064_584_324_140), (138, t_c1104_d1064_584_324_138), (137, t_c1104_d1064_584_324_137), (133, t_c1104_d1064_584_324_133), (131, t_c1104_d1064_584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_324_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [324]) t_c1104_d1064_584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_584_324_290_ok, t_c1104_d1064_584_324_289_ok, t_c1104_d1064_584_324_274_ok, t_c1104_d1064_584_324_273_ok, t_c1104_d1064_584_324_266_ok, t_c1104_d1064_584_324_265_ok, t_c1104_d1064_584_324_259_ok, t_c1104_d1064_584_324_194_ok, t_c1104_d1064_584_324_193_ok, t_c1104_d1064_584_324_176_ok, t_c1104_d1064_584_324_164_ok, t_c1104_d1064_584_324_162_ok, t_c1104_d1064_584_324_161_ok, t_c1104_d1064_584_324_148_ok, t_c1104_d1064_584_324_146_ok, t_c1104_d1064_584_324_145_ok, t_c1104_d1064_584_324_140_ok, t_c1104_d1064_584_324_138_ok, t_c1104_d1064_584_324_137_ok, t_c1104_d1064_584_324_133_ok, t_c1104_d1064_584_324_131_ok, Bool.and_self]

private def t_c1104_d1064_584_321 : Tree := .layer 0x0 0x3c32298905d4bc1a2b10840f0ca86421752f0ca86421786453120ba98734562108cf08a64217512eac68421 [(292, .layer 0x4109420409b2a5e065563688 0x8796453120ba9783456120c3cb2298905d4bc1a2b10840ed128a642174f12ac684218796543210ba9786543120c3cb2a19085d4bc32a190861e5914c482ea61cd158482 [(274, .endScan 0x4c720ee10d5636880c4059e364aac6d1010ec83c299558da2130f4c8a6241752f068ac241987a6453120ba9783456210898e41e161aac6d1010e41cc2e3558da2026390b8466ab1b4404c7077088d5636884bb452299085d3c4ab1a108661e9950c842ea5e1950c48330f4ca86421752f0ca86421a10442044c720ee10d563688),
(162, .endScan 0x136a5e10aaac6d1010ed43c215558da2130f4c8a6241752f068ac421026d4b0665558da2030973c602aab1b44009b52f0315563688),
(161, .endScan 0x261e9914c482ea5e0d15848330f4c8a6241752f068ac421026c8e0657558da20308aec602eab1b44009b2a7031d563688),
(148, .endScan 0x300a678ca6ab1b44061162ec18d5636884c3d32298905d4bc1a2b09046115cf180d563688),
(146, .endScan 0x4d9178436ab1b44043b20f0a655636884c3d32298905d4bc1a2b108409b22f032d563688),
(145, .endScan 0x987a6453120ba9783456120cc3d32298905d4bc1a2b108409b2a58335563688),
(137, .endScan 0x43b2a1e10d563688),
(133, .endScan 0x9b2a5e10d563688),
(131, .endScan 0x9b2a5e065563688)]),
(276, .layer 0x410502046466a2e60c563688 0x43cb2298905d4bc1a2b09061e5914c482ea5e0d15884207689543120ba7894365210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2c8a62417530e68ac241 [(164, .endScan 0x1a5c3474a2ac6d10c36a431615158da2130f4c8a6241752f068ac241034b8674c4558da218694306e2a2b1b4400d2e1a3a51563688),
(162, .endScan 0xb819860cd5158da2185d2862628ab1b44261e9914c482ea5e0d15884235330cc52a2b1b4406a661ab054563688),
(161, .endScan 0x4c3d32298905d4bc1a2b090661e9914c482ea5e0d15884382d0182eacab1b44285a607035c563688),
(146, .endScan 0x5c0c43066e8ac6d10879a6453120ba9783456120cc3d32298905d4bc1a2b1084646617306c563688),
(145, .endScan 0x987a6453120ba9783456120cc3d32298905d4bc1a2b10846466a2b074563688),
(137, .endScan 0x5a621e94d563688),
(133, .endScan 0x2e062c3066c563688),
(131, .endScan 0x6466a2e60c563688)]),
(176, .layer 0x2620298674d563688 0x3b4c2299085d3cc2b1a1085da6114c842e9e6158d0842ed308a642174f30ac68421 []),
(164, .layer 0x6a65c3460a563688 0x7896453120ba9783456210c3cb2298905d4bc1a2b0904 [(146, .endScan 0x4bc532298905d4bc1a2b10870ba50c198a563688),
(145, .endScan 0x4c3d32298905d4bc1a2b09046a65c33062563688),
(131, .endScan 0x6a65c3460a563688)]),
(161, .layer 0x28534c0e06b563688 0x21e5914c482ea5e0d158842 [(148, .endScan 0x4c3d32298905d4bc1a2b090685a6070363563688)]),
(148, .layer 0x6466a2e60c563688 0x1e25914c482ea5e0d1588430f2c8a6241752f068ac241 [(131, .endScan 0x6466a2e60c563688)]),
(145, .layer 0x650cd4560e563688 0x10f2c8a6241752f068ac421 []),
(137, .layer 0x574c43d29563688 0x0 []),
(133, .layer 0x3640ca40af4563688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_321_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [321]) t_c1104_d1064_584_321 = true := by
  simp only [t_c1104_d1064_584_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_304 : Tree := .layer 0x0 0x433a299085d44bab1a108619d14c842ea25d58d08430cea862417512e86ca421867543120ba8974365210c33a299085d44bab1a108619d14c842ea25d58d0842f0ca86421752f0ca86421786543210ba9786543210c33a299085d44bab1a108619d14c842ea25d58d08430ce8a64217512eac68421 [(133, .layer 0x30862c160cdb63688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_304_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [304]) t_c1104_d1064_584_304 = true := by
  simp only [t_c1104_d1064_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_292 : Tree := .layer 0x0 0xf0c8a6241752f068ac421786453120ba9783456120bc32298905d4bc1a2b10840f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842786453120ba9873456210bc32298905d4c39a2b0904 [(274, .layer 0x0 0x25e1914c482ea61cd1584829786453120ba9873456120cbc32298905d4c39a2b09065e1914c482ea61cd1584832f0c8a62417530e68ac2419786453120ba987345612090f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8432f0c8a62417530e68ac241 [(162, .endScan 0x633674294ab1b44269e1914c482ea61cd15848334f0c8a62417530e68ac241131c03d54a558da20),
(161, .endScan 0x134f0c8a62417530e68ac2419a786453120ba9873456120cd3c32298905d4c39a2b09040b9633035c563688),
(133, .endScan 0x360650847a9563688)]),
(273, .layer 0x410442076065210774563688 0x8796453120ba9783456210c3cb2298905d4bc1a2b09061e5914c482ea5e0d15884210f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a189061e5950c842ea5e1950c8430f2c8a62417530e68ac241 [(162, .endScan 0x2ed0c611b958da2130f4c8a6241752f068ac421987a6453120ba9783456210c3d4b2a19085d4bc32a189040bb43182ae563688),
(161, .endScan 0x261e9914c482ea5e0d15848330f4c8a6241752f068ac421c2e40e12c6558da2186941c222eab1b44309b506029d563688),
(148, .endScan 0x6075220794aac6d1087a96453120ba9783456210c3d4b2298905d4bc1a2b108703a9103ca5563688),
(146, .endScan 0x6c0ca107a98ac6d1087a96453120ba9783456120c3d4b2298905d4bc1a2b09076065083b8c563688),
(133, .endScan 0x360652107ac563688),
(131, .endScan 0x36065210774563688)]),
(259, .layer 0x410442074075210af4563688 0x8796453120ba9783456210c3cb2298905d4bc1a2b09061e5914c482ea5e0d15884208796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c4830f2ca86421752f0ca86421 [(162, .endScan 0x62a6ce894ab1b4421ea5950c842ea5e1950c4830f52ca86421752f0ca8624187a96543210ba9786543120c3d4b2a19085d4bc32a189040c54d9d129563688),
(161, .endScan 0x261e9914c482ea5e0d15848330f4c8a6241752f068ac421879a6453120ba9783456120c3cd32298905d4bc1a2b108709b505505c563688),
(148, .endScan 0x87a96453120ba9783456210c3d4b2298905d4bc1a2b108703a90857a4563688),
(146, .endScan 0x680ea10af18ac6d1087a96453120ba9783456120c3d4b2298905d4bc1a2b0907407508578c563688),
(145, .endScan 0x987a6453120ba9783456120cc3d32298905d4bc1a2b108740752107ac563688),
(133, .endScan 0x34075210af4563688)]),
(162, .layer 0x0 0x12f0ca86421752f0ca862419786543210ba9786543120cbc32a19085d4bc32a189065e1950c842ea5e1950c4832f0ca86421752f0ca86241 []),
(161, .layer 0x309b5065053563688 0x8796453120ba9783456120c3cb2298905d4bc1a2b1085e25914c482ea5e0d158482f12c8a6241752f068ac421 []),
(148, .layer 0x0 0x4bc32298905d4bc1a2b10865e1914c482ea5e0d1588432f0c8a6241752f068ac421 []),
(146, .layer 0x0 0x4bc32298905d4bc1a2b09065e1914c482ea5e0d1584832f0c8a6241752f068ac241 []),
(145, .layer 0x36065210774563688 0x21e5914c482ea5e0d1584830f2c8a6241752f068ac421 []),
(133, .layer 0x360652108f5563688 0x0 []),
(131, .layer 0x360652108ee563688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_292_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [292]) t_c1104_d1064_584_292 = true := by
  simp only [t_c1104_d1064_584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_289 : Tree := .layer 0x0 0x1e1914c482ea5e0d158842f0c8a6241752f068ac4213c32298905d4bc1a2b1085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1914c482ea61cd158842f0c8a62417530e68ac421 [(145, .layer 0x3210ea407a5563688 0x12f0c8a6241752f068ac421 []),
(133, .layer 0x3210ea40ae6563688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_289_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [289]) t_c1104_d1064_584_289 = true := by
  simp only [t_c1104_d1064_584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421 [(131, .layer 0xd4c586b19563688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_261_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [584]) ++ [261]) t_c1104_d1064_584_261 = true := by
  simp only [t_c1104_d1064_584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_584 : Tree := .layer 0x0 0x3b2298905d4c39a2b1085d914c482ea61cd158842ec8a62417530e68ac42176453120ba987345621080ec8a62417530e68ac42176453120ba98734562108 [(560, t_c1104_d1064_584_560), (548, t_c1104_d1064_584_548), (545, t_c1104_d1064_584_545), (517, t_c1104_d1064_584_517), (324, t_c1104_d1064_584_324), (321, t_c1104_d1064_584_321), (304, t_c1104_d1064_584_304), (292, t_c1104_d1064_584_292), (289, t_c1104_d1064_584_289), (261, t_c1104_d1064_584_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_584_ok : valid 3 (((base ++ [1104]) ++ [1064]) ++ [584]) t_c1104_d1064_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_584_560_ok, t_c1104_d1064_584_548_ok, t_c1104_d1064_584_545_ok, t_c1104_d1064_584_517_ok, t_c1104_d1064_584_324_ok, t_c1104_d1064_584_321_ok, t_c1104_d1064_584_304_ok, t_c1104_d1064_584_292_ok, t_c1104_d1064_584_289_ok, t_c1104_d1064_584_261_ok, Bool.and_self]

private def t_c1104_d1064_580_546 : Tree := .layer 0x0 0x867453210ba9875634120c2a3b11885cd43b290a18619d14c842ea61d58d04830ce8a64217530eac68241867453210ba98756341208867453210ba9875634120c33a299085d4c3ab1a090619d14c842ea61d58d0482854762310b9a876521430bb42a19085d44bb2a1908619d14c842ea61d58d04830a8ec46217350eca42861 [(321, .layer 0xa1044206dc40c58d62523688 0x4c2a3b11885cd43b290a1866151d88c42e6a1d94850c24c2a3b11885cd43b290a1842259d14c842ea5e158d048312ce8a6421752f0ac682418976543210ba9786543210c4bb2a19085d4bc32a1908530a8ec46217350eca428612259d14c842ea61d58d048312ce8a64217530eac68241 [(276, .endScan 0x54c2a3b11885cd43b290a186a6151d88c42e6a1d94850c236b7074425291b4406d45b9884a52368854c2a3b11885cd43b290a1868d702f0b0a5236880b761ab0614a46d101b5b852232948da21314ce8a6421752f0ac6824198a67453210ba9785634120cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed152a862417512e86ca421210582046d6e0e910a523688),
(274, .endScan 0x16e20163599291b4405d402e6a725236886a2e06839c4a46d101b516e6418948da2036b43d4425291b4405d402f1b325236880b761ab04c4a46d10d68c0d0738948da21314ce8a6421752f0ac6824198a67453210ba9785634120cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed152a862417512e86ca241a1044206dc402c6b32523688),
(266, .endScan 0x2a6151d88c42e6a1d94850c3530a8ec46217350eca42861d68c288732948da21530a8ec46217350eca42861175033c6c2948da2036a2dcc885291b4406d45b9884a5236885d851a03594a46d1098a67453210ba9785634120cc533a299085d4bc2b1a0906629d950c842ea5e1950c843314eca86421752f0ca86421a1044206dc40cc6b0a523688),
(161, .endScan 0x2a259d14c842ea5e158d0483512ce8a6421752f0ac68241a8967453210ba9785634120d44b3a299085d4bc2b1a09075a30a6039a523688),
(148, .endScan 0x1530a8ec46217350eca428611b5b8580b2948da217603306ca5291b4406d6e0e910a523688),
(146, .endScan 0xd70a7560c4a46d10d45c0d0738948da202eb8338531291b442dc402c6b32523688),
(145, .endScan 0x3006eb5e0625236884d42a3b11885cd43b290a1845d40c5e362523688),
(138, .endScan 0x54c2a3b11885cd43b290a186dc40cc6b0a523688),
(137, .endScan 0x3517086839a523688)]),
(276, .layer 0x0 0x9854762310b9a876521430cc2a3b11885cd43b290a1849854762310b9a876521430912eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc2a3b11885cd43b290a184 [(266, .endScan 0xa8967453210ba9875634120d4c2a3b11885cd43b290a186a259d14c842ea61d58d0483512ce8a64217530eac68241a7698543120ba8974365210d3b4c2a18905d44ba1b29086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xc2ec2d1116548da2176035a214ca91b4436a05a22c59523688602cda846b2a46d10c2ec2d08c6548da2180b76a118ca91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582070bb0b44459523688),
(146, .endScan 0x5036b706542a46d10bb016b0b18548da20ed152a8624174f1286ca241),
(145, .endScan 0x89a67453210ba9785634120cd42a3b11885cd43b290a1870168cabc61523688),
(138, .endScan 0x1512ce8a6421752f0ac68241),
(137, .endScan 0x5b862b5119523688)]),
(274, .layer 0x0 0x9845672310b9a875612340cc22b391885cd43ab091a0512ce8a6421752f0ac68241225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc22b391885cd43ab091a04 [(268, .endScan 0xa8967453210ba9875634120d44aa3b11885cd43b290a186a259d14c842ea61d58d0483512ce8a64217530eac68241a7698543120ba8974365120cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xd45c0aa0e7148da21ad18142e2e291b4426299d14c842ea5e158d0483b502d0562e291b4405a702b0b1e5236884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a105020751702a839c523688),
(145, .endScan 0x98a67453210ba9785634120c4d33a299085d4bc2b1a09045d4029e366523688),
(140, .endScan 0x1512ce8a6421752f0ac68241),
(137, .endScan 0x351702a839c523688)]),
(273, .layer 0x410902085d40c53c6c523688 0x8967453210ba9785634120c4b3a299085d4bc2b1a090625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19086259d14c842ea61d58d048312ce8a64217530eac68241 [(137, .endScan 0x5a70c5615c523688),
(133, .endScan 0x5d40c53d4c523688),
(131, .endScan 0x5d40c53c6c523688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_546_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [546]) t_c1104_d1064_580_546 = true := by
  simp only [t_c1104_d1064_580_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_530 : Tree := .layer 0x28886108210882040d2d471626aa3688 0x8769453210ba897563421090ed2a864217512eca86421 [(322, .endScan 0x1a5471625d546d10a06a8c0e9d328da2006951c4477551b44281ae83146c6a36880baa1a304cd546d10034a8e621baa8da2006a8e2c497551b4406d45b8c0a16a36885a36031b122e46d109876a453210ba798563421081a544b135d546d109a876543210ba9786543210c084410340d5181d3a651b4408422081034a8e223baa8da2142090408baa1a304cd546d10210882040d2a39886eaa36882a118d4bc304c5d3b10a281e1daa550c842ea25d950c4830ed52a864217512eca86241210882040d2a38b12eaa3688),
(321, .endScan 0x34b512c4daa8da2140d7221d32651b4400d2d4488f6aa36885d85a3028c8d46d10175c8660992a8da200696a2c43b551b4400d6a258936aa36885026d71a142d46d1016ed4622245c8da2130ed48a642174f30ac684219a876543210ba9786543210cd43b2a19085d4bc32a190870415081bb0b4605191a8da2142090408bae43304c9546d10210882040d6a258936aa3688408241036e80118d53351b44150c86a61d8262e9d881504f30ed48a64217512eac68421210882040d2d44b136aa3688),
(292, .endScan 0xd85540a7445c8da21a822ed02a8b91b4406d55160c517236886d42141d2a2e46d10c2d1b4a1145c8da21a8da806a88b91b440637012e5517236880daa1611aa2e46d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421410542075a05c81d117236884082410236aa8b0628b91b4430412081da84283a545c8da21020b040ea36a01aa22e46d10c10482076155029d11723688),
(290, .endScan 0x5a26c063622d46d10a04dacc4545a8da21761601a528b51b4430a35c6c0546a36885d80b30a4a8d46d10a06376a8445c8da2140dacc6888b51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430209040d026d6622a2d46d10c1048206ec2c034a516a3688608241037602cc292a351b4420411081a06376a8445c8da210209040d036b31a222d46d10810482068136b31a116a3688),
(276, .endScan 0x1ad471624d546d10a05c8c0e9d328da2006b51c4473551b4435185d4444c6a36880d6e13508c2d46d10035a8e6219aa8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210c084410340b91819ba651b4408422081035a8e2239aa8da210ed52a862417512e86ca421210882040d6a38b126aa3688),
(273, .endScan 0x34b51cc43aa8da2140d7235886651b4400d2d4708ceaa36885c351a88898d46d101758866099aa8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190868411081169c36111b1a8da2102088408b72c3314c2a46d10210882040d2d47310eaa3688),
(268, .endScan 0x2eb10d1827551b4405d7203330caa36880daaa2e1192a46d10c2c4256352568da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8424209040da364017299946d10a10482045d621a304eaa3688),
(266, .endScan 0x5d85a260518d46d10bb0b44c1131a8da2035c2e062a6351b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843420b040dc351a90a18d46d10c1054206ec2d13028c6a3688),
(265, .endScan 0x34b51c447aa8da2140d723052e651b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210882040d2d47111eaa3688),
(261, .endScan 0x281ae46074cca36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864218108820681ae46074cca3688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421210882040d2d471626aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_530_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [530]) t_c1104_d1064_580_545_530 = true := by
  simp only [t_c1104_d1064_580_545_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_522 : Tree := .layer 0x30844104a10482045d445b4641aa3688 0x8769453210ba897563421090ed2a864217512eca86421 [(322, .endScan 0xba05466663546d101750b68c186a8da21ad18510e68a91b4400d15999171aa36880ba85b380c3546d101b516e6444548da202e0b68c8b0d51b4430a35d290a16a36886c28b48d122e46d109876a453210ba79856342108ba85a32343546d109a876543210ba9786543210d08241022ea16d1830d51b4420415081d68c288734548da20a846352f0c13174ec426a09a10482045d42d9c061aa3688508241022e0b68c8b0d51b4421daa550c842ea25d950c4830ed52a864217512eca86241a10482045d42da3221aa3688),
(321, .endScan 0xd511850f446c8da202ea3299830d51b4400a72d708e952368801a657322c3546d1017519464686a8da202ea32cc890d51b4405c32b99121aa36885d851303542d46d10d8516507245c8da2130ed48a642174f30ac684219a876543210ba9786543210cd43b2a19085d4bc32a190860412081034cae64586a8da21820a0408da8ab52222e46d10a10482045c32999161aa36886082410236a2cd4850b51b44150c86a61d8262e9d8814c5330ed48a64217512eac68421a10482045d46533221aa3688),
(292, .endScan 0xd85162a0e45c8da21b0a2c54628b91b442ec2e0215517236886070a83d2a3646d10d8516207545c8da21b0b42a0e88b91b4428d70d2845172368801768b522a2e46d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca8642141054206e168c88d117236884082c1037617010aa8b91b4410414081d8516207545c8da20820a040ec2d0a83a22e46d104105020761458a8391723688),
(290, .endScan 0xda516e0622d46d10bb0a24c2945a8da21b5828074a8b51b4400d35999151aa36885c251a0d4a2d46d10c28d71b0445a8da2170a3423588b51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8438209040dd8512614a2d46d1043215a9687098ab75013624a0842103803aa0f4a8d91b4420412081b84a341a945a8da210209040dc28d08d622d46d10c1048206ec289303516a3688),
(276, .endScan 0x5c32a33321aa36880b8656660c3546d1002e5adc232548da2006caccc8b0d51b4405c32b191a1aa36885032d839612ac6d109a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190848422081168ca02e5c728da2082108408172d6e1192a46d10810482045c32b33221aa3688),
(274, .endScan 0x17616898150b51b4405d46533061aa36880da856e21c2a46d10034ca6645a6a8da2032a2e57030b91b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210d08241022ea3299830d51b44304140811b50adc438548da210ed52a862417512e86ca241a10482045d46533221aa3688),
(273, .endScan 0x2e832a1998d51b4405d445b3061aa36886b4642839c2a46d10c04cac78526a8da21350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c8430209040e026563c293546d10a10482045d445b3221aa3688),
(268, .endScan 0x1a55b16253546d10034caccc1a6a8da200699598874d51b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c842421104081a55b16253546d10810482040d32b33229aa3688),
(265, .endScan 0xb41cb01ac6548da21ad190a262ca91b4426a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421810542075a32144399523688),
(261, .endScan 0x5d06546709aa36884d43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10482045d445b4609aa3688),
(259, .endScan 0x9a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca864219a876543210ba9786543210cd43b2a19085d4bc32a190866a1d950c842ea5e1950c843350eca86421752f0ca86421a10882045d06546661aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_522_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [522]) t_c1104_d1064_580_545_522 = true := by
  simp only [t_c1104_d1064_580_545_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_322 : Tree := .layer 0x810482040d2aa66646aa3688 0x21da514c842e9e6158d08428976543210ba978654321081da6150c842ea25d950c482ed30a864217512eca86241 [(276, .endScan 0x6ab1c5892d51b4400d55333066aa368801aaa6621cd546d101705b4641b2a8da2035584ac132e51b443015531e066aa368801aa33322cd546d10b7018632a31a8da2146c2dc4445391b44261da914c842e9e6158d084206aa9cc893551b442629d950c842ea5e1950c842ed152a862417512e86ca421810482040d55333226aa3688),
(273, .endScan 0x695639886d51b443012aa6318eaa3688602554cc19d546d101750b670132a8da21a88a80f427551b443012a31e14eaa3688602aa63c21d546d10c28d4eb0231a8da21a8d4806e51391b44261da914c842e9e6158d0843809552f087551b442629d950c842ea5e1950c842ed1348a62417512e68ac42181048207012aa63c0eaa3688),
(268, .endScan 0x1755868c132a8da202eaa019987551b4406d6e1602ca523688616032b1a94b46d1017558660c32a8da202ea868c1c6551b4430a2ec6850c6a36886c28b60c518d46d10c2d1b4a0a29c8da2130ed48a642174f30ac6842117558460e32a8da21314eca86421752f0ca86421a10482045d561a304caa3688),
(265, .endScan 0x34ab1c4476a8da20069553302f551b4435a30a21c5a5236880dadc2c04b4a46d10c04aa99817aa8da2006951988af551b4400d5533111eaa36880da836e8118d46d1018dd45c2229c8da2130ed48a642174f30ac68421034aa9c447aa8da21314eca86421752f0ca86421810482040d2aa6621eaa3688),
(261, .endScan 0xa06aa181d3b28da200695533067551b4405d42da304caa36880baa80664cd546d10034aa98c63aa8da2006951998a7551b4400d5533310eaa36886146a74a118d46d10d8514d83229c8da2130ed48a642174f30ac68421034aa9cc43aa8da21314eca86421752f0ca86421810482040d2aa6660eaa3688),
(193, .endScan 0x2ea168c83a551b4405d56118274aa368801a547322cd546d10035589624d6a8da214614ec6056351b44283b0b888aa7236884c3b52299085d3cc2b1a10840d2aa73226aa3688),
(164, .endScan 0x168d8818d89391b44063751708527236886c28b48d0a4e46d10d46a4037449c8da2168d80c6c29391b442d1b1031b12723688),
(162, .endScan 0x16e20618d8a351b4406d41b740546a36886c28b60c4a8d46d10d690303ac51a8da216e030c652a351b442dc40c319546a3688),
(148, .endScan 0x140aa1819bb651b4400d553310e6aa368843b54aa18905d3cc21b290840d55333226aa3688),
(146, .endScan 0x695199837551b4400d2a3310eeaa368843b54aa18905d3cc21b289040d2a33322eaa3688),
(145, .endScan 0xb71080ca999c8da202eab0cc132551b443012aa63c0eaa3688),
(140, .endScan 0x1a88a805e87551b4405d561a304caa3688),
(138, .endScan 0x2ea16c5886551b4405d42da320caa3688),
(137, .endScan 0xd2aa6621eaa3688),
(133, .endScan 0xd2aa6660eaa3688),
(131, .endScan 0xd2ac71625aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [322]) t_c1104_d1064_580_545_322 = true := by
  simp only [t_c1104_d1064_580_545_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_321 : Tree := .layer 0x810482040d2e54e644aa3688 0x21da514c842e9e6158d084312eca86421752f0ca864218976543210ba9786543210810ed28a64217512eac68421 [(292, .endScan 0xc2ec0d84255c8da2036a353022ab91b44299e2514c842ea25d58d08434cf128a64217512eac68421a6789453210ba8975634210e1760690a2ae46d10c2ec2c21155c8da2186c0d842aab91b44299e2514c842ea25d58d08434cf128a64217512eac6842198a76543210ba9786543210cc53b2a19085d4bc32a1908699e2514c842ea25d58d08434cf128a64217512eac68421810582070bb0361095723688),
(290, .endScan 0x299e2514c842ea25d58d048236a2c3a82a351b44299e2514c842ea25d58d04834cf128a64217512eac68241a6789453210ba89756341208ba0d4ea0a8d46d10b74008c6e51a8da216e03118d8a351b44299e2514c842ea25d58d04834cf128a64217512eac6824198a76543210ba9786543210cc53b2a19085d4bc32a1908699e2514c842ea25d58d04834cf128a64217512eac6824181048206dd00c463546a3688),
(276, .endScan 0x1ad589624d546d10a05ca10e9d328da2006b5624473551b4405c3299906caa368851a0d4e08cad46d10035ab16219aa8da2006b512c4d3551b4428160d8ca8a7a3688617506e1114e46d109876a453210ba7985634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ed52a862417512e86ca421210882040d6ac4b126aa3688),
(274, .endScan 0x503558866cca46d10034b91cc1b2a8da200697238876551b4406d455a90627236880ba643304d9546d10c04b91781b2a8da2006b91cc896551b4428136b8d08c6a36886c2d0683944e46d109876a453210ba7985634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ed52a862417512e86ca241810482040d2e47322caa3688),
(268, .endScan 0x5d7283304caa36886a2e5006719546d101b557080b3548da2185881ac6a62d1b4405d7281838caa36880bae4330619546d10a35436a0c31a8da2176025c2946351b4406b741a828a7236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045d7283304caa3688),
(266, .endScan 0x35446143d0ab236880ba8ca66099546d10029cb5c233548da2006995cc8a6551b4405d4651918caa36880ba8cb32219546d10170cae64432a8da2176144c0d46351b4436145941c8a7236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045d4653320caa3688),
(164, .endScan 0x17114622e89391b4406d6e2288527236886c28b2838a4e46d10b85a311a149c8da21b0b41a0e89391b442e228c45d12723688),
(162, .endScan 0x168860d81a93d1b4406d2d228c546a36885d80970a4a8d46d10b44c3116159a8da2140b06c65293d1b442e10dc05c546a3688),
(148, .endScan 0x140b94219ba651b4400d72a710e4aa368843b54aa18905d3cc21b290840d72a73224aa3688),
(146, .endScan 0x697239836551b4400d2e4710ecaa368843b54aa18905d3cc21b289040d2e47322caa3688),
(145, .endScan 0xc28d95a4189c8da2036b5614131391b443012e54bc0caa3688),
(140, .endScan 0x2dd94058a6651b4405d7283304caa3688),
(138, .endScan 0x2ea22c5887551b4405d4653320caa3688),
(137, .endScan 0xd2e54e21caa3688),
(133, .endScan 0xd2e54e60caa3688),
(131, .endScan 0xd2d589626aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [321]) t_c1104_d1064_580_545_321 = true := by
  simp only [t_c1104_d1064_580_545_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_292 : Tree := .layer 0xa1050206dc30841d52723688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(274, .endScan 0x17608510dc5391b44361452a8c627236880dadc151094e46d10d85a1507189c8da2035b82d4425391b4428c70b7050a7236886168da908c4e46d101b542c23529c8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed152a862417512e86ca24181048206ec10a21b8a723688),
(273, .endScan 0x146344da845391b4406d46a684627236880daaa4518c4e46d10d85162071a9c8da2035ba054139391b4428c68da850a723688617506e08c4e46d1014e586225a9c8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed1348a62417512e68ac241210502068c689b508a723688),
(266, .endScan 0xd85162a0e29c8da21b0a2c54625391b442ec2e02154a7236886c058a83a94e46d10d8516207529c8da21b0b42a0e85391b4428d70d2844a72368801768b52294e46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214105020761458a838a723688),
(265, .endScan 0x1b5b8854429c8da21710b0a34a5391b4436a1034694a7236880dae2151294e46d101b5548a3429c8da2036b7054425391b4406ab517084a7236880a72c351294e46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582046d6e21510a723688),
(259, .endScan 0xb46431d01a9c8da2036b710a831391b442e168c88c627236880d6e816a094e46d10a35c21581a9c8da214638543531391b4406ab51710627236880d4ac04ba94e46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206d1b085606a723688),
(162, .endScan 0x5cb1d2835391b443615102e86a7236880d56025c4d4e46d10035d0dc11a9c8da202ed00c6a35391b44053961a912a723688),
(148, .endScan 0x355a8b8885391b4428d703a054a72368843b54aa18905d3cc21b290846ab517110a723688),
(146, .endScan 0x1a8c29d4231391b4430368da846272368843b54aa18905d3cc21b28906ec10a21b8a723688),
(145, .endScan 0x1b51ad05189c8da2185546d4131391b4428c689b508a723688),
(140, .endScan 0x35b885a885391b4406b740b504a723688),
(138, .endScan 0x1a8d85444a5391b44361458a838a723688),
(137, .endScan 0x6d6e21510a723688),
(133, .endScan 0x3614585518a723688),
(131, .endScan 0x2dc30841d52723688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [292]) t_c1104_d1064_580_545_292 = true := by
  simp only [t_c1104_d1064_580_545_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_290 : Tree := .layer 0x21048206e108d691a26a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x502c1963294f46d10a05832c6c29e8da2170b3013525351b442e146846a626a36886168d8d10c4d46d10a0598dc8429e8da2140b74c50853d1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed152a862417512e86ca4214108420a8160cb194a7a3688),
(273, .endScan 0x5c2518d1a14d46d10b44c31c2529a8da21851b1b5031391b442e128d06a4a6a36886d40960c4d4d46d10a06376b0429a8da2168c31c2c85351b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed1348a62417512e68ac421a1048206d130c70b0a6a3688),
(268, .endScan 0x2ec04b30a4a6a36885d809660694d46d10da894098d29a8da2176024c29a5351b4436a04b0634a6a36885d80b30a614d46d10c2d1b1a2429a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048206ec04b30a4a6a3688),
(265, .endScan 0x2dd003b0b0a6a36885d85840d614d46d10bb103216529c8da21761081a5a5351b4430a3636a10a7236885d858069494d46d10b859809a929a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048206ec2c20694a6a3688),
(261, .endScan 0x2d10c19606a7a3688614686ea0c4d46d10bb0a24c2929a8da2176025b8131351b442d130c7086a6a36885026d6620d4d46d10a05b32c4189e8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206d10c19606a7a3688),
(148, .endScan 0x140b0658ca53d1b4400d69da88626a368843b54aa18905d3cc21b290868160cb194a7a3688),
(146, .endScan 0x1409b5988453b1b4430076b2a06276368843b54aa18905d3cc21b289068136b31a0a6a3688),
(145, .endScan 0xc28daaa4189c8da217603542931391b442d130c70b0a6a3688),
(140, .endScan 0x17603544585391b442ec04b30a4a6a3688),
(138, .endScan 0x176144a4685351b442ec2893034a6a3688),
(137, .endScan 0x2ec2c20694a6a3688),
(133, .endScan 0x2e108d691326a3688),
(131, .endScan 0x2e108d691a26a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [290]) t_c1104_d1064_580_545_290 = true := by
  simp only [t_c1104_d1064_580_545_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_276 : Tree := .layer 0x810482040d72a66644aa3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108ed30a862417512e86ca421 [(265, .endScan 0x35ab1c4472a8da2006b953302e551b4429da6150c482ea25d0d948434ed30a862417512e86ca421a7698543120ba8974365210d3b4c2a18905d44ba1b29086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482040d72a6621caa3688),
(259, .endScan 0xa05ca1819bb28da2140b9430177651b4405a3280b86eca36886160bb1a0a8d46d10035571cc58548da2140b9181997651b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181088206817286066eca3688),
(146, .endScan 0x1ae46660d9546d10768a9543120ba7894365120c3b54aa18905d3cc21b289040d7233322caa3688),
(145, .endScan 0x7689a453120ba7893456120bb44d2298905d3c49a2b10870172a63c0caa3688),
(140, .endScan 0x18582ec6846351b4430b05d8d08c6a3688),
(138, .endScan 0x2e116c5886d51b4405c32b3320caa3688),
(137, .endScan 0xd72a6621caa3688),
(133, .endScan 0xd72a6660caa3688),
(131, .endScan 0xd6ac71624aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [276]) t_c1104_d1064_580_545_276 = true := by
  simp only [t_c1104_d1064_580_545_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_274 : Tree := .layer 0x810482040d2e466645aa3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108ed30a862417512e86ca241 [(265, .endScan 0x29da6150c482ea25d0d94482069723302ed51b4429da6150c482ea25d0d944834ed30a862417512e86ca241a7698543120ba8974365120cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482040d2e46621daa3688),
(261, .endScan 0x281ae46074cca368801a5c8cc19b546d10175194cc132a8da21a8b908193a551b4400d2e46318daa36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482040d2e46660daa3688),
(145, .endScan 0x7689a453120ba7893456120bb44d2298905d3c49a2b1087012e463c0daa3688),
(140, .endScan 0x1a899005e86d51b4405d621a304eaa3688),
(138, .endScan 0x2dc3205d86651b4405d4653320caa3688),
(137, .endScan 0xd2e46621daa3688),
(133, .endScan 0xd2e46660daa3688),
(131, .endScan 0xd2d471626aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [274]) t_c1104_d1064_580_545_274 = true := by
  simp only [t_c1104_d1064_580_545_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_273 : Tree := .layer 0x81048207012e54c781aa3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x1758b0cc132a8da2170cb0b4146391b44299e2514c482ea25cd1588434cf128a62417512e68ac42198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045d62c3304caa3688),
(266, .endScan 0x299e2514c482ea25cd15848340d720b526391b44299e2514c482ea25cd1584834cf128a62417512e68ac24198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181044206dc4640654c723688),
(140, .endScan 0x1a899501e84d51b4405d62c3304caa3688),
(138, .endScan 0x2ea22d9884d51b4405d445b320caa3688),
(137, .endScan 0x3012e54cc19aa3688),
(133, .endScan 0x3012e54c631aa3688),
(131, .endScan 0xd2d58e621aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [273]) t_c1104_d1064_580_545_273 = true := by
  simp only [t_c1104_d1064_580_545_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_268 : Tree := .layer 0xa10482045d62c34609aa3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x35132a017a1aa36880daab8521c2a46d1002c58dcc58568da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482075132a017a1aa3688),
(138, .endScan 0x140cb4c5894ab1b4430b1032b1a95a3688),
(137, .endScan 0x6d55c2c059523688),
(133, .endScan 0x5d72806661aa3688),
(131, .endScan 0x5d62c34609aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [268]) t_c1104_d1064_580_545_268 = true := by
  simp only [t_c1104_d1064_580_545_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_266 : Tree := .layer 0xa10482045d445b4641aa3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x16e19405d8728da216839603474a91b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045d445b1621aa3688),
(137, .endScan 0x35a32144399523688),
(133, .endScan 0x5d445b4609aa3688),
(131, .endScan 0x5d06546661aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [266]) t_c1104_d1064_580_545_266 = true := by
  simp only [t_c1104_d1064_580_545_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_265 : Tree := .layer 0x810482040d2e54cc43aa3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0xd2e54cc0baa3688),
(131, .endScan 0xd2d58e223aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [265]) t_c1104_d1064_580_545_265 = true := by
  simp only [t_c1104_d1064_580_545_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_261 : Tree := .layer 0x810482040d2e54ccc1aa3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x281ae50c0e9ca3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [261]) t_c1104_d1064_580_545_261 = true := by
  simp only [t_c1104_d1064_580_545_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545_259 : Tree := .layer 0x210882040d2d58e2c4aa3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) ++ [259]) t_c1104_d1064_580_545_259 = true := by
  simp only [t_c1104_d1064_580_545_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_545 : Tree := .layer 0x0 0x1da114c842ea25d58d08423b42a19085d44bb2a19084 [(530, t_c1104_d1064_580_545_530), (522, t_c1104_d1064_580_545_522), (322, t_c1104_d1064_580_545_322), (321, t_c1104_d1064_580_545_321), (292, t_c1104_d1064_580_545_292), (290, t_c1104_d1064_580_545_290), (276, t_c1104_d1064_580_545_276), (274, t_c1104_d1064_580_545_274), (273, t_c1104_d1064_580_545_273), (268, t_c1104_d1064_580_545_268), (266, t_c1104_d1064_580_545_266), (265, t_c1104_d1064_580_545_265), (261, t_c1104_d1064_580_545_261), (259, t_c1104_d1064_580_545_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_545_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [545]) t_c1104_d1064_580_545 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_545_530_ok, t_c1104_d1064_580_545_522_ok, t_c1104_d1064_580_545_322_ok, t_c1104_d1064_580_545_321_ok, t_c1104_d1064_580_545_292_ok, t_c1104_d1064_580_545_290_ok, t_c1104_d1064_580_545_276_ok, t_c1104_d1064_580_545_274_ok, t_c1104_d1064_580_545_273_ok, t_c1104_d1064_580_545_268_ok, t_c1104_d1064_580_545_266_ok, t_c1104_d1064_580_545_265_ok, t_c1104_d1064_580_545_261_ok, t_c1104_d1064_580_545_259_ok, Bool.and_self]

private def t_c1104_d1064_580_530_322 : Tree := .layer 0x0 0x43b4a299085d3cc2b1a108512eca86421752f0ca8642103b4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(276, .endScan 0x53b4c2a19085d44bb2a189068171c8b1358a3688544b3aa18905d4c3a1b289069da6150c842ea25d950c483512cea862417530e86ca241a8967543120ba9874365120d02e38b816b146d10a7698543210ba8976543120a61da914c842e9e6158d084340b8a2e0dac51b442629d950c842ea5e1950c8434ed30a864217512eca86241),
(273, .endScan 0x6951d5886e51b44281ae39310d8a36885035c72819b146d10a06bb27013628da216e0860e526651b4428171c9c18d8a36885035c73811b146d10c28d73302b0a8da2006b75cc851191b44261da914c842e9e6158d084340d714e0c6c51b442629d950c842ea5e1950c8430ed348a62417512e68ac4214105420681ae39380d8a3688),
(268, .endScan 0x16ec328c530a8da2168d8641d86151b4405bb0ca0acc2a368805bb0c98b0c2a368805bb0d1828caa3688130ed48a642174f30ac6842116ec1462e30a8da21314eca86421752f0ca86421),
(265, .endScan 0xa06a8cc0d7a28da2140d71c888ec51b4430172941c5d8a36880b7619414b8546d10a06b8e5017628da2140b8e460cec51b44281ae38c09d8a36880d70b742138546d10d46a0397228c8da2130ed48a642174f30ac68421a06b8a3067628da21314eca86421752f0ca864214105420681ae39181d8a3688),
(261, .endScan 0xa06a8cc1d3a28da2140d71c8872c51b44281ae8c644d8a36885b8218464d9946d10a06b8e4c19628da2140b8e458d2c51b44281ae38b0a58a36880d70b746118546d1016ec05ce228c8da2130ed48a642174f30ac68421a06b8a2c69628da21314eca86421752f0ca864214105420681ae3916258a3688),
(193, .endScan 0xa06b98c519628da202dd828c53a151b4422699d50c482ea5e10d944830ed348a642174f30ac682418769a453210ba7985634210cc3b52299085d3cc2b1a108681ae28b8358a3688),
(164, .endScan 0x2ec05b833123236886a3501cb8a4646d1001add732224646d10),
(162, .endScan 0xd70b7460a8546d101ae16e84350a8da201ae16e64450a8da21134cea86241752f086ca241),
(161, .endScan 0x140d7418a2ec51b4405bb0d18254aa368844d33aa18905d4bc21b2890681ae38b8158a3688),
(148, .endScan 0x544b3aa18905d4bc21b28906a259d50c482ea5e10d94483512cea86241752f086ca241),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681ae39380d8a3688),
(140, .endScan 0xb761946298546d10),
(138, .endScan 0x500ed16629b146d10),
(137, .endScan 0x281ae39181d8a3688),
(133, .endScan 0x281ae3916258a3688),
(131, .endScan 0x281aa33066e8a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [322]) t_c1104_d1064_580_530_322 = true := by
  simp only [t_c1104_d1064_580_530_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530_321 : Tree := .layer 0x4105420681adc517068a3688 0x112cea86241752f086ca24110ed28a642174f30ac684218976543210ba9786543210c4bb2a19085d4bc32a190848967543120ba9874365120bb44a299085d44bab1a0905da2514c842ea25d58d08430ed28a64217512eac68421 [(268, .endScan 0x16ec86ac13228da2168d90c19a6451b4405bb21a82cc8a368851a60b3129a546d1016ec8660d3228da21314cea86241752f086ca241175c8660d3228da216e1008e947651b4406b70b9888a3236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045bb21ab04c8a3688),
(266, .endScan 0xda91431723228da21a8b8541e26451b4435170a81ccc8a36885035c8b829d146d10031babc153228da21314cea86241752f086ca24116e035c533228da2036a2dcc846451b443523041eb4c8a36884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421810942085b80cee28c8a3688),
(164, .endScan 0xc2ec2d0cc48c8da21a83a817469191b442ec10c1995532368844d33aa18905d4bc21b28907507502bd12323688),
(162, .endScan 0x1409b5788aa151b4428136af20543636885b84023a4ad946d1089a67543120ba9784365120cc533aa18905d4bc21b289068136af1a142a3688),
(161, .endScan 0x2dc06b8a2e451b4405d7219826c8a36884c533aa18905d4bc21b2890681adc4b8168a3688),
(145, .endScan 0xa8967543120ba9784365120d44b3aa18905d4bc21b2890681ae47380d8a3688),
(140, .endScan 0x2dd90c58a6451b4405bb21ab04c8a3688),
(138, .endScan 0x17622841ea6451b4405b80cee28c8a3688),
(137, .endScan 0x281adc5181e8a3688),
(133, .endScan 0x281adc516268a3688),
(131, .endScan 0x281ae47066c8a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [321]) t_c1104_d1064_580_530_321 = true := by
  simp only [t_c1104_d1064_580_530_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530_292 : Tree := .layer 0x0 0x8967543120ba9784365120c4b3aa18905d4bc21b289048976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421112cea862417530e86ca241 [(266, .endScan 0x2a259d50c482ea61d0d9448385c86a1c35191b4429da6114c842ea25d58d08434ed308a64217512eac68421a8967543120ba9874365120d44b3aa18905d4c3a1b289069da6114c842ea25d58d08434ed308a64217512eac6842198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xd4654614c68c8da21ad02ec222d191b4430b90d4195a3236886168dac08b4646d1098a67543120ba9784365120cc533aa18905d4bc21b289046d55160cca3236880daa15c1a94646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1048207519518531a323688),
(259, .endScan 0xc2ec2aa1988c8da2185d8554171191b4430b90d433623236880bb50b560c4646d1098a67543120ba9784365120cc533aa18905d4bc21b289075a05c81ce232368801aad9d22c4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070bb0aa8662323688),
(162, .endScan 0x5c8e72835691b4406d50ae0c6a3236883b454a299085d3c4ab1a09066299d50c482ea5e10d94483314cea86241752f086ca241),
(161, .endScan 0x44d33aa18905d4bc21b289070b46d2845a3236884c533aa18905d4bc21b289076155029d1a323688),
(140, .endScan 0x6168d9ca114646d10),
(138, .endScan 0x1512cea86241752f086ca241),
(137, .endScan 0x3519518531a323688),
(133, .endScan 0x6d5503570a323688),
(131, .endScan 0x35195185662323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [292]) t_c1104_d1064_580_530_292 = true := by
  simp only [t_c1104_d1064_580_530_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530_290 : Tree := .layer 0x0 0x44b3aa18905d4bc21b2890512cea86241752f086ca2418967543120ba9784365120a25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8422259d50c482ea61d0d9448312cea862417530e86ca241 [(268, .endScan 0x29da6114c842ea25d58d04836e10605d85651b4429da6114c842ea25d58d04834ed308a64217512eac68241a8967543120ba9874365120d44b3aa18905d4c3a1b289069da6114c842ea25d58d0483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421),
(265, .endScan 0xb44d807ac28a8da21409b58f0451b1b4426299d50c482ea5e10d94483ad0360652d451b4426299d50c482ea5e10d94483314cea86241752f086ca241bb0b00d2b28a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542068136b1e40a363688),
(261, .endScan 0xb44d8078ca8a8da21409b58f035151b4426299d50c482ea5e10d944822eb80b9931451b4426299d50c482ea5e10d94483314cea86241752f086ca241a04dacc43a8a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482068136b1e22a2a3688),
(161, .endScan 0x1314cea86241752f086ca24189a67543120ba9784365120cc533aa18905d4bc21b289068136b31a1a2a3688),
(140, .endScan 0x1512cea86241752f086ca241),
(137, .endScan 0x28136b1e40a363688),
(133, .endScan 0x28136b1e22a2a3688),
(131, .endScan 0x2d13601e3622a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [290]) t_c1104_d1064_580_530_290 = true := by
  simp only [t_c1104_d1064_580_530_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530_289 : Tree := .layer 0x4105420681adc717028a3688 0x112cea86241752f086ca2418967543120ba9784365120c4b3aa18905d4bc21b28906259d50c482ea5e10d9448312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4b3aa18905d4c3a1b28906259d50c482ea61d0d9448312cea862417530e86ca241 [(137, .endScan 0x281adc7181a8a3688),
(133, .endScan 0x281adc716228a3688),
(131, .endScan 0x281ae46066e8a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [289]) t_c1104_d1064_580_530_289 = true := by
  simp only [t_c1104_d1064_580_530_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530_261 : Tree := .layer 0x4105420681adc722c48a3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x281ae4660e98a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) ++ [261]) t_c1104_d1064_580_530_261 = true := by
  simp only [t_c1104_d1064_580_530_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_530 : Tree := .layer 0x0 0x433aa18905d4c3a1b289050cea862417530e86ca241867543120ba9874365120c33aa18905d4c3a1b2890619d50c482ea61d0d944830cea862417530e86ca2410ed08a64217512eac684211da150c842ea25d950c8430cea862417530e86ca241 [(322, t_c1104_d1064_580_530_322), (321, t_c1104_d1064_580_530_321), (292, t_c1104_d1064_580_530_292), (290, t_c1104_d1064_580_530_290), (289, t_c1104_d1064_580_530_289), (261, t_c1104_d1064_580_530_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_530_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [530]) t_c1104_d1064_580_530 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_530_322_ok, t_c1104_d1064_580_530_321_ok, t_c1104_d1064_580_530_292_ok, t_c1104_d1064_580_530_290_ok, t_c1104_d1064_580_530_289_ok, t_c1104_d1064_580_530_261_ok, Bool.and_self]

private def t_c1104_d1064_580_529_322 : Tree := .layer 0x2108820a81ae07272c2a3688 0x21da514c842e9e6158d08428976543210ba978654321087698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(268, .endScan 0xb705860e530a8da216e0b0c1d86151b442dc16184acc2a36885180d93b294646d10b7043072e30a8da21461ad78286151b4405bb519828c8a36886a28c2bc519146d101adc2e62228c8da2130ed48a642174f30ac68421b7058072e30a8da21314eca86421752f0ca8642121048206dc1618394c2a3688),
(265, .endScan 0xa06b81ca570a8da2140d703958e151b4405b86b9105c8a36885b82c3094b8546d10a06b8e50474a8da2140b81ca5ce151b44281ae074a9c2a36886b48183d519146d10171d46a2268c8da2130ed48a642174f30ac68421a06b8152e70a8da21314eca86421752f0ca864212108820a81ae07295c2a3688),
(261, .endScan 0xa06b81c9d3228da2140d7039566451b4405d45d9304c8a36885b82c3064d9146d10a06b8e4c494a8da2140b81c9dc6451b44281ae073a8c8a368850353ae6119146d10b46188ce2a8c8da2130ed48a642174f30ac68421a06b814ee3228da21314eca86421752f0ca864218108820a81ae07274c8a3688),
(193, .endScan 0x2dc354c83a451b442dc1601ca742a36885035c53826a546d10a0550e706b8a8da210ed348a642174f30ac682418769a453210ba7985634210cc3b52299085d3cc2b1a108681ae0539742a3688),
(164, .endScan 0x1a9b85cc448c8da202e3a8d4469191b4421daa514c842e9e6158d0843a8c0e62ca9191b4406a6e173112323688),
(162, .endScan 0xd45230ace5228da21ad2060f52a451b4421daa514c842e9e6158d0483a8230af1aa451b4435148c2bc548a3688),
(161, .endScan 0x5b86b9c0542a36880b76a3304a9146d10a06b8e70454a8da2140b81ce5ca151b44281ae0739542a3688),
(148, .endScan 0x502e07272e8546d10876a9543120ba7984365210c3b54aa18905d3cc21b2908681703939742a3688),
(146, .endScan 0x600da62634d546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681ae3938252a3688),
(140, .endScan 0x16e0b0c1ca6151b442dc1618394c2a3688),
(138, .endScan 0x2ea2ec9886151b4405b86b9320c8a3688),
(137, .endScan 0x281ae07295c2a3688),
(133, .endScan 0x281ae0727642a3688),
(131, .endScan 0x281ae07272c2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [322]) t_c1104_d1064_580_529_322 = true := by
  simp only [t_c1104_d1064_580_529_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_321 : Tree := .layer 0x2108820a81acc0a72e2a3688 0x21da514c842e9e6158d084312eca86421752f0ca864218976543210ba978654321083b44a299085d44bab1a0905da2514c842ea25d58d08430ed28a64217512eac68421 [(276, .endScan 0x602ea0a7a4a546d10a05ca1cc4d4a8da214cf12a862417512e86ca421a6789543120ba8974365210d33c4aa18905d44ba1b2908699e2550c482ea25d0d9484340b942e0da951b442e1462c68a52a368861a886b1954646d109876a453210ba7985634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca421a104820681728738352a3688),
(274, .endScan 0x14cf12a862417512e86ca241a06b91cc494a8da214cf12a862417512e86ca241a6789543120ba8974365120d33c4aa18905d44ba1b2890699e2550c482ea25d0d9448340d722e0d2951b442818eaf40a52a36880b86a73a144646d109876a453210ba7985634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca241a104820681ae4738252a3688),
(268, .endScan 0x5bb283304caa36885b865006699946d1016eca0c0b32a8da21461844e1a6e51b4405bb219830caa36880d42d73121a546d10175ca060d3328da202eb30ac147451b4428d84b9848d3236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045bb283304caa3688),
(266, .endScan 0x35b06403d4c2a36880b70ca66099546d1016e194c4332a8da2140d304e5a7151b4406545d5e10a3236880b465332319546d1016e19464632a8da21ad2300f445591b4406d46b5888a3236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045b8653320caa3688),
(164, .endScan 0xc2ed4174448c8da2036a3534469191b4421daa514c842e9e6158d08422e1a9ce889191b4430ba886b192323688),
(162, .endScan 0xb44c3162558a8da2140c6cce0ab151b4421daa514c842e9e6158d048368c3162c8b151b442d130c58b162a3688),
(161, .endScan 0x5b86519074aa36880bae50304d9946d10a06b7170458a8da2140b302e5cb151b44281acc0b9562a3688),
(148, .endScan 0x502cc0a72ec546d10876a9543120ba7984365210c3b54aa18905d3cc21b2908681660539762a3688),
(146, .endScan 0x600dd4a6349546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681ae4738252a3688),
(140, .endScan 0x2dd94198a6151b4405bb283304caa3688),
(138, .endScan 0x2e235898a6651b4405b8653320caa3688),
(137, .endScan 0x281acc0a95e2a3688),
(133, .endScan 0x281acc0a7662a3688),
(131, .endScan 0x281acc0a72e2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [321]) t_c1104_d1064_580_529_321 = true := by
  simp only [t_c1104_d1064_580_529_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_292 : Tree := .layer 0x210482046a55c2e622323688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211da6114c842ea25d58d0842 [(274, .endScan 0x146b81b9851191b442e050a33972323688617507509c4646d10035bb561188c8da2185a3674231191b4430346ce8562323688617507509c4646d10035c6bc1588c8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842f2d508a64217512eac68421210502070a68d9d0a2323688),
(265, .endScan 0x1b51a954468c8da2176170284ad191b4429da6114c842ea25d58d08434ed308a64217512eac68421c2ea0ea1468c8da2031570b84ad191b4429da6114c842ea25d58d08434ed308a64217512eac6842198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582046d46a5511a323688),
(259, .endScan 0xd46c294c588c8da2036a352a871191b4406d46aab06232368861551b3a0c4646d10d46c0a62d88c8da2031570b98b1191b4430bb50550e23236880172c73a2c4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070bb5053a22323688),
(162, .endScan 0x6d44298c6ab236883b454a299085d3c4ab1a09061daa514c842e9e6158d04822e58664435591b4400d7435e0aa323688),
(161, .endScan 0x30bb50a885a32368861689b508b4646d10c2ea0ea1468c8da2186d41544ad191b4430bb505511a323688),
(148, .endScan 0xc55c2e6254646d10876a9543120ba7984365210c3b54aa18905d3cc21b2908462ae17312a323688),
(146, .endScan 0x6a08bb06ac4646d10876a9543120ba7984365120c3b54aa18905d3cc21b289070a68d9d0a2323688),
(140, .endScan 0x35570b9885191b4406aae17310a323688),
(138, .endScan 0x16e034c1aa5191b4400d6e9ab08a323688),
(137, .endScan 0x6d46a5511a323688),
(133, .endScan 0x2e050d4672a323688),
(131, .endScan 0x6a55c2e622323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [292]) t_c1104_d1064_580_529_292 = true := by
  simp only [t_c1104_d1064_580_529_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_290 : Tree := .layer 0xa1048206d130c731622a3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864211da6114c842ea25d58d0482 [(276, .endScan 0x5c28c6b1a44546d10b4618e62588a8da2140d31cd0b11b1b4435a3041e84ab236886168d9d10c4546d10b4607316688a8da2168c31c2c71151b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842f2d508a64217512eac68241a1048206d186398b222a3688),
(265, .endScan 0x29da6114c842ea25d58d04837086e01cd5151b4429da6114c842ea25d58d04834ed308a64217512eac68241a06376704a8a8da2140d31cd0951b1b4429da6114c842ea25d58d0483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121048206e10dc03d2a2a3688),
(261, .endScan 0x2d130c7312a2a36885031b3662c4546d10d691020f18ae8da2140da5b9831151b442818dd9d1222a36885a30c731254546d10b44c31c23a8a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1048206d130c7312a2a3688),
(161, .endScan 0x2e128d06a5a2a36886d40960c4b5546d10a06376b0468a8da2168c31c2c8d151b442d130c70b1a2a3688),
(148, .endScan 0x5a0cc03cac4746d10876a9543120ba7984365210c3b54aa18905d3cc21b29086d186398b222a3688),
(146, .endScan 0x5031bb3a144646d10876a9543120ba7984365120c3b54aa18905d3cc21b28906818dd9d8222a3688),
(140, .endScan 0x1a89a80f585151b4405d661ab04a8a3688),
(138, .endScan 0x1ad23041cc5591b4435a46083d0ab23688),
(137, .endScan 0x2e10dc03d2a2a3688),
(133, .endScan 0x2d130c7312a2a3688),
(131, .endScan 0x2e128c6b1a22a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [290]) t_c1104_d1064_580_529_290 = true := by
  simp only [t_c1104_d1064_580_529_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_289 : Tree := .layer 0x2108820a81acc0e72a2a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x140b3039cb9151b4428166073b322a3688502cc0e95e4546d10d68c287a188a8da20350b5ac433151b442816e39c1322a36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ed52a862417512e86ca4212108820a81660739722a3688),
(274, .endScan 0x146370318b1651b44281adc731222a36885035b8e81c4546d10195172b818cc8da202dd30cc135451b442816e39c1a22a36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ed52a862417512e86ca2414105420681adc738222a3688),
(268, .endScan 0x16e9a8cc12a28da202eb9401986e51b44299e2514c482ea25cd1588434cf128a62417512e68ac421a6789453120ba8973456210d33c4a298905d44b9a2b1086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045ba6a3304a8a3688),
(266, .endScan 0x299e2514c482ea25cd158483ad830a1cc5151b44299e2514c482ea25cd1584834cf128a62417512e68ac241a6789453120ba8973456120d33c4a298905d44b9a2b0906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542075b06143d0a2a3688),
(148, .endScan 0x502cc0e72e4546d10876a9543120ba7984365210c3b54aa18905d3cc21b2908681660739722a3688),
(146, .endScan 0x600dd4c6345546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681adc738222a3688),
(140, .endScan 0x2dd31198a5451b4405ba6a3304a8a3688),
(138, .endScan 0x2dc26b9885151b4435b06143d0a2a3688),
(137, .endScan 0x281acc0e95a2a3688),
(133, .endScan 0x281acc0e7622a3688),
(131, .endScan 0x281acc0e72a2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [289]) t_c1104_d1064_580_529_289 = true := by
  simp only [t_c1104_d1064_580_529_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_276 : Tree := .layer 0x2108820a816607272e2a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109da6150c482ea25d0d94842ed30a862417512e86ca421 [(259, .endScan 0x2816607272e2a3688502cc0e51dc546d101681a64e1b8a8da218582ece82a151b4428d603931a98a36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212108820a816607272e2a3688),
(146, .endScan 0x602ea626343546d10876a9543120ba7984365120c3b54aa18905d3cc21b28906816e3938262a3688),
(140, .endScan 0x350b5b9886151b4406a16b7310c2a3688),
(138, .endScan 0x2d135c9887151b4405a0699394e2a3688),
(137, .endScan 0x2816607295e2a3688),
(133, .endScan 0x281660727662a3688),
(131, .endScan 0x2816607272e2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [276]) t_c1104_d1064_580_529_276 = true := by
  simp only [t_c1104_d1064_580_529_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_274 : Tree := .layer 0x4105420681adc727042a3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109da6150c482ea25d0d94482ed30a862417512e86ca241 [(261, .endScan 0xa30b11c1d3a28da21803753107a551b44281ae5730543236885b8443074cc546d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141044207006ea62634aa3688),
(140, .endScan 0x16e110c1ca7151b442dc2218394e2a3688),
(138, .endScan 0x1b2a05a1ac6191b4436540b43c8c323688),
(137, .endScan 0x281adc7281c2a3688),
(133, .endScan 0x281adc726242a3688),
(131, .endScan 0xd2d4756262a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [274]) t_c1104_d1064_580_529_274 = true := by
  simp only [t_c1104_d1064_580_529_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_268 : Tree := .layer 0x21048206dc22c307292a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x2dc22c307292a36885b8458611d2546d10c10c24af544d8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121048206dc22c307292a3688),
(138, .endScan 0x140d94b9854991b4428c30953869ca3688),
(137, .endScan 0x2dc22c309592a3688),
(133, .endScan 0x2dc22c307612a3688),
(131, .endScan 0x2dc22c307292a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [268]) t_c1104_d1064_580_529_268 = true := by
  simp only [t_c1104_d1064_580_529_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_266 : Tree := .layer 0x210882085b80d327292a3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x16e19419d84a8da202dc3283570951b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210882045b865067612a3688),
(137, .endScan 0x5b80d329592a3688),
(133, .endScan 0x5b80d327612a3688),
(131, .endScan 0x5b80d327292a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [266]) t_c1104_d1064_580_529_266 = true := by
  simp only [t_c1104_d1064_580_529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_265 : Tree := .layer 0x2108820a81acc0e52b2a3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x281acc0e5632a3688),
(131, .endScan 0x281acc0e52b2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [265]) t_c1104_d1064_580_529_265 = true := by
  simp only [t_c1104_d1064_580_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_261 : Tree := .layer 0x2108820a81acc0e4ec2a3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x281acc0e4ec2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [261]) t_c1104_d1064_580_529_261 = true := by
  simp only [t_c1104_d1064_580_529_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529_259 : Tree := .layer 0x2108820a81acc0e4e52a3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) ++ [259]) t_c1104_d1064_580_529_259 = true := by
  simp only [t_c1104_d1064_580_529_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_529 : Tree := .layer 0x0 0xed08a64217512eac684211da150c842ea25d950c842cf08a62417530e68ac241 [(322, t_c1104_d1064_580_529_322), (321, t_c1104_d1064_580_529_321), (292, t_c1104_d1064_580_529_292), (290, t_c1104_d1064_580_529_290), (289, t_c1104_d1064_580_529_289), (276, t_c1104_d1064_580_529_276), (274, t_c1104_d1064_580_529_274), (268, t_c1104_d1064_580_529_268), (266, t_c1104_d1064_580_529_266), (265, t_c1104_d1064_580_529_265), (261, t_c1104_d1064_580_529_261), (259, t_c1104_d1064_580_529_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_529_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [529]) t_c1104_d1064_580_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_529_322_ok, t_c1104_d1064_580_529_321_ok, t_c1104_d1064_580_529_292_ok, t_c1104_d1064_580_529_290_ok, t_c1104_d1064_580_529_289_ok, t_c1104_d1064_580_529_276_ok, t_c1104_d1064_580_529_274_ok, t_c1104_d1064_580_529_268_ok, t_c1104_d1064_580_529_266_ok, t_c1104_d1064_580_529_265_ok, t_c1104_d1064_580_529_261_ok, t_c1104_d1064_580_529_259_ok, Bool.and_self]

private def t_c1104_d1064_580_522_322 : Tree := .layer 0x0 0x43b4a299085d3cc2b1a108512eca86421752f0ca864210ed30a864217512eca862417698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(268, .endScan 0x29da6150c842ea25d950c48340d8651d36151b442a259d14c482ea61cd158483512ce8a62417530e68ac241a7698543210ba8976543120d44b3a298905d4c39a2b09040d2ed590ac2a368853b4c2a19085d44bb2a1890530ed48a642174f30ac68421a06c1466eb0a8da21314eca86421752f0ca86421),
(265, .endScan 0xb7403640d70a8da202dc35ca02e151b44281b0ca1b5c2a36880b70d722238546d101b516ac4468c8da202d1ae508ce151b4435a40906a9e2a36880ba8dac2138546d10da8a283a268c8da2130ed48a642174f30ac6842116e1aa84670a8da21314eca86421752f0ca86421410542045b86b9421c2a3688),
(261, .endScan 0xb7403641d30a8da202dc35ca066151b44281b0ca3b4c2a36880ba8bb26218546d1016e1b2ac428c8da202d1ae518c6151b4405b86ba308c2a36880d70b746118546d10d461458f228c8da2130ed48a642174f30ac6842116e1aa8c630a8da21314eca86421752f0ca86421410542045b86b9460c2a3688),
(193, .endScan 0x89a67453120ba9783456120c3b4d2a18905d3cc21b289061da6950c482e9e610d948430ed348a642174f30ac682418769a453210ba7985634210cc3b52299085d3cc2b1a10845b86aa32342a3688),
(164, .endScan 0xb461862ec48c8da210ed528a642174f30ac68421d4614567448c8da20),
(162, .endScan 0x35c2dd182a151b4421daa514c842e9e6158d04830ed528a642174f30ac682411ae16e70150a8da20),
(161, .endScan 0x1134ce8a6241752f068ac2411b516e64448c8da202d1ae8c8ca151b4405b86ba32142a3688),
(148, .endScan 0xb701b20cd90a8da210ed52a8624174f3086ca421),
(146, .endScan 0x36a2d59831191b4421daa550c482e9e610d944830ed52a8624174f3086ca241),
(145, .endScan 0x44d33a298905d4bc1a2b09045b86b932242a3688),
(140, .endScan 0x1512ce8a6241752f068ac241),
(137, .endScan 0x5b86b9421c2a3688),
(133, .endScan 0x5b86b9460c2a3688),
(131, .endScan 0x2dd00d9066c2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [322]) t_c1104_d1064_580_522_322 = true := by
  simp only [t_c1104_d1064_580_522_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522_321 : Tree := .layer 0xa10482045b865356442a3688 0x8967453120ba9783456120810ed28a642174f30ac684218976543210ba9786543210c4bb2a19085d4bc32a19086259d14c482ea61cd158482ed12a862417512e86ca2417689543120ba8974365210bb44a299085d44bab1a0905da2514c842ea25d58d08430ed28a64217512eac68421 [(164, .endScan 0xc2ed4334448c8da210ed528a642174f30ac68421a06a3676148c8da2005dabd4889191b442e228d83b12323688),
(162, .endScan 0x1ad22015e891d1b4421daa514c842e9e6158d04830ed528a642174f30ac68241d691807ac48c8da21ad1808f529191b4435a46023d52323688),
(161, .endScan 0x1314ce8a6241752f068ac241d691807ac50a8da21ad1840f52a151b4435a46103d542a3688),
(148, .endScan 0x2dc320333642a368843b54aa18905d3cc21b290845a329ab2342a3688),
(146, .endScan 0xb70cb560c8546d10876a9543120ba7984365120c3b54aa18905d3cc21b289045b865ab2242a3688),
(145, .endScan 0x4c533a298905d4bc1a2b09045b8653322c2a3688),
(137, .endScan 0x5b8653521c2a3688),
(133, .endScan 0x5b8653560c2a3688),
(131, .endScan 0x2dd0640666c2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [321]) t_c1104_d1064_580_522_321 = true := by
  simp only [t_c1104_d1064_580_522_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522_292 : Tree := .layer 0x0 0x44b3a298905d4bc1a2b0906259d14c482ea5e0d15848208976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2299085d44bab1a1084 [(274, .endScan 0x533c4aa18905d44ba1b289070ba8cc546232368853b4c2299085d44bab1a10869da6114c842ea25d58d08434cf12a862417512e86ca241a6789543120ba8974365120d3b4c2299085d44bab1a10869da6114c842ea25d58d0843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a64217512eac68421),
(273, .endScan 0xa35c2578228c8da2185da8a1a31191b4426299d14c482ea5e0d158483314ce8a6241752f068ac241035bb561428c8da2035175cc231191b4436145881cea32368801ae95e0a94646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502068d7095e08a323688),
(259, .endScan 0xbb0b8205d88c8da21314ce8a6241752f068ac24198a67453120ba97834561208da8d5560c4646d10d48c131ad88c8da2035172d5831191b442e168c88ce23236886b460817ac4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070bb5099a22323688),
(162, .endScan 0x36a2274635191b4421daa514c842e9e6158d04830ed528a642174f30ac68241035d2bc11a8c8da20ed1528a642174f12ac68241),
(161, .endScan 0x4c533a298905d4bc1a2b09062699d14c482ea5e0d15848346b869422d191b44361458a839a323688),
(148, .endScan 0x1a8d55cc428c8da210ed52a8624174f3086ca421),
(146, .endScan 0x544b3a298905d4bc1a2b09061daa550c482e9e610d944830ed52a8624174f3086ca241),
(145, .endScan 0x4c533a298905d4bc1a2b09068d7095e08a323688),
(133, .endScan 0x2ec28898b8a323688),
(131, .endScan 0x2dc30819d52323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [292]) t_c1104_d1064_580_522_292 = true := by
  simp only [t_c1104_d1064_580_522_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522_290 : Tree := .layer 0x0 0x8967453120ba9783456120c4b3a298905d4bc1a2b090512ce8a6241752f068ac241225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427698453210ba8975634120bb4c2299085d44bab1a0904 [(276, .endScan 0x53b4c2299085d44bab1a09075a30423b8a32368853b4c2299085d44bab1a09069da6114c842ea25d58d04834cf12a862417512e86ca421a6789543120ba8974365210d3b4c2299085d44bab1a0906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a64217512eac68241),
(273, .endScan 0x1859a8ce885151b4435a46083ba23236884c533a298905d4bc1a2b09066299d14c482ea5e0d158483314ce8a6241752f068ac241d68c107a988c8da217094683565151b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8432ed508a64217512eac68241810442075a46083d62323688),
(261, .endScan 0xc04daa62c28d8da21314ce8a6241752f068ac24198a67453120ba9783456120eb488107ac4746d1098a67453120ba9783456120eb4408578c4746d10bb0a24c2b28a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10442075a440857a23a3688),
(161, .endScan 0x1314ce8a6241752f068ac24198a67453120ba9783456120c4d33a298905d4bc1a2b0906ec2893035a2a3688),
(148, .endScan 0x2a259d14c482ea5e0d1584830ed52a8624174f3086ca421),
(145, .endScan 0x4c533a298905d4bc1a2b09075a46083d62323688),
(133, .endScan 0x35a46084772323688),
(131, .endScan 0x3012d09dc623a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [290]) t_c1104_d1064_580_522_290 = true := by
  simp only [t_c1104_d1064_580_522_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522_289 : Tree := .layer 0x410442075a461207aa2a3688 0x2259d14c482ea5e0d15848312ce8a6241752f068ac24144b3a298905d4bc1a2b0906259d14c482ea5e0d15848312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4b3a298905d4c39a2b0906259d14c482ea61cd15848312ce8a62417530e68ac241 [(145, .endScan 0x544b3a298905d4bc1a2b09075b06143d0a2a3688),
(133, .endScan 0x35a461207722a3688),
(131, .endScan 0x35a461207aa2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [289]) t_c1104_d1064_580_522_289 = true := by
  simp only [t_c1104_d1064_580_522_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522_261 : Tree := .layer 0x210882085b80d322ec2a3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x5b80d322ec2a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) ++ [261]) t_c1104_d1064_580_522_261 = true := by
  simp only [t_c1104_d1064_580_522_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_522 : Tree := .layer 0x0 0x219d14c482ea61cd158482867453120ba9873456120c33a298905d4c39a2b090619d14c482ea61cd1584830ce8a62417530e68ac241867453120ba98734561208768453210ba89756342108ed0a864217512eca86421 [(322, t_c1104_d1064_580_522_322), (321, t_c1104_d1064_580_522_321), (292, t_c1104_d1064_580_522_292), (290, t_c1104_d1064_580_522_290), (289, t_c1104_d1064_580_522_289), (261, t_c1104_d1064_580_522_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_522_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [522]) t_c1104_d1064_580_522 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_522_322_ok, t_c1104_d1064_580_522_321_ok, t_c1104_d1064_580_522_292_ok, t_c1104_d1064_580_522_290_ok, t_c1104_d1064_580_522_289_ok, t_c1104_d1064_580_522_261_ok, Bool.and_self]

private def t_c1104_d1064_580_521_322 : Tree := .layer 0x8108820a81ae07286c6a3688 0x21da514c842e9e6158d08428976543210ba97865432109da6150c842ea25d950c482ed30a864217512eca862417698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(261, .endScan 0xa06b81ca531a8da202dc35ca026351b442dc1618426c6a36885035c0e5618d46d10a06b8e44495a8da2140b81ca5c6351b44281ae074a8c6a3688602e3758118d46d10b85c451a229c8da2130ed48a642174f30ac68421a06b8152e31a8da21314eca86421752f0ca864218108820a81ae07294c6a3688),
(193, .endScan 0x2dc355083a351b4405bb50a02746a368843b4d2a18905d3cc21b289061da6950c482e9e610d948430ed348a642174f30ac682418769a453210ba7985634210cc3b52299085d3cc2b1a108681ae0543746a3688),
(164, .endScan 0x2d1b101eb1232368843b54a299085d3cc2b1a108751a901dd1232368843b54a299085d3cc2b1a1086d1b101eb12323688),
(162, .endScan 0x2dc40c1eb142a368843b54a299085d3cc2b1a09075a40c1eb142a368843b54a299085d3cc2b1a0906dc40c1e9542a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac421a06b8e30455a8da2140b81d0dca351b44281ae0743546a3688),
(148, .endScan 0x281703943746a368843b54aa18905d3cc21b2908681703943746a3688),
(146, .endScan 0x281aa330a666a368843b54aa18905d3cc21b2890681ae3918256a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681ae07294c6a3688),
(140, .endScan 0x2dd88ca0a6351b4405bb519404c6a3688),
(138, .endScan 0x2dc35c8886351b4405b86b9420c6a3688),
(133, .endScan 0x281ae07294c6a3688),
(131, .endScan 0x281ae07286c6a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [322]) t_c1104_d1064_580_521_322 = true := by
  simp only [t_c1104_d1064_580_521_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_321 : Tree := .layer 0x8108820a81acc0a86e6a3688 0x21da514c842e9e6158d084312eca86421752f0ca864218976543210ba97865432108ed12a862417512e86ca2417689543120ba8974365210bb44a299085d44bab1a0905da2514c842ea25d58d08430ed28a64217512eac68421 [(268, .endScan 0x5bb283504c6a36885a365060698d46d10a6789453120ba8973456210d33c4a298905d44b9a2b108699e2514c482ea25cd1588434cf128a62417512e68ac4211aeba0a0a31a8da21b512806646b51b4406b7417028a7236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045bb283504c6a3688),
(266, .endScan 0xa6789453120ba89734561208b70ca6a098d46d10a6789453120ba8973456120d33c4a298905d44b9a2b090699e2514c482ea25cd1584834cf128a62417512e68ac241c01bacb8231a8da21ad23013545391b4435a3500e88a7236884c3b52299085d3cc2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a10482045b8653520c6a3688),
(164, .endScan 0x2e228c70b1272368843b54a299085d3cc2b1a108681a8c7585272368843b54a299085d3cc2b1a1086e228c70b12723688),
(162, .endScan 0x2e1ac218d152a368843b54a299085d3cc2b1a090681ad39a11632368843b54a299085d3cc2b1a0906e1ac2189952a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac421a06b7130459a8da2140b3030dcb351b44281acc0c3566a3688),
(148, .endScan 0x281660543766a368843b54aa18905d3cc21b2908681660543766a3688),
(146, .endScan 0x281ae470a646a368843b54aa18905d3cc21b2890681adc518266a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681acc0a94e6a3688),
(140, .endScan 0x2dd94188a6351b4405bb283504c6a3688),
(138, .endScan 0x2e2358b0a6351b4405b8653520c6a3688),
(133, .endScan 0x281acc0a94e6a3688),
(131, .endScan 0x281acc0a86e6a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [321]) t_c1104_d1064_580_521_321 = true := by
  simp only [t_c1104_d1064_580_521_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_292 : Tree := .layer 0x210482068390d73162323688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2299085d44bab1a1084ed308a64217512eac68421 [(273, .endScan 0x176081a1dd1191b4430bb506846272368853b4c2299085d44bab1a10869da6114c842ea25d58d0843760850ee31191b4430ba8358462d2368853b4c2299085d44bab1a10869da6114c842ea25d58d0843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a64217512eac6842181048206ec10343ba2323688),
(259, .endScan 0xc2ec0d54189c8da21ad1a840e31391b4406b740ae04a72368851aa0766254646d10a06c2a7a988c8da2185d414e831691b4406d6e2150e23236880a72c33a2c4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210482068390d73162323688),
(162, .endScan 0x2e58e701aac8da210ed528a642174f30ac68241768a9453210ba7895634120c3b54a299085d3cc2b1a0904539619d12a323688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac4211b5b82a2168c8da20355a8b842d191b4406d6e21511a323688),
(148, .endScan 0x30ba835c08ad2368843b54aa18905d3cc21b290870ba835c08ad23688),
(146, .endScan 0x30ba83a846272368843b54aa18905d3cc21b289068390b98b32323688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b1086ec10343ba2323688),
(140, .endScan 0x35b8857085391b4406b740ae04a723688),
(138, .endScan 0x17617040ca5391b4436a15141d0a723688),
(133, .endScan 0x30bb506888a723688),
(131, .endScan 0x28390d73162323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [292]) t_c1104_d1064_580_521_292 = true := by
  simp only [t_c1104_d1064_580_521_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_290 : Tree := .layer 0xa1048206e1ac22b1322a3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2299085d44bab1a0904ed308a64217512eac68241 [(273, .endScan 0x53b4c2299085d44bab1a0906e1ad203ca232368853b4c2299085d44bab1a09069da6114c842ea25d58d048370d680d631191b44281a6b9d0622a368853b4c2299085d44bab1a0906629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a64217512eac6824181054206e1ad2035a2323688),
(261, .endScan 0x281ac3b31622a36886b48810b8c4f46d10bb012d18989a8da21403a6b9895151b44281acd98a622a3688502c3b31744546d10c28d0dd4388a8da21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212108820681ac3b31622a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac421bb0b00d2968a8da2170b301352d151b442ec2c20695a2a3688),
(148, .endScan 0x2e16601cd4a2a368843b54aa18905d3cc21b29086e1611589b22a3688),
(146, .endScan 0x2e1ac158d0a2a368843b54aa18905d3cc21b28906e1ac15898a2a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b1086e1ad2035a2323688),
(140, .endScan 0x1ad02ec0a85391b4435a04d8194a6a3688),
(138, .endScan 0x1b5205a2645391b4435a46084d4a723688),
(133, .endScan 0x2e1ac22b1a22a3688),
(131, .endScan 0x2e1ac22b1322a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [290]) t_c1104_d1064_580_521_290 = true := by
  simp only [t_c1104_d1064_580_521_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_289 : Tree := .layer 0x8108820a81acc0e86a6a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217689453120ba8973456120bb44a298905d44b9a2b1084 [(276, .endScan 0x140b303a1b9351b4428166074a726a3688533c4aa18905d44ba1b2908699e2550c482ea25d0d948434cf12a862417512e86ca421a6789543120ba8974365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca4218108820a81660743726a3688),
(274, .endScan 0x533c4aa18905d44ba1b2890681adc711226a3688533c4aa18905d44ba1b2890699e2550c482ea25d0d944834cf12a862417512e86ca241a6789543120ba8974365120cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca2414105420681adc718226a3688),
(148, .endScan 0x281660743726a368843b54aa18905d3cc21b2908681660743726a3688),
(146, .endScan 0x281ae460a666a368843b54aa18905d3cc21b2890681adc718226a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681acc0e94a6a3688),
(140, .endScan 0x185885d48853d1b4436155228d0a723688),
(138, .endScan 0x180bb594885351b4435a46120d4a6a3688),
(133, .endScan 0x281acc0e94a6a3688),
(131, .endScan 0x281acc0e86a6a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [289]) t_c1104_d1064_580_521_289 = true := by
  simp only [t_c1104_d1064_580_521_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_276 : Tree := .layer 0x8108820a816607286e6a3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084ed30a862417512e86ca421 [(259, .endScan 0x2816607286e6a36880b40d3230dcd46d101acd4558131a8da2140b3039437351b442817233032e6a36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218108820a816607286e6a3688),
(146, .endScan 0x28172330a666a368843b54aa18905d3cc21b2890681723303666a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b1086816607294e6a3688),
(140, .endScan 0x185a0eca886351b4430b41d9510c6a3688),
(138, .endScan 0x2d135c8887351b4405a0699194e6a3688),
(133, .endScan 0x2816607294e6a3688),
(131, .endScan 0x2816607286e6a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [276]) t_c1104_d1064_580_521_276 = true := by
  simp only [t_c1104_d1064_580_521_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_274 : Tree := .layer 0x4105420681adc723046a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084ed30a862417512e86ca241 [(261, .endScan 0xa06b9198531a8da202dc329a826351b442d1a6190a616a3688600dd4c42e8d46d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218108820681ae46614c6a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681adc7280c6a3688),
(140, .endScan 0x2dd30ca0a4b51b4405ba61941496a3688),
(138, .endScan 0x2dc06c8d86351b4405b80d9194c6a3688),
(133, .endScan 0x281adc722246a3688),
(131, .endScan 0x281ae46606c6a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [274]) t_c1104_d1064_580_521_274 = true := by
  simp only [t_c1104_d1064_580_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_273 : Tree := .layer 0x2108820a81acc0e5296a3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085da2514c482ea25cd158482ed128a62417512e68ac421 [(140, .endScan 0x16e116184a4b51b442dc22c309496a3688),
(138, .endScan 0x2dc3283584b51b4405b80d329496a3688),
(133, .endScan 0x281acc0e5616a3688),
(131, .endScan 0x281acc0e5296a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [273]) t_c1104_d1064_580_521_273 = true := by
  simp only [t_c1104_d1064_580_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_268 : Tree := .layer 0x410542045ba6a328096a3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xb46988c84a5a8da2182981946a8bb1b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442045ba62328296a3688),
(138, .endScan 0x146194a3154b91b4428c309568696a3688),
(133, .endScan 0x2d1a62321616a3688),
(131, .endScan 0x5ba6a328096a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [268]) t_c1104_d1064_580_521_268 = true := by
  simp only [t_c1104_d1064_580_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_266 : Tree := .layer 0x210882085b80d323296a3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x5b865063616a36884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210882045b865063616a3688),
(133, .endScan 0x5b80d323616a3688),
(131, .endScan 0x5b80d323296a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [266]) t_c1104_d1064_580_521_266 = true := by
  simp only [t_c1104_d1064_580_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_261 : Tree := .layer 0x8108820a81acc0e5296a3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x281acc0e5296a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [261]) t_c1104_d1064_580_521_261 = true := by
  simp only [t_c1104_d1064_580_521_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521_259 : Tree := .layer 0x8108820a81acc0e50d6a3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_259_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) ++ [259]) t_c1104_d1064_580_521_259 = true := by
  simp only [t_c1104_d1064_580_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_521 : Tree := .layer 0x0 0x768453210ba89756342108ed0a864217512eca86421 [(322, t_c1104_d1064_580_521_322), (321, t_c1104_d1064_580_521_321), (292, t_c1104_d1064_580_521_292), (290, t_c1104_d1064_580_521_290), (289, t_c1104_d1064_580_521_289), (276, t_c1104_d1064_580_521_276), (274, t_c1104_d1064_580_521_274), (273, t_c1104_d1064_580_521_273), (268, t_c1104_d1064_580_521_268), (266, t_c1104_d1064_580_521_266), (261, t_c1104_d1064_580_521_261), (259, t_c1104_d1064_580_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_521_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [521]) t_c1104_d1064_580_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_521_322_ok, t_c1104_d1064_580_521_321_ok, t_c1104_d1064_580_521_292_ok, t_c1104_d1064_580_521_290_ok, t_c1104_d1064_580_521_289_ok, t_c1104_d1064_580_521_276_ok, t_c1104_d1064_580_521_274_ok, t_c1104_d1064_580_521_273_ok, t_c1104_d1064_580_521_268_ok, t_c1104_d1064_580_521_266_ok, t_c1104_d1064_580_521_261_ok, t_c1104_d1064_580_521_259_ok, Bool.and_self]

private def t_c1104_d1064_580_515_322 : Tree := .layer 0x8108820a81ae0728ccaa3688 0x43b4a299085d3cc2b1a108512eca86421752f0ca864213b4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca862417698543210ba8976543120bb4c2a19085d44bb2a18905da6150c842ea25d950c482ed30a864217512eca86241 [(261, .endScan 0x281ae0728ccaa368853b4c2a19085d44bb2a18906dc1618466c2a36885035c0e4e19546d10a7698543210ba8976543120d02e0728f19546d10a06b81d1a32a8da214ed30a864217512eca86241b881a8d1aa8c8da2130ed48a642174f30ac68421a06b8151e32a8da21314eca86421752f0ca864218108820a81ae0728ccaa3688),
(193, .endScan 0x10ed348a624174f3068ac2418769a453120ba7983456210c3b4d2a18905d3cc21b289061da6950c482e9e610d948430ed348a642174f30ac682418769a453210ba7985634210cc3b52299085d3cc2b1a108681ae054674aa3688),
(164, .endScan 0x21daa514c842e9e6158d08430ed528a642174f30ac68421876a9453210ba7985634210c3b54a299085d3cc2b1a10868386b74612323688),
(162, .endScan 0x170370b838a151b4421daa514c842e9e6158d04830ed528a642174f30ac68241876a9453210ba7985634120c3b54a299085d3cc2b1a09045c45c2e7142a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac4218769a543120ba7984365120c3b4d2a18905d3cc21b2908681ae074654aa3688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290868170394674aa3688),
(146, .endScan 0x50354660ccd546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681aa330666aa3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681ae07270caa3688),
(140, .endScan 0x5bb519460c2a3688),
(138, .endScan 0x16e206c8386551b442dd00d9064caa3688),
(137, .endScan 0x281ae07285caa3688),
(133, .endScan 0x281ae0728ccaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_322_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [322]) t_c1104_d1064_580_515_322 = true := by
  simp only [t_c1104_d1064_580_515_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_321 : Tree := .layer 0x8108820a81acc0a8ceaa3688 0x21da514c842e9e6158d084312eca86421752f0ca864218976543210ba9786543210bb44a298905d44b9a2b0905da2514c482ea25cd158842ed12a862417512e86ca2417689543120ba8974365210bb44a299085d44bab1a0905da2514c842ea25d58d08430ed28a64217512eac68421 [(164, .endScan 0x21daa514c842e9e6158d08430ed528a642174f30ac68421876a9453210ba7985634210c3b54a299085d3cc2b1a10846a6e82e612323688),
(162, .endScan 0x168860cf0a91d1b4421daa514c842e9e6158d04830ed528a642174f30ac68241876a9453210ba7985634120c3b54a299085d3cc2b1a0906e10dc18b942a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac4218769a543120ba7984365120c3b4d2a18905d3cc21b2908681acc0c656aa3688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290868166054676aa3688),
(146, .endScan 0x5035c8e0cc9546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681ae470664aa3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681acc0a70eaa3688),
(140, .endScan 0x5bb283560c2a3688),
(138, .endScan 0x1ad230883c6551b442dd0640664caa3688),
(137, .endScan 0x281acc0a85eaa3688),
(133, .endScan 0x281acc0a8ceaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_321_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [321]) t_c1104_d1064_580_515_321 = true := by
  simp only [t_c1104_d1064_580_515_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_292 : Tree := .layer 0xa1050206dc308433aa523688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217698453210ba8975634210bb4c2299085d44bab1a1085da6114c842ea25d58d0842ed308a64217512eac68421 [(162, .endScan 0x3b454a299085d3c4ab1a09061daa514c842e9e6158d04830ed528a642174f30ac68241876a9453210ba7985634120c3b54a299085d3cc2b1a09046a5601cbaa323688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac4218769a543120ba7984365120c3b4d2a18905d3cc21b29086dc30841d5a523688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290870ba835cc0a523688),
(146, .endScan 0x51ae06e0cc4a46d10876a9543120ba7984365120c3b54aa18905d3cc21b289068c70b5cc0a523688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b10868c689b3a0a523688),
(140, .endScan 0x6aae17460a323688),
(138, .endScan 0x17614418ba5291b4406a2e82e64a523688),
(137, .endScan 0x283b096bc0a523688),
(133, .endScan 0x6d6e2058ca523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_292_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [292]) t_c1104_d1064_580_515_292 = true := by
  simp only [t_c1104_d1064_580_515_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_290 : Tree := .layer 0x21048206e108d6b2328a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427698453210ba8975634120bb4c2299085d44bab1a0905da6114c842ea25d58d0482ed308a64217512eac68241 [(261, .endScan 0x29da6114c842ea25d58d04834ed308a64217512eac68241a7698453210ba8975634120da2618e60d5146d10b44d80789aa28da2140b064f1315d1b4429da6114c842ea25d58d0483314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206d10c193c2a3a3688),
(161, .endScan 0x21da6914c482e9e60d1584830ed348a624174f3068ac4218769a543120ba7984365120c3b4d2a18905d3cc21b29086e108d6919a8a3688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290868160c9e30aba3688),
(146, .endScan 0x5a26c03c695146d10876a9543120ba7984365120c3b54aa18905d3cc21b28906d13601e34a8a3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b1086e128c6b18a8a3688),
(140, .endScan 0x2dc2618474a2a3688),
(138, .endScan 0x1689b018ba5451b443612d02978a8a3688),
(137, .endScan 0x2e1ac22b10aca3688),
(133, .endScan 0x2e108d6b2328a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_290_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [290]) t_c1104_d1064_580_515_290 = true := by
  simp only [t_c1104_d1064_580_515_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_289 : Tree := .layer 0x8108820a81acc0e8caaa3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217689453120ba8973456120bb44a298905d44b9a2b1085da2550c482ea25d0d94482ed12a862417512e86ca421 [(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290868166074672aa3688),
(146, .endScan 0x5035c8c0ccd546d10876a9543120ba7984365120c3b54aa18905d3cc21b2890681ae460666aa3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b108681acc0e70aaa3688),
(140, .endScan 0x5ba6a3460a2a3688),
(138, .endScan 0x2dc0698b85551b4435a4612078aaa3688),
(137, .endScan 0x281acc0e85aaa3688),
(133, .endScan 0x281acc0e8caaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_289_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [289]) t_c1104_d1064_580_515_289 = true := by
  simp only [t_c1104_d1064_580_515_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_276 : Tree := .layer 0x8108820a81660728ceaa3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085da6150c482ea25d0d94842ed30a862417512e86ca421 [(146, .endScan 0xed152a8624174f1286ca241876a9543120ba7984365120c3b54aa18905d3cc21b289068172330666aa3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b1086816607270eaa3688),
(140, .endScan 0x6a16b7160c8a3688),
(138, .endScan 0x3b454a298905d3c49a2b09045a0699170eaa3688),
(137, .endScan 0x2816607285eaa3688),
(133, .endScan 0x281660728ceaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_276_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [276]) t_c1104_d1064_580_515_276 = true := by
  simp only [t_c1104_d1064_580_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_274 : Tree := .layer 0x8108820681ae4660ccaa3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109da6150c482ea25d0d94482ed30a862417512e86ca241 [(261, .endScan 0xa7698543120ba8974365120d3b4c2a18905d44ba1b289069da6150c482ea25d0d944834ed30a862417512e86ca24198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218108820681ae4660ccaa3688),
(145, .endScan 0x8769a453120ba7983456120c3b4d2298905d3cc1a2b10840d2d47560e8a3688),
(140, .endScan 0x5ba619460d2a3688),
(138, .endScan 0x3b454a298905d3c49a2b09046545c2e64c523688),
(137, .endScan 0x281ae46605caa3688),
(133, .endScan 0x281ae4660ccaa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_274_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [274]) t_c1104_d1064_580_515_274 = true := by
  simp only [t_c1104_d1064_580_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_273 : Tree := .layer 0x2108820a81acc0e4e1aa3688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085da2514c482ea25cd158482ed128a62417512e68ac421 [(140, .endScan 0x5ba6a3260c2a3688),
(138, .endScan 0x3b454a298905d3c49a2b09045b80d32709aa3688),
(137, .endScan 0x281acc0e519aa3688),
(133, .endScan 0x281acc0e4e1aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_273_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [273]) t_c1104_d1064_580_515_273 = true := by
  simp only [t_c1104_d1064_580_515_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_268 : Tree := .layer 0x410542045ba6a328c12a3688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(138, .endScan 0x3b454a298905d3c49a2b09068c309567292a3688),
(137, .endScan 0x5ba6a328192a3688),
(133, .endScan 0x2dc22c308e92a3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_268_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [268]) t_c1104_d1064_580_515_268 = true := by
  simp only [t_c1104_d1064_580_515_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_266 : Tree := .layer 0x210882085b80d322e1aa3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xa7698453120ba8973456120cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210882045b865062e1aa3688),
(137, .endScan 0x5b80d32319aa3688),
(133, .endScan 0x5b80d322e1aa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_266_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [266]) t_c1104_d1064_580_515_266 = true := by
  simp only [t_c1104_d1064_580_515_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_265 : Tree := .layer 0x8108820a81acc0e50baa3688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x281acc0e50baa3688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_265_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [265]) t_c1104_d1064_580_515_265 = true := by
  simp only [t_c1104_d1064_580_515_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515_261 : Tree := .layer 0x8108820a81acc0e519aa3688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_261_ok : valid 1 (((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) ++ [261]) t_c1104_d1064_580_515_261 = true := by
  simp only [t_c1104_d1064_580_515_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_515 : Tree := .layer 0x0 0x768453210ba89756342108ed0a864217512eca86421 [(322, t_c1104_d1064_580_515_322), (321, t_c1104_d1064_580_515_321), (292, t_c1104_d1064_580_515_292), (290, t_c1104_d1064_580_515_290), (289, t_c1104_d1064_580_515_289), (276, t_c1104_d1064_580_515_276), (274, t_c1104_d1064_580_515_274), (273, t_c1104_d1064_580_515_273), (268, t_c1104_d1064_580_515_268), (266, t_c1104_d1064_580_515_266), (265, t_c1104_d1064_580_515_265), (261, t_c1104_d1064_580_515_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_515_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [515]) t_c1104_d1064_580_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_515_322_ok, t_c1104_d1064_580_515_321_ok, t_c1104_d1064_580_515_292_ok, t_c1104_d1064_580_515_290_ok, t_c1104_d1064_580_515_289_ok, t_c1104_d1064_580_515_276_ok, t_c1104_d1064_580_515_274_ok, t_c1104_d1064_580_515_273_ok, t_c1104_d1064_580_515_268_ok, t_c1104_d1064_580_515_266_ok, t_c1104_d1064_580_515_265_ok, t_c1104_d1064_580_515_261_ok, Bool.and_self]

private def t_c1104_d1064_580_322 : Tree := .layer 0x0 0x219d50c842ea25d950c482433aa19085d44bb2a18904867543210ba897654312090cea864217512eca862413b42299085d3cc2b1a1084f0ca86421752f0ca86421867543210ba8976543120c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241867543210ba8976543120c33aa19085d44bb2a1890619d50c842ea25d950c4830cea864217512eca86241 [(193, .layer 0x281ae05466e8a3688 0x4c33aa19085d44bb2a18905da2514c482e9e60d15884330cea864217512eca862417689543120ba7984365210cc33aa19085d44bb2a18905da2514c842e9e6158d08430ed28a642174f30ac68421 []),
(164, .layer 0x0 0xed308a642174f30ac684217698453210ba7985634210bb4c2299085d3cc2b1a1085da6114c842e9e6158d0842ed308a642174f30ac68421 []),
(161, .layer 0x281ae07466a8a3688 0x9867543210ba8976543120bb44a298905d3cc1a2b1086619d50c842ea25d950c482ed12a8624174f3086ca421 []),
(148, .layer 0x0 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(145, .layer 0x281ae0727298a3688 0x2619d50c842ea25d950c482ed128a624174f3068ac421 []),
(140, .layer 0x0 0xed308a624174f3068ac421 []),
(137, .layer 0x281ae07286b8a3688 0x0 []),
(133, .layer 0x281ae0728e98a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_322_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [322]) t_c1104_d1064_580_322 = true := by
  simp only [t_c1104_d1064_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_321 : Tree := .layer 0x0 0x1da114c842e9e6158d0842f0ca86421752f0ca86421786543210ba9786543210b3c2298905d44b9a2b09059e114c482ea25cd158842cf0a862417512e86ca241678543120ba8974365210b3c2299085d44bab1a09059e114c842ea25d58d0842ed08a64217512eac68421 [(164, .layer 0x2e228c70762523688 0xed308a642174f30ac684217698453210ba7985634210bb4c2299085d3cc2b1a1085da6114c842e9e6158d0842ed308a642174f30ac68421 []),
(162, .layer 0x2e10dc18b8a8a3688 0xed308a642174f30ac682417698453210ba7985634120bb4c2299085d3cc2b1a0905da6114c842e9e6158d0482ed308a642174f30ac68241 []),
(161, .layer 0x281acc0c66aca3688 0x7689453120ba7983456120bb44a298905d3cc1a2b1085da2550c482e9e610d94482ed12a8624174f3086ca421 []),
(148, .layer 0x2816605466eca3688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x281adc51704ca3688 0x3b4c2a18905d3cc21b28905da6150c482e9e610d94482ed30a8624174f3086ca241 []),
(145, .layer 0x281acc0a729ca3688 0x1da2514c482e9e60d158482ed128a624174f3068ac421 []),
(140, .layer 0x5bb28356098a3688 0xed308a624174f3068ac421 []),
(138, .layer 0x5b865356418a3688 0xed308a624174f3068ac241 []),
(137, .layer 0x281acc0a86bca3688 0x0 []),
(133, .layer 0x281acc0a8e9ca3688 0x0 []),
(131, .layer 0x281acc0a8cdca3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_321_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [321]) t_c1104_d1064_580_321 = true := by
  simp only [t_c1104_d1064_580_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_292 : Tree := .layer 0x0 0x10ce8a64217512eac68421867453210ba8975634210c33a299085d44bab1a1084433a299085d44bab1a108619d14c842ea25d58d0842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a64217512eac68421867453210ba8975634210c33a299085d44bab1a108619d14c842ea25d58d08430ce8a64217512eac68421 [(148, .layer 0x0 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x0 0x3b4c2a18905d3cc21b28905da6150c482e9e610d9448312ce8a64217512eac68421 []),
(145, .layer 0x28c689b3a11523688 0x2259d14c842ea25d58d084312ce8a64217512eac68421 []),
(133, .layer 0x281a8c73951523688 0x0 []),
(131, .layer 0x2dc308433aa523688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_292_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [292]) t_c1104_d1064_580_292 = true := by
  simp only [t_c1104_d1064_580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_290 : Tree := .layer 0x0 0x433a299085d44bab1a09050ce8a64217512eac68241867453210ba8975634120c33a299085d44bab1a0904433a299085d44bab1a0905e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a64217512eac68241867453210ba8975634120c33a299085d44bab1a090619d14c842ea25d58d04830ce8a64217512eac68241 [(148, .layer 0x0 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x0 0x3b4c2a18905d3cc21b28905da6150c482e9e610d94482ed30a8624174f3086ca241 []),
(145, .layer 0x2d130c731614a3688 0x2259d14c842ea25d58d048312ce8a64217512eac68241 []),
(133, .layer 0x2e108d6b2264a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_290_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [290]) t_c1104_d1064_580_290 = true := by
  simp only [t_c1104_d1064_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421678453120ba8973456120b3c2298905d44b9a2b10859e150c482ea25d0d94482cf0a862417512e86ca421 [(148, .layer 0x2816607466e4a3688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x281adc717044a3688 0x3b4c2a18905d3cc21b28905da6150c482e9e610d94482ed30a8624174f3086ca241 []),
(145, .layer 0x281acc0e7294a3688 0x1da2514c482e9e60d158482ed128a624174f3068ac421 []),
(140, .layer 0x5ba6a346094a3688 0xed308a624174f3068ac421 []),
(138, .layer 0x35a461207a94a3688 0xed308a624174f3068ac241 []),
(137, .layer 0x281acc0e86b4a3688 0x0 []),
(133, .layer 0x281acc0e8e94a3688 0x0 []),
(131, .layer 0x281acc0e8cd4a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_289_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [289]) t_c1104_d1064_580_289 = true := by
  simp only [t_c1104_d1064_580_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_276 : Tree := .layer 0x0 0x433aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421867543120ba8974365210c33aa18905d44ba1b29085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210c33aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421 [(133, .layer 0x281660728e9ca3688 0x0 []),
(131, .layer 0x281660728cdca3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_276_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [276]) t_c1104_d1064_580_276 = true := by
  simp only [t_c1104_d1064_580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_274 : Tree := .layer 0x0 0x10cea862417512e86ca241433aa18905d44ba1b2890619d50c482ea25d0d944830cea862417512e86ca241867543120ba8974365120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210c33aa18905d44ba1b2890619d50c482ea25d0d944830cea862417512e86ca241 [(133, .layer 0x281adc722c48a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_274_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [274]) t_c1104_d1064_580_274 = true := by
  simp only [t_c1104_d1064_580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_273 : Tree := .layer 0x0 0xcf08a624174f1268ac241678453120ba7893456210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190859e114c482ea25cd158482cf08a62417512e68ac421 [(137, .layer 0x281acc0e52b2a3688 0x0 []),
(133, .layer 0x281acc0e4ec2a3688 0x0 []),
(131, .layer 0x281acc0e4e52a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_273_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [273]) t_c1104_d1064_580_273 = true := by
  simp only [t_c1104_d1064_580_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_268 : Tree := .layer 0x0 0x10ce8a62417512e68ac421867453120ba8973456210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a62417512e68ac421 [(133, .layer 0x2d1a62320ec2a3688 0x0 []),
(131, .layer 0x5ba6a328c12a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_268_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [268]) t_c1104_d1064_580_268 = true := by
  simp only [t_c1104_d1064_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_266 : Tree := .layer 0x0 0x433a298905d44b9a2b09050ce8a62417512e68ac241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a62417512e68ac241 [(133, .layer 0x5b80d322ec2a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_266_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [266]) t_c1104_d1064_580_266 = true := by
  simp only [t_c1104_d1064_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x281acc0e5296a3688 0x0 []),
(131, .layer 0x281acc0e50d6a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_265_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [265]) t_c1104_d1064_580_265 = true := by
  simp only [t_c1104_d1064_580_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x281acc0e51d2a3688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_261_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [261]) t_c1104_d1064_580_261 = true := by
  simp only [t_c1104_d1064_580_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_259_ok : valid 2 ((((base ++ [1104]) ++ [1064]) ++ [580]) ++ [259]) t_c1104_d1064_580_259 = true := by
  simp only [t_c1104_d1064_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_580 : Tree := .layer 0x0 0x67453210ba89756342108cea864217512eca8642100ce8a64217530eac68421 [(546, t_c1104_d1064_580_546), (545, t_c1104_d1064_580_545), (530, t_c1104_d1064_580_530), (529, t_c1104_d1064_580_529), (522, t_c1104_d1064_580_522), (521, t_c1104_d1064_580_521), (515, t_c1104_d1064_580_515), (322, t_c1104_d1064_580_322), (321, t_c1104_d1064_580_321), (292, t_c1104_d1064_580_292), (290, t_c1104_d1064_580_290), (289, t_c1104_d1064_580_289), (276, t_c1104_d1064_580_276), (274, t_c1104_d1064_580_274), (273, t_c1104_d1064_580_273), (268, t_c1104_d1064_580_268), (266, t_c1104_d1064_580_266), (265, t_c1104_d1064_580_265), (261, t_c1104_d1064_580_261), (259, t_c1104_d1064_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_580_ok : valid 3 (((base ++ [1104]) ++ [1064]) ++ [580]) t_c1104_d1064_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_580_546_ok, t_c1104_d1064_580_545_ok, t_c1104_d1064_580_530_ok, t_c1104_d1064_580_529_ok, t_c1104_d1064_580_522_ok, t_c1104_d1064_580_521_ok, t_c1104_d1064_580_515_ok, t_c1104_d1064_580_322_ok, t_c1104_d1064_580_321_ok, t_c1104_d1064_580_292_ok, t_c1104_d1064_580_290_ok, t_c1104_d1064_580_289_ok, t_c1104_d1064_580_276_ok, t_c1104_d1064_580_274_ok, t_c1104_d1064_580_273_ok, t_c1104_d1064_580_268_ok, t_c1104_d1064_580_266_ok, t_c1104_d1064_580_265_ok, t_c1104_d1064_580_261_ok, t_c1104_d1064_580_259_ok, Bool.and_self]

private def t_c1104_d1064_577 : Tree := .layer 0x0 0x67453120ba897345621099d50c482ea25d0d9484267453210ba8975634210b3a299085d44bab1a10859d50c842ea25d950c842cea864217512eca8642167453120ba9873456210b3aa18905d4c3a1b290859d14c842ea61d58d0842ce8a64217530eac68421 [(289, .layer 0x0 0x219d14c842ea25d58d08430ce8a64217512eac684213b42a18905d3cc21b29085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1908619d14c842ea25d58d08430ce8a64217512eac68421 [(145, .layer 0x30425d417a1563688 0x112ce8a64217512eac68421 []),
(133, .layer 0x30425d412e6563688 0x0 [])]),
(273, .layer 0x0 0x10cea862417512e86ca421867543120ba8974365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430cea862417512e86ca421 [(133, .layer 0x28c255814e1d63688 0x0 [])]),
(265, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x28c255815a1763688 0x0 [])]),
(261, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543120bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86241786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c482f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a18905e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28c2558159c363688 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_577_ok : valid 3 (((base ++ [1104]) ++ [1064]) ++ [577]) t_c1104_d1064_577 = true := by
  simp only [t_c1104_d1064_577, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064_517 : Tree := .layer 0x0 0x19d50c842ea25d950c842cea864217512eca8624167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c482cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a189059d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a189059d50c842ea25d950c842cea864217512eca86421 [(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_517_ok : valid 3 (((base ++ [1104]) ++ [1064]) ++ [517]) t_c1104_d1064_517 = true := by
  simp only [t_c1104_d1064_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1064 : Tree := .layer 0x0 0x32299085d4c3ab1a1085914c842ea61d58d0842ca862417530e86ca4216543120ba9874365210b2299085d4c3ab1a1085914c842ea61d58d0842c8a64217530eac684210 [(1029, t_c1104_d1064_1029), (584, t_c1104_d1064_584), (580, t_c1104_d1064_580), (577, t_c1104_d1064_577), (517, t_c1104_d1064_517)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1064_ok : valid 4 ((base ++ [1104]) ++ [1064]) t_c1104_d1064 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1064_1029_ok, t_c1104_d1064_584_ok, t_c1104_d1064_580_ok, t_c1104_d1064_577_ok, t_c1104_d1064_517_ok, Bool.and_self]



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1104 :
    ∃ ds w, frontier (base ++ [1104]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (1060 < d) → ∃ t, valid 4 ((base ++ [1104]) ++ [d]) t = true := by
  refine ⟨[1064, 1060, 1057, 1029, 584, 580, 577, 552, 548, 545, 517], 0xa862417530e86ca421543120ba9874365210aa18905d4c3a1b2908550c482ea61d0d94842150c482ea61d0d948420a862417530e86ca421543120ba98743652108, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t_c1104_d1064_ok⟩
  · omega
  · omega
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
      ∀ d ∈ ds, d ≠ 1060 → (1060 < d) → ∃ t, valid 4 ((base ++ [1089]) ++ [d]) t = true := by
  refine ⟨[545, 529], 0x2a11885d4c3b290a1848a62417350e86ca4212299085cd43ab21908514c842e6a1d590c8428a64217350eca86421453210b9a876543210a298905d4c3a1b2908514c842ea61d590c8428a64217530eac86421, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · omega
  · omega

private theorem all_children : ∀ c ∈ [1104, 1089],
    ∃ ds w, frontier (base ++ [c]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (1060 < d) → ∃ t, valid 4 ((base ++ [c]) ++ [d]) t = true := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact child_1104
  · exact child_1089

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x108c42ea61d94850c2862417530e86ca42143120ba9874365210908c42ea61d94850c2 = some (0, [1104, 1089]) :=
  by decide +kernel

private theorem finish : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hcond' : 1060 < d := by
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

end E19InsideH2_1

open E19InsideH2_1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := finish
