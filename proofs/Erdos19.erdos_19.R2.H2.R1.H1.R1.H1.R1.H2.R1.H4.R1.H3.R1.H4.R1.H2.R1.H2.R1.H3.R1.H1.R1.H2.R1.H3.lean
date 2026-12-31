import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-! Finite coverage for normalized prefixes with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideH2_3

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

private def t_c1104_d1029_584_515_324 : Tree := .layer 0x4104c2043b8dd00572323688 0x3b2a4c11885c54bb2909a04eca93046217152eca428617654982310b8a976521430bb2a4c11885c54bb290a185d95224c842e2a5d58d0842eca91264217152eac86421 [(273, .endScan 0x1dc6e802d5191b442e845183a625336880bad9807894a46d100ee3700b4a8c8da201d374016d5191b4403b8dd00caa3236880771b005b54646d10ac6a311ac8942da2141d7401579191b4418d6e045d0a523688563510ec2c4a16d100ee3a00b5a8c8da20eca953046217152eca428614104c2043b8dd005aa323688),
(265, .endScan 0xba11460e1a94cda2035d610152d691b4403b8dd005723236880771b805664646d100e9ba00aec8c8da201dc6e80559191b4403b8d802bb23236886176a087254a16d10c2e10dd432948da2141d560358d191b4428d2898b17250b6880771d0056e4646d104104c2043b8dd00572323688),
(194, .endScan 0x2a2551d8c842e69e194d0483512a8ec6421734f0ca68241a8954763210b9a786534120d44aa3b19085cd3c329a0906a2551d8c842e69e194d0483512a8ec6421734f0ca68241a8954763210b9a786534120d44aa3b19085cd3c329a09043b8e802baa323688),
(193, .endScan 0x3970bb406a50b6885630d2a18d4646d10ae6035131a942da2146a262c695285b4421d952688c42dea6158490c30eca93446216f530ac42861876549a3210b7a985634210c3b2a4d19085bd4c2b219086b1a887682a50b688),
(176, .endScan 0x10eca95264216f530ac8642187654a93210b7a985643120c3b2a5499085bd4c2b21908683aac06ae2323688),
(168, .endScan 0x10eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a108683ae802d5a323688),
(164, .endScan 0x30bb504396250b68843b2a5491885bd4c2b109a045c2e843d6250b68843b2a5491885bd4c2b10a186b1a8c4696250b688),
(162, .endScan 0x5875802cf232b68843b2a5491885bd4c2b091a043b8d802d7232368843b2a5491885bd4c2b0921843b8d802bb2323688),
(161, .endScan 0x2e845184a5a5336880775d00b8a4646d100ee37017448c8da201d37402ec9191b4403b8dd00b92323688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2843a6e802bb2323688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932843b8dc02ba2323688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2843b8dd005aa323688),
(140, .endScan 0x3bae802b8a323688),
(138, .endScan 0x2e84518394a533688),
(137, .endScan 0x3b8dd00572323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_324_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [324]) t_c1104_d1029_584_515_324 = true := by
  simp only [t_c1104_d1029_584_515_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_321 : Tree := .layer 0x410582070c8d12ea1a323688 0x130a8ec64217350eca682419854763210b9a876534120cc2a3b19085cd43b29a090426151d8c842e6a1d94d04829854763210b9a876534120a25d950c842ea5e1950c84312eca86421752f0ca864219854763210b9a876534120cc2a3b19085cd43b29a09049854763210b9a876534120bb2a4491885c54bab10a1866151d8c842e6a1d94d0482eca91264217152eac86421 [(276, .endScan 0x186544ba865191b4433d40505d4a3236884d855850e94646d108e8c16b8528c8da215d1b218585191b4430ca897074a32368861951750e14646d10c3512ea1a28c8da2128c16ba865191b4418d72a28d0a3236884c53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8642ca1410582070ca89750ca323688),
(274, .endScan 0x17518e418b1191b4433d48085d62323688619517314c4646d10185c72ac588c8da215d1b218531191b4406171cad0e23236885d463831544646d10a2e23563288c8da2005c72ba871191b443518e418b623236884c53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ca1a1058206ea31c83162323688),
(176, .endScan 0x10eca95264216f530ac8642187654a93210b7a985643120c3b2a5499085bd4c2b2190858c6e5451a2323688),
(164, .endScan 0x30c689750d232368843b2a5491885bd4c2b109a075c0d13315232368843b2a5491885bd4c2b10a1870c689750d2323688),
(161, .endScan 0x2a6151d8c842e6a1d94d0483530a8ec64217350eca68241185c72b4468c8da213606ac05ad191b4426d410b5a1a323688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2870ca89750ca323688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ea31c83162323688),
(145, .endScan 0x9a854763210b9a876534120cd42a3b19085cd43b29a09066d410b562a323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_321_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [321]) t_c1104_d1029_584_515_321 = true := by
  simp only [t_c1104_d1029_584_515_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_304 : Tree := .layer 0x8104c2058c6e542a34323688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210bb2a4c19085c54bab219085d95260c842e2a5d590c482eca93064217152eac86421 [(168, .endScan 0x1512a8ec6421734f0ca68241a8954763210b9a786534120d44aa3b19085cd3c329a09068c56172a1c323688),
(164, .endScan 0x2ea28383c5452368843b2a5491885bd4c2b109a06ea2e043c5452368843b2a5491885bd4c2b10a18683b0a6bc14523688),
(162, .endScan 0x3518ea150d432368843b2a5491885bd4c2b091a042b8e14675432368843b2a5491885bd4c2b0921858c6ea15194323688),
(161, .endScan 0x36428ba905c5236885a32d460ca8646d10c86ba8a097148da20c6b9508636191b4418c6e5421ac323688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2858d72a1518c323688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c2189328721aea2b04c523688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b286e545c0878c523688),
(140, .endScan 0x2ac2ac30acc323688),
(138, .endScan 0x2a75c03d4c523688),
(137, .endScan 0x3518e542a1c323688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_304_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [304]) t_c1104_d1029_584_515_304 = true := by
  simp only [t_c1104_d1029_584_515_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_292 : Tree := .layer 0x410542075a0e94211a333688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c11885c54bab109a04eca93046217152eac42861 [(273, .endScan 0x660e528c2ca626d10a10d740e9d142da21ae16108331695b440618a833b653136880782970d4ca626d101862a51ab94c4da2018c55d7092989b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953046217152eac428618108c204318a975c25313688),
(265, .endScan 0x5d45d04c5a50b6886b8584210b5a56d10d41d9514470c4da2140396ba08d195b4405074a1699a32b6880ba15a81a34656d10d683a842468ccda21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542075a0e94211a333688),
(162, .endScan 0x2a2551d8c842e69e194d0483512a8ec6421734f0ca68241a8954763210b9a786534120d44aa3b19085cd3c329a09075a0ea108e2333688),
(161, .endScan 0x2e445184a5c5336880ba2d40ccc4656d10af114642cc8c8da20282b51a3ca195b4405d0ad40ce232b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2845074a168f232b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286ea461540e2333688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2843a72b80d64313688),
(140, .endScan 0x35c2c2108cad2b688),
(138, .endScan 0x2e44518394c533688),
(137, .endScan 0x35a0e94211a333688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_292_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [292]) t_c1104_d1029_584_515_292 = true := by
  simp only [t_c1104_d1029_584_515_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_289 : Tree := .layer 0x4105020455a1d2819a32b688 0x130a8ec64217350eca682419854763210b9a876534120cc2a3b19085cd43b29a090444bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864219854763210b9a876534120cc2a3b19085cd43b29a0904 [(276, .endScan 0xab1d2819c4656d10b941461292d4cda2030aa6ba831989b443010e42dd2b3136885026cad0e1c626d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8642ac141050204558e940ce232b688),
(274, .endScan 0x6aa1146c1c4656d10b82d70a418d48da21aa17402325599b4405b0ec80766313688578558518c4646d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ac1a104c206bc0d5851a2323688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b284558e940ce232b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286810ecad0e6313688),
(145, .endScan 0x9a854763210b9a876534120cd42a3b19085cd43b29a0906e131c85a23313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_289_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [289]) t_c1104_d1029_584_515_289 = true := by
  simp only [t_c1104_d1029_584_515_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_276 : Tree := .layer 0x41050207540e94541c333688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c85942eca93026417152e8642ca1 [(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893286813656e0e1313688),
(145, .endScan 0x89a54763210b9a786534120c3b2a4d09905bd4c1a10b2843b829a8ba1313688),
(140, .endScan 0x35c02bac0cc313688),
(138, .endScan 0x2e505183949533688),
(137, .endScan 0x3540e94541c333688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_276_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [276]) t_c1104_d1029_584_515_276 = true := by
  simp only [t_c1104_d1029_584_515_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_274 : Tree := .layer 0xa1090206810ecadc1c313688 0x22551d8c842e69e194d048244bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c49942eca93026417152e8624ca1 [(145, .endScan 0x98a54763210b9a786534120c4d2a3b19085cd3c329a09045b0ec80cec313688),
(140, .endScan 0x5d2d4068ce313688),
(137, .endScan 0x2810ecadc1c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_274_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [274]) t_c1104_d1029_584_515_274 = true := by
  simp only [t_c1104_d1029_584_515_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515_273 : Tree := .layer 0xa104c206ba0e5301ac313688 0x22551d8c842e69e194d048312a8ec6421734f0ca682418976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190862551d8c842e6a1d94d048312a8ec64217350eca68241 [(137, .endScan 0x3510eca8a1c313688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_273_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) ++ [273]) t_c1104_d1029_584_515_273 = true := by
  simp only [t_c1104_d1029_584_515_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_515 : Tree := .layer 0x0 0x2151d8c842e6a1d94d04830a8ec64217350eca68241854763210b9a876534120842a3b19085cd43b29a09050a8ec64217350eca682412151d8c842e6a1d94d0482 [(324, t_c1104_d1029_584_515_324), (321, t_c1104_d1029_584_515_321), (304, t_c1104_d1029_584_515_304), (292, t_c1104_d1029_584_515_292), (289, t_c1104_d1029_584_515_289), (276, t_c1104_d1029_584_515_276), (274, t_c1104_d1029_584_515_274), (273, t_c1104_d1029_584_515_273)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_515_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [515]) t_c1104_d1029_584_515 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_515_324_ok, t_c1104_d1029_584_515_321_ok, t_c1104_d1029_584_515_304_ok, t_c1104_d1029_584_515_292_ok, t_c1104_d1029_584_515_289_ok, t_c1104_d1029_584_515_276_ok, t_c1104_d1029_584_515_274_ok, t_c1104_d1029_584_515_273_ok, Bool.and_self]

private def t_c1104_d1029_584_324_273 : Tree := .layer 0x81044204598dc4079452b688 0xca930e46217152eca42861 [(194, .endScan 0x14ca930e462170f52ca42861a6549872310b87a96521430d32a4c391885c3d4b290a186995261c8c42e1ea594850c34ca930e462170f52ca42861876549a3210b7a985634120c3b2a4d19085bd4c2b218904598e203cac52b688),
(193, .endScan 0x5980d5e46c50b68857809a8c8d2a46d10ae6035191b142da215c031a32d6285b4421d952688c42dea6158490c30eca93446216f530ac42861876549a3210b7a985634210c3b2a4d19085bd4c2b219086b1a88760ac50b688),
(176, .endScan 0x21daa550c482e9e610d948430eca95264216f530ac8642187654a93210b7a985643120c3b2a5499085bd4c2b2190858d6e045ca1523688),
(168, .endScan 0xa75980c53aa46d1087654a93210b7a985634120c3b2a5499085bd4c2b1a108453acc0629d523688),
(164, .endScan 0x21d952a48c42dea6158850c2ca9530e426170f5242ca86187654a92310b7a985621340c3b2a5491885bd4c2b10a186b1a8c46aa450b688),
(162, .endScan 0xb0eb80c5a8a56d1087654a92310b7a985612340c3b2a5491885bd4c2b0921845875c0665452b688),
(161, .endScan 0x2e84518545c5336880bad980c8b2a46d10166370191714ada21a8d6101eaa285b440598dc40c9c52b688),
(148, .endScan 0x10eca95226416f5308642ca187654a91320b7a984321650c3b2a5489905bd4c2190b28751ac2027ac50b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893284598dc03c8c52b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2845d6cc03c89523688),
(138, .endScan 0x2e845183a8c533688),
(137, .endScan 0x598dc406b452b688),
(131, .endScan 0x598dc4079452b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_273_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [273]) t_c1104_d1029_584_324_273 = true := by
  simp only [t_c1104_d1029_584_324_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_265 : Tree := .layer 0x8104c206b135c4099550b688 0x0 [(194, .endScan 0xa94d30e462170f34ca4268154a69872310b879a6521340aa534c391885c3cd32909a05529a61c8c42e1e699484d02a94d30e462170f34ca42681876549a3210b7a985634120c3b2a4d19085bd4c2b218906b136204cad50b688),
(193, .endScan 0x251705b086b50b6885c3086a18d6a46d10ba6015131ad42da21a8c2528695a85b4421d952688c42dea6158490c30eca93446216f530ac42861876549a3210b7a985634210c3b2a4d19085bd4c2b21908689a847612b50b688),
(176, .endScan 0x10ed52a8624174f3086ca42187654a93210b7a985643120c3b2a5499085bd4c2b2190870d6a0453a3523688),
(168, .endScan 0xc2e10dd426548da210eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a10868384d6e099523688),
(164, .endScan 0x21d952a48c42dea6158850c30eca95246216f530ac42681654a9872130b87a92165340c3b2a5491885bd4c2b10a1845c2a386b2350b688),
(162, .endScan 0x43b2a5491885bd4c2b091a045875c0631352b68843b2a5491885bd4c2b0921845875c0685352b688),
(161, .endScan 0x28875c0685352b6880d75840b8a6a46d10ac4d701919542da21a8d6102e89a85b442b135c40ca550b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b28751ac202ba350b688),
(146, .endScan 0x43b2a5489905bd4c21893286b135c04c8d50b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b284598dc406a652b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2846bac202b8b523688),
(138, .endScan 0x28875c02d0b52b688),
(131, .endScan 0x2b135c4099550b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_265_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [265]) t_c1104_d1029_584_324_265 = true := by
  simp only [t_c1104_d1029_584_324_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_194 : Tree := .layer 0x2b136204d5550b688 0x3b2a4c11885bd4c32891a05951e608c42de2a594490c2eca93046216f530ca248617654982310b7a986512430bb2a4c11885bd4c32892185d95224c842dea6158d0482eca91264216f530ac86241 [(137, .endScan 0x261aa203b8d523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_194_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [194]) t_c1104_d1029_584_324_194 = true := by
  simp only [t_c1104_d1029_584_324_194, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_193 : Tree := .layer 0x2b1a887681550b688 0x7654892310b7a985612430bb2a4491885bd4c2b10a185d95224c842dea6158d0842eca91264216f530ac86421 [(148, .endScan 0x3b2a54489905bd4c2190b2875184a507a550b688),
(146, .endScan 0x3b2a54489905bd4c21893286e98054478d50b688),
(140, .endScan 0x2b186950c4d523688),
(138, .endScan 0x3970bb408d50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_193_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [193]) t_c1104_d1029_584_324_193 = true := by
  simp only [t_c1104_d1029_584_324_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_176 : Tree := .layer 0x30d6a0452f4523688 0x7698543120ba7984365210bb2a4c19085bd4c2b219085d95260c842dea61590c482eca93064216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_176_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [176]) t_c1104_d1029_584_324_176 = true := by
  simp only [t_c1104_d1029_584_324_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_168 : Tree := .layer 0x53acc06a53523688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x53acc06a53523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_168_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [168]) t_c1104_d1029_584_324_168 = true := by
  simp only [t_c1104_d1029_584_324_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_164 : Tree := .layer 0x2b1a8c4695450b688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x3b2a54c11885bd4c2b10a1846d7520272c50b688),
(137, .endScan 0x5c2a386b1c50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_164_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [164]) t_c1104_d1029_584_324_164 = true := by
  simp only [t_c1104_d1029_584_324_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_162 : Tree := .layer 0x5875c068ca52b688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b0921845875c0666252b688),
(137, .endScan 0x5875c0685a52b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_162_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [162]) t_c1104_d1029_584_324_162 = true := by
  simp only [t_c1104_d1029_584_324_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_161 : Tree := .layer 0x2b135c40d5450b688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab0751ac2057a250b688),
(146, .endScan 0x3b2a54489905bd4c21892b06b135c06a8c50b688),
(140, .endScan 0x3bae805c4a523688),
(138, .endScan 0x2e845184a8b533688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_161_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [161]) t_c1104_d1029_584_324_161 = true := by
  simp only [t_c1104_d1029_584_324_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_148 : Tree := .layer 0x351ac202af450b688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_148_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [148]) t_c1104_d1029_584_324_148 = true := by
  simp only [t_c1104_d1029_584_324_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_146 : Tree := .layer 0x2b135c04d5150b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_146_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [146]) t_c1104_d1029_584_324_146 = true := by
  simp only [t_c1104_d1029_584_324_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_145 : Tree := .layer 0x598dc4079452b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_145_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [145]) t_c1104_d1029_584_324_145 = true := by
  simp only [t_c1104_d1029_584_324_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_140 : Tree := .layer 0x3bae802b89523688 0xeca93026416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_140_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [140]) t_c1104_d1029_584_324_140 = true := by
  simp only [t_c1104_d1029_584_324_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_138 : Tree := .layer 0x2e845183951533688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_138_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [138]) t_c1104_d1029_584_324_138 = true := by
  simp only [t_c1104_d1029_584_324_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_137 : Tree := .layer 0x2b135c4099550b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_137_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [137]) t_c1104_d1029_584_324_137 = true := by
  simp only [t_c1104_d1029_584_324_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324_131 : Tree := .layer 0x2b135c409aa50b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_131_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) ++ [131]) t_c1104_d1029_584_324_131 = true := by
  simp only [t_c1104_d1029_584_324_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_324 : Tree := .layer 0x0 0xca90e46217152eca4286132a4391885c54bb2909a04ca90e46217152eca42861654872310b8a976521430b2a4391885c54bb290a185951e0c842e2a5d58d0842ca8f064217152eac86421 [(273, t_c1104_d1029_584_324_273), (265, t_c1104_d1029_584_324_265), (194, t_c1104_d1029_584_324_194), (193, t_c1104_d1029_584_324_193), (176, t_c1104_d1029_584_324_176), (168, t_c1104_d1029_584_324_168), (164, t_c1104_d1029_584_324_164), (162, t_c1104_d1029_584_324_162), (161, t_c1104_d1029_584_324_161), (148, t_c1104_d1029_584_324_148), (146, t_c1104_d1029_584_324_146), (145, t_c1104_d1029_584_324_145), (140, t_c1104_d1029_584_324_140), (138, t_c1104_d1029_584_324_138), (137, t_c1104_d1029_584_324_137), (131, t_c1104_d1029_584_324_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_324_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [324]) t_c1104_d1029_584_324 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_324_273_ok, t_c1104_d1029_584_324_265_ok, t_c1104_d1029_584_324_194_ok, t_c1104_d1029_584_324_193_ok, t_c1104_d1029_584_324_176_ok, t_c1104_d1029_584_324_168_ok, t_c1104_d1029_584_324_164_ok, t_c1104_d1029_584_324_162_ok, t_c1104_d1029_584_324_161_ok, t_c1104_d1029_584_324_148_ok, t_c1104_d1029_584_324_146_ok, t_c1104_d1029_584_324_145_ok, t_c1104_d1029_584_324_140_ok, t_c1104_d1029_584_324_138_ok, t_c1104_d1029_584_324_137_ok, t_c1104_d1029_584_324_131_ok, Bool.and_self]

private def t_c1104_d1029_584_322_273 : Tree := .layer 0x4108c2043ba0b885a550b688 0x21e5950c842ea5e1950c842ca930e46217152eca24861 [(193, .endScan 0x281a599e0695136885026d2bc0d2a26d10c04a6e4c4a54cda2198b8530694a89b4421d952688c42dea6158490c30eca93446216f530ac42861876549a3210b7a985634210c3b2a4d19085bd4c2b21908681a598bc29513688),
(176, .endScan 0x21daa550c482e9e610d948430eca95264216f530ac8642187654a93210b7a985643120c3b2a5499085bd4c2b219085dc08d45d21513688),
(168, .endScan 0xb30a70c63aa26d1087654a93210b7a985634120c3b2a5499085bd4c2b1a1084598538631d513688),
(164, .endScan 0x87654a92310b7a9856214308b70870d5a8a16d1087654a92310b7a985621340c3b2a5491885bd4c2b10a1845b8438675450b688),
(162, .endScan 0xca9530e426170f5224ca86187654a92310b7a985612340c3b2a5491885bd4c2b092186ba31186a64513688),
(161, .endScan 0x3ba0b8685550b6885d46840b8b8a26d1016cc311ac6544da215dc04c2933289b4403ba0b88d1550b688),
(148, .endScan 0x10eca95226416f5308642ca187654a91320b7a984321650c3b2a5489905bd4c2190b286bb80984a4e513688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932845b30c43d61513688),
(140, .endScan 0x43b2a5489905bd4c1a10b286ea34203b8c513688),
(138, .endScan 0x3ba0b82d0d50b688),
(137, .endScan 0x6ab0b0899d50b688),
(131, .endScan 0x3ba0b885a550b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_273_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [273]) t_c1104_d1029_584_322_273 = true := by
  simp only [t_c1104_d1029_584_322_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_265 : Tree := .layer 0x810882046ab0b0897350b688 0x10f2ca86421752f0ca86421 [(193, .endScan 0x2e0b5804c6b50b6884035a72c0d6a46d10982368626a54cda213056e0c434a99b4421d952688c42dea6158490c30eca93446216f530ac42861876549a3210b7a985634210c3b2a4d19085bd4c2b219086608db83129533688),
(176, .endScan 0x10ed52a8624174f3086ca42187654a93210b7a985643120c3b2a5499085bd4c2b219085dc08d45326513688),
(168, .endScan 0xc25c0dd446544da210eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a10845985386b19513688),
(164, .endScan 0x87654a92310b7a985621430c3b2a5491885bd4c2b109a045b84386b1350b68843b2a5491885bd4c2b10a1845b8438695350b688),
(162, .endScan 0x10eca95246216f530ac24681654a9872130b87a91265340c3b2a5491885bd4c2b092186ba31186865513688),
(161, .endScan 0x6ab0b05c6350b6885170870d4a6a46d10baa80106e8d4cda215dc04c3530a89b4406ab0b08ba350b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b286bb80984d49513688),
(146, .endScan 0x43b2a5489905bd4c218932846ab0a44ba350b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2846ab0b089ab50b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2868b84382d4b523688),
(138, .endScan 0x6ab0b04b8b50b688),
(131, .endScan 0x6ab0b0897350b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_265_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [265]) t_c1104_d1029_584_322_265 = true := by
  simp only [t_c1104_d1029_584_322_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_193 : Tree := .layer 0x2e13112b235513688 0x7654892310b7a985612430bb2a4491885bd4c2b10a185d95224c842dea6158d0842eca91264216f530ac86421 [(148, .endScan 0x3b2a54489905bd4c2190b28601ad19e30d513688),
(146, .endScan 0x3b2a54489905bd4c218932868131d5cc0d513688),
(140, .endScan 0x2e13095918d513688),
(138, .endScan 0x610db9460d533688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_193_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [193]) t_c1104_d1029_584_322_193 = true := by
  simp only [t_c1104_d1029_584_322_193, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_176 : Tree := .layer 0x1dc08d453a4513688 0x7698543120ba7984365210bb2a4c19085bd4c2b219085d95260c842dea61590c482eca93064216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_176_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [176]) t_c1104_d1029_584_322_176 = true := by
  simp only [t_c1104_d1029_584_322_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_168 : Tree := .layer 0x5985386a63513688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x5985386a63513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_168_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [168]) t_c1104_d1029_584_322_168 = true := by
  simp only [t_c1104_d1029_584_322_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_164 : Tree := .layer 0x5b843868ea50b688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x3b2a54c11885bd4c2b10a1845b8438676250b688),
(137, .endScan 0x5b8438695a50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_164_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [164]) t_c1104_d1029_584_322_164 = true := by
  simp only [t_c1104_d1029_584_322_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_162 : Tree := .layer 0x2ba3118694c513688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b0921870d41baa60c523688),
(137, .endScan 0x2ba3118686c513688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_162_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [162]) t_c1104_d1029_584_322_162 = true := by
  simp only [t_c1104_d1029_584_322_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_161 : Tree := .layer 0x3ba0b88ba250b688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab06bb80986a4c513688),
(146, .endScan 0x3b2a54489905bd4c21892b045b30c41d63513688),
(140, .endScan 0x2ea34204b8b513688),
(138, .endScan 0x3ba0b85d0a50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_161_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [161]) t_c1104_d1029_584_322_161 = true := by
  simp only [t_c1104_d1029_584_322_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_148 : Tree := .layer 0x2bb80984d49513688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_148_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [148]) t_c1104_d1029_584_322_148 = true := by
  simp only [t_c1104_d1029_584_322_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_146 : Tree := .layer 0x5b30c433ac513688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_146_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [146]) t_c1104_d1029_584_322_146 = true := by
  simp only [t_c1104_d1029_584_322_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_145 : Tree := .layer 0x3ba0b885a550b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_145_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [145]) t_c1104_d1029_584_322_145 = true := by
  simp only [t_c1104_d1029_584_322_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_140 : Tree := .layer 0x2ea34203971513688 0xeca93026416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_140_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [140]) t_c1104_d1029_584_322_140 = true := by
  simp only [t_c1104_d1029_584_322_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_138 : Tree := .layer 0x3ba0b82ba150b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_138_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [138]) t_c1104_d1029_584_322_138 = true := by
  simp only [t_c1104_d1029_584_322_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_137 : Tree := .layer 0x6ab0b0897350b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_137_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [137]) t_c1104_d1029_584_322_137 = true := by
  simp only [t_c1104_d1029_584_322_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322_131 : Tree := .layer 0x3ba0b8857450b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_131_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) ++ [131]) t_c1104_d1029_584_322_131 = true := by
  simp only [t_c1104_d1029_584_322_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_322 : Tree := .layer 0x0 0xf0ca86421752f0ca8642132a4391885c54bb2891a04ca90e46217152eca24861654872310b8a976512430b2a4391885c54bb2892185951e0c842e2a5d58d0482ca8f064217152eac86241 [(273, t_c1104_d1029_584_322_273), (265, t_c1104_d1029_584_322_265), (193, t_c1104_d1029_584_322_193), (176, t_c1104_d1029_584_322_176), (168, t_c1104_d1029_584_322_168), (164, t_c1104_d1029_584_322_164), (162, t_c1104_d1029_584_322_162), (161, t_c1104_d1029_584_322_161), (148, t_c1104_d1029_584_322_148), (146, t_c1104_d1029_584_322_146), (145, t_c1104_d1029_584_322_145), (140, t_c1104_d1029_584_322_140), (138, t_c1104_d1029_584_322_138), (137, t_c1104_d1029_584_322_137), (131, t_c1104_d1029_584_322_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_322_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [322]) t_c1104_d1029_584_322 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_322_273_ok, t_c1104_d1029_584_322_265_ok, t_c1104_d1029_584_322_193_ok, t_c1104_d1029_584_322_176_ok, t_c1104_d1029_584_322_168_ok, t_c1104_d1029_584_322_164_ok, t_c1104_d1029_584_322_162_ok, t_c1104_d1029_584_322_161_ok, t_c1104_d1029_584_322_148_ok, t_c1104_d1029_584_322_146_ok, t_c1104_d1029_584_322_145_ok, t_c1104_d1029_584_322_140_ok, t_c1104_d1029_584_322_138_ok, t_c1104_d1029_584_322_137_ok, t_c1104_d1029_584_322_131_ok, Bool.and_self]

private def t_c1104_d1029_584_321_276 : Tree := .layer 0xa104c206bb80470d6450b688 0xca92f0264170f528642ca107689543120ba7894365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca92f026417152e8642ca1 [(168, .endScan 0x5b80470d638a16d1087654a93210b7a985634210c3b2a5499085bd4c2b1a0906dc02386b1c50b688),
(164, .endScan 0x43b2a5491885bd4c2b10a1870b84a68cd450b68843b2a5491885bd4c2b109a043b85c7095450b68843b2a5491885bd4c2b10a1845b86a5e11450b688),
(162, .endScan 0x15dc01c34aa285b4421d952a48c42dea615848d022dc062f4aa285b442bb80386b1450b688),
(161, .endScan 0xb700b5d0b8a16d106945a781230b87a92143650cb2a53c09905c3d4a190b286bb80588d6450b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845b8058bd2c50b688),
(140, .endScan 0x43b2a5489905bd4c1a10b28651aac18c4d523688),
(138, .endScan 0x5b8059dd0c50b688),
(137, .endScan 0x2bb80470d2c50b688),
(131, .endScan 0x2bb80470d6450b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_276_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [276]) t_c1104_d1029_584_321_276 = true := by
  simp only [t_c1104_d1029_584_321_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_274 : Tree := .layer 0xa104c206bba00b0d6150b688 0xca92f0264170f528624ca107689543120ba7894365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca92f026417152e8624ca1 [(168, .endScan 0x5b300b61632a16d1087654a93210b7a985634210c3b2a5499085bd4c2b1a1086d9805b0b1950b688),
(164, .endScan 0x21d952a48c42dea6158850c22d802d3578a85b4421d952a48c42dea615884d022d8022f4bb285b442bb00586b3150b688),
(162, .endScan 0x2bba018695150b68843b2a5491885bd4c2b091a045ba005e95650b68843b2a5491885bd4c2b092186bba0186b1150b688),
(161, .endScan 0x32a4d3c09185c3d48921b284617656825c5236884b2a53c09905c3d4a1893286bba0088d6650b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845ba008bd2e50b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2873d45405c4c523688),
(138, .endScan 0x6d48a9ea0c523688),
(137, .endScan 0x2bba00b0d2950b688),
(131, .endScan 0x2bba00b0d6150b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_274_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [274]) t_c1104_d1029_584_321_274 = true := by
  simp only [t_c1104_d1029_584_321_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_268 : Tree := .layer 0xc104c2073d45500b89523688 0x2a34bc09905c3cd1a10b284021e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x10ed52a8624174f3086ca42187654a93210b7a985643210c3b2a5499085bd4c2b218907616ac28661523688),
(168, .endScan 0x1d521aa4c482de628d1584830eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a10860d7216e059523688),
(164, .endScan 0x43b2a5491885bd4c2b10a1875c2c205cd152368843b2a5491885bd4c2b109a070a3435e15152368843b2a5491885bd4c2b10a18451ae81dc51523688),
(162, .endScan 0x1ae42902e70a91b4428b8695e05152368843b2a5491885bd4c2b0921873d45805c51523688),
(161, .endScan 0x4aa353c09905c3cd1a10b284617656831952368834a2d3c09185c3d4909a32866d405ad059523688),
(148, .endScan 0x10eca95226416f5308642ca187654a91320b7a984321650caa353c09905c3cd1a10b28651aac18c69523688),
(146, .endScan 0x43b2a5489905bd4c218932873d45405c61523688),
(145, .endScan 0x4aa353c09905c3cd1a10b2868b8652bc09523688),
(137, .endScan 0x35c85840b99523688),
(131, .endScan 0x30ca8b33149523688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_268_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [268]) t_c1104_d1029_584_321_268 = true := by
  simp only [t_c1104_d1029_584_321_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_266 : Tree := .layer 0x410942085ba00b3ba150b688 0x2a34bc09905c3cd1a093284021e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x10ed52a8624174f3086ca42187654a93210b7a985643210c3b2a5499085bd4c2b21908585adc05d2150b688),
(168, .endScan 0x1d521aa4c482de628d1584830eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a108605aea3511950b688),
(164, .endScan 0x21d952a48c42dea6158850c375804c0d68a99b4405b0059e97150b68843b2a5491885bd4c2b10a1845b0059dd3150b688),
(162, .endScan 0x2eaa0181ae153368843b2a5491885bd4c2b091a045ba019e95150b68843b2a5491885bd4c2b0921845ba019dd1150b688),
(161, .endScan 0x4aa353c09905c3cd1a09328595269e048c2e1ea448d19422dc02d748ca85b4405ba00b5d1950b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2845b8059dd2150b688),
(146, .endScan 0x87654a91320b7a984312650caa353c09905c3cd1a0932846d48a9ea21523688),
(145, .endScan 0x4aa353c09905c3cd1a0932845ba00b3d2950b688),
(137, .endScan 0x2eaa0130359533688),
(131, .endScan 0x33c250ad1a150b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_266_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [266]) t_c1104_d1029_584_321_266 = true := by
  simp only [t_c1104_d1029_584_321_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_176 : Tree := .layer 0x1d580c6d1a450b688 0x7698543120ba7984365210bb2a4c19085bd4c2b219085d95260c842dea61590c482eca93064216f530ac86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_176_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [176]) t_c1104_d1029_584_321_176 = true := by
  simp only [t_c1104_d1029_584_321_176, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_168 : Tree := .layer 0x2d98047616350b688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x2d98047616350b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_168_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [168]) t_c1104_d1029_584_321_168 = true := by
  simp only [t_c1104_d1029_584_321_168, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_164 : Tree := .layer 0x2bb00470d6650b688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x3b2a54c11885bd4c2b10a1845b0058bd2e50b688),
(137, .endScan 0x5b00474d5e50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_164_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [164]) t_c1104_d1029_584_321_164 = true := by
  simp only [t_c1104_d1029_584_321_164, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_162 : Tree := .layer 0x2bba0070d6250b688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b0921845ba018bd2a50b688),
(137, .endScan 0x2bba0070d2a50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_162_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [162]) t_c1104_d1029_584_321_162 = true := by
  simp only [t_c1104_d1029_584_321_162, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_161 : Tree := .layer 0x2bba00b11ac50b688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab045b8058dd2350b688),
(146, .endScan 0x3b2a54489905bd4c21892b06bba0088d7450b688),
(140, .endScan 0x26d405ad04b523688),
(138, .endScan 0x5ba00b5d0b50b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_161_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [161]) t_c1104_d1029_584_321_161 = true := by
  simp only [t_c1104_d1029_584_321_161, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_148 : Tree := .layer 0x2bb80470d6450b688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_148_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [148]) t_c1104_d1029_584_321_148 = true := by
  simp only [t_c1104_d1029_584_321_148, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_146 : Tree := .layer 0x2bba00b0d6150b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_146_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [146]) t_c1104_d1029_584_321_146 = true := by
  simp only [t_c1104_d1029_584_321_146, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_145 : Tree := .layer 0x5ba00b17a550b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_145_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [145]) t_c1104_d1029_584_321_145 = true := by
  simp only [t_c1104_d1029_584_321_145, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_140 : Tree := .layer 0x33d45500b89523688 0xeca93026416f5306842ca1 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_140_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [140]) t_c1104_d1029_584_321_140 = true := by
  simp only [t_c1104_d1029_584_321_140, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_138 : Tree := .layer 0x5ba00b3ba150b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_138_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [138]) t_c1104_d1029_584_321_138 = true := by
  simp only [t_c1104_d1029_584_321_138, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_137 : Tree := .layer 0x2bba008e1a550b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_137_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [137]) t_c1104_d1029_584_321_137 = true := by
  simp only [t_c1104_d1029_584_321_137, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321_131 : Tree := .layer 0x2bba008e1ac50b688 0x0 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_131_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) ++ [131]) t_c1104_d1029_584_321_131 = true := by
  simp only [t_c1104_d1029_584_321_131, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_321 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca864210654782310b8a975612430b2a3c11885c54bab10a185951e0c842e2a5d58d0842ca8f064217152eac86421 [(276, t_c1104_d1029_584_321_276), (274, t_c1104_d1029_584_321_274), (268, t_c1104_d1029_584_321_268), (266, t_c1104_d1029_584_321_266), (176, t_c1104_d1029_584_321_176), (168, t_c1104_d1029_584_321_168), (164, t_c1104_d1029_584_321_164), (162, t_c1104_d1029_584_321_162), (161, t_c1104_d1029_584_321_161), (148, t_c1104_d1029_584_321_148), (146, t_c1104_d1029_584_321_146), (145, t_c1104_d1029_584_321_145), (140, t_c1104_d1029_584_321_140), (138, t_c1104_d1029_584_321_138), (137, t_c1104_d1029_584_321_137), (131, t_c1104_d1029_584_321_131)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_321_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [321]) t_c1104_d1029_584_321 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_321_276_ok, t_c1104_d1029_584_321_274_ok, t_c1104_d1029_584_321_268_ok, t_c1104_d1029_584_321_266_ok, t_c1104_d1029_584_321_176_ok, t_c1104_d1029_584_321_168_ok, t_c1104_d1029_584_321_164_ok, t_c1104_d1029_584_321_162_ok, t_c1104_d1029_584_321_161_ok, t_c1104_d1029_584_321_148_ok, t_c1104_d1029_584_321_146_ok, t_c1104_d1029_584_321_145_ok, t_c1104_d1029_584_321_140_ok, t_c1104_d1029_584_321_138_ok, t_c1104_d1029_584_321_137_ok, t_c1104_d1029_584_321_131_ok, Bool.and_self]

private def t_c1104_d1029_584_304 : Tree := .layer 0x0 0x10cea862417512e86ca421867543120ba8974365210c33aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421867543120ba897436521083c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421867543120ba8974365210b2a4399085c54bab2190859521cc842e2a5d590c482ca90e64217152eac86421 [(168, .layer 0x28c56175223913688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x28c56175223913688)]),
(164, .layer 0x283b0a6bc12923688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a06259d50c482ea25d0d94842eca93046216f530ac42861 [(137, .endScan 0x2dc103b314a923688)]),
(162, .layer 0x35188353a32923688 0x3b2a4c11885bd4c2b091a06259d50c482ea25d0d94842eca93046216f530ac24861 [(137, .endScan 0x3518835519a923688)]),
(161, .layer 0x321aea08ae290b688 0x8967543120ba8974365210c4b3aa18905d44ba1b29086259d50c482ea25d0d9484312cea862417512e86ca421 []),
(131, .layer 0x3518e542629923688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_304_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [304]) t_c1104_d1029_584_304 = true := by
  simp only [t_c1104_d1029_584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_296 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4399085c54bab1a10859521cc842e2a5d58d0482ca90e64217152eac68421 [(259, .layer 0x8104c2068d2e40a98570b688 0x12a8d0e62417134e68ac2419546873120b89a73456120caa34398905c4d39a2b0906551a1cc482e269cd1584832a8d0e62417134e68ac2419546873120b89a7345612088796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x9a546873120b89a73456120c3b2a5491885bd4c2b109a0683ae810b9172368843b2a5491885bd4c2b10a18683acc16151723688),
(162, .endScan 0x9a546873120b89a73456120c3b2a5491885bd4c2b091a06dd00390b9470b68843b2a5491885bd4c2b092186d98039615470b688),
(161, .endScan 0x26951a1cc482e269cd15848334a8d0e62417134e68ac2419a546873120b89a73456120cd2a34398905c4d39a2b0906ac2e840c55723688)]),
(164, .layer 0x283acc1614a723688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x3b2a54c11885bd4c2b10a1870bac210ba270b688),
(137, .endScan 0x28d7222e10c713688)]),
(162, .layer 0x2d98039616270b688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b092186dd00390b3270b688),
(137, .endScan 0x289ae22e10a713688)]),
(161, .layer 0x2ac2e840c6a723688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab06e15680634a723688),
(146, .endScan 0x3b2a54489905bd4c21892b06ac2e80634a723688),
(140, .endScan 0x654695604d723688),
(138, .endScan 0xd2e55610d70b688)]),
(148, .layer 0x2e816168c61713688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x289ae42e061713688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x2e42898ac29723688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x26a02d56a09723688 0xeca93026416f5306842ca1 []),
(138, .layer 0x205aea16a2170b688 0x0 []),
(137, .layer 0x289ae445c21713688 0x0 []),
(131, .layer 0x28d2e40a98570b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_296_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [296]) t_c1104_d1029_584_296 = true := by
  simp only [t_c1104_d1029_584_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e46217152eac4286132a4391885c54bab109a04ca90e46217152eac42861 [(273, .layer 0x810882085075982ccc52b688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e46217152eac42861 [(162, .endScan 0x14ca930e462170f52ac42861a6549872310b87a95621430d32a4c391885c3d4ab10a184612dc55621533688),
(161, .endScan 0x35d02143c6152b6880a35d0668c2a56d10144d70461794ada2028d660993a295b440507598267452b688),
(148, .endScan 0x10eca95226416f5308642ca187654a91320b7a984321650c3b2a5489905bd4c2190b28451acc1664c52b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c2189328631adc10d0d50b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2875c2c21078c52b688),
(138, .endScan 0x5b8695660c50b688),
(137, .endScan 0x5075982c5c52b688),
(131, .endScan 0x518dd0278d523688)]),
(265, .layer 0x810882085075982d0b52b688 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(162, .endScan 0xa94d30e462170f34ac4268154a69872310b879a5621340aa534c391885c3cd2b109a04612dc55223533688),
(161, .endScan 0x35c45110c6352b6880ba2d40c4c6a56d10144d705a1654ada2028d660a139a95b440507598287352b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b28451acc1684b52b688),
(146, .endScan 0x43b2a5489905bd4c2189328631adc10b0e50b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845075982c6352b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2875c2c21098b52b688),
(138, .endScan 0x5b8695680b50b688),
(131, .endScan 0x2b075d0218d523688)]),
(162, .layer 0x612dc552c4533688 0x3b2a4c11885bd4c2b091a05951e608c42de2a558490c2eca93046216f530ac24861 [(137, .endScan 0x612dc5521c533688)]),
(161, .layer 0x50759828ce52b688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab0451acc1464e52b688),
(146, .endScan 0x3b2a54489905bd4c21892b045135c1630b52b688),
(140, .endScan 0x5d16a0664c52b688),
(138, .endScan 0x35c4511078c52b688)]),
(148, .layer 0x51acc168c952b688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x231adc10ba150b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x5075982ccc52b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x35c2c2108f152b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x5b869568c150b688 0x0 []),
(137, .layer 0x5075982d0b52b688 0x0 []),
(131, .layer 0x2b075d021a9523688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_292_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [292]) t_c1104_d1029_584_292 = true := by
  simp only [t_c1104_d1029_584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4391885c54bab091a04ca90e46217152eac24861 [(273, .layer 0x410942085ba018a7a550b688 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e46217152eac24861 [(161, .endScan 0x55a0bb306550b6880a34b8664caa26d1016e8015a67542da202dc062b48ea85b4405ba018ad1d50b688),
(148, .endScan 0x10eca95226416f5308642ca187654a91320b7a984321650c3b2a5489905bd4c2190b2845b80c53d2550b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932845ba0053d3550b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2845d2dc0664c513688),
(138, .endScan 0x35b08c1074c533688),
(137, .endScan 0x5ba018a73550b688),
(131, .endScan 0x5ba018a7a550b688)]),
(265, .layer 0xa104c206bba00721a550b688 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x55a0bb506350b6880a34b86a4c6a26d10aee80142e9942da202dc062ac8f285b442bba018a16650b688),
(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b286bb80390d2550b688),
(146, .endScan 0x43b2a5489905bd4c21893286bba0190d0d50b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845ba018a72e50b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2845d2dc0684b513688),
(138, .endScan 0x35b08c1094b533688),
(131, .endScan 0x2bba00721a550b688)]),
(161, .layer 0x2bba018a1ac50b688 0x0 [(148, .endScan 0x3b2a54489905bd4c2190ab045b80c55d2350b688),
(146, .endScan 0x3b2a54489905bd4c21892b06bba0050d7450b688),
(140, .endScan 0x51a5c3564c513688),
(138, .endScan 0x55a0bb560c50b688)]),
(148, .layer 0x2bb80390d6450b688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x2bba0190d6150b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x5ba018a7a550b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x5d2dc068c9513688 0xeca93026416f5306842ca1 []),
(138, .layer 0x35b08c108e9533688 0x0 []),
(137, .layer 0x2bba00721a550b688 0x0 []),
(131, .layer 0x2bba00721ac50b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_290_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [290]) t_c1104_d1029_584_290 = true := by
  simp only [t_c1104_d1029_584_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_289 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, .layer 0x410842045d02d48ce152b688 0x322cbc09185c3d490a1ab04ca92f0264170f528642ac18796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca92f026417152e8642ac1 [(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845b82988d61713688),
(138, .endScan 0x35d0214478952b688),
(137, .endScan 0x5d02d48d1952b688),
(131, .endScan 0x5d02d48ce152b688)]),
(274, .layer 0xc104c2073a2654616150b688 0xca92f0264170f528624ac18796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca92f026417152e8624ac1 [(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2873c85b00ca1b0b688),
(140, .endScan 0x43b2a5489905bd4c1a10b287542e804749533688),
(138, .endScan 0x35528c0174c533688),
(137, .endScan 0x33a2654612950b688),
(131, .endScan 0x33a2654616150b688)]),
(268, .layer 0x41044207542e8408e9533688 0x32a4bc09905c3d49a10ab046459781230b87a92134560c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x43b2a5489905bd4c21893287542e804749533688),
(145, .endScan 0x4b2a53c09905c3d49a10ab07542e840761533688),
(137, .endScan 0x3542e840959533688),
(131, .endScan 0x3542e8408e9533688)]),
(266, .layer 0x410502075528c202e9533688 0x32a4bc09905c3d49a092b0443cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x87654a91320b7a984321650c3b2a5489905bd4c2190b2875d0214478952b688),
(146, .endScan 0x87654a91320b7a984312650cb2a53c09905c3d49a092b045b88c86761913688),
(145, .endScan 0x4b2a53c09905c3d49a092b075528c20749533688),
(137, .endScan 0x35528c20359533688),
(131, .endScan 0x35528c202e9533688)]),
(148, .layer 0x5d02d48ce152b688 0x3b2a4c09905bd4c2190b285d952604c82dea610c85942eca93026416f5308642ca1 []),
(146, .layer 0x33a2654616150b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x5b305a91a1713688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x3542e8408e9533688 0xeca93026416f5306842ca1 []),
(138, .layer 0x35528c202e9533688 0x0 []),
(137, .layer 0x2b135c88a21d13688 0x0 []),
(131, .layer 0x3ba057117450b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_289_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [289]) t_c1104_d1029_584_289 = true := by
  simp only [t_c1104_d1029_584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_276 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210b2a4389905c54ba190b2859521c4c82e2a5d0c85942ca90e26417152e8642ca1 [(146, .layer 0x281ae4531ac323688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x5b829887ac313688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x5b94c03b89913688 0xeca93026416f5306842ca1 []),
(138, .layer 0x5a869568c1d0b688 0x0 []),
(137, .layer 0x35a8680a12b333688 0x0 []),
(131, .layer 0x35a8680a11d333688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_276_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [276]) t_c1104_d1029_584_276 = true := by
  simp only [t_c1104_d1029_584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190859521c4c82e2a5d0c49942ca90e26417152e8624ca1 [(145, .layer 0x33c85b00b9430b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x35d054108f132b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x5b88c84ce9913688 0x0 []),
(137, .layer 0x33b06546161313688 0x0 []),
(131, .layer 0x33b0654614c313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_274_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [274]) t_c1104_d1029_584_274 = true := by
  simp only [t_c1104_d1029_584_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085951e04c82e2a5cd049942ca8f026417152e6842ca1 [(140, .layer 0x5d2d580cc9913688 0xeca93026416f5306842ca1 []),
(138, .layer 0x5ab0d2acc190b688 0x0 []),
(137, .layer 0x30d05aa1173313688 0x0 []),
(131, .layer 0x2bb064311ac313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_273_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [273]) t_c1104_d1029_584_273 = true := by
  simp only [t_c1104_d1029_584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_268 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e26417152e6842ca1 [(138, .layer 0x23d40596a0d323688 0x0 []),
(137, .layer 0x5d2d580d0b313688 0x0 []),
(131, .layer 0x5d2d580d19313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_268_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [268]) t_c1104_d1029_584_268 = true := by
  simp only [t_c1104_d1029_584_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x5ab0d2ad0330b688 0x0 []),
(131, .layer 0x5ab0d28d1a30b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_266_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [266]) t_c1104_d1029_584_266 = true := by
  simp only [t_c1104_d1029_584_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_265 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2b135c88b84313688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_265_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [265]) t_c1104_d1029_584_265 = true := by
  simp only [t_c1104_d1029_584_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_259_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [584]) ++ [259]) t_c1104_d1029_584_259 = true := by
  simp only [t_c1104_d1029_584_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_584 : Tree := .layer 0x0 0x2a3b19085cd43b29a108551d8c842e6a1d94d0482a8ec64217350eca6842154763210b9a876534210aa3b19085cd43b29a090551d8c842e6a1d94d0842a8ec64217350eca68421 [(515, t_c1104_d1029_584_515), (324, t_c1104_d1029_584_324), (322, t_c1104_d1029_584_322), (321, t_c1104_d1029_584_321), (304, t_c1104_d1029_584_304), (296, t_c1104_d1029_584_296), (292, t_c1104_d1029_584_292), (290, t_c1104_d1029_584_290), (289, t_c1104_d1029_584_289), (276, t_c1104_d1029_584_276), (274, t_c1104_d1029_584_274), (273, t_c1104_d1029_584_273), (268, t_c1104_d1029_584_268), (266, t_c1104_d1029_584_266), (265, t_c1104_d1029_584_265), (259, t_c1104_d1029_584_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_584_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [584]) t_c1104_d1029_584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_515_ok, t_c1104_d1029_584_324_ok, t_c1104_d1029_584_322_ok, t_c1104_d1029_584_321_ok, t_c1104_d1029_584_304_ok, t_c1104_d1029_584_296_ok, t_c1104_d1029_584_292_ok, t_c1104_d1029_584_290_ok, t_c1104_d1029_584_289_ok, t_c1104_d1029_584_276_ok, t_c1104_d1029_584_274_ok, t_c1104_d1029_584_273_ok, t_c1104_d1029_584_268_ok, t_c1104_d1029_584_266_ok, t_c1104_d1029_584_265_ok, t_c1104_d1029_584_259_ok, Bool.and_self]

private def t_c1104_d1029_580_529_321 : Tree := .layer 0x410582046ba0b314c4a8b688 0x130a8ec46217350eca4286126151d88c42e6a1d94850c226151d88c42e6a1d94850c330a8ec46217350eca4286143b4aa18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864214c2a3b11885cd43b290a1849854762310b9a876521430cc2a3b11885cd43b290a185d95224c842e2a5d58d0842eca91264217152eac86421 [(276, .endScan 0x1530a8ec46217350eca42861a6789543120ba8974365210d33c4aa18905d44ba1b29086a6151d88c42e6a1d94850c34cf12a862417512e86ca4211741a98c2d2a2da21530a8ec46217350eca42861a9854762310b9a8765214308d05c6262e9516d10a6789543120ba8974365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca421410582045d06a62634a8b688),
(274, .endScan 0x12ba3613046545b4406b30ba20cca8b6883b2a54489185c3d48921b2876140953d0ca8b6883b2a54489905c3d4a18932846b30ba308ca8b6880d661626319516d109854a762130b97a821654308d30ba26299516d109876a543120ba7984365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ecb491226417152e8624ca1410582046b30ba260ca8b688),
(266, .endScan 0xa9854762310b9a876521430ea20dac4199516d10a9854762310b9a876521430bb2a54489185c3d4891a3284097647312ca8b6886a20dac6119516d10a9854762310b9a876521430d4c2a3b11885cd43b290a1845986b1318ca8b6884c3b52a18905d3cc21b29086629d950c842ea5e1950c843314eca86421752f0ca86421410582075106d6260ca8b688),
(168, .endScan 0x6a26d416149516d1087654a93210b7a985634120c3b2a5499085bd4c2b1a10846d0598a62ca8b688),
(161, .endScan 0x1ae82ccc152a2da21530a8ec46217350eca428611ae82c2c652a2da2004bb23589a545b4406ba0b31614a8b688),
(148, .endScan 0x1530a8ec46217350eca42861876a9543120ba7984365210c3b54aa18905d3cc21b29084097646e624a8b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932846b30ba260ca8b688),
(138, .endScan 0x6ba0b3260ca8b688),
(137, .endScan 0x6ba0b3141ca8b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_321_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [321]) t_c1104_d1029_580_529_321 = true := by
  simp only [t_c1104_d1029_580_529_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_296 : Tree := .layer 0x810982046d44b8875488b688 0x8954762310b9a786521430c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109d95260c842e2a5d58d0482eca93064217152eac68421 [(259, .endScan 0x6d44b8875488b6880da897074a9116d10175131d444e22da2024bb503529c45b440598633515388b6885d85831a1a9116d10d05c0dd444e22da21314a8ec4621734f0ca4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810982046d44b8875488b688),
(162, .endScan 0x1512a8ec4621734f0ca42861a8954762310b9a786521430d44aa3b11885cd3c3290a1844b85386aa388b688),
(161, .endScan 0x6d44b8545c88b6880174d4ea227116d10126b70191ae22da202cc31985a9c45b4406d44b88a9c88b688),
(148, .endScan 0x10eca95226416f5308642ca1876a9543120ba7984365210c3b54aa18905d3cc21b2908459863350ab88b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932844976a06a8b88b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2846b84a6e0a388b688),
(138, .endScan 0x6d44b83a8c88b688),
(137, .endScan 0x5b84470d5c88b688),
(131, .endScan 0x6d44b8875488b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_296_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [296]) t_c1104_d1029_580_529_296 = true := by
  simp only [t_c1104_d1029_580_529_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_289 : Tree := .layer 0x81058207412ed4115388b688 0x130a8ec46217350eca4286126151d88c42e6a1d94850c244bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864214c2a3b11885cd43b290a184 [(276, .endScan 0x1530a8ec46217350eca4286102cd71983aa22da202b98638595445b442a6151d88c42e6a1d94850c2eca9512264170f528642ac198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430ed52a862417512e86ca4214104c2045730c6616a88b688),
(274, .endScan 0x8e6b70191b116d101a5c26b432a22da20eca9512246170f522486ac1b70da00ec2a22da20eca9512264170f528624ac198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ac18104c2044735b80c8d88b688),
(266, .endScan 0xa9854762310b9a8765214308d3512ea195116d10a9854762310b9a876521430bb2a54489185c3d4891a2b045730c70b6288b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181058207412ed40a8b88b688),
(148, .endScan 0x1530a8ec46217350eca42861876a9543120ba7984365210c3b54aa18905d3cc21b290845730c6616a88b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932844735b80c8d88b688),
(138, .endScan 0x3412ed40a8b88b688),
(137, .endScan 0x69a8971a1a88b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_289_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [289]) t_c1104_d1029_580_529_289 = true := by
  simp only [t_c1104_d1029_580_529_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_276 : Tree := .layer 0xa104c2045730c66a1588b688 0x9854762310b9a876521430930a8ec46217350eca4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc2a3b11885cd43b290a185da6150c482ea25d0d94842ed30a862417512e86ca421 [(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c218932845730d3508d88b688),
(138, .endScan 0x5730c750a588b688),
(137, .endScan 0xb35c6641d88b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_276_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [276]) t_c1104_d1029_580_529_276 = true := by
  simp only [t_c1104_d1029_580_529_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_274 : Tree := .layer 0x8104c204472ed40d5188b688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c49942eca93026417152e8624ca1 [(140, .endScan 0x544aa3b11885cd3c3290a186dc3680276188b688),
(138, .endScan 0x2e730a06aa188b688),
(137, .endScan 0x2e83598055988b688),
(131, .endScan 0x472ed40d5188b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_274_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [274]) t_c1104_d1029_580_529_274 = true := by
  simp only [t_c1104_d1029_580_529_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_266 : Tree := .layer 0x81058207412ed4075188b688 0x130a8ec46217350eca4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x2e83598055988b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_266_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [266]) t_c1104_d1029_580_529_266 = true := by
  simp only [t_c1104_d1029_580_529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529_265 : Tree := .layer 0x41058206e9858310ab88b688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e9858310ab88b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_265_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) ++ [265]) t_c1104_d1029_580_529_265 = true := by
  simp only [t_c1104_d1029_580_529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_529 : Tree := .layer 0x0 0x42a3b11885cd43b290a184854762310b9a8765214308854762310b9a876521430c2a3b11885cd43b290a184ed0a862417512e86ca42142a3b11885cd43b290a185da150c842ea25d950c8430a8ec46217350eca42861 [(321, t_c1104_d1029_580_529_321), (296, t_c1104_d1029_580_529_296), (289, t_c1104_d1029_580_529_289), (276, t_c1104_d1029_580_529_276), (274, t_c1104_d1029_580_529_274), (266, t_c1104_d1029_580_529_266), (265, t_c1104_d1029_580_529_265)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_529_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [529]) t_c1104_d1029_580_529 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_580_529_321_ok, t_c1104_d1029_580_529_296_ok, t_c1104_d1029_580_529_289_ok, t_c1104_d1029_580_529_276_ok, t_c1104_d1029_580_529_274_ok, t_c1104_d1029_580_529_266_ok, t_c1104_d1029_580_529_265_ok, Bool.and_self]

private def t_c1104_d1029_580_521_321 : Tree := .layer 0x41058206e1a513142c68b688 0x10a92ec426172f5042ca68143b4aa18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864212a44bb10985cc5390b29a04ed12a862417512e86ca4217654892310b8a975612430bb2a4491885c54bab10a185d95224c842e2a5d58d0842eca91264217152eac86421 [(274, .endScan 0x1709a8d10a6345b441d952a2448c2e1ea4490d943b516c08686345b4406b30ba214c68b6883b52a4489905c53ca18932846b30ba508c68b6885b869821618d16d109854a762130b97a82165340da26c861618d16d109876a543120ba7984365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842ed4a91226417152e8624ca141058206e1351a214c68b688),
(266, .endScan 0xc2cbb088531a2da20eca9512264170f526824ca1d441b588531a2da20eca9512246170f522468ca1d45c2543431a2da21a8836b2846345b442e1a5190b0c68b6884c2a53b10985cbd410b29a06e1a8d10b0c68b6884c3b52a18905d3cc21b29086629d950c842ea5e1950c843314eca86421752f0ca86421410582070b2ec2214c68b688),
(168, .endScan 0xb86a3428591a2da210eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a1086e1a8d0a16468b688),
(162, .endScan 0x43b2a5491885bd4c2b091a040966b8e15468b68843b2a5491885bd4c2b092186dc34c4216468b688),
(161, .endScan 0x1ae82cd4151a2da2108b34ec426172f5042ca6811ae82c34651a2da2035c2cc688a345b4406ba0b31a1468b688),
(148, .endScan 0x87654a91320b7a984321650c3b54aa18905d3cc21b29086e1a898a16468b688),
(146, .endScan 0x43b2a5489905bd4c21893286e1a510a17468b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2846ba0b3142c68b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2876a2d8421a468b688),
(138, .endScan 0x2e1a513214c68b688),
(131, .endScan 0x2e1a513142c68b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_321_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [321]) t_c1104_d1029_580_521_321 = true := by
  simp only [t_c1104_d1029_580_521_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_296 : Tree := .layer 0x410502075b0407642c68b688 0x10a92ec426172f5042ca6818976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c19085c54bab1a1085d95260c842e2a5d58d0482eca93064217152eac68421 [(259, .endScan 0x2e1a8d2206c68b6886c2c445826ad16d10bb0b06214b1a2da21ad1a218436345b442d1a623212b88b6885185c219958d16d10d68d08c22b1a2da2130a94ec426172f5042ca68198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058206e1a8d0c42c68b688),
(162, .endScan 0x43b2a5491885bd4c2b091a07017437511468b68843b2a5491885bd4c2b0921875a3423095468b688),
(161, .endScan 0xc28d4497151a2da2108b34ec426172f5042ca681dac105a3151a2da2168d3118589c45b4436b0406d19468b688),
(148, .endScan 0x87654a91320b7a984321650c3b54aa18905d3cc21b29086d1a623216388b688),
(146, .endScan 0x43b2a5489905bd4c218932875b041b214c68b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2845b84470d6468b688),
(140, .endScan 0x43b2a5489905bd4c1a10b28701623b416568b688),
(138, .endScan 0x6b055a6a0c68b688),
(131, .endScan 0x35b0407642c68b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_296_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [296]) t_c1104_d1029_580_521_296 = true := by
  simp only [t_c1104_d1029_580_521_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_290 : Tree := .layer 0xc1048207082e86eb0268b688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210bb2a4c11885c54bab091a04eca93046217152eac24861 [(273, .endScan 0x16e980330b1345b443082e87516268b6886820a76a2c4d16d10c20ba5d4189a2da20059b1970b1345b443082e86e16268b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953046217152eac24861c1048207082e86ea2268b688),
(161, .endScan 0xd051acd4189a2da2108b34ec426172f5042ca681035d25d4189a2da216b1a11858b445b4400d7486ea2268b688),
(148, .endScan 0x87654a91320b7a984321650c3b54aa18905d3cc21b29086d63423216688b688),
(146, .endScan 0x43b2a5489905bd4c21893287082e97580a68b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2874a2ec4056468b688),
(140, .endScan 0x43b2a5489905bd4c1a10b28751443b4a2268b688),
(138, .endScan 0x3510697580a68b688),
(131, .endScan 0x3412e06ea2268b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_290_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [290]) t_c1104_d1029_580_521_290 = true := by
  simp only [t_c1104_d1029_580_521_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_289 : Tree := .layer 0x4105820469a8971b0268b688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca8642122c4bb10985cc5390b29a04 [(276, .endScan 0x5ac6988c2c5116d10a6789543120ba8974365210d33c4aa18905d44ba1b2908699e2550c482ea25d0d948434cf12a862417512e86ca42198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca4214104c206d634c4616288b688),
(274, .endScan 0x4c2e835a214d16d107654a891230b87a91243560ea288b6a218d16d101a5c26b4429a2da20eca9512264170f528624ac198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca951226417152e8624ac14105820469709ad80a68b688),
(266, .endScan 0x30966c2d10a68b6883b2a54489905c3d49a092b0469a897510a68b6883b2a54489185c3d4891a2b06883646892e68b6884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582074146d2d80a68b688),
(148, .endScan 0x87654a91320b7a984321650c3b54aa18905d3cc21b29086d634c4616288b688),
(146, .endScan 0x43b2a5489905bd4c2189328469709ad80a68b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b28469a8971a2268b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2875144476a2468b688),
(138, .endScan 0x34146d2d80a68b688),
(131, .endScan 0x261ac171a2268b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_289_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [289]) t_c1104_d1029_580_521_289 = true := by
  simp only [t_c1104_d1029_580_521_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_276 : Tree := .layer 0x4104c206d634c4642c88b688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952604c82e2a5d0c85942ed30a862417512e86ca421 [(146, .endScan 0x43b2a5489905bd4c21893286d634c3214c88b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2840974c6e42c68b688),
(140, .endScan 0x43b2a5489905bd4c1a10b286e802c6e12c68b688),
(138, .endScan 0x28635c740a4a8b688),
(131, .endScan 0x2d634c4642c88b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_276_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [276]) t_c1104_d1029_580_521_276 = true := by
  simp only [t_c1104_d1029_580_521_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_274 : Tree := .layer 0x41058206e1351a442968b688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842eca93026417152e8624ca1 [(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b286e83598056168b688),
(140, .endScan 0x43b2a5489905bd4c1a10b28751445b4a2168b688),
(138, .endScan 0x25d700a0ba168b688),
(131, .endScan 0x261741ad42168b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_274_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [274]) t_c1104_d1029_580_521_274 = true := by
  simp only [t_c1104_d1029_580_521_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_273 : Tree := .layer 0x41058206e9858310ac68b688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19085d952244c82e2a5cd049942eca91226417152e6842ca1 [(140, .endScan 0x43b2a5489905bd4c1a10b286dc3684056468b688),
(138, .endScan 0x2e83598054c68b688),
(131, .endScan 0x2e9858310ac68b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_273_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [273]) t_c1104_d1029_580_521_273 = true := by
  simp only [t_c1104_d1029_580_521_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_268 : Tree := .layer 0xa1048207514447694468b688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842eca93026417152e6842ca1 [(138, .endScan 0x261455a6a0c68b688),
(131, .endScan 0x3514087652c68b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_268_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [268]) t_c1104_d1029_580_521_268 = true := by
  simp only [t_c1104_d1029_580_521_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_266 : Tree := .layer 0x410582070b2ec2442968b688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x30966c2d42168b688)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_266_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [266]) t_c1104_d1029_580_521_266 = true := by
  simp only [t_c1104_d1029_580_521_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521_259 : Tree := .layer 0x4105820661ac171a8468b688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_259_ok : valid 1 (((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) ++ [259]) t_c1104_d1029_580_521_259 = true := by
  simp only [t_c1104_d1029_580_521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_521 : Tree := .layer 0x0 0x1521d884c2e629c8594d02768543120ba89743652109521d88c42e629d9484d02ed0a864217512eca86421 [(321, t_c1104_d1029_580_521_321), (296, t_c1104_d1029_580_521_296), (290, t_c1104_d1029_580_521_290), (289, t_c1104_d1029_580_521_289), (276, t_c1104_d1029_580_521_276), (274, t_c1104_d1029_580_521_274), (273, t_c1104_d1029_580_521_273), (268, t_c1104_d1029_580_521_268), (266, t_c1104_d1029_580_521_266), (259, t_c1104_d1029_580_521_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_521_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [521]) t_c1104_d1029_580_521 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_580_521_321_ok, t_c1104_d1029_580_521_296_ok, t_c1104_d1029_580_521_290_ok, t_c1104_d1029_580_521_289_ok, t_c1104_d1029_580_521_276_ok, t_c1104_d1029_580_521_274_ok, t_c1104_d1029_580_521_273_ok, t_c1104_d1029_580_521_268_ok, t_c1104_d1029_580_521_266_ok, t_c1104_d1029_580_521_259_ok, Bool.and_self]

private def t_c1104_d1029_580_322 : Tree := .layer 0x0 0x3b42a18905d3cc21b29084f0ca86421752f0ca86421546872310b89a76512340b2a4391885c54bb2891a059521c8c42e2a5d94490c2ca90e46217152eca24861654872310b8a976512430b2a4391885c54bb2892185951e0c842e2a5d58d0482ca8f064217152eac86241 [(193, .layer 0x288354768c588b688 0x1d952244c82dea610c49942ed12a8624174f3086ca4217654892310b7a985612430bb2a4491885bd4c2b10a185d95224c842dea6158d0842eca91264216f530ac86421 [(140, .endScan 0xbaa3a662588b688),
(138, .endScan 0xb2e5b460d88b688)]),
(168, .layer 0x25075c06a538a3688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x25075c06a538a3688)]),
(164, .layer 0x5d82a458f488b688 0xeca93046216f530ac428617546982130b79a82156340bb2a4c11885bd4c2b109a05d51a6084c2de6a085590c2eca93046216f530ac42861 []),
(162, .layer 0x2d80ec068ca8ab688 0x6547982130b78a91256340bb2a4c11885bd4c2b091a05951e6084c2de2a449590c2eca93046216f530ac24861 []),
(161, .layer 0x2d626c40c548ab688 0xed12a8624174f3086ca421 [(146, .endScan 0x3b2a54489905bd4c21892b06d626c0628c8ab688),
(140, .endScan 0x25c3520578a8a3688),
(138, .endScan 0x25d4818588b8b3688)]),
(148, .layer 0x35835202af488b688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x2d626c04c518ab688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x3582ea404f488b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x25c35202af18a3688 0xeca93026416f5306842ca1 []),
(138, .layer 0x25d48183b118b3688 0x0 []),
(137, .layer 0x2d626c409918ab688 0x0 []),
(131, .layer 0x2d626c4098a8ab688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_322_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [322]) t_c1104_d1029_580_322 = true := by
  simp only [t_c1104_d1029_580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_321 : Tree := .layer 0x0 0x3b42a18905d3cc21b29085e1950c842ea5e1950c842f0ca86421752f0ca864211951e04c82e2a5d0c49942cf0a862417512e86ca421654782310b8a975612430b2a3c11885c54bab10a185951e0c842e2a5d58d0842ca8f064217152eac86421 [(268, .layer 0x8104820409a5475cc588b688 0x128acf024617134e4268ca19456781230b89a72134650b2a4bc09905c3d49a10b28528acf024617134e4268ca19456781230b89a72134650928acf024617134e4268ca143b4aa18905d3cc21b290861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0xa06ca1c1d9622da210eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a108681b287076588b688),
(162, .endScan 0x54a2b3c09185c4d3909a328407a5c5616588b68843b2a5491885bd4c2b09218409a53ae61588b688),
(161, .endScan 0x12ca94f0264170f526842ca19a456781230b89a72134650c3b4d2a18905d3cc21b2908409a547662d88b688),
(145, .endScan 0x4b2a53c09905c3d49a10b2840d36b0a62d88b688)]),
(266, .layer 0x81098207082ed6315188b688 0x32a4bc09905c3d49a093284ca92f0246170f522468ca1043b4aa18905d3cc21b290861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x1951e2a4c482de2a4d1584830eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a1086ed05198aa188b688),
(164, .endScan 0x21d952a48c42dea6158850c30ea8d5242616f35042ac68187546a92130b79a82156430c3b2a5491885bd4c2b10a1876745110ba188b688),
(162, .endScan 0x65478a92130b78a91256340c3b2a5491885bd4c2b091a046b30b3315188b68843b2a5491885bd4c2b0921870625d68ca188b688),
(161, .endScan 0x12ca94f0264170f526824ca19654a781230b87a91234650c3b4d2a18905d3cc21b29087082ed60a9988b688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290870976158aa188b688),
(145, .endScan 0x4b2a53c09905c3d49a0932875106d6262988b688),
(137, .endScan 0x30b2ec2215988b688),
(131, .endScan 0x3082ed6315188b688)]),
(168, .layer 0x2ed0518b15488b688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x2ed0518b15488b688)]),
(164, .layer 0x3674506217488b688 0xeca93046216f530ac428617546982130b79a82156340bb2a4c11885bd4c2b109a05d51a6084c2de6a085590c2eca93046216f530ac42861 []),
(162, .layer 0x2e634a4615488b688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b0921840966b8e62a88b688),
(137, .endScan 0x2dc34c4215c88b688)]),
(161, .layer 0x3082ed6115388b688 0xed12a8624174f3086ca421 [(146, .endScan 0x3b2a54489905bd4c21892b07082ed48aa388b688),
(140, .endScan 0x26628b88aa688b688),
(138, .endScan 0x3082ed60a8b88b688)]),
(148, .layer 0x2d8364460ec88b688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x3082ed4b15488b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x6ba0b314c588b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x26628b8e15488b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x3082ed6315188b688 0x0 []),
(137, .layer 0x2e1a513142b88b688 0x0 []),
(131, .layer 0x3082ed6162a88b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_321_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [321]) t_c1104_d1029_580_321 = true := by
  simp only [t_c1104_d1029_580_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_296 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4399085c54bab1a10859521cc842e2a5d58d0482ca90e64217152eac68421 [(259, .layer 0xc104c207417086eb0268b688 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x21519ea48c42de2695884d030eca95246216f530ac4268187546a92130b79a82156430c3b2a5491885bd4c2b10a1846a25c4696268b688),
(162, .endScan 0x2995261cc842e1ea558d04834ca930e642170f52ac68241a6549873210b87a95634120d32a4c399085c3d4ab1a09074a3523096268b688),
(161, .endScan 0x6954a873120b87a93456120b2a43cd09905bc549a10ab044b30d7506268b68834c3d2a18905d3c4a1b290844d28b8ea2268b688),
(148, .endScan 0xa6879543120ba7894365210d343caa18905d3c4a1b29086d1a623212568b688),
(146, .endScan 0x87654a91320b7a984312650c3b2a5489905bd4c21893287417097580a68b688),
(145, .endScan 0x6954a873120b87a93456120c3b2a4d09905bd4c1a10b2846d44b8876288b688),
(140, .endScan 0x251b5066a2268b688),
(138, .endScan 0x49a8d7580a68b688),
(137, .endScan 0x3097406ea2268b688)]),
(164, .layer 0x6a25c4695468b688 0xeca93046216f530ac428615467982310b789a5621340bb2a4c11885bd4c2b109a05d51a6084c2de6a085590c2eca93046216f530ac42861 []),
(162, .layer 0x34a30a7095468b688 0x3b2a4c11885bd4c2b091a04eca93046216f530ac24861 [(145, .endScan 0x3b2a54c11885bd4c2b09218681ac3ae62288b688),
(137, .endScan 0x20c2cc72a2568b688)]),
(161, .layer 0x20a34c6eb0268b688 0xd0f2a8624174f1286ca421 [(146, .endScan 0x3b2a54489905bd4c21892b060a34d7580a68b688),
(140, .endScan 0x2dc3086616268b688),
(138, .endScan 0x9add3580a68b688)]),
(148, .layer 0x2d1a623212c68b688 0x4b3c2a18905d3c4a1b2908659e150c482e9e250d948432cf0a8624174f1286ca421 []),
(146, .layer 0x2c83616e81168b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x6d44b8875488b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x251b5066a1468b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x4970bae81168b688 0x0 []),
(137, .layer 0x289ac075c1468b688 0x0 []),
(131, .layer 0x3417086eb0268b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_296_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [296]) t_c1104_d1029_580_296 = true := by
  simp only [t_c1104_d1029_580_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_292 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e46217152eac42861546872130b89a72156340b2a4391885c54bab109a0551a1c84c2e269c85590c2ca90e46217152eac42861 [(162, .layer 0x6b44c6e8c288b688 0x6547982310b78a95612340bb2a4c11885bd4c2b091a05951e608c42de2a558490c2eca93046216f530ac24861 []),
(161, .layer 0x6b4458d8c688b688 0x322bc489185bc54909a2b04ed12a8624174f3086ca421 [(146, .endScan 0x3b2a54489905bd4c21892b044d45474a3388b688),
(138, .endScan 0x6b445ac60e88b688)]),
(148, .layer 0x6a22c6e8c588b688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x6b4446e8c688b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x34176a0875488b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x2cc28c7381588b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6b445ae8c188b688 0x0 []),
(137, .layer 0x6b4458dd0388b688 0x0 []),
(131, .layer 0x4d40b8e72a88b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_292_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [292]) t_c1104_d1029_580_292 = true := by
  simp only [t_c1104_d1029_580_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_290 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4391885c54bab091a04ca90e46217152eac24861 [(273, .layer 0xa10482068835875cc448b688 0x151a61c84c2e1e6849590c2ed12a8624174f1286ca42143cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e46217152eac24861 [(161, .endScan 0x548679a1230b789a123456081ae94ea238916d109546a872130b879a1256430cbb452a18905d3c4a1b290840d7494ea1c48b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2840bacc6bc2448b688),
(138, .endScan 0x2883586e63448b688),
(137, .endScan 0x3082e86ea1c48b688),
(131, .endScan 0x2d106988cec48b688)]),
(265, .layer 0xc1048207082e86eb0348b688 0x5469872130b879a1256340821e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x9546a872130b879a12563408175a74c227116d10548679a1230b789a1243560c3b4d2a18905d3cc21b290840d7486ea2348b688),
(148, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b29086d634232164c8b688),
(146, .endScan 0x43b2a5489905bd4c21893287082e97580b48b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2874a2ec4056388b688),
(140, .endScan 0x43b2a5489905bd4c1a10b28751443b4a2348b688),
(131, .endScan 0x3412e06ea2348b688)]),
(161, .layer 0x2514698eb0348b688 0xed12a8624174f3086ca421 [(146, .endScan 0x3b2a54489905bd4c21892b040d35a7582348b688),
(140, .endScan 0x25d40c7512348b688),
(138, .endScan 0xd35b3580b48b688)]),
(148, .layer 0x2d63423212cc8b688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x697096e8c148b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x4770a70d5488b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x26145c66ac448b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6b3096e8c148b688 0x0 []),
(137, .layer 0x3082e86eb0348b688 0x0 []),
(131, .layer 0x2c135075c1c48b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_290_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [290]) t_c1104_d1029_580_290 = true := by
  simp only [t_c1104_d1029_580_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_289 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210cf0a862417512e86ca421 [(274, .layer 0x8108c2060635ba4191a8b688 0x6549781230b87a912435608ed12a8624174f1286ca4218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca92f026417152e8624ac1 [(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b2844735b80ca1a8b688),
(140, .endScan 0x43b2a5489905bd4c1a10b2860d4507572648b688),
(137, .endScan 0x69709ad81948b688),
(131, .endScan 0x287a5c2519188b688)]),
(268, .layer 0xa10502065d4418ea1468b688 0x32a4bc09905c3d49a10ab047689543120ba7894365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x43b2a5489905bd4c218932865d440750b468b688),
(145, .endScan 0x4b2a53c09905c3d49a10ab06dc3684076448b688),
(137, .endScan 0x3614086d99c48b688),
(131, .endScan 0x25d4418ea1468b688)]),
(266, .layer 0x81098207082ed6415168b688 0x32a4bc09905c3d49a092b04ca92f0246170f522468ac17689543120ba7894365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x4b2a53c09905c3d49a092b07412ed40aa168b688),
(137, .endScan 0x34146d2d81948b688),
(131, .endScan 0x2cc35d0581168b688)]),
(148, .layer 0x2d634c4612c48b688 0x3b4c2a18905d3cc21b29085da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(146, .layer 0x20635ba4191a8b688 0x1d952604c82dea610c49942eca93026416f5308624ca1 []),
(145, .layer 0x3412ed4115468b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x25d4418ea1468b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x3082ed6415168b688 0x0 []),
(137, .layer 0x69a8971b0348b688 0x0 []),
(131, .layer 0x2cc35d01b0268b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_289_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [289]) t_c1104_d1029_580_289 = true := by
  simp only [t_c1104_d1029_580_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_276 : Tree := .layer 0x0 0x867543120ba8974365210c33aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421867543120ba8974365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210c33aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421 [(131, .layer 0x2d634c4642588b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_276_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [276]) t_c1104_d1029_580_276 = true := by
  simp only [t_c1104_d1029_580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a190859521c4c82e2a5d0c49942ca90e26417152e8624ca1 [(145, .layer 0x472ed40d5428b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x25d44073a14c8b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x25d700a0af428b688 0x0 []),
(137, .layer 0x2e1351a442b28b688 0x0 []),
(131, .layer 0x2062ed64c2a28b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_274_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [274]) t_c1104_d1029_580_274 = true := by
  simp only [t_c1104_d1029_580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085951e04c82e2a5cd049942ca8f026417152e6842ca1 [(140, .layer 0x2dc368404ec88b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x3412ed4075188b688 0x0 []),
(137, .layer 0x2e9858310ab88b688 0x0 []),
(131, .layer 0x3412ed410ea88b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_273_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [273]) t_c1104_d1029_580_273 = true := by
  simp only [t_c1104_d1029_580_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_268 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e26417152e6842ca1 [(138, .layer 0x25d441b3a1188b688 0x0 []),
(137, .layer 0x3514447694388b688 0x0 []),
(131, .layer 0x25d4418e74288b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_268_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [268]) t_c1104_d1029_580_268 = true := by
  simp only [t_c1104_d1029_580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x30b2ec2442b28b688 0x0 []),
(131, .layer 0x3082ed6462a28b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_266_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [266]) t_c1104_d1029_580_266 = true := by
  simp only [t_c1104_d1029_580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_265 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x261ac171a8468b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_265_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [265]) t_c1104_d1029_580_265 = true := by
  simp only [t_c1104_d1029_580_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_259_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [580]) ++ [259]) t_c1104_d1029_580_259 = true := by
  simp only [t_c1104_d1029_580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_580 : Tree := .layer 0x0 0xcea862417512e86ca42119d50c842ea25d950c842a8ec46217350eca428612a3b11885cd43b2909a04a8ec46217350eca4286154762310b9a876521430aa3b11885cd43b290a185519cc842e6a1d58d0842a8ce64217350eac86421 [(529, t_c1104_d1029_580_529), (521, t_c1104_d1029_580_521), (322, t_c1104_d1029_580_322), (321, t_c1104_d1029_580_321), (296, t_c1104_d1029_580_296), (292, t_c1104_d1029_580_292), (290, t_c1104_d1029_580_290), (289, t_c1104_d1029_580_289), (276, t_c1104_d1029_580_276), (274, t_c1104_d1029_580_274), (273, t_c1104_d1029_580_273), (268, t_c1104_d1029_580_268), (266, t_c1104_d1029_580_266), (265, t_c1104_d1029_580_265), (259, t_c1104_d1029_580_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_580_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [580]) t_c1104_d1029_580 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_580_529_ok, t_c1104_d1029_580_521_ok, t_c1104_d1029_580_322_ok, t_c1104_d1029_580_321_ok, t_c1104_d1029_580_296_ok, t_c1104_d1029_580_292_ok, t_c1104_d1029_580_290_ok, t_c1104_d1029_580_289_ok, t_c1104_d1029_580_276_ok, t_c1104_d1029_580_274_ok, t_c1104_d1029_580_273_ok, t_c1104_d1029_580_268_ok, t_c1104_d1029_580_266_ok, t_c1104_d1029_580_265_ok, t_c1104_d1029_580_259_ok, Bool.and_self]

private def t_c1104_d1029_578_521 : Tree := .layer 0x0 0x2151d88c42e6a1d9448d030a8ec46217350eca246810ed0a862417512e86ca42142a3b11885cd43b2891a06151d88c42e6a1d9448d02768543120ba89743652109da150c842ea25d950c842ed0a864217512eca86421 [(321, .layer 0x21048206dc1193062c2b3688 0x130a8ec46217350eca246819854762310b9a87651234088769543120ba7984365210a6151d88c42e6a1d9448d0330a8ec46217350eca2468143b4aa18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864219854762310b9a8765123409da2550c482ea25d0d948430ed2a862417512e86ca4219854762310b9a876512340cc2a3b11885cd43b2891a05d95224c842e2a5d58d0842eca91264217152eac86421 [(268, .endScan 0xa9854762310b9a876512340d4c2a3b11885cd43b2891a06602ed6304ca9368851acc231899526d109876a543120ba7984365210c1b502cc599526d10a9854762310b9a876512340d4c2a3b11885cd43b2891a060d46b062cca936884c3b52a18905d3cc21b29086629d950c842ea5e1950c843314eca86421752f0ca86421a10442068d6606318ca93688),
(168, .endScan 0xba8c740c192a4da210eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a10845174876a1c293688),
(161, .endScan 0x2a6151d88c42e6a1d9448d036e08cc058e159b442dc11900b9c2b36884c3b52a18905d3cc21b29086dc1193015c2b3688),
(146, .endScan 0x43b54aa18905d3cc21b29086dc119031742b3688),
(145, .endScan 0x9a854762310b9a876512340c3b2a4d09905bd4c1a10b2860d8537460ca93688),
(140, .endScan 0x54c2a3b11885cd43b2891a06dc119831642b3688)]),
(296, .layer 0xc104c207082e86eb03293688 0x8549762130b97a8126534088769543120ba7984365210a2551d88c42e69e19448d028976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b2a4c19085c54bab1a1085d95260c842e2a5d58d0482eca93064217152eac68421 [(259, .endScan 0x1d952a60c482e1ea4d15848305c46ba891949b4434b06a461632936886825c2ea0c6526d109876a543120ba7984365210e825c0dc2c6526d107654a983210b87a95634120e82e06ea246526d1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c207412e06ea23293688),
(164, .endScan 0x2a2551d88c42e69e19448d03512a8ec4621734f0ca24681a8954762310b9a786512340d44aa3b11885cd3c32891a074a35230b23293688),
(161, .endScan 0x765489a1320b78a93412560bb2a44d09905bc549a10ab070a26b350632936884c3b52a18905d3cc21b290870a26a66a23293688),
(146, .endScan 0x43b54aa18905d3cc21b29087082e97580b293688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b287082e86ea23293688),
(140, .endScan 0x43b2a5489905bd4c1a10b2865176230b23293688),
(131, .endScan 0x3412e06ea23293688)]),
(289, .layer 0xa10882045d1616117468b688 0x130a8ec46217350eca246819854762310b9a87651234088769543120ba7984365210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864219854762310b9a87651234090ed2a862417512e86ca421 [(274, .endScan 0x1530a8ec46217350eca24681a9854762310b9a876512340d33c4aa18905d44ba1b2908699e2550c482ea25d0d948434cf12a862417512e86ca42198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434cf12a862417512e86ca421a1058206e026ba580a68b688),
(268, .endScan 0xa9854762310b9a876512340d4c2a3b11885cd43b2891a06e026d2d04b8936885bb0900d497126d109876a543120ba7984365210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642121058206dd8498034b893688),
(146, .endScan 0x43b54aa18905d3cc21b29086e026ba580a68b688),
(145, .endScan 0x9a854762310b9a876512340c3b2a4d09905bd4c1a10b2868d84335a0b893688),
(140, .endScan 0x54c2a3b11885cd43b2891a06dd8498034b893688)]),
(274, .layer 0xa1058206e026ba550168b688 0x26151d88c42e6a1d9448d0330a8ec46217350eca24681225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ed30a862417512e86ca421 [(145, .endScan 0x9a854762310b9a876512340c3b2a4d09905bd4c1a10b286e026ba542168b688),
(140, .endScan 0x54c2a3b11885cd43b2891a040d2e973a09893688)]),
(273, .layer 0x210582068d84335ac1893688 0x22551d88c42e69e19448d028976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a190862551d88c42e6a1d9448d02eca91226417152e6842ca1 [(140, .endScan 0x44d2a3b11885cd3c32891a06e026d2d609893688),
(131, .endScan 0x4da51710e1a93688)]),
(268, .layer 0x210542045d2e940671893688 0x26151d88c42e6a1d9448d0330a8ec46217350eca246818976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84330a8ec46217350eca24681 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_521_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [521]) t_c1104_d1029_578_521 = true := by
  simp only [t_c1104_d1029_578_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_321 : Tree := .layer 0x0 0x768543120ba798436521083b42a18905d3cc21b29085e1950c842ea5e1950c842f0ca86421752f0ca86421546781230b89a7123465099e150c482ea25d0d94842ed0a862417512e86ca421654782310b8a975612430b2a3c11885c54bab10a185951e0c842e2a5d58d0842ca8f064217152eac86421 [(268, .layer 0x210542065c2e163231893688 0x32a4bc09905c3d49a10b2848769543120ba7984365210843b4aa18905d3cc21b290861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x1951e2a4c482de2a4d1584830eca95264216f530ac6842187654a93210b7a985634120c3b2a5499085bd4c2b1a108451a4bae059893688),
(164, .endScan 0x43b2a5491885bd4c2b10a185d9522a484c2de2a48558d030eca95246216f530ac4268176458a92130b78a92156430c3b2a5491885bd4c2b10a186dd80d19161893688),
(162, .endScan 0x10ea8d5242616f35024ac68187546a92130b79a81256430c3b2a5491885bd4c2b0921875784a28c61893688),
(161, .endScan 0x12ca94f0264170f526842ca18769a543120ba7984365210cc3b52a18905d3cc21b29086dda01a1159893688),
(146, .endScan 0x43b54aa18905d3cc21b290865c2e11d189893688),
(145, .endScan 0x4b2a53c09905c3d49a10b286602ed63a09893688),
(137, .endScan 0x28d660631a9893688),
(131, .endScan 0x20d85ba3149893688)]),
(168, .layer 0x2514e1a6a0b893688 0x3b2a4c19085bd4c2b1a1085d95260c842dea6158d0482eca93064216f530ac68421 [(131, .endScan 0x2ea31d0314c893688)]),
(164, .layer 0x5631d65384893688 0xeca93046216f530ac428613b2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x3b2a54c11885bd4c2b10a1840da9ba3a0c893688),
(137, .endScan 0x2dc0c98314a8b3688)]),
(162, .layer 0x3562cc40a74893688 0x7546982130b79a81256340bb2a4c11885bd4c2b091a05d51a6084c2de6a049590c2eca93046216f530ac24861 []),
(161, .layer 0x25c2e22c233893688 0x1da2550c482e9e610d948430ed2a8624174f3086ca421 [(140, .endScan 0x25c2e16118b893688),
(138, .endScan 0x5c2993560a8b3688)]),
(146, .layer 0x25c2e223a31893688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(145, .layer 0x20d85374741893688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x25c2e163231893688 0xeca93026416f5306842ca1 []),
(138, .layer 0x5c29932ac18b3688 0x0 []),
(137, .layer 0x2dc119306298b3688 0x0 []),
(131, .layer 0x20d85374629893688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_321_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [321]) t_c1104_d1029_578_321 = true := by
  simp only [t_c1104_d1029_578_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_296 : Tree := .layer 0x0 0x768543120ba79843652108786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4399085c54bab1a10859521cc842e2a5d58d0482ca90e64217152eac68421 [(259, .layer 0xc104c2074a0e82eb01693688 0x6549873120b87a9345612088769543120ba7984365210995261cc842e1ea558d04828796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(164, .endScan 0x2995261cc842e1ea558d04834ca930e642170f52ac68241a6549873210b87a95634120d32a4c399085c3d4ab1a09070a75130961693688),
(161, .endScan 0x25952a1cc482e1ea4d158482d2a950e624170f5268ac2416987a543120ba7894365210cc3b52a18905d3cc21b29087414e12ea21693688),
(146, .endScan 0xa6879543120ba7894365210d343caa18905d3c4a1b29086e13116e121693688),
(145, .endScan 0x9654a873120b87a93456120b4aa54398905c3d49a2b09074a0e82ea21693688),
(140, .endScan 0x41acd75809693688),
(137, .endScan 0x30b0e12ea21693688)]),
(164, .layer 0x2ca30c7282c68b688 0xeca93046216f530ac428616547982310b78a95621340bb2a4c11885bd4c2b109a04eca93046216f530ac42861 [(145, .endScan 0x52a33cc11885bc4d2b10a1874175070b0c693688)]),
(162, .layer 0x5166c72b0468b688 0x6547982310b78a95612340bb2a4c11885bd4c2b091a05519e608c42de26958490c2eca93046216f530ac24861 []),
(161, .layer 0x20985b8eb0268b688 0x6547891320b78a93412560b2a3c489905bc549a10ab05a1e550c482e9e250d948430ed2a8624174f3086ca421 []),
(146, .layer 0x697096e841693688 0x259e150c482e9e250d948432cf0a8624174f1286ca421 []),
(145, .layer 0x30a2694eb01693688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x2cc2616cc09693688 0xeca93026416f5306842ca1 []),
(138, .layer 0x697096e301693688 0x0 []),
(137, .layer 0x3082e86eb01693688 0x0 []),
(131, .layer 0x34a0e82eb01693688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_296_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [296]) t_c1104_d1029_578_296 = true := by
  simp only [t_c1104_d1029_578_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_292 : Tree := .layer 0x0 0xed0a8624174f3086ca4211e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e46217152eac4286132a4391885c54bab109a04ca90e46217152eac42861 [(273, .layer 0xc1048206e03486dcc448b688 0x322cc390985c3d490ab2185da2550c482e9e250d948430ed2a8624174f3086ca42132a4c391885c3d4ab10a1861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e46217152eac42861 [(161, .endScan 0x35d25d417122da212c8b50e426170f5242ac8619768a543120ba7894365210cc3b52a18905d3cc21b290840d7494ea1c48b688),
(138, .endScan 0x2e03486e62c48b688),
(137, .endScan 0x3414686ea1c48b688),
(131, .endScan 0x2e905188cec48b688)]),
(265, .layer 0xc1048207414686eb0348b688 0x32a4c390985c3d490ab1a048769543120ba7984365210995261c8c42e1ea55884d030f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x1521da6848c2de62848d15832ca950e426170f5242ac6818769a543120ba7984365210cc3b52a18905d3cc21b290875106a66a2348b688),
(146, .endScan 0x43b54aa18905d3cc21b29087414697580b48b688),
(145, .endScan 0x876549a1320b7a983412650c3b2a4d09905bd4c1a10b287414686ea2348b688),
(138, .endScan 0x3510697580b48b688),
(131, .endScan 0x3096606ea2348b688)]),
(162, .layer 0x4ba9c033ac4a3688 0x6547982310b78a95612340bb2a4c11885bd4c2b091a05951e608c42de2a558490c2eca93046216f530ac24861 []),
(161, .layer 0xd35b0eb0348b688 0x32a3c489185bc54909a2b05da2550c482e9e610d948430ed2a8624174f3086ca421 [(138, .endScan 0x35106b3580b48b688)]),
(146, .layer 0x2e03496e8c148b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(145, .layer 0x2e03486dcc448b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x28d44c708ec48b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6b3096e8c148b688 0x0 []),
(137, .layer 0x3414686eb0348b688 0x0 []),
(131, .layer 0x2e93006dc1c48b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_292_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [292]) t_c1104_d1029_578_292 = true := by
  simp only [t_c1104_d1029_578_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_290 : Tree := .layer 0x0 0x768543120ba79843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421546872130b89a71256340b2a4391885c54bab091a0551a1c84c2e269c49590c2ca90e46217152eac24861 [(161, .layer 0x673506dd0288b688 0x5476891230b798a12345609da2550c482e9e610d948430ed2a8624174f3086ca421 [(140, .endScan 0x6635366225893688)]),
(146, .layer 0x2e01696e8c188b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(145, .layer 0x4b95075cc488b688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x6635365c44893688 0xeca93026416f5306842ca1 []),
(138, .layer 0x4d561752c18a3688 0x0 []),
(137, .layer 0x672e06dd01893688 0x0 []),
(131, .layer 0x4c2e346729893688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_290_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [290]) t_c1104_d1029_578_290 = true := by
  simp only [t_c1104_d1029_578_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_289 : Tree := .layer 0x0 0x768543120ba7984365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642119e150c482ea25d0d94842ed0a862417512e86ca421 [(268, .layer 0x21058206dda01a4229693688 0x32a4bc09905c3d49a10ab04ed12a8624174f1286ca4218769543120ba7984365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x4b2a53c09905c3d49a10ab06e026d2d809693688),
(137, .endScan 0x2dd84980361693688),
(131, .endScan 0x2cda01ad809693688)]),
(266, .layer 0xa10582046b661a4ac148b688 0x128acf024617134e2468ac19456781230b89a71234560b2a4bc09905c3d49a092b04ed12a8624174f1286ca4218769543120ba7984365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x4b2a53c09905c3d49a092b068d84b35809693688)]),
(146, .layer 0x2e026ba58c148b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(145, .layer 0x28d84335b01693688 0x1d952244c82dea60d049942eca91226416f5306842ca1 []),
(140, .layer 0x2dda01a4229693688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6b661a4ac148b688 0x0 []),
(137, .layer 0x5d1616117388b688 0x0 []),
(131, .layer 0x2cda0235b01693688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_289_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [289]) t_c1104_d1029_578_289 = true := by
  simp only [t_c1104_d1029_578_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_274 : Tree := .layer 0x0 0x433aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421867543120ba8974365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1908619d50c482ea25d0d948430cea862417512e86ca421 [(131, .layer 0x2e906b8541c28b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_274_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [274]) t_c1104_d1029_578_274 = true := by
  simp only [t_c1104_d1029_578_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_273 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085951e04c82e2a5cd049942ca8f026417152e6842ca1 [(140, .layer 0x2602ed64741293688 0xeca93026416f5306842ca1 []),
(138, .layer 0x20d85974741293688 0x0 []),
(137, .layer 0x28d84335ac4293688 0x0 []),
(131, .layer 0x4da51710ec293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_273_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [273]) t_c1104_d1029_578_273 = true := by
  simp only [t_c1104_d1029_578_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_268 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e26417152e6842ca1 [(138, .layer 0x26a1616e0cc2a3688 0x0 []),
(137, .layer 0x5d2e940674293688 0x0 []),
(131, .layer 0x20d85ba4629293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_268_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [268]) t_c1104_d1029_578_268 = true := by
  simp only [t_c1104_d1029_578_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x6a1692cc432ab688 0x0 []),
(131, .layer 0x26b16028c5c2ab688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_266_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [266]) t_c1104_d1029_578_266 = true := by
  simp only [t_c1104_d1029_578_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_265 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28d84335ac1893688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_265_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [265]) t_c1104_d1029_578_265 = true := by
  simp only [t_c1104_d1029_578_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_259_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [578]) ++ [259]) t_c1104_d1029_578_259 = true := by
  simp only [t_c1104_d1029_578_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_578 : Tree := .layer 0x0 0xcea862417512e86ca421067543120ba897436521099d50c842ea25d950c842cea864217512eca864212a3b11885cd43b2891a0551d88c42e6a1d94490c2a8ec46217350eca2486154762310b9a876512430aa3b11885cd43b2892185519cc842e6a1d58d0482a8ce64217350eac86241 [(521, t_c1104_d1029_578_521), (321, t_c1104_d1029_578_321), (296, t_c1104_d1029_578_296), (292, t_c1104_d1029_578_292), (290, t_c1104_d1029_578_290), (289, t_c1104_d1029_578_289), (274, t_c1104_d1029_578_274), (273, t_c1104_d1029_578_273), (268, t_c1104_d1029_578_268), (266, t_c1104_d1029_578_266), (265, t_c1104_d1029_578_265), (259, t_c1104_d1029_578_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_578_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [578]) t_c1104_d1029_578 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_578_521_ok, t_c1104_d1029_578_321_ok, t_c1104_d1029_578_296_ok, t_c1104_d1029_578_292_ok, t_c1104_d1029_578_290_ok, t_c1104_d1029_578_289_ok, t_c1104_d1029_578_274_ok, t_c1104_d1029_578_273_ok, t_c1104_d1029_578_268_ok, t_c1104_d1029_578_266_ok, t_c1104_d1029_578_265_ok, t_c1104_d1029_578_259_ok, Bool.and_self]

private def t_c1104_d1029_577_524 : Tree := .layer 0x0 0x21159c48c2e6a1c84d194308ace24617350e4268ca1548671320b98a734216509da150c482ea25d0d94842ed0a862417512e86ca42121159c48c2e6a1c84d1942a90ce26417314e6842ca1768543120ba8974365210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(290, .layer 0x410542070b50d4b98488b688 0x9845671230b9a872134650cc22b389185cd43909a328615259c4c82e5ea0d0859428769543120ba7984365210c3b4aa18905d3cc21b2908512eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc22b389185cd43909a3284eca93046217152eac24861 [(273, .endScan 0x6a3598b16288b6885c2e13162c5116d109854a671320b97a83421650cc3b52a18905d3cc21b2908661da950c482e9e610d9484370b84c6871445b442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1058206e17098ba2288b688),
(161, .endScan 0x130a94ce264172f506842ca19876a543120ba7984365210cc3b52a18905d3cc21b290870b50d4cc1c88b688),
(145, .endScan 0x43b54aa18905d3cc21b290845c16d4d62488b688)]),
(289, .layer 0x4104c2070750d61b8488b688 0x215259c4c82e5ea0d0859428769543120ba7984365210c3b4aa18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c2a4b389905cc539a10b2861da550c482ea25d0d948430ed2a862417512e86ca421 [(145, .endScan 0x43b54aa18905d3cc21b290840d56d29a2388b688),
(137, .endScan 0x351a888ea1c88b688),
(131, .endScan 0x25da80b1a2388b688)]),
(273, .layer 0x410582045c16d29ac488b688 0x225159c48c2e69e084d19428549671320b97a83421650c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ed30a862417512e86ca421 [(137, .endScan 0x5c16d29a1c88b688)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_524_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [524]) t_c1104_d1029_577_524 = true := by
  simp only [t_c1104_d1029_577_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_522 : Tree := .layer 0x0 0x548671320b98a734126509da150c482ea25d0d94842ed0a862417512e86ca4212a43389185cc53891a3284a90ce26417314e6824ca1768543120ba8974365210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(292, .layer 0x410582074146d2b94228b688 0x42a4b389905cbd41a0932850ed2a8624174f3086ca4218769543120ba7984365210a15259c48c2e5ea048d194312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217654982310b8a9756214309da2550c482ea25d0d94842eca93046217152eac42861 [(265, .endScan 0x2952259c4c82e629cd0499434a912ce26417314e6824ca1a5489671320b98a73412650cc3b52a18905d3cc21b2908661da950c482e9e610d94843a8836b288d145b441d952a608c42e1ea55884d03314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582075106d2d81a28b688),
(161, .endScan 0x130a94ce264172f506824ca19876a543120ba7984365210cc3b52a18905d3cc21b290875106d6581a28b688),
(145, .endScan 0x43b54aa18905d3cc21b290845da88b562428b688),
(137, .endScan 0x35106d2d81a28b688),
(131, .endScan 0x359a00ab1a528b688)]),
(289, .layer 0x410582046b16174b0328b688 0x215259c4c82e5ea0d0499428769543120ba7984365210c3b4aa18905d3cc21b2908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c2a4b389905cc539a0932861da550c482ea25d0d948430ed2a862417512e86ca421 [(145, .endScan 0x43b54aa18905d3cc21b290846956135a2328b688),
(137, .endScan 0x6b16174a2328b688),
(131, .endScan 0x26a16970a2328b688)]),
(273, .layer 0xa10582045da5116ac428b688 0x8549671320b97a83412650c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ed30a862417512e86ca421 [(137, .endScan 0x5da5116a1c28b688),
(131, .endScan 0x357a51101ac28b688)]),
(265, .layer 0x410582046956135b0328b688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x26156835a2328b688)]),
(259, .layer 0xc105420759ac01563428b688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_522_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [522]) t_c1104_d1029_577_522 = true := by
  simp only [t_c1104_d1029_577_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_296 : Tree := .layer 0x0 0xed0a8624174f3086ca421768543120ba79843652108786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4399085c54bab1a10859521cc842e2a5d58d0482ca90e64217152eac68421 [(259, .layer 0x4108c2044166c8dd4468b688 0x6549873120b87a93456120b2a4c398905c3d49a2b09050ed2a8624174f3086ca4218769543120ba7984365210995261cc842e1ea558d0482ca930e642170f52ac682418796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2995261cc842e1ea558d04834ca930e642170f52ac68241a6549873210b87a95634120d32a4c399085c3d4ab1a0904412ec8dc2c68b688),
(145, .endScan 0xa6879543120ba7894365210d343caa18905d3c4a1b290844166c8dc2c68b688),
(137, .endScan 0x240aed48c2c68b688)]),
(164, .layer 0xb3686eb0268b688 0xeca93046216f530ac428616547982310b78a95621340bb2a4c11885bd4c2b109a05951e608c42de2a558850c2eca93046216f530ac42861 []),
(162, .layer 0x5d60876b0268b688 0x6547982310b78a95612340bb2a4c11885bd4c2b091a05951e608c42de2a558490c2eca93046216f530ac24861 []),
(161, .layer 0xaa6d4cd4468b688 0x6547891320b78a93412560b2a3c489905bc549a10ab061da550c482e9e610d948430ed2a8624174f3086ca421 []),
(145, .layer 0x3082ec8dac488b688 0x259e150c482e9e250d948432cf0a8624174f1286ca421 []),
(140, .layer 0x2517640ea2468b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6970aa6b0168b688 0x0 []),
(137, .layer 0xaa6d0dd4468b688 0x0 []),
(131, .layer 0x30aa6c0da1c88b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_296_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [296]) t_c1104_d1029_577_296 = true := by
  simp only [t_c1104_d1029_577_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_292 : Tree := .layer 0x0 0x1da150c482e9e610d94842ed0a8624174f3086ca4211e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e46217152eac42861645872130b8a972156340b2a4391885c54bab109a059e150c482ea25d0d94842ca90e46217152eac42861 [(162, .layer 0x28d84b8b94448b688 0x6547982310b78a95612340bb2a4c11885bd4c2b091a05951e608c42de2a558490c2eca93046216f530ac24861 []),
(161, .layer 0x35106d61b0348b688 0x3b22c489185bd4c109a2b061da550c482e9e610d948430ed2a8624174f3086ca421 [(138, .endScan 0x35106d6580b48b688)]),
(145, .layer 0x5da88b1ac488b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(140, .layer 0x30746b0cb8448b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x34146d2b94148b688 0x0 []),
(137, .layer 0x4da8b31b0348b688 0x0 []),
(131, .layer 0x25d30c29a1c48b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_292_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [292]) t_c1104_d1029_577_292 = true := by
  simp only [t_c1104_d1029_577_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_290 : Tree := .layer 0x0 0xed0a8624174f3086ca421768543120ba79843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642132a4391885c54bab091a059e150c482ea25d0d94842ca90e46217152eac24861 [(265, .layer 0xa10582045da5131b0348b688 0x6549872130b87a9125634090ed2a8624174f3086ca4218769543120ba7984365210a1e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2995261c8c42e1ea55848d034ca930e462170f52ac24681a6549872310b87a95612340d32a4c391885c3d4ab091a045dac131a2348b688),
(145, .endScan 0x876a9543120ba7984365210c3b54aa18905d3cc21b290845da5131a2348b688),
(140, .endScan 0x43b2a5489905bd4c1a10b286e15018e96388b688),
(131, .endScan 0x25d85831a2348b688)]),
(161, .layer 0x30b60da1b0348b688 0x6547891230b78a91234560bb22c489185bd4c109a2b061da550c482e9e610d948430ed2a8624174f3086ca421 []),
(145, .layer 0x5da5131ac448b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(140, .layer 0x30b50d4b98488b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x351a892b98148b688 0x0 []),
(137, .layer 0x5da5131b0348b688 0x0 []),
(131, .layer 0x25d85831a1c48b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_290_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [290]) t_c1104_d1029_577_290 = true := by
  simp only [t_c1104_d1029_577_290, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_289 : Tree := .layer 0x0 0xed0a8624174f3086ca421768543120ba7984365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421322bc09185c54b909a2b05da150c482ea25d0d94842ed0a862417512e86ca421 [(266, .layer 0x410582046b16174b0168b688 0x6549781320b87a93412560b2a4bc09905c3d49a092b05da2550c482e9e250d948430ed2a8624174f3086ca4218769543120ba7984365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(131, .endScan 0x26a16970a2168b688)]),
(145, .layer 0x695613534468b688 0x1da6150c482e9e610d94842ed30a8624174f3086ca421 []),
(140, .layer 0x30750d61b8488b688 0xeca93026416f5306842ca1 []),
(138, .layer 0x6b16174b0168b688 0x0 []),
(137, .layer 0x6b1617434468b688 0x0 []),
(131, .layer 0x26a1697034468b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_289_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [289]) t_c1104_d1029_577_289 = true := by
  simp only [t_c1104_d1029_577_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_273 : Tree := .layer 0x0 0x433aa18905d44ba1b2908619d50c482ea25d0d948430cea862417512e86ca421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a1908619d50c482ea25d0d948430cea862417512e86ca421 [(131, .layer 0x2e816b302c588b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_273_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [273]) t_c1104_d1029_577_273 = true := by
  simp only [t_c1104_d1029_577_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_268 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e26417152e6842ca1 [(138, .layer 0x30750d64b8188b688 0x0 []),
(137, .layer 0x28d50c219ab88b688 0x0 []),
(131, .layer 0x25635c88a3488b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_268_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [268]) t_c1104_d1029_577_268 = true := by
  simp only [t_c1104_d1029_577_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x6956135b0328b688 0x0 []),
(131, .layer 0x359ac01563428b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_266_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [266]) t_c1104_d1029_577_266 = true := by
  simp only [t_c1104_d1029_577_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_265 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x24d9514634468b688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_265_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [265]) t_c1104_d1029_577_265 = true := by
  simp only [t_c1104_d1029_577_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_259_ok : valid 2 ((((base ++ [1104]) ++ [1029]) ++ [577]) ++ [259]) t_c1104_d1029_577_259 = true := by
  simp only [t_c1104_d1029_577_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_577 : Tree := .layer 0x0 0x19d50c482ea25d0d94842cea862417512e86ca421067543120ba8974365210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642119d50c482ea61d0d94842cea862417530e86ca42154672310b9a875612430aa3391885cd43ab10a185519cc842e6a1d58d0842a8ce64217350eac86421 [(524, t_c1104_d1029_577_524), (522, t_c1104_d1029_577_522), (296, t_c1104_d1029_577_296), (292, t_c1104_d1029_577_292), (290, t_c1104_d1029_577_290), (289, t_c1104_d1029_577_289), (273, t_c1104_d1029_577_273), (268, t_c1104_d1029_577_268), (266, t_c1104_d1029_577_266), (265, t_c1104_d1029_577_265), (259, t_c1104_d1029_577_259)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_577_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [577]) t_c1104_d1029_577 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_577_524_ok, t_c1104_d1029_577_522_ok, t_c1104_d1029_577_296_ok, t_c1104_d1029_577_292_ok, t_c1104_d1029_577_290_ok, t_c1104_d1029_577_289_ok, t_c1104_d1029_577_273_ok, t_c1104_d1029_577_268_ok, t_c1104_d1029_577_266_ok, t_c1104_d1029_577_265_ok, t_c1104_d1029_577_259_ok, Bool.and_self]

private def t_c1104_d1029_552 : Tree := .layer 0x0 0x1d950c482ea61d0d94842eca862417530e86ca42176543120ba9874365210bb2a18905d4c3a1b29085d950c482ea61d0d94842eca862417530e86ca4210cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca864212a3b19085cd43ab1a108551d8c842e6a1d58d0482a8ec64217350eac68421 [(515, .layer 0x0 0x2151d8c842e6a1d58d04830a8ec64217350eac68241854763210b9a875634120c3b2a18905d4c3a1b290861d950c482ea61d0d948430eca862417530e86ca421854763210b9a875634120c2a3b19085cd43ab1a0906151d8c842e6a1d58d0482ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 []),
(292, .layer 0x0 0x3c32a18905d4bc21b29085e1950c482ea5e10d94842f0ca86241752f086ca4211e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842ca90e46217152eac42861546872310b89a75621340b2a4391885c54bab109a0551a1c8c42e269d58850c2ca90e46217152eac42861 [(162, .layer 0x2c18d1b03544e3688 0x7546982310b79a85612340bb2a4c11885bd4c2b091a05d51a608c42de6a158490c2eca93046216f530ac24861 []),
(161, .layer 0x34a30b0ea144cb688 0x7546891320b79a83412560bc4b2a18905d4bc21b290861e5950c482ea5e10d948430f2ca86241752f086ca421 []),
(140, .layer 0x51a6a758144cb688 0x12f0ca86241752f086ca421 []),
(138, .layer 0x34a309758114cb688 0x0 []),
(137, .layer 0x30b3414ea144cb688 0x0 []),
(131, .layer 0x34a3094eb024cb688 0x0 [])]),
(290, .layer 0x0 0x3c32a18905d4bc21b29085e1950c482ea5e10d94842f0ca86241752f086ca421786543120ba97843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421546872310b89a75612340b2a4391885c54bab091a0551a1c8c42e269d58490c2ca90e46217152eac24861 [(161, .layer 0x2ca3113614c4d3688 0x7896543120ba9784365210c3cb2a18905d4bc21b290861e5950c482ea5e10d948430f2ca86241752f086ca421 []),
(138, .layer 0x30b069753014d3688 0x0 []),
(137, .layer 0x30b0686eb014d3688 0x0 []),
(131, .layer 0x4b0e1aeb014d3688 0x0 [])]),
(289, .layer 0x0 0x786543120ba9784365210bc32a18905d4bc21b29085e1950c482ea5e10d94842f0ca86241752f086ca421786543120ba9784365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543120ba9874365210bc32a18905d4c3a1b29085e1950c482ea61d0d94842f0ca862417530e86ca421 [(137, .layer 0x535ba1d444cb688 0x0 []),
(131, .layer 0x24435b81d444cb688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_552_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [552]) t_c1104_d1029_552 = true := by
  simp only [t_c1104_d1029_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_548 : Tree := .layer 0x0 0x67543120ba8974365210b3aa18905d44ba1b290859d50c482ea25d0d9484233aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842a8ec46217350eac4286145762130b9a872156340aa3b11885cd43ab109a059d50c482ea61d0d94842a8ec46217350eac42861 [(290, .layer 0x0 0x1da150c482e9e610d94842ed0a8624174f3086ca421768543120ba79843652109e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421546872310b89a75612340b2a4391885c54bab091a059521c8c42e2a5d58490c2ca90e46217152eac24861 [(161, .layer 0x2c166c08d5388b688 0x5476891230b798a1234560bb44aa18905d3cc21b290861da550c482e9e610d948430ed2a8624174f3086ca421 []),
(140, .layer 0x6b32a033318ab688 0xed30a8624174f3086ca421 []),
(138, .layer 0x2cc35a332118a3688 0x0 []),
(137, .layer 0x6a34a427318ab688 0x0 []),
(131, .layer 0x4a0eb8674a8a3688 0x0 [])]),
(289, .layer 0x0 0x1da150c482e9e610d94842ed0a8624174f3086ca421768543120ba7984365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca8642133c2a18905d44ba1b29085da150c482ea25d0d94842ed0a862417512e86ca421 [(266, .layer 0xa1058206cd8513581168b688 0x128acf024617134e2468ac16549781320b87a93412560bb44aa18905d3c4a1b290861da550c482e9e610d948430ed2a8624174f3086ca4218769543120ba7984365210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 []),
(140, .layer 0x30b44076ad488b688 0xed30a8624174f3086ca421 []),
(138, .layer 0x2cd8513581168b688 0x0 []),
(137, .layer 0x28da5831a1468b688 0x0 []),
(131, .layer 0x2cd85131b0268b688 0x0 [])]),
(268, .layer 0x0 0x219d50c482ea25d0d948430cea862417512e86ca421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430cea862417512e86ca421 [(131, .layer 0x30b4407695a88b688 0x0 [])]),
(266, .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(137, .layer 0x2cc35c2581328b688 0x0 []),
(131, .layer 0x25c34c2ca1a28b688 0x0 [])]),
(265, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28da5831b0268b688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_548_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [548]) t_c1104_d1029_548 = true := by
  simp only [t_c1104_d1029_548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_546 : Tree := .layer 0x0 0x67543120ba8974365210b3aa18905d44ba1b290859d50c482ea25d0d94842cea862417512e86ca42133aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca864212a3b11885cd43ab091a0551d88c42e6a1d58490c2a8ec46217350eac24861 [(521, .layer 0x0 0x2151d88c42e6a1d5848d030a8ec46217350eac24681768543120ba8974365210bb42a18905d44ba1b29085da150c482ea25d0d94842ed0a862417512e86ca421854762310b9a875612340bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 []),
(289, .layer 0x0 0x3b42a18905d3cc21b29085da150c482e9e610d94842ed0a8624174f3086ca421768543120ba7984365210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421678543120ba8974365210bb42a18905d44ba1b29085da150c482ea25d0d94842ed0a862417512e86ca421 [(138, .layer 0x2e034b35301693688 0x0 []),
(137, .layer 0x2e031935b01693688 0x0 []),
(131, .layer 0x2cc26385b01693688 0x0 [])]),
(266, .layer 0x0 0x10cea862417512e86ca421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x2e906b40c5c293688 0x0 [])]),
(265, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28d063a5b01693688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_546_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [546]) t_c1104_d1029_546 = true := by
  simp only [t_c1104_d1029_546, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_545 : Tree := .layer 0x0 0xcea862417512e86ca42167543120ba8974365210b3aa18905d44ba1b290859d50c482ea25d0d94842cea862417512e86ca42167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543120ba9874365210b3aa18905d4c3a1b290859d50c482ea61d0d94842cea862417530e86ca421 [(265, .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28954d0628578b688 0x0 [])]),
(259, .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_545_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [545]) t_c1104_d1029_545 = true := by
  simp only [t_c1104_d1029_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029_515 : Tree := .layer 0x0 0x33aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_515_ok : valid 3 (((base ++ [1104]) ++ [1029]) ++ [515]) t_c1104_d1029_515 = true := by
  simp only [t_c1104_d1029_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d1029 : Tree := .layer 0x0 0x32a18905d4c3a1b29085950c482ea61d0d94842ca862417530e86ca4216543120ba9874365210b2a18905d4c3a1b29085950c482ea61d0d948420ca862417530e86ca4210 [(584, t_c1104_d1029_584), (580, t_c1104_d1029_580), (578, t_c1104_d1029_578), (577, t_c1104_d1029_577), (552, t_c1104_d1029_552), (548, t_c1104_d1029_548), (546, t_c1104_d1029_546), (545, t_c1104_d1029_545), (515, t_c1104_d1029_515)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d1029_ok : valid 4 ((base ++ [1104]) ++ [1029]) t_c1104_d1029 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d1029_584_ok, t_c1104_d1029_580_ok, t_c1104_d1029_578_ok, t_c1104_d1029_577_ok, t_c1104_d1029_552_ok, t_c1104_d1029_548_ok, t_c1104_d1029_546_ok, t_c1104_d1029_545_ok, t_c1104_d1029_515_ok, Bool.and_self]

private def t_c1104_d584_324 : Tree := .layer 0x0 0x1d914c842e6a1d94d0842ec8a64217350eca6842176453210b9a87653421080ec8a64217350eca684210a8ec46217152eca4286176453210b9a876534210bb2299085cd43b29a108551d88c42e2a5d94850c2a8ec46217152eca4286154762310b8a976521430aa3b11885c54bb290a185d914c842e6a1d94d0842a8ce64217152eac86421 [(194, .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(193, .layer 0x0 0x876453210b9a876534210c3b2299085cd43b29a1085951e04c82dea610c49942ca8f026416f5308642ca1654782310b7a985612430b2a3c11885bd4c2b10a1861d914c842e6a1d94d0842ca8f064216f530ac86421 []),
(176, .layer 0x0 0xca90e64216f530ac86241654873210b7a985643210b2a4399085bd4c2b2190859521cc842dea61590c482ca90e64216f530ac86421 []),
(164, .layer 0x0 0xca90e46216f530ac42861876453210b9a876534210c3b2299085cd43b29a10859521c8c42dea6158850c2ca90e46216f530ac42861 []),
(162, .layer 0x0 0xca90e46216f530ac24861876453210b9a876534210c3b2299085cd43b29a10859521c8c42dea6158490c2ca90e46216f530ac24861 []),
(161, .layer 0x0 0x876453210b9a876534210c3b2299085cd43b29a1085951e04c82dea610c49582ca8f026416f5308642ac1 []),
(148, .layer 0x0 0x32a4389905bd4c2190b2859521c4c82dea610c85942ca90e26416f5308642ca1 []),
(146, .layer 0x0 0x32a4389905bd4c218932859521c4c82dea610c49942f0c8a64217350eca68421 []),
(145, .layer 0x0 0x1e1914c842e6a1d94d0842f0c8a64217350eca68421 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_324_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [324]) t_c1104_d584_324 = true := by
  simp only [t_c1104_d584_324, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_321 : Tree := .layer 0x0 0x1d914c842e6a1d94d0842ec8a64217350eca68421076453210b9a87653421099d50c842ea5e1950c842ec8a64217350eca6842154671320b8a974321650aa3391885c54bab10a185d914c842e6a1d94d0842a8ce64217152eac86421 [(176, .layer 0x0 0x32a4399085bd4c2b2190859521cc842dea61590c842ca90e64216f530ac86421 []),
(164, .layer 0x0 0xca90e46216f530ac42861876453210b9a876534210c3b2299085cd43b29a10859521c8c42dea6158850c2ca90e46216f530ac42861 []),
(161, .layer 0x0 0x21d914c842e6a1d94d0842ca8f026416f5308642ac1 []),
(148, .layer 0x0 0x32a4389905bd4c2190b2859521c4c82dea610c85942ca90e26416f5308642ca1 []),
(145, .layer 0x0 0xf0c8a64217350eca68421 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_321_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [321]) t_c1104_d584_321 = true := by
  simp only [t_c1104_d584_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_304 : Tree := .layer 0x0 0x75643120ba8974365210bab218905d44ba1b29085d590c482ea25d0d94842eac862417512e86ca4210cea86421752f0ca8642167543210ba9786543210aa3b19085c54bab21908551d8c842e2a5d590c842a8ec64217152eac86421 [(168, .layer 0x0 0x433a299085cd3c329a108619d14c842e69e194d08430ce8a6421734f0ca68421 []),
(164, .layer 0x0 0xca90e46216f530ac42861654872310b7a985621340b2a4391885bd4c2b109a059521c8c42dea6158850c2ca90e46216f530ac42861 []),
(161, .layer 0x0 0x1e1590c482ea25d0d94842f0ac862417512e86ca421 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_304_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [304]) t_c1104_d584_304 = true := by
  simp only [t_c1104_d584_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_292 : Tree := .layer 0x0 0x1d914c842e6a1d94d0842ec8a64217350eca6842176453210b9a876534210819d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842a8ec46217152eac4286176453210b9a876534210bb2299085cd43b29a108551d88c42e2a5d58850c2a8ec46217152eac42861 [(162, .layer 0x0 0x10cea86421752f0ca86241867543210ba9786543120c33aa19085d4bc32a1890619d50c842ea5e1950c4830cea86421752f0ca86241 []),
(161, .layer 0x0 0x876453210b9a876534210c3b2299085cd43b29a1085951e04c82dea610c49582ca8f026416f5308642ac1 []),
(148, .layer 0x0 0x32a4389905bd4c2190b2859521c4c82dea610c85942ca90e26416f5308642ca1 []),
(146, .layer 0x0 0x32a4389905bd4c218932859521c4c82dea610c49942f0c8a64217350eca68421 []),
(145, .layer 0x0 0x1e1914c842e6a1d94d0842f0c8a64217350eca68421 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_292_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [292]) t_c1104_d584_292 = true := by
  simp only [t_c1104_d584_292, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_289 : Tree := .layer 0x0 0x3b2299085cd43b29a1085d914c842e6a1d94d084233aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19085d914c842e6a1d94d0842a8ce26417152e8642ac1 [(148, .layer 0x0 0x32a4389905bd4c2190b2859521c4c82dea610c85942ca90e26416f5308642ca1 []),
(145, .layer 0x0 0xf0c8a64217350eca68421 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_289_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [289]) t_c1104_d584_289 = true := by
  simp only [t_c1104_d584_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_276 : Tree := .layer 0x0 0x54761320b87a94321650b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210aa3b09905c54ba190b28551d84c82e2a5d0c85942a8ec26417152e8642ca1 [(145, .layer 0x0 0x19e114c842e69e194d0482cf08a6421734f0ca68421 []),
(140, .layer 0x0 0x10ce8a6421734f0ca68421 []),
(138, .layer 0x0 0x10ce8a6421734f0ca68241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_276_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [276]) t_c1104_d584_276 = true := by
  simp only [t_c1104_d584_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_273 : Tree := .layer 0x0 0xce8a6421734f0ca6842167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842ce8a64217350eca68421 [(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_273_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [273]) t_c1104_d584_273 = true := by
  simp only [t_c1104_d584_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584_261 : Tree := .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_261_ok : valid 3 (((base ++ [1104]) ++ [584]) ++ [261]) t_c1104_d584_261 = true := by
  simp only [t_c1104_d584_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d584 : Tree := .layer 0x0 0x6453210b9a876534210b2299085cd43b29a10841914c842e6a1d94d08421914c842e6a1d94d0842c8a64217350eca684216453210b9a876534210b2299085cd43b29a1085914c842e6a1d94d0842c8a64217350eca68421 [(324, t_c1104_d584_324), (321, t_c1104_d584_321), (304, t_c1104_d584_304), (292, t_c1104_d584_292), (289, t_c1104_d584_289), (276, t_c1104_d584_276), (273, t_c1104_d584_273), (261, t_c1104_d584_261)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d584_ok : valid 4 ((base ++ [1104]) ++ [584]) t_c1104_d584 = true := by
  apply layer_ok
  · decide +kernel
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, t_c1104_d584_324_ok, t_c1104_d584_321_ok, t_c1104_d584_304_ok, t_c1104_d584_292_ok, t_c1104_d584_289_ok, t_c1104_d584_276_ok, t_c1104_d584_273_ok, t_c1104_d584_261_ok, Bool.and_self]

private def t_c1104_d580 : Tree := .layer 0x0 0xc8a46217350eca428616452310b9a8765214308c8a46217350eca4286106452310b9a876521430b2291885cd43b290a184ac862417512e86ca42132291885cd43b290a185590c842ea25d950c842c8a46217350eca428616452310b9a876521430b2291885cd43b290a1859148c42e6a1d94850c2c8a46217350eca428616452310b9a876521430b2291885cd43b290a185158c842e6a1d58d08428ac64217350eac86421 [(321, .layer 0x0 0x3b2291885cd43b290a185d9148c42e6a1d94850c23b2291885cd43b290a1841d9148c42e6a1d94850c2ec8a46217350eca4286132ba18905d3cc21b290859d50c842ea5e1950c842cea86421752f0ca8642154671320b8a973412650bb2291885cd43b290a18559d0c482ea25d0d94482ace862417512e86ca42176452310b9a876521430bb2291885cd43b290a185519cc842e2a5d58d0842a8ce64217152eac86421 [(168, .layer 0x0 0xca90e64216f530ac68241654873210b7a985634210b2a4399085bd4c2b1a10859521cc842dea6158d0482ca90e64216f530ac68421 []),
(161, .layer 0x0 0x654781320b7a983412560c3b2291885cd43b290a18595e10c482e9e610d94482caf08624174f3086ca421 []),
(148, .layer 0x0 0x43b2291885cd43b290a185961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []),
(145, .layer 0x0 0x1951e04c82dea60d049942f0c8a46217350eca42861 []),
(138, .layer 0x0 0x10ec8a46217350eca42861 []),
(137, .layer 0x0 0x0 [])]),
(296, .layer 0x0 0x19d148c42e69e194850c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842a8ec64217152eac6824154763210b8a975634210aa3b19085c54bab1a108551d8c842e2a5d58d0482a8ec64217152eac68421 [(162, .layer 0x0 0x10a8ec642170f52ac68241854763210b87a95634120c2a3b19085c3d4ab1a0906151d8c842e1ea558d04830a8ec642170f52ac68241 []),
(161, .layer 0x0 0x574863120b87a93456120aba4318905c3d49a2b10855da10c482e9e250d94482aed08624174f1286ca421 []),
(148, .layer 0x0 0x42b3a18905d3c4a1b29086159d0c482e9e250d948430ace8624174f1286ca421 []),
(146, .layer 0x0 0x42b3a18905d3c4a1b28906159d0c482e9e250d944830ace8624174f1286ca241 []),
(145, .layer 0x0 0x15d218c482e1ea4d158482ae90c624170f5268ac421 []),
(140, .layer 0x0 0x10a8ec624170f5268ac421 []),
(138, .layer 0x0 0x10a8ec624170f5268ac241 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(289, .layer 0x0 0x3b2291885cd43b290a185d9148c42e6a1d94850c23b2291885cd43b290a18433aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642154671320b8a973412560bb2291885cd43b290a18559d0c482ea25d0d94482ace862417512e86ca421 [(148, .layer 0x0 0x43b2291885cd43b290a185961d0c482e9e610d94842cb0e8624174f3086ca421 []),
(146, .layer 0x0 0x32c3a18905d3cc21b28905961d0c482e9e610d94482cb0e8624174f3086ca241 []),
(145, .layer 0x0 0x1951e04c82dea60d049942f0c8a46217350eca42861 []),
(138, .layer 0x0 0x10ec8a46217350eca42861 []),
(137, .layer 0x0 0x0 [])]),
(276, .layer 0x0 0x1d9148c42e6a1d94850c2ec8a46217350eca4286175643120ba8974365210bab218905d44ba1b29085d9148c42e6a1d94850c2eac862417512e86ca42175643120ba8974365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bb2291885cd43b290a185d590c482ea25d0d94842eac862417512e86ca421 []),
(274, .layer 0x0 0x1d590c482ea25d0d9448275643120ba8974365120bab218905d44ba1b28905d590c482ea25d0d94482eac862417512e86ca24167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210bab218905d44ba1b28905d590c482ea25d0d94482eac862417512e86ca241 [(133, .layer 0x0 0x0 [])]),
(273, .layer 0x0 0xce8a4621734f0ca4286167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19085519c4c82e2a5cd049942ce8a46217350eca42861 [(138, .layer 0x0 0xcf08a4621734f0ca42861 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(266, .layer 0x0 0x76452310b9a876521430bb2291885cd43b290a184cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842ec8a46217350eca42861 [(137, .layer 0x0 0x0 [])]),
(265, .layer 0x0 0x19d148c42e69e194850c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d580_ok : valid 4 ((base ++ [1104]) ++ [580]) t_c1104_d580 = true := by
  simp only [t_c1104_d580, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d577 : Tree := .layer 0x0 0x5643120ba897436521085643120ba8974365210ab219085d44bb2a19085590c842ea25d950c8428ac26417350e6842ca15643120ba9874365210a2b11885cd43ab10a185158c842e6a1d58d08428ac64217350eac86421 [(296, .layer 0x0 0x2a3b18905c3d49a2b1084cae8624174f3086ca4212a3b19085c3d4ab1a10859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210aa3b19085c54bab1a108551d8c842e2a5d58d0842a8ec64217152eac68421 [(161, .layer 0x0 0x2151d8c842e1ea558d08430a8ec642170f52ac68421 []),
(145, .layer 0x0 0x10ace8624174f1286ca421 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(292, .layer 0x0 0x54762130b87a92156340995d0c482e9e610d94482cae8624174f3086ca4212a3b11885c3d4ab10a1859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842a8ec46217152eac4286154762310b8a975621340aa3b11885c54bab109a0551d88c42e2a5d58850c2a8ec46217152eac42861 [(161, .layer 0x0 0x854762310b87a95621430c2a3b11885c3d4ab10a186151d88c42e1ea558850c30a8ec462170f52ac42861 []),
(145, .layer 0x0 0x1961d0c482e9e610d94482cb0e8624174f3086ca421 []),
(138, .layer 0x0 0xca90e26416f5306824ca1 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(289, .layer 0x0 0x65743120ba7984365210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a19085519c4c82e2a5cd085582cae862417512e86ca421 [(145, .layer 0x0 0xcb0e8624174f3086ca421 []),
(140, .layer 0x0 0xca90e26416f5306842ca1 []),
(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])]),
(273, .layer 0x0 0x1d590c482ea25d0d94842eac862417512e86ca42167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842eac862417512e86ca421 [(133, .layer 0x0 0x0 [])]),
(268, .layer 0x0 0x151d84c82e1ea4d085942a8ec264170f526842ca167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842a8ec26417152e6842ca1 [(133, .layer 0x0 0x0 []),
(131, .layer 0x0 0x0 [])]),
(265, .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d577_ok : valid 4 ((base ++ [1104]) ++ [577]) t_c1104_d577 = true := by
  simp only [t_c1104_d577, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d552 : Tree := .layer 0x0 0xc8a64217350eac684216453210b9a875634210b2a18905d4c3a1b29085950c482ea61d0d94842c8a64217350eac684216453210b9a875634210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210b2299085cd43ab1a1085914c842e6a1d58d0842c8a64217350eac68421 [(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d552_ok : valid 4 ((base ++ [1104]) ++ [552]) t_c1104_d552 = true := by
  simp only [t_c1104_d552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d548 : Tree := .layer 0x0 0xc8a46217350eac428616452310b9a8756214308c8a46217350eac428615643120ba8974365210ab218905d44ba1b28905590c482ea25d0d94842c8a46217350eac428616452310b9a875621430ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543120ab219085d44bb2a19085590c842ea25d950c842c8a46217350eac428616452310b9a875621430b2291885cd43ab10a1859148c42e6a1d58850c2c8a46217350eac42861 [(266, .layer 0x0 0x76452310b9a875621430bb2291885cd43ab10a185d590c482ea25d0d94482cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842ec8a46217350eac42861 []),
(265, .layer 0x0 0x19d148c42e69e158850c2cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d548_ok : valid 4 ((base ++ [1104]) ++ [548]) t_c1104_d548 = true := by
  simp only [t_c1104_d548, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d545 : Tree := .layer 0x0 0x2b218905d44ba1b29085590c482ea25d0d94842ac862417512e86ca4215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c482ea61d0d94842ac862417530e86ca421 [(265, .layer 0x0 0xcea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [(133, .layer 0x0 0x0 [])]),
(261, .layer 0x0 0x19d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c482cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca86421 [(131, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d545_ok : valid 4 ((base ++ [1104]) ++ [545]) t_c1104_d545 = true := by
  simp only [t_c1104_d545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1104_d517 : Tree := .layer 0x0 0x2b219085d44bb2a19085590c842ea25d950c482ac864217512eca864215643210ba8976543210ab219085d44bb2a18905590c842ea25d950c842ac864217512eca864215643210ba8976543120ab219085d44bb2a19085590c842ea25d950c842ac864217512eca864215643210ba8976543210ab219085d44bb2a18905590c842ea25d950c842ac864217512eca86421 [(259, .layer 0x0 0x33aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1104_d517_ok : valid 4 ((base ++ [1104]) ++ [517]) t_c1104_d517 = true := by
  simp only [t_c1104_d517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1089_d545 : Tree := .layer 0x0 0x6542310ba98765214309518c482e2a5d0d94842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d950c842c8a64217350eac86421 [(273, .layer 0x0 0xcea86421752f0ca6842167543210ba9786543210b3aa19085d4bc32a190859d50c842ea5e194d0842cea86421752f0ca8642167543210ba9786543210b3aa19085d4bc329a10859d50c842ea5e1950c842cea864217530eca68421 [(137, .layer 0x0 0x0 []),
(133, .layer 0x0 0x0 [])])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1089_d545_ok : valid 4 ((base ++ [1089]) ++ [545]) t_c1089_d545 = true := by
  simp only [t_c1089_d545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t_c1089_d529 : Tree := .layer 0x0 0x32298905cd43a1b29085590c842ea25d94d0842ac864217512eca864215643210ba8976543210ab219085d44bb2a19085590c842ea25d94d0842ac864217512eca864215643210ba8976543210ab219085d44bb29a1085590c842ea25d950c842ac864217530eca68421 [(261, .layer 0x0 0x3ab211885d44bb290a1859d50c842ea5e1950c842cea86421752f0ca8624167543210ba9786543210b3aa19085d4bc32a189059d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca8642167543210ba9786543120b3aa19085d4bc32a190859d50c842ea5e1950c842cea86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t_c1089_d529_ok : valid 4 ((base ++ [1089]) ++ [529]) t_c1089_d529 = true := by
  simp only [t_c1089_d529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1104 :
    ∃ ds w, frontier (base ++ [1104]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d < 1060 ∧ d ≠ 1057) → ∃ t, valid 4 ((base ++ [1104]) ++ [d]) t = true := by
  refine ⟨[1064, 1060, 1057, 1029, 584, 580, 577, 552, 548, 545, 517], 0xa862417530e86ca421543120ba9874365210aa18905d4c3a1b2908550c482ea61d0d94842150c482ea61d0d948420a862417530e86ca421543120ba98743652108, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hcond with ⟨_, _⟩ <;> omega
  · rcases hcond with ⟨_, _⟩ <;> omega
  · rcases hcond with ⟨_, _⟩ <;> omega
  · exact ⟨_, t_c1104_d1029_ok⟩
  · exact ⟨_, t_c1104_d584_ok⟩
  · exact ⟨_, t_c1104_d580_ok⟩
  · exact ⟨_, t_c1104_d577_ok⟩
  · exact ⟨_, t_c1104_d552_ok⟩
  · exact ⟨_, t_c1104_d548_ok⟩
  · exact ⟨_, t_c1104_d545_ok⟩
  · exact ⟨_, t_c1104_d517_ok⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child_1089 :
    ∃ ds w, frontier (base ++ [1089]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d < 1060 ∧ d ≠ 1057) → ∃ t, valid 4 ((base ++ [1089]) ++ [d]) t = true := by
  refine ⟨[545, 529], 0x2a11885d4c3b290a1848a62417350e86ca4212299085cd43ab21908514c842e6a1d590c8428a64217350eca86421453210b9a876543210a298905d4c3a1b2908514c842ea61d590c8428a64217530eac86421, by decide +kernel, ?_⟩
  intro d hd hne hcond
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨_, t_c1089_d545_ok⟩
  · exact ⟨_, t_c1089_d529_ok⟩

private theorem all_children : ∀ c ∈ [1104, 1089],
    ∃ ds w, frontier (base ++ [c]) w = some (0, ds) ∧
      ∀ d ∈ ds, d ≠ 1060 → (d < 1060 ∧ d ≠ 1057) → ∃ t, valid 4 ((base ++ [c]) ++ [d]) t = true := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact child_1104
  · exact child_1089

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x108c42ea61d94850c2862417530e86ca42143120ba9874365210908c42ea61d94850c2 = some (0, [1104, 1089]) :=
  by decide +kernel

private theorem finish : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have hcond' : d < 1060 ∧ d ≠ 1057 := by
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

end E19InsideH2_3

open E19InsideH2_3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := finish
