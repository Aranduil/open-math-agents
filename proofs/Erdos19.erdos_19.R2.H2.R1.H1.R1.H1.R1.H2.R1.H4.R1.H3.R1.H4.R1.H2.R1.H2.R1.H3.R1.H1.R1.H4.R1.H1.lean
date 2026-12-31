import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-! Finite coverage for the normalized prefix with no outside triples.
A rejected child carries an explicit point order and block order that
increase the prefix. An eligible child carries an explicit coloring. -/

namespace E19InsideLow

open private Shape Shape.lo Shape.hi Shape.bound Shape.size Shape.nodup Shape.linear
  Maximal PaintCertificate nextBlocks nextBlocks_mem eligible eligible_true smaller smaller_false
  maximal_prefix clearBit clearBit_zero_iff count12 pop pop_eq ordered_digits digit
  required missing Group verifies paint_of_verifies sameRows badRows readMask rowOrder better
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

open private outsideCount from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1

private def base : List Nat := [3968,2144,2072,2054,1104,1060]

private def allowed : List Nat :=
  ((List.range 584).reverse).filter fun a =>
    128 ≤ a && pop a == 3 && base.all (fun b => clearBit (b &&& a) == 0)

private def smallPool : List Nat := [580, 578, 577, 560, 552, 546, 545, 532, 530, 529, 524, 522, 521, 517, 515, 328, 324, 322, 321, 304, 296, 290, 289, 276, 274, 273, 268, 266, 265, 261, 259, 200, 196, 194, 193, 176, 168, 162, 161, 148, 146, 145, 140, 138, 137, 133, 131]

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
    (hb : 128 ≤ b ∧ b < 584 ∧ pop b = 3)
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
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 584 ∧ pop b = 3)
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
    (ht : ∀ b ∈ tail, 128 ≤ b ∧ b < 584 ∧ pop b = 3)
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
    (h4 : tail.getD 3 0 = 1060) (h5 : tail.getD 4 0 < 584) :
    ∃ ts, [3968,2144] ++ tail = base ++ ts ∧
      ∀ b ∈ ts, 128 ≤ b ∧ b < 584 ∧ pop b = 3 := by
  have hlo := Shape.lo hs
  simp only [List.cons_append, List.nil_append, List.length_cons] at hlo
  have hpop := branch_triples hs hm
  have hin : ∀ a ∈ tail, 128 ≤ a := by
    intro a ha
    by_contra! he
    have hmem : a ∈ tail.filter (fun a => a < 128) :=
      List.mem_filter.mpr ⟨ha, by simp [he]⟩
    have hn : tail.filter (fun a => a < 128) = [] := by
      apply List.length_eq_zero_iff.mp
      simpa only [outsideCount, List.countP_eq_length_filter] using hc
    simp [hn] at hmem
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
  have he : e < 584 := h5
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact (triple_lt (pre := base) hs hm (hpop e (by simp)) (hpop x (by simp [hx])) hx).trans he

private theorem finish
    (first : ∀ a ∈ candidates base, Maximal (base ++ [a]) → a ∈ [580, 578, 577, 532, 530, 529, 522, 521])
    (second : ∀ a ∈ [580, 578, 577, 532, 530, 529, 522, 521],
      ∃ cs w, frontier (base ++ [a]) w = some (0, cs) ∧
        ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [a]) ++ [b]) t = true) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro tail hs hm ⟨⟨hout,h2,h4,h5⟩,hlab⟩
  obtain ⟨ts, heq, ht⟩ := prefix_data hs hm hout h2 h4 h5
  have hs' : Shape (base ++ ts) := heq ▸ hs
  have hm' : Maximal (base ++ ts) := heq ▸ hm
  have hlo := Shape.lo hs'
  have hhi := Shape.hi hs'
  simp only [base, List.length_append, List.length_cons, List.length_nil] at hlo hhi
  rcases ts with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try simp at hlo
  have hb : 522 ≤ b := by
    have hget : ([3968,2144] ++ tail).getD 7 0 = tail.getD 5 0 := rfl
    rw [← hget, heq] at hlab
    exact hlab
  have haq : a ∈ candidates base :=
    candidate_mem hs' hm' rfl (List.Subset.refl _) (ht a (by simp)) (by decide)
  have har := first a haq (maximal_prefix (base ++ [a]) (b :: bs) (by simpa using hm'))
  obtain ⟨cs,w,hf,hc⟩ := second a har
  have e₁ : base ++ a :: b :: bs = (base ++ [a]) ++ b :: bs := by simp
  have hs₁ : Shape ((base ++ [a]) ++ b :: bs) := e₁ ▸ hs'
  have hm₁ : Maximal ((base ++ [a]) ++ b :: bs) := e₁ ▸ hm'
  have hbq : b ∈ candidates (base ++ [a]) :=
    candidate_mem hs₁ hm₁ rfl (fun x hx => List.mem_append_left _ hx) (ht b (by simp))
      (by simpa using (ht a (by simp)).2.2)
  have hbr := frontier_mem hbq hm₁ hf
  obtain ⟨t,hv⟩ := hc b hbr hb
  have e₂ : (base ++ [a]) ++ b :: bs = ((base ++ [a]) ++ [b]) ++ bs := by simp
  have hs₂ : Shape (((base ++ [a]) ++ [b]) ++ bs) := e₂ ▸ hs₁
  have hm₂ : Maximal (((base ++ [a]) ++ [b]) ++ bs) := e₂ ▸ hm₁
  have hcert := valid_sound hs₂ hm₂ rfl
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
    (fun x hx => ht x (by simp [hx]))
    (by simpa using (ht b (by simp)).2.2) (by simp at hhi; omega) hv
  change PaintCertificate ([3968,2144] ++ tail).tail
  rw [heq,e₁,e₂]
  exact hcert

private def t580_560 : Tree := .layer 0x0 0x10ce8a46217530eac42861867452310ba987562143090ce8a46217530eac42861108ace64217350eac86421845673210b9a875643210c22b399085cd43ab2190850a8ec46217350eca42861768543210ba8976543210c22b399085cd43ab2190861159cc842e6a1d590c84308ace64217350eac86421 [(321, .layer 0x41054206e130ad60e12ab2a0 0x4c2a3b11885cd43b290a1866151d88c42e6a1d94850c24c2a3b11885cd43b290a184225159cc842e69e1590c843128ace6421734f0ac864218976543210ba9786543210c4bb2a19085d4bc32a1908530a8ec46217350eca42861225159cc842e6a1d590c843128ace64217350eac86421 [(276, .endScan 0x54c2a3b11885cd43b290a186a6151d88c42e6a1d94850c384135d4325276264309709a864a4ec4c854c2a3b11885cd43b290a187417021685366c75009b058194a6cd8ea0c2cc1e829691951613148ace6421734f0ac8642198a45673210b9a785643210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1210502070826ba90ca4ec4c8),
(274, .endScan 0x18843594629b94b8823170598a4a8d598850368f56094a56a10c02ba578144cadc41a8198d2a25c4ec44041b0394a536ac74805b098194a6d58e90185d64781691951613148ace6421734f0ac8642198a45673210b9a785643210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a105020681b47a960a52b508),
(266, .endScan 0x2a6151d88c42e6a1d94850c3530a8ec46217350eca42861c051a2d294ca74b81530a8ec46217350eca42861c01b36ac1694ad420303abd502a2b1b8430a2ed086624e54c84c2e13074b48ca8b098a45673210b9a785643210cc522b399085cd3c2b219086629d950c842ea5e1950c843314eca86421752f0ca864214104c2043cb098c14a46b760),
(161, .endScan 0x2a25159cc842e69e1590c8435128ace6421734f0ac86421a8945673210b9a785643210d44a2b399085cd3c2b21908661708f074a465458),
(148, .endScan 0x54c2a3b11885cd43b290a187401eb844552ec2d043b2a5489905bd4c2190b2870a2e9a10ca4e54c8),
(146, .endScan 0xee181c152a352b84060b592e05335c2d043b2a5489905bd4c2189328681b47a960a52b508),
(145, .endScan 0x60a8d296562ec8d04d42a3b11885cd43b290a187006ccf560a52b508),
(138, .endScan 0x54c2a3b11885cd43b290a1874228d858ca4ec4c8),
(137, .endScan 0x39b110674a46b560)]),
(276, .layer 0x0 0x9867452310ba9875621430cc33a291885d4c3ab10a1849867452310ba9875621430912eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc33a291885d4c3ab10a184eca93026417152e8642ca1 [(265, .endScan 0x1a682d781453b1321a80b198329952d8c06946d286514ec4c80d467a504a6654a301aea0c1994d19546026c13c25253363a82629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642161048204694659d10a2ec2d0),
(146, .endScan 0x1c3061694a65592b0830d72159462763210eca95226416f5308624ca1),
(145, .endScan 0x2da89a865189d8c84d433a291885d4c3ab10a1841d709a308a66c750),
(138, .endScan 0x1530ce8a46217530eac42861),
(137, .endScan 0x30826af50896ac688)]),
(274, .layer 0x0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x2e0f0825c5346c4586020d6ccca29d8990b83c04c694cca946030d2d1a328a76264031b53350534e55084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1048206e0b0825cca2ec2d0),
(261, .endScan 0x6d7052865385d8506b8409e14a2ccae20c02b83d6128cadc4180990ba328a72d64310d402cc535743584c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c205dc3033054a6a5708),
(145, .endScan 0x150f0131a5333551844d33a291885d4bc2b10a18441b02f294a6ac748),
(140, .endScan 0x1512ce8a4621752f0ac42861),
(138, .endScan 0x6a8088674a2e6ae10),
(137, .endScan 0x181ae9958096ac688),
(133, .endScan 0x3015a23394e89d888),
(131, .endScan 0x281869a568a66c650)]),
(273, .layer 0x2109420681b3a464e152b508 0x44b3a291885d4bc2b10a18625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908512ce8a46217530eac42861 [(266, .endScan 0x3134a86a534746680c151b4ac945d91a0b831360a94cca8c61314ce8a4621752f0ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c108820860a8da52ca2ec8d0),
(138, .endScan 0x44d33a291885d4bc2b10a18681b4a328c94ec4c8),
(137, .endScan 0x30084d6e8ca2ec2d0),
(133, .endScan 0x60a8c73b0a32b710),
(131, .endScan 0x6c6c0b3a0a32b710)]),
(266, .layer 0x0 0x2619d148c42ea61d58850c330ce8a46217530eac4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84330ce8a46217530eac42861 [(137, .endScan 0x34428c358ca2ec2d0)]),
(265, .layer 0xc109020b0103d6e8d12ab2a0 0x8967452310ba9785621430c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x6158d3570a45d460)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_560_checked : valid 2 ((base ++ [580]) ++ [560]) t580_560 = true := by
  simp only [t580_560, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_552 : Tree := .layer 0x0 0x422b399085cd43ab1a10861159cc842e6a1d58d084308ace64217350eac68421108ace64217350eac68421845673210b9a875634210c22b399085cd43ab1a1084a90ec46217314eca42681768543210ba8976543210c22b399085cd43ab1a10861159cc842e6a1d58d084308ace64217350eac68421 [(321, .layer 0x2104c2045985cb216168b660 0x225159cc842e69e158d0843128ace6421734f0ac684218976543210ba9786543210c4bb2a19085d4bc32a19084225159cc842e6a1d58d0843128ace64217350eac68421 [(276, .endScan 0x35af0d582546a4442e033435853319b1031750b50c951a93101a8d0d199313893a18605d7822a272d8430b8537045385c8d05c06b01c8aae16e20184c9cb81691969613148ace6421734f0ac6842198a45673210b9a785634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410502070b8575e04a8d4888),
(274, .endScan 0x16e184c142994cd701da30583a4a8d49886a26a05d094ca6d401701a16a9594adc2035b85cc12e271284281b03a2a5355c8c85c06b02c4aae26e10118d5cb81291956613148ace6421734f0ac6842198a45673210b9a785634210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14104c206ec2884598a6536a0),
(268, .endScan 0x1ac786941293853a1701931ac2998cd880d12e02e4536627306a30b48c8a8cc6e201ad386a218994da80351a183525a8d274068f0d284512e5ad00cc5d20ccd48ca8b098a45673210b9a785634210cc522b399085cd3c2b1a1086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2046b1e1a504a4e14e8),
(266, .endScan 0xd46c22a214d9a9980ed182c1d2546a4c405c347aa0537293106a30b50c4a8d46e10b70c40d298994da81aa1840f528995b8830b85ab025389c8c80cc4ba5c0b48ca8b098a45673210b9a785634210cc522b399085cd3c2b1a1086629d950c842ea5e1950c843314eca86421752f0ca864218104c204682bdac20a4e94e0),
(161, .endScan 0x2a25159cc842e69e158d08435128ace6421734f0ac68421a8945673210b9a785634210d44a2b399085cd3c2b1a10846625ce5c0a465458),
(148, .endScan 0x35174d502a331b28060b4af40554e92e043b2a5489905bd4c2190b2870ba86ae04b89c888),
(146, .endScan 0x2e1a9d502a351b8406806af28554e92e043b2a5489905bd4c21893287017592e20b51a4c8),
(145, .endScan 0xbb01a08694d565380350f4d412a270a7428d31146b0a6536a0),
(140, .endScan 0x35174ca82a331b2806a2e98d0cc4e24c8),
(138, .endScan 0x351715a82a351b8406d459a82cc4e24c8),
(137, .endScan 0x59b1a1e10a4e94e0),
(133, .endScan 0x1da3047074a8d4988),
(131, .endScan 0xea05d04b8a6536a0)]),
(276, .layer 0x0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x1a5d0077144ba9381a8886c2b29950d8c351829466516a3b086141da50ca6e54a10a3642cc194cd88c61701ad83225385b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642161050204697401dc8a4e92e0),
(259, .endScan 0xd0615d8314caa62618582ed6028b51b4410d858750516a37280d1e0b4a0949cb590c1615d9814cca8c6146c29c1d29c4644c2629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2070b05dac40a663650),
(146, .endScan 0x6830614d4a65532b0156a02d59463d23211348ace6421734f0ac68421),
(145, .endScan 0x28da07a0a5155c4c844d22b399085cd3c2b1a1086e16023568a70bd10),
(140, .endScan 0x15128ace6421734f0ac68421),
(138, .endScan 0x3c28c3570a4652e20),
(137, .endScan 0x6b7412e0c94e24c8),
(133, .endScan 0x2e1065708ca2e1ad0),
(131, .endScan 0x6b3515e8094e24c8)]),
(274, .layer 0x0 0x8945673210b9a785634210a25d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432109128ace64217350eac68421 [(265, .endScan 0x5461a31614d9b918034035af4289752703622812bc5372a5084c522b399085cd3c2b1a108681b2b330533623184c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c108c2086806b5e50a4e92e0),
(261, .endScan 0xd68c13a314e172141b514294628b31b88080ae72e04a72e7104c522b399085cd3c2b1a108700ead8585332a3184c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2076a28310b8a6a3708),
(145, .endScan 0x89a45673210b9a785634210cc522b399085cd3c2b1a108681a638354a563708),
(138, .endScan 0x15128ace6421734f0ac68421),
(137, .endScan 0x636e12e0cc4e24c8),
(133, .endScan 0x6a1d233a8e89c888),
(131, .endScan 0x2e16614458a663650)]),
(273, .layer 0x210482046a65c2e8194e24c8 0x8945673210b9a785634210c4a2b399085cd3c2b1a108625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625159cc842e6a1d58d0843128ace64217350eac68421 [(137, .endScan 0x5996a3310a4e92e0),
(133, .endScan 0x36142a5d18a89c8c8),
(131, .endScan 0x6843d6e80a4e94e0)]),
(261, .layer 0xc10902046a1dc4675189c888 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x6a25c8694a663650)]),
(259, .layer 0x610482048bb5118d6145a4e0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_552_checked : valid 2 ((base ++ [580]) ++ [552]) t580_552 = true := by
  simp only [t580_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_545 : Tree := .layer 0x0 0x768452310ba897562143083b42a19085d44bb2a19085d161884c2e6a1c8594d02e8b0c42617350e42ca861 [(322, .layer 0x41044205517610652968b660 0x8769452310ba798562143088976543210ba978654321081d51a608c42e269d9448d02ed128a46217512eac42861 [(276, .endScan 0x4c461469494e26d5073019e0a146b969402e470d4431a2d5702e170b9084a7137083b2a54489185c3d490a1b2868d60790a5170bd1000b6ba908a70b91d09876a452310ba79856214308d7517404c68b49c01a8cb58094d1723a006af1ab02546a4742629d950c842ea5e1950c842eca953042617152e24ca8612104820467751710ca8d4888),
(273, .endScan 0x168c5093029b50d7800575c750546a370808aed0614a6d425d0dad0209a92994da81b0a85ac625c4e4442a036ba10537548c8543617304a92a6e109876a452310ba7985621430d1a89b414968b49c01b4116a094d956b8006ad6b3029b464342629d950c842ea5e1950c842eca935042617152e24ca681a10482046b4686cc0a6536a0),
(268, .endScan 0x6b7417404a7136886c404e318a35cb620980ca8d614d464ba006b7634229c2e46800d6e3a886345a4e06168da114c4ca6d407654a891230b87a92134650cc3b52291885d3cc2b10a187601412e25345dae06170b7110c68b49c0026c5bc29a93322a1314eca86421752f0ca86421a10482046b7317304a8d4888),
(265, .endScan 0xd8d0258314d9893a08616e3a82a351b840dd80984a5366a4e02c33144b8a85c29d010dda0c294d9893a16ec04c2525329b500657517044b89c8c84c3b52291885d3cc2b10a187016a98c053655ce00ba0bb0b0968b49c0023d95d414da321a1314eca86421752f0ca864212105020489ae0f314a45c8a8),
(261, .endScan 0x116ba80f14e16a1a04616e5a82a331b8825d40d84a4a7136883d4640670a25cb62000dd72d415198dc41a81acd4831329b5004c1e5a50512e5ad04c3b52291885d3cc2b10a1876145948c6345a4e05d40d3034c68b49c08366141714dc36941314eca86421752f0ca8642161048205dd40c7074a8d4888),
(193, .endScan 0x46ac613529b2a454189b0b706512d48a8612b181d4a6ca9150c250f07a944b522a130ed48a462174f30ac42861c1e064a314d956a81a863483129b2ad50189ae06e0ca4cc8a8),
(176, .endScan 0x36622c2c29b46d302ea06382a546a37086025cacc0a2d16ec087654a93120b7a984356120c3b2a5498905bd4c21ab10845d05d81b0b45a4e0),
(168, .endScan 0x183c14c2c29b46d3036145350c546a37080136474a0aad16ec0d461053314d9a9381860a61632894ed702d1869a0a4b45a4e0),
(148, .endScan 0x7303581529631b9434158da0a524e12e843b2a5489905bd4c2190b286e17037308b89c888),
(146, .endScan 0x1b214494628b51b343543082cc536a92e043b2a5489905bd4c21893286dd8098194a6536a0),
(145, .endScan 0xae1a0d294cd6538015da01a5299aca7006b4686cc0b45a4e0),
(140, .endScan 0x46a3581e29231b9406b7117308b89c888),
(138, .endScan 0x181185cac28b51b9436b4080cd4a6536a0),
(137, .endScan 0xd17610694b45a4e0),
(133, .endScan 0x1dd40c7074c4e2508),
(131, .endScan 0x36b00b2858a653660)]),
(321, .layer 0x210542045d60b9b1a14ca460 0x8769452310ba7985621430912eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a184 [(304, .endScan 0xa6789452310ba8975621430d33c4a291885d44bab10a187012e8b504a6537600a6663214a72e8990a6789452310ba8975621430e18d61518a7159190ba8c103a951a8dc2185b82d0129d4e464299e25148c42ea25d58850c34cf128a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a1908699e25148c42ea25d58850c34cf128a46217512eac42861410442075c28844b8a6536a0),
(296, .endScan 0xa06c25d292994da8170a3438531389b4406d6e22845389c8c80d04d7520a72b4990c26060b914ca76b803617452825329bb0009b59a905395a4c8617506e08a71391909876a452310ba7985621430e0e0a70a8a2d47a5098a76543210ba9786543210cc53b2a19085d4bc32a19085d9522a4c482e2a5cd158482eca915262417152e68ac42141050206e828d05c4a6536a0),
(276, .endScan 0x5c2dc1680c4ca6cc00b0d19d414d476c21b0b4894631329b5000d7395604c2e24e80d43d2a04a99c35a0c25c29c114e97234170a320742ab85b88261da9148c42e9e6158850c385d44b8131a2d27030b705a0253a5c8d04c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca141044207077506e0ca8d4888),
(274, .endScan 0x6528c18b8a68b90d01751a9d0189c4da216898698525329b5036615146853329710616e0961497139190ba04311a94d5723215602506e2a3c9b84261da9148c42e9e6158850c37614416625a2d2702ea30216a546637104c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141044206e38510598a6536a0),
(268, .endScan 0x2e1ae0a50626536605c00cceb0a6a35610c28c549814d176b8170d703422a331b882e1ae0688626536a0616e1261496a349901a87a52115338ab2130ed48a462174f30ac42861a36064c195516ab8035d41d4431a2d2702629d950c842ea5e1950c843314eca86421752f0ca864212104c2046b03ca8d0a2d1ae0),
(266, .endScan 0x30b360ec05345aa600ba8d668094e26d101ae831a214d16ab8170d705412a351b8405d46b2604a6536a06cc1a28d0a6a54e10c15d45c112e27232130ed48a462174f30ac428619b06288b155ca4b41ae14412e25a2d2702629d950c842ea5e1950c843314eca86421752f0ca8642141054206dd00783d0a2d1aa0),
(176, .endScan 0x18870558529331e941dc30286a546a57086018356b0a4cc7a5087654a93120b7a984356120c3b2a5498905bd4c21ab10875c28844b8b45a4e0),
(168, .endScan 0x70702b8529331e942e146470a546a370801ae35e10a4cc6a50026d66a414e56932184c111742994ed702e828d05c4b45a4e0),
(148, .endScan 0x170b709902a331b28361438a8c544e12e843b2a5489905bd4c2190b287057506e08b89c8c8),
(146, .endScan 0x1a81b53502a351b842e024d720539592d043b2a5489905bd4c21893287500eb26a0b51a4c8),
(145, .endScan 0x930a161a94ca663a130a1e50529958c7406b45d0cc0a6536a0),
(140, .endScan 0x170d708a82a331b283616a0cd18b89c888),
(138, .endScan 0x9e1703852a352b8402b8670ea0c4e54c8),
(137, .endScan 0x2d130c6614a6536a0),
(133, .endScan 0x5d46b0e80a713688),
(131, .endScan 0x28d2d19098a653660)]),
(304, .layer 0x210502045d289b521945a4e0 0x21da5148c42e9e6158850c28976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8421d95260c482e2a5d0d58482eca93062417152e86ac421 [(265, .endScan 0xc03154ba14594f58180b3223528b51b940615c5ac051654ce80b9a10c18a2d4b5e03b082b1714e3294a186a2a94625351b8406b465a864a89c8c84c3b52291885d3cc2b10a1846b02da86538d13284c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1088207012e286b0a68b760),
(261, .endScan 0x785832d4145989ca17502e58428b31b880612bdaa04a8ec4c85c20cb50ca65c3620c355810e94e3322a1a8632b8425351d840e1065856532e5b104c3b52291885d3cc2b10a1858d8543584a6a17284c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206ea20c7054a6a3708),
(259, .endScan 0xb5c2983145a8dca1ad14682628b29b5006d30b4b0538ac6880d68cb1a0b51391901b2d41ac14e33254060d8519d2996a45406b465a905a89c8c84c3b52291885d3cc2b10a1846705d82a4a6635284c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502045d289b540a68b660),
(168, .endScan 0x35626d6028b3127408d06ba84516a37286c20a43b8a7194a50034d756414e3a94203614cd432997129406705d82a4a663528),
(148, .endScan 0x185b8299828d31b8806b465a865185c8d043b2a5489905bd4c2190b2846b465a90ca89c8c8),
(146, .endScan 0x5618517428b51b942e0b503565185c8d043b2a5489905bd4c218932875a06541d0a6a3708),
(145, .endScan 0x1aaa36a194617234036ac2d4128c7646830105c6ad0a68b760),
(140, .endScan 0xf0835c8528b32b8806b4658d0ca89c8c8),
(138, .endScan 0xf6029c2c29352b843012bc8dc0a8ec4c8),
(137, .endScan 0x35c18b2898945a4e0),
(133, .endScan 0x2ea20c7074b4e2508),
(131, .endScan 0x2e13089d18945aae0)]),
(296, .layer 0xa1044206dc30304d5945a4e0 0x21da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x357a8ba030a2d27032101d856534e5b080c2e306a8c4d16ec0c26098ba128a76b80284f4c8129d70d982e17042e8516637103b2a54489905c3d4a190ab0661da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac421c10482070c429858ca29dae0),
(274, .endScan 0x190d44d4429a35b303017035e86b4e25080d05d06a894d16ec0d461330a94cca5c41b06205662514ed702e16e0168516637103b2a54489905c3d4a1892b0661da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac24181048206019ebac20a72a4c8),
(273, .endScan 0x6c2e884a516537600744c50d4a2d4ce5002e98ac294e22dca184cc2d4425346d7028d82970662299ae05a30cb0b0a2cc6e20a34c16a0945d8dc4130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10902086805c6cc8a68b760),
(261, .endScan 0x6a169468516636a80d42c68cca71991501b072897129ca9321a8c1a17429970d8836160aa8c516637100b83d04d494e54990c440b61594cb96c4130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1048206e14646e10a6a3708),
(259, .endScan 0x131a0d750516a17280d95c4074a71992a0a26c1dd014cb46a8146c14b302d14cd7028d3096e0516536a06135130a4a7156d10c2d0b6a416a27232130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a108820a81a8d32b0a68b660),
(148, .endScan 0x359a8b9028b31b8820cc59704527292f043b2a5489905bd4c2190b2846af517108a89c8c8),
(146, .endScan 0x1b0b4194629351b8434198a25c526a12e843b2a5489905bd4c21893286019ebac20a72a4c8),
(145, .endScan 0xa34c25c1948a66b81b060c1662914ed7028d3096e0c945a4e0),
(140, .endScan 0x35b909a828b31b8828d829660ca299ae0),
(138, .endScan 0x98d851ac28b50b9406c1ca2538a72a4c8),
(137, .endScan 0x682e306a8a68b760),
(133, .endScan 0x2e14666e10b4e2508),
(131, .endScan 0x28d30958d4945a4e0)]),
(276, .layer 0x21054206e16e0de21189c888 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x446174b0145a8ddc19d011d8429b52d8436143928c512e24e821a8cf510a6652a30b817851a14dd8942170a32a3425385b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c20741531b414a4e12e8),
(259, .endScan 0x4f0a31c214dab252185d8596028b51b4400d65dac0516a368861708a5c0b45c35a00ca12ed414dcc8ca168c33c0d29c4644c2629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104820741750acc0a663650),
(146, .endScan 0x1b40c1a1629b564a405cb102e6518ec8d043b2a5489905bd4c21893286e146541d0a70b710),
(145, .endScan 0xa8678682945d5232016b30d4329994a8c2dc34042d4a70b710),
(140, .endScan 0xc6d05b9828a9538430b9896608a2e1ad0),
(138, .endScan 0x2e1a119d29295b8400d65dac0c94e24c8),
(137, .endScan 0x3616911d18c45a4e0),
(133, .endScan 0x32a203b08ca4e5ac8),
(131, .endScan 0x3317512bc0c45a460)]),
(274, .layer 0x2109420ae028d2c3994e24c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x33346160c536625282d7018d10aad46e10540c36ae14cca5461b011d12e289712742bc0e1468537625084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502065033d3540a7292d0),
(261, .endScan 0x3581e085c5366c8506d68a1418a2cc6e20d58580ba1294adc21ab18217429970d883621c085c53665b104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482076545060b8a6a3708),
(145, .endScan 0xd50c260e94cca5461700f213528baa4642e02dc42d0a713708),
(140, .endScan 0x1a0a2ed2829331b2806b5e17308989c888),
(138, .endScan 0x2e43419d28a95b843661501dd0a329710),
(137, .endScan 0x35036b1d80945a4e0),
(133, .endScan 0x36b4066898c4e24c8),
(131, .endScan 0x28c2e12c58a663650)]),
(273, .layer 0x2104c2045373d0682945a4e0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x36d62b0129a8dd214611e3a829a7158405d844f0a535293186c0588598a2cd6e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2042d2bc3510a2e94e0),
(266, .endScan 0x2f0b858314d189ca1b2160b4625351b8436098968c535293186c15205d0a2e56e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542045530d740ca2e94e0),
(140, .endScan 0x2eb2e1a029331b2806b5e22b08e89c888),
(138, .endScan 0x19817533029352b8406b44784d494e24c8),
(137, .endScan 0x4573d0614a6a12e8),
(133, .endScan 0x3642c14d18a6a3708),
(131, .endScan 0x30b7611580a663650)]),
(268, .layer 0xa10442046b5e22e61189c888 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x24c28c750536ab88860ae0ec18a6d42650a36a1e3414e152261314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045d65c3280a663650),
(138, .endScan 0x1841818b529b55ca40e16e13508a663710),
(137, .endScan 0xc183bb0b0a4e22e8),
(133, .endScan 0x28c23c74a0a4e2ac8),
(131, .endScan 0x5d5dc3460c45a460)]),
(266, .layer 0x2108c2046b447819a94e24c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xd631821714d9b2141b560150629b32d882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482053c2e06614a6a5708),
(137, .endScan 0x6983d6c40a7292d0),
(133, .endScan 0x36b407289894e24c8),
(131, .endScan 0x36b4510298a663650)]),
(265, .layer 0xc10502075130a66a1945a4e0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x36b4508c18a6a3708),
(131, .endScan 0x360e342d80a66ac60)]),
(261, .layer 0xa104c2076b4070d1314e24c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x6b45d10d0a663650)]),
(259, .layer 0x6105020683a612b1a945a4e0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_545_checked : valid 2 ((base ++ [580]) ++ [545]) t580_545 = true := by
  simp only [t580_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_529 : Tree := .layer 0x0 0x3b42291885d44bab10a1841da150c842ea25d950c842e8b0c42617350e42ca681 [(322, .layer 0xa1044206d430d0675188b660 0x8769452310ba798562143088976543210ba978654321081d51a608c42e269d9448d02ed128a46217512eac42861 [(289, .endScan 0x2dad83405365d4600ba8b8e80a6d39110dac02c1714da64a8005d35ce825429b500696e15847329c8880bb1a03b8c4a26e101a5b85219c935232130ed48a462174f30ac42861bb01289714da64a818097307428bad2b0306205ae85368da604c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca8612105020689a87b314a454858),
(276, .endScan 0x522bb4489185c4d390a1b286915da2448c2e269c850d94234b70b832526a4642915da2448c2e269c850d94348aed1224617134e4286ca1a4576891230b89a721436508336a350c949a91d09876a452310ba79856214308c2e634a4b48a92b0c1d0ac2314d9d254181ac61352526a4742629d950c842ea5e1950c842eca953042617152e24ca86121050204696e1710ca4d48c8),
(268, .endScan 0x35168da304a51370869407b310a29cb4a01a5b85c214d464b4005dae32829a2e46830b46d18a4a5137083b2a54489185c3d4909a32845d6e1988624536604c3b52291885d3cc2b10a1846b70ba025345c8d00d46bab04a88c6e20616c1cc29a93321a1314eca86421752f0ca8642121048204676e1740ca2d4888),
(265, .endScan 0xc0cd44c294d969580b0d7062528b4e43400ba6b8d05385a4e009abc3510aa5c49901763409716944dc2034b70b832526a46436b00b05c5365a4604c3b52291885d3cc2b10a18409959706562ea2e00d50d7504b88c6e20420c75d414da721a1314eca86421752f0ca8642161058206e1ae10394a4d12e0),
(261, .endScan 0x1a51721a94d97214034d5103529b2e45436b44143c4a5137083d40ca60ca25cb620d58436829294adc201e132d4828b8ed8805d45cb405365c8504c3b52291885d3cc2b10a1846c2977405a4549585786085c4b88c7620c08d2a1714dc68ca1314eca86421752f0ca86421a104c2046b43c6e80a4d48c8),
(193, .endScan 0x10ee1b414a6ca9150626176a1944b522a034ad034629b3a45420b86788851715a984c3b52291885d3cc2b10a1860cf0970651315a9843b4d2291885d3cc2b10a1858570cf414a4cc868),
(176, .endScan 0x146383d502a350d8c30d70622a5169c8680d58d7508a8d4263087654a93120b7a984356120c3b54a291885d3cc2b10a1846a86bab04c463710),
(168, .endScan 0x36a04a1cc524636680d8546e80a6d39290d46630869493b232030b88d2a29b4e4a406aee17404a654898),
(161, .endScan 0xcd80a1dc528636a80badc3404a6d39110b80390ba14dc6ac21b0b41b0629b4e444287a89b414a453660),
(148, .endScan 0x34b70b9029b2e42836168560c5371931043b2a5489905bd4c2190b284696e1710ca4d48c8),
(146, .endScan 0x1cb881952b34e4342e016b6605371931043b2a5489905bd4c218932845d8d023b8a513708),
(140, .endScan 0x1a302ec8529431b340696e17308b29c888),
(138, .endScan 0xa6146cc528c51b3400ba6b8ba0a8536a0),
(137, .endScan 0x2e1ae10394a4d12e0),
(133, .endScan 0x6b43c6e80a4d48c8),
(131, .endScan 0x8da8b3560a8536a0)]),
(321, .layer 0x410502046950b8ea194cc8d0 0x8769452310ba7985621430912eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a184ed128a46217512eac42861 [(296, .endScan 0x1ab172d41899521614078c5a831388dcc30b91160c5345c8e851ae83414a6634990176a868094ea7232140d83c5d2a2b1a84060b52ee0614d48e851a610e14a6ab29c09876a452310ba79856214308bb513504a70b49c098a76543210ba9786543210cc53b2a19085d4bc32a19085d9522a4c482e2a5cd158482eca915262417152e68ac421410442070ba82ec18a654898),
(276, .endScan 0x6700b30b894e2ad101a0171d514e56634198c22b462538ab8406506b4684b55c4c80d43d3204a95c35a019c1951a145d31d41857823842538ad8c261da9148c42e9e6158850c235b08d032d52a64c308e839085175cd504c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410502073805985c4a715688),
(274, .endScan 0x6846c2a14a71331d001dd8dd0189c45aa1a81b57282532a44c05d86ad50542a37086106ad6a0a6539290026c5e42945ab2561a81b57282532a44c261da9148c42e9e6158850c22e1abd282532a44c041b0794a516ac3584c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410582075036ae1a0a654898),
(268, .endScan 0x6945cb505a6548585c0039eb0a6a33620036c8d9414d1723a068da8cc22a531b8828c344ee04c5537080d43d3108a95c5590036d519416995256130ed48a462174f30ac42861176a868094e97234186b82ac136231b882629d950c842ea5e1950c843314eca86421752f0ca86421210502046945cb50ca2d48c8),
(266, .endScan 0x9adcee05345c8506a03d15c094e236301761a99414d172340a8da8cc12a551b84286369a90545537080c40d65cca29a91d0d40daa9416995216130ed48a462174f30ac4286102ed66a1951384b4145da8cc12a231b882629d950c842ea5e1950c843314eca86421752f0ca864214105420687adc260ca2d4888),
(176, .endScan 0xf51a0a262932e23431144cf0a527195285176a1e08a8d4263087654a93120b7a984356120c3b54a291885d3cc2b10a1868bb50b304c463710),
(168, .endScan 0x6d1ea2505265c468602ea8cc0a7539190a06c263294d57132186d438422ab4e4a430ba82ec18a654898),
(161, .endScan 0x3d8696c05168c6a801b6ad4a0a6539290d40dab94145a3226006b8d73028b4e45435036a9ca0a654858),
(148, .endScan 0x32a357062932e43400d72ae605271932843b2a5489905bd4c2190b28403b3ab4a094d48e8),
(146, .endScan 0x3bb43a829388b942e01b372054761d1043b2a5489905bd4c21893286a03697320c553708),
(140, .endScan 0x33a2e9a82a231b2806945cf508b29c888),
(138, .endScan 0x1a81b52982a551b842e1a8d1a14c2e24c8),
(137, .endScan 0x35036a5ca0a654898),
(133, .endScan 0x2e018396b0a711b18),
(131, .endScan 0x6958b96a0a654858)]),
(304, .layer 0x410442046aa8c75621463710 0x21da5148c42e9e6158850c28976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8421d95260c482e2a5d0d58482ed308a46217512eac42861 [(265, .endScan 0x1ab835d414598946180ae623528b8d29406b28da865185a4e0614e103d4a31c49d0606b9694129a72521a0b831722534e4a418d621b0a538626684c3b52291885d3cc2b10a1876015705c532e23284c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610502046ae0d7508a6a1318),
(261, .endScan 0xa7698452310ba8975621430e1aac1894a2cb9150b30cc0ca988bb13214ed308a46217512eac42861c01b98b11c9a72521a843419929c72d4429da61148c42ea25d58850c34ed308a46217512eac42861a7698452310ba8975621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070d4e0c454a69c868),
(259, .endScan 0x706c291a945a722a1465307a828b3158c2c186b838532ac6880d68cb580b4539190c421a50f14e1a9d81a0b831562534e4a406b28cf50538d12a04c3b52291885d3cc2b10a1845d709aa05a8992e04c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502068c660f540a6a1b18),
(168, .endScan 0x5da88f505185a4e06118c46a8a313b5c0036ae6a414d39542036a25cc129c712a405d709aa0ca8992e0),
(161, .endScan 0x181ae9a505165a5600b989b404a2d3b540181d657814e389520f0d4407329cb12a430105cead0a699360),
(148, .endScan 0x1a0b8315628b2e4a83513062645165db1043b2a5489905bd4c2190b285e1a8544c4a69c948),
(146, .endScan 0x50d831a528b564ac060b472e05165db1043b2a5489905bd4c21893287006e62cc8a69c948),
(140, .endScan 0x35835d5828a31b8806b465ac0ca29c8c8),
(138, .endScan 0x136029a1e29451ba4281b4a328ca2ec4c8),
(137, .endScan 0x4bb50ae0c945c8d0),
(133, .endScan 0x16c350688cb4d4948),
(131, .endScan 0x6aa0d75609463710)]),
(296, .layer 0x610482046ad5c2e809654898 0x10ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x146b82ce82626a464351a062e451719b100b86b340c949d89901a0d6c199293b132034582d4329972d841d952a244c82e1ea50c8558346234d43254ad270261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac421c108420460ee234a8a69c948),
(274, .endScan 0x198d85b0228b94b8806d4557064c4d48c86a3073094949d8990b851941a94cc4dc21a0d431aa2544ec641d952a244c82e1ea50c4958346886d43312ac970261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac241610502076104b5838a4ec4c8),
(261, .endScan 0x331685b505465c85011ac43614a6cc4e50d8582d6312a389321a009ec2c29972d44281b0731a5a5635086c1c0a838aae35610bb08111714dd85c4130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10982046c2e2c588a69c948),
(259, .endScan 0x331683b505469c888603632d10a6d52d401a8970d494e28da2185a16d282d14e464300acd8525372a7080d55c2e20b89a919002678cd414d956a8130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2043b86734a0a45c468),
(161, .endScan 0x2dc30834a5328b6a051a87b510a65c4a10b4619e1614598946185d43b812a34e44428d109b50ca5592e0),
(148, .endScan 0x18562ed502a32e42800cb57a505271932843b2a5489905bd4c2190b2846aae1710cc4d48c8),
(146, .endScan 0x5c73d282934e4342e1467468526a131843b2a5489905bd4c2189328681b073174a563508),
(140, .endScan 0x35970ba029a31b2806aee17408a29c8c8),
(138, .endScan 0x1a0c29a8629c51ba436a2501d38a8e24c8),
(137, .endScan 0x5996a3310a4e92e0),
(133, .endScan 0x2e150c6e0cc4d48c8),
(131, .endScan 0x358151b094b453660)]),
(289, .layer 0x21058206dd86110729453660 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x146b467a02534e44402a22c6e0538e1af00131d5ea094d391501941ad1a12d3b132185c44b8229c70d6803c3556605165c9504c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14105020709750ee04a69c888),
(274, .endScan 0x194070a3529c68c7400daeaec04a69c8885a0619eb094e34a10ab0b851a14cc4dc2182b85b832a14e46403c3535605469c9484c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca12109420ae028ce9d0a71a508),
(268, .endScan 0xa36c23b0129a86a61461163a829c7156406956206a534cc8e860eea2e10a28c6e20b801953a1ad44dc2185c84b8129c715642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045d5dc3404a69c888),
(266, .endScan 0xc28d44d294d14d98006d753602d34e44436b45104c534d12e021ad1b510a6546e10b40c363614d44dc2190ba8b832626a4642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058206dd8610394a28b6a0),
(148, .endScan 0x19c1854352932e4343615d0a8c5471931043b2a5489905bd4c2190b28709750ae04b4d48c8),
(146, .endScan 0x4b8e7a82934e4342d034cf50526a131843b2a5489905bd4c21893286e028ca9d0b513708),
(140, .endScan 0x2eb2e1a029a31b2803d6ac350cc29c888),
(138, .endScan 0x26c3535829451ba434b4660634a8e24c8),
(137, .endScan 0x30b6313614a6992a0),
(133, .endScan 0xdaea5d80a69c888),
(131, .endScan 0x30b7611d80a662458)]),
(276, .layer 0xa104c206e143cae8094d48c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x2e144cee05171a50869414360ca714b4b0d859456314638932033135b832999528403c3556604a65c9504c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050206e144cee08a719310),
(259, .endScan 0x34a310e8c538a1a980d2bb85c0a2d3911019d1a4a3145a95a21a8846d502d470d68045ae18b05386a9584c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864216104820731750acc0a65c850),
(146, .endScan 0x1b504409e29c52d2c00ba679405169db0843b2a5489905bd4c218932843c3554cc0a65c950),
(140, .endScan 0x118c85ba028b953c430b8895e08a8e1ad0),
(138, .endScan 0x1e14ed2829394b8806506b60cc94ec4c8),
(137, .endScan 0x6955c2e0c94d48c8),
(133, .endScan 0x33a310a8d0a719b10),
(131, .endScan 0x2e143cae8094d48c8)]),
(274, .layer 0xa109020ad030cb4669513708 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xa20d35c194e529161b5a0474628b8d28428c2e8c6a5331a508616c1b314a31c499098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181048206e013d6cc0a719310),
(261, .endScan 0xce5016c294e16a1a01cbb203528b2e45435616026a4a7297105c84c288ca39c559098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642161048204357620694a69c868),
(140, .endScan 0x18312ec2529332b2830970b560ca29c8c8),
(138, .endScan 0x1b5a04a1e28a89b8428c2e95ac0a313708),
(137, .endScan 0x2d030cb4ac94d48c8),
(133, .endScan 0x36945083b894d48c8),
(131, .endScan 0x3060d9b0a8a729710)]),
(268, .layer 0x210482043d6ac3581929c888 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x14c28c730538ab94821ac1aea0a6d42630c25d453814d952261314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045d65c3380a463650),
(138, .endScan 0x8614ed2829b5642c3077514e10a463710),
(137, .endScan 0x4d6bc3510a4e12d0),
(133, .endScan 0x35033305c8a8e2ac8),
(131, .endScan 0x321459b3a0c453660)]),
(266, .layer 0x8104c2074b46602c698e24c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0xd651821714d97214074a10c3529b2e4542629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482054d8504578a8a3748),
(137, .endScan 0x2e1a5c03b0a4d12e0),
(133, .endScan 0x6b427ae8094d48c8),
(131, .endScan 0x34746a28c8a863650)]),
(265, .layer 0x61058206e1a5c107614d12e0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x161a9c1894a69c868),
(131, .endScan 0x5da3506a0a65aa60)]),
(261, .layer 0xa104c2046b4278dd014d48c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x3d40b9694a65c850)]),
(259, .layer 0x8109420a8c2e115731453660 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_529_checked : valid 2 ((base ++ [580]) ++ [529]) t580_529 = true := by
  simp only [t580_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_552 : Tree := .layer 0x0 0x108ace64217350eac68241867452310ba9875621430c22b399085cd43ab1a09061159cc842e6a1d58d048308ace64217350eac68241108ace64217350eac68241845673210b9a875634120c22b399085cd43ab1a0904ed0a864217512eca86421768543210ba8976543210c22b399085cd43ab1a09061159cc842e6a1d58d048308ace64217350eac68241 [(321, .layer 0xa1088204519d9b51192932a0 0x4c2a3b11885cd43b2891a066151d88c42e6a1d9448d029854762310b9a8765123408225159cc842e69e158d0483128ace6421734f0ac682418976543210ba9786543210c4bb2a19085d4bc32a190866151d88c42e6a1d9448d02225159cc842e6a1d58d0483128ace64217350eac68241 [(276, .endScan 0x86b46d603116ca7006a2e7aa05385c8506a25185d094ca6d4003598dd01293713a035b86a812a46cc6828d58d90a5384c8d05a36101a8ace16e20171b85c19694854613148ace6421734f0ac6824198a45673210b9a785634120cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14104c206dc04d8194a6536a0),
(274, .endScan 0x54c2a3b11885cd43b2891a06a6151d88c42e6a1d9448d03a8b06a342526e2642a6151d88c42e6a1d9448d0230d29a262526e2740614eb5605385c8d05c2e102c4aae26e1017218dcc169486c613148ace6421734f0ac6824198a45673210b9a785634120cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14104c20750a502e30a4dccc8),
(268, .endScan 0x2a6151d88c42e6a1d9448d03530a8ec46217350eca24681173d45c114dc84c41530a8ec46217350eca24681b70580d618992da8035d46ac430949b5006b70d484548da8c85198d46ac94a42a3098a45673210b9a785634120cc522b399085cd3c2b1a0906629d950c842ea5e1950c843314eca86421752f0ca864218108c2040bb596604a4d94e0),
(161, .endScan 0x2a25159cc842e69e158d04835128ace6421734f0ac68241a8945673210b9a785634120d44a2b399085cd3c2b1a0906dcc0c46aca521518),
(148, .endScan 0x309a899529b4633435128c2e8524d92e043b2a5489905bd4c2190b2860d68dac04a713688),
(146, .endScan 0x54c2a3b11885cd43b2891a076a2502e8524d92e043b2a5489905bd4c21893286dc20cf0b092936a0),
(145, .endScan 0x26a151d88c42e6a1d9448d0370da012929aaca702dc22c06b0a64b6a0),
(140, .endScan 0x54c2a3b11885cd43b2891a06ea0698894a4dc4c8),
(137, .endScan 0x2ea26404d4a4d92e0)]),
(276, .layer 0x0 0x9867452310ba9875621430cc33a291885d4c3ab10a1849867452310ba9875621430912eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc33a291885d4c3ab10a184eca93026417152e8642ca1 [(265, .endScan 0xd46a2612944b693803519517329c2a42c15806d438516b3b086145da90ca6e44a10a0ec2e1594cc8946168d8682a25385b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c20751a8984a8a4d92e0),
(146, .endScan 0xd46a2e4ca70a90b0d46a30a99461723410eca95226416f5308624ca1),
(145, .endScan 0x89a45673210b9a785634120cd433a291885d4c3ab10a1868d60d3214a64b710),
(138, .endScan 0x15128ace6421734f0ac68241),
(137, .endScan 0x4d751660894da8c8)]),
(274, .layer 0x0 0x9854762310b9a876512340cc2a3b11885cd43b2891a05128ace6421734f0ac68241225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210cc2a3b11885cd43b2891a04eca93026417152e8624ca1 [(265, .endScan 0xd42d461594e232161a89a8c2c2896d2702629159cc842e69e158d0483ae10415e28b49d842d236183a533225184c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c207513518550a4d92e0),
(145, .endScan 0x98a45673210b9a785634120c4d22b399085cd3c2b1a0906dc08c3354a523708),
(140, .endScan 0x15128ace6421734f0ac68241),
(137, .endScan 0x2cc2e0265494da8c8)]),
(273, .layer 0x2104c2060d4d1ae8114da8c8 0x8945673210b9a785634120c4a2b399085cd3c2b1a090625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625159cc842e6a1d58d0483128ace64217350eac68241 [(137, .endScan 0x2e129c28d0a4d94e0),
(133, .endScan 0x28c21d68d0a693660),
(131, .endScan 0x30d55128d0a68b660)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_552_checked : valid 2 ((base ++ [578]) ++ [552]) t578_552 = true := by
  simp only [t578_552, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_545 : Tree := .layer 0x0 0x768452310ba89756214309da1148c42ea25d58850c2768543210ba8976543210bb42a19085d44bb2a1908551e1884c2e6a1c4994d02a8f0c42617350e24ca861 [(321, .layer 0x81084208562ed068e94ca460 0x8769452310ba7985621430a1da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a1850ed28a46217512eac42861 [(296, .endScan 0xa6789452310ba8975621430d33c4a291885d44bab10a1846b8636a05389c8c81c2c13074a31e49d0a6789452310ba8975621430dc34128b894ca6d4018236417145acdd81740341712d4a9b44299e25148c42ea25d58850c34cf128a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a1908699e25148c42ea25d58850c34cf128a46217512eac4286141050206dc209b034a6536a0),
(276, .endScan 0x2e06e16631389b4408da8c84a5345c8e86a06a259894ca6d401989ae1612ca51aa034b70a812a66cc682e80b085c535748c85a06c8194ace16e209876a452310ba7985621430dc288b084a6ab39c09876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14104420683a89b414a6536a0),
(274, .endScan 0xd6c08b8529a90b9430385bac0626536a06c288adc0c4c96d408360aea415137632033174c252594a3542e031d5505385c8d05585801d4a8f26e109876a452310ba7985621430d5841b0b0a6ab25c09876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141058206e033d59a0a8d4888),
(268, .endScan 0x970b7013129c4da2185d0263429a2ed30087a6130a5346a76001b5b9520a8d46e101a8ba09a92994da80311b5a1430b55b500696e148454cda8c84c3b52291885d3cc2b10a186dc04d84a514da2e04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca864212104c20685a0d46b0a2d94e0),
(266, .endScan 0x636a68d414d489c2031b86b2831329b500078cd30a5346a76001b5b8d40a8cc6e2018dc35b018994da8184c2db882a26d46405986b3504a7136884c3b52291885d3cc2b10a186eb8082cc514da2e04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca86421c104c20755a0146b0a2d94e0),
(168, .endScan 0x352ea1a829391e842bc283b045476270801a3ba6a0a4c96ac0d35030ad14632a3a1868191ac299ad2b028ca0c86b0b5592e0),
(148, .endScan 0x1b314581629c4633428da0c858535592e043b2a5489905bd4c2190b287616506518a713688),
(146, .endScan 0x1e1a512e2932ab3006425d2e0528d92e843b2a5489905bd4c21893286d3841b0b096936a0),
(145, .endScan 0x980cb59414ca663a126198a2e29948c7406a29d04d4a6536a0),
(140, .endScan 0x183c058b529c463340682dc25c4a713688),
(138, .endScan 0x185d6083529329b301e144d7520b894688),
(137, .endScan 0x3500ea2598a6536a0),
(133, .endScan 0x2dd8419414a653660),
(131, .endScan 0x25c29b8098a713688)]),
(296, .layer 0x41044206e5809687314d92a0 0x21da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x642d1a318969caa10d281761514636634183b46d443132527035c0417444a2daae03b2a54c18905c3d49a2b10868bb05a88516637103b2a54489905c3d4a190ab0661da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac421210482041bb419c14a2da560),
(274, .endScan 0x640ea3074a89b9290d45d461198516938033a35ba0313252701d952a60c482e1ea4d158483458321742516f2702ea1602e8516637103b2a54489905c3d4a1892b0661da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac241c104c20752309a888a2daae0),
(273, .endScan 0x31a59b0a5169176005a0ba5c0a2ca6ec01661aad414e12dc41b31451162534647430c298b50622dd4e05146cb520a2e46e20a2ec16a214598dc4130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864216104820687a89b414a64a4e0),
(261, .endScan 0x2e06e0ae0517237100b30ab6a0a7096e20c28d6654188b6538005daace829990b882d19e0b0851663b106a2613034a7156d10128d566415636a62130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642161048206e78036898a7224c8),
(259, .endScan 0x28ba09b0a516536a06115a36a0a7096e20d30a289994cb462a0359a85a83116ca702d1a09b0a516536a06216a3074a85b92a0d05132a312e54da2130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482068ca89ae80a68b660),
(148, .endScan 0x16e0261a529345b3030720ba845264cce843b2a5489905bd4c2190b2874144ca8c4b953688),
(146, .endScan 0x35c3411528b29bb030624baa05264cce843b2a5489905bd4c21893287513098154b8ab688),
(145, .endScan 0xbae020b3148b6538168c26c252916ca702e1909689894da2e0),
(140, .endScan 0xb103594628b51b942d184d9094a2d94e0),
(138, .endScan 0x35c340a528b29bb02eb8088598a2d94e0),
(137, .endScan 0x2d7809b094a64a4e0),
(133, .endScan 0x2a1a0968cc95994e0),
(131, .endScan 0x2e18e16314b4e2508)]),
(276, .layer 0x210482076164165231693688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x18cb3017145a4dca01c1b2ba829b2a43430b70984a512da4e021a8d750ca6642a30a36283a314dc8ac21681b2c2525385b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2070b708b094a4d92e0),
(259, .endScan 0x3a50351594f152261b5a0582628b29b5025c15128c512de8d00d2dc2540959b31a0da202b1714d9322a1b3168a0e29c6a4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502068da096e40a68b660),
(146, .endScan 0x35a3319529c2a42c05d9503565185c8d043b2a5489905bd4c21893286d03658194a70b710),
(145, .endScan 0xa33b0682945a5332015da8b8329990a8c28d2c0f214a64bd10),
(140, .endScan 0xb0b8599828d51b840696e12a04acd98d0),
(138, .endScan 0x26a2ed2829331b282dd808339492936a0),
(137, .endScan 0x6b44ce5c0b44a518),
(133, .endScan 0x4d45c7540a8d98d0),
(131, .endScan 0x32b80b28d094dc4c8)]),
(274, .layer 0xc10482076105b2c381693688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x16843146a536b486803a612ea0a2d26e50d411aeac14cc89461b5a041352896d2702dd83045c537225084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2072a2e13094a4d92e0),
(261, .endScan 0x54eea0685368c870616cc2614a2d16d40d421aeb012937232146a03ce92b44e44403da8544c5364c8a84c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10482072ba8104d4a653660),
(145, .endScan 0xb5c2eac14cc8546170635b3028b4a4642d086c73a0a523708),
(140, .endScan 0x1b3068a2629291ba42dd808339492936a0),
(138, .endScan 0x1a8435d5828a91b8402da8b7420a4dc8c8),
(137, .endScan 0x36a2b820d4b44a518),
(133, .endScan 0x329a8168d094dc4c8),
(131, .endScan 0x3280ea3074a4dc948)]),
(273, .layer 0x610502070b1e81563144ab18 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xb90d8582929a8dc21b4148b0629a6d43405c354f505352131851a81b588a2e16e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c206d4309b094a2d94e0),
(266, .endScan 0x930cc5c294d32a1a156828d84253a9b8400ab3d750535213186c2aa05d0a2cc6e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c206ac3513094a2d94e0),
(140, .endScan 0x1b510594629345b3020d45d35809693688),
(138, .endScan 0x185a309a529329b3004d70b35809693688),
(137, .endScan 0x36ae0160b8a6912e0),
(133, .endScan 0x2a03533680a753660),
(131, .endScan 0x28d7212e80a68b660)]),
(268, .layer 0xc10482068da416e809693688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xe146746853a548981d100e8d4a6ce91501a8dad6094e352221314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502076a20b2a18a68b660),
(138, .endScan 0x1b5143a8629c2a42c36a08b50d0a6a3708),
(137, .endScan 0x36b40504d4a4d92e0),
(133, .endScan 0x28d40c72aca89c8c8),
(131, .endScan 0xd64d758094da4c8)]),
(266, .layer 0xa1048206e105d2e841693688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x500d68b314da2e1c1301aa12e29b25c542629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502070bac110d4a653660),
(137, .endScan 0x8aae12898a4de2e0),
(133, .endScan 0x35106b358094da4c8),
(131, .endScan 0x20d71a3580a4da8c8)]),
(265, .layer 0xa1050206d10699e74144a518 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x2d0263a614a693660),
(131, .endScan 0x16a60160d4a6b3660)]),
(261, .layer 0xc104c2040d35b0eb014da4c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x3056616614a68b660)]),
(259, .layer 0x8104c2065131a36b014da4c8 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_545_checked : valid 2 ((base ++ [578]) ++ [545]) t578_545 = true := by
  simp only [t578_545, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_532 : Tree := .layer 0x0 0x422b389185cd4390a1b2861159c48c2e6a1c850d942845671230b9a872143650c22b389185cd4390a1b284a90ec42617314e24ca8613b42291885d44bab10a184ed08a46217512eac428613b42a19085d44bb2a19085da150c842ea25d950c842a90ec42617350e24ca861 [(321, .layer 0xa1050206d011d1ad418b3660 0x44a2b389185cd3c10a1b2850a92ec426172f5024ca86143b4a291885d3cc2b10a1850ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a19085128ace24617350e4286ca18549762130b98a71265430c3b4a291885d44bab10a185da25148c42ea25d58850c30ed28a46217512eac42861 [(266, .endScan 0xc1eb405a14cc55c2035a16d602526e4640e740d428538727604c522b389185cd3c10a1b2845585d9d04a5237084c2a53b10985cbd40932a1845d855a505a6548584c3b52291885d3cc2b10a1840d665740514dc2e84c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca864218104c2046545dac20a8d94e0),
(168, .endScan 0x6a6e1ac0528d94e044d22b389185cd3c10a1b2845c2e3a50524dc8c8432a3cd09905bcd421892b076a05505cca711318),
(161, .endScan 0x1b5bac0ca2d1913098a45671230b9a782143650cc2a53b10985cbd40932a1840dadcac0ca654858),
(145, .endScan 0x2dd83025c532948c84c522b389185cd3c10a1b2840b8abb3a0a523708),
(138, .endScan 0x42a54bb10985cbd40932a1868da88f41492936a0),
(137, .endScan 0x28daa11e14a84b6a0),
(133, .endScan 0x55853b580a4dc8c8),
(131, .endScan 0x1518d1b580a8d94e0)]),
(296, .layer 0x0 0x8945671230b9a7821436509128ace2461734f04286ca142a4bb10985cbd40932a1850ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca8642144a2b389185cd4390a1b284ca8f1226417134e8624ac1 [(273, .endScan 0xa321add0144b723413148ace2461734f04286ca1b70830d194ca4ec2186a2ab062526e4642629159c48c2e69e0850d94330a94ec426172f5024ca861c35a158314e14d98130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2070a45dac08a4dc8c8),
(259, .endScan 0x98a45671230b9a7821436508c2ea2ccca65a91101a8b86b194cb522213148ace2461734f04286ca1a2e82bd0145670b4130a94ec426172f5024ca861a351a31a14dd44a8130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1090208617512e68a2a3708),
(161, .endScan 0x11348ace2461734f04286ca198a45671230b9a782143650cc2a53b10985cbd40932a186ea0423588a4d9ce0),
(145, .endScan 0x89a45671230b9a782143650cc522b389185cd3c10a1b2868d60d3214b44b710),
(138, .endScan 0x10a952ec426172f5024ca861),
(137, .endScan 0x4d7516608a2da8c8),
(131, .endScan 0x3616c10578c293688)]),
(289, .layer 0x610482076164165631691298 0x44a2b389185cd3c10a1b285128ace2461734f04286ca18945671230b9a782143650a1525d884c2e5ea049950c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4a2b389185cd4390a1b28625159c48c2e6a1c850d9430a92ec42617314e24ca861 [(145, .endScan 0x98a45671230b9a782143650cc522b389185cd3c10a1b2845c0dcb3a0a523708),
(137, .endScan 0x6b44ce5c0a64a518),
(131, .endScan 0x2e15616660a2a3708)]),
(273, .layer 0x4104c206d78418652944b710 0x4c22b389185cd4390a1b28661159c48c2e6a1c850d9429845671230b9a872143650cc22b389185cd4390a1b28625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908661159c48c2e6a1c850d943308ace24617350e4286ca1 [(137, .endScan 0x2d98318674a2948c8)]),
(265, .layer 0x210482040976973b01293688 0x1308ace24617350e4286ca19845671230b9a872143650c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_532_checked : valid 2 ((base ++ [578]) ++ [532]) t578_532 = true := by
  simp only [t578_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_529 : Tree := .layer 0x0 0x3b42291885d44bab10a184ed08a46217512eac428613b42a19085d44bb2a19085da150c842ea25d950c842a8f0c42617350e24ca681 [(321, .layer 0x210502045833d53d414cc850 0x8769452310ba7985621430a1da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a185da25148c42ea25d58850c30ed28a46217512eac42861 [(276, .endScan 0x199145d0631388b54009aea560538998e80bb0b9ca094ca91307a89811a92e255a8034b70c812a56cc680099dd9505168c9580bb0b9ca094ca91309876a452310ba7985621430dd06105ccb52a25309876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1410502045986acea0a654898),
(274, .endScan 0xf480e01629cb4ba836625a04c4a7156886704d40b894e2ad10c260aad4150b76321b3144a26253aa344007a633205176c75042307958094e2b7309876a452310ba79856214308174d6660b56225309876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1410442046621d6cc0a715688),
(268, .endScan 0x16b73d4129c8546006d6e72829a2e42828d83d6505344c8d00d46d53a0a8546e10b80dab9414533234034b70c422a56d464351855a505a6548584c3b52291885d3cc2b10a1875160c26a514dc2d04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca8642121050205d82ac0674a2f4888),
(266, .endScan 0x1ea6ed414d485c4031b855a02d32a4ac05d88ba505345c8d00d46d4ba0a88c6e20c2616bc415135632150d60cc13a2a9b8405d88ba505a6548984c3b52291885d3cc2b10a1875d44034a514dc2d04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca86421410502045833d5ea0a2d4888),
(168, .endScan 0x35373d4149c85461a61610352946ea640614cac4c514f44e843b54a291885d3cc2b10a1870c254e6a0a711358),
(161, .endScan 0x6a33d6505168c8980d0634598a66349d0d460ee94145a322601cc353a828b4e45435183ab4a0a654858),
(148, .endScan 0x199c10a3529390b942e02e0e645571931043b2a5489905bd4c2190b286a1ac1b304c553708),
(146, .endScan 0x34b857a82932a42c35183ba505271131843b2a5489905bd4c218932846970ab56094cc8d0),
(140, .endScan 0xe11a8c8529c50bb81e82e168d0b294688),
(138, .endScan 0x5ba6af029429b301ea2cc20d4b294688),
(137, .endScan 0x35183574a0a64c898),
(133, .endScan 0x6370a9e80a654958),
(131, .endScan 0x5a9b9ea0a721518)]),
(296, .layer 0xc104420751740f0529691318 0x10ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210ed308a46217512eac42861 [(274, .endScan 0x6785a28c8a2e42e20b709809a92937132146166ba02526e2641d952a60c482e1ea4d15848206b31d602526e2741d952a244c82e1ea50c4958342d46d053126c970261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842f2d508a46217512eac42861a108c2068c26b4630a4dc4c8),
(261, .endScan 0xa7698452310ba89756214308d285a8d0a6c94e50d45d06129293713214ed308a46217512eac42861a309ad1a129371321b502b14e2a34e44429da61148c42ea25d58850c34ed308a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2068a36334a0a4dc4c8),
(259, .endScan 0x2315617085165a9a811aa1acc0a6cc4e501ae1a8b194cb5222186b05a342526e26436155141c537227085584186b096aa6e10199ba81314d9522a130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2070d4d128d0a4d94e0),
(161, .endScan 0x2eb8082cc5328b6a05c3076878a6644a10a307a9d4151a322601dda0d0528b2d2b0285a89b414a4d92e0),
(148, .endScan 0x198a2e88628b50b942d1b078545272131843b2a5489905bd4c2190b286ac20c3584b553708),
(146, .endScan 0x1451b3c152a32a42c061ad77205272131843b2a5489905bd4c218932868c26b4630a4dc4c8),
(140, .endScan 0x19e02e0ac2a3463342ea068b094a2dc4c8),
(138, .endScan 0x1859a8c2c29a29b302e1ac0b094a2dc4c8),
(137, .endScan 0x2e129c28d0a4d94e0),
(133, .endScan 0x30b350b0b0b453660),
(131, .endScan 0x32175130b094d94e0)]),
(289, .layer 0xc10502068d74116629453660 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x198d68d602534e44436b40b02c53863650016ed5e8094e34a10c1e829a3131a51aa034b708812b56cc68035869710546ac7484c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1210542076b40ac198a71a508),
(274, .endScan 0x194c08a3529c68c7430985aee04a69c8885d28780d494d191300b5c2e8414eb52321a8c2c3a825c49b5003da4150c5166c7504c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca161054206e143d4cc0a68c898),
(268, .endScan 0xc2602b9a929a662a0a6a0638529c51ba406b2cc06a5344b71021aea3510a6546e10b851909a92d35232130b858422ae6d4642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2060d45d3580a2da4c8),
(266, .endScan 0x836646b014d3a654185a309a52d32d23030b46134a534d12e060f5a2e10a28c6e20176a2a8414f35232156c2016625aa9b842629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502068d7413314a28b6a0),
(148, .endScan 0x199145d0629350b9428d990a8c52721b1843b2a5489905bd4c2190b286ad8404598b553708),
(146, .endScan 0x1941707852932e43406435aea05672131843b2a5489905bd4c21893286a146d7420b4d48c8),
(140, .endScan 0x1e1a51ac2934633420d45d3580b293688),
(138, .endScan 0x185a309a529a29b3004d70b3580b293688),
(137, .endScan 0x30b4611e94a6992a0),
(133, .endScan 0x30b4611e94a65a460),
(131, .endScan 0x3098115cd4a6998a8)]),
(276, .layer 0x4104c206a19b186b09513b08 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x2e02a0ee85171ad086835230aca72c48b0024dae341463693a146a35cc42997128403da4150c4a6ac7484c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218109420ae02e0ecc8a719310),
(259, .endScan 0x4236a33a538d18a80aa3986a0a2ce5630686b40d1946b5262034b709902556cc6806816159c538ea9484c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542073228ba218a6a1728),
(146, .endScan 0x4cb1af029c74ca806616b2e05166571043b2a5489905bd4c218932843da415118a6ac748),
(140, .endScan 0xbb708b028d51b980696e13204aad98d0),
(138, .endScan 0x21a35d5829431bc803d84a0d9896946a8),
(137, .endScan 0x28da40a87894d4ac8),
(133, .endScan 0x2e940cc654a65c850),
(131, .endScan 0x32228ba318b4e1528)]),
(274, .layer 0x61084206e141c839a94d48c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xd0d1a8c194e246561701ae76028b8d28406635b730533225080b8653560a31c559098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502046435aee40a721318),
(261, .endScan 0x4e0a70c294e2666a144a3678528b4644c06835b7205a2d48c851a80f4a4acd3911098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1048206a146cf4a0a654858),
(140, .endScan 0x199c050b529390b9403dac00d9896946a8),
(138, .endScan 0x2ed4551828e89b8406835b7260a2d48c8),
(137, .endScan 0x2a146d746094d48c8),
(133, .endScan 0x2a146d738094d48c8),
(131, .endScan 0x33385a28c8a721710)]),
(268, .layer 0x21048206c184d6e701293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xe146745853c548980d56d4580a6c99130036b757014cb52221314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810582073980b82b0a68c668),
(138, .endScan 0x168c3313529a2a42c307ad15610a2a3708),
(137, .endScan 0x4c2cd7580a4d92d0),
(133, .endScan 0x339403b214a69c948),
(131, .endScan 0x3222d130b0e4d94e0)]),
(266, .layer 0xa1048206c1859ae701293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x466a281a94da3266182c2594629b4c9b02629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1050206dc3413314a453660),
(137, .endScan 0x3414697580a4d92d0),
(133, .endScan 0x2dc3413314a453660),
(131, .endScan 0x1e831a2e0ca4d4948)]),
(265, .layer 0xc104c2074146956b014d92d0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x2dc3441e10a65aa60),
(131, .endScan 0x6731d4094a691728)]),
(261, .layer 0xc1050206dc34116629453660 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x3438515898a6998a8)]),
(259, .layer 0xc104c207222ea261614d94e0 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_529_checked : valid 2 ((base ++ [578]) ++ [529]) t578_529 = true := by
  simp only [t578_529, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_524 : Tree := .layer 0x0 0x21159c48c2e6a1c84d194308ace24617350e4268ca1845671230b9a872134650aa43b10985cc5389329a0508ace24617350e4268ca1845671230b9a8721346509da1148c42ea25d58850c2768452310ba89756214309da150c842ea25d950c842ed0a864217512eca86421 [(321, .layer 0x21054206d436104c9968ba60 0x8549762130b97a812653409128ace2461734f04268ca143b4a291885d3cc2b10a1850ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a190861525d884c2e629c4994d02a912ec42617314e24ca6818945671230b9a872134650c3b4a291885d44bab10a185da25148c42ea25d58850c30ed28a46217512eac42861 [(168, .endScan 0x1b0b4412e2916ca7021daa5148c42e9e6158850c330a701352998d2742e184c2c4512daae043b54a291885d3cc2b10a186ea069909494dc2d0),
(161, .endScan 0x4c2a53b10985cbd409329a070ba8ce0a5168c8984c522b389185cd3c109a32846b4ea340ca654898),
(146, .endScan 0x2152a5d884c2e5ea04994d023518cd602926cd702e630aa0b8988b6a0),
(145, .endScan 0x4c2a53b10985cbd409329a040baa9b314a84b6a0),
(137, .endScan 0x36a2a104d4a4d92e0),
(133, .endScan 0x16145c7580a4dc8c8),
(131, .endScan 0x15385c04d4a8d94e0)]),
(296, .layer 0x0 0x1128ace2461734f04268ca142a4bb10985cbd409329a048945671230b9a782134650a1da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427698452310ba89756214308ed308a46217512eac42861 [(274, .endScan 0x14ed308a46217512eac42861a7698452310ba8975621430d2a33cc18905c4d39a2b09069519e60c482e269cd1584834a8cf3062417134e68ac241a5467983120b89a73456120d3b4c2291885d44bab10a1869da61148c42ea25d58850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8434ed308a46217512eac42861),
(273, .endScan 0x82e176b01453663413148ace2461734f04268ca1146d46ae14d384c4130a94ec426172f5024ca681b701866694548dc413148ace2461734f04268ca1c0da36a214e24d98130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864212104c2065c35106a8a2da8c8),
(259, .endScan 0x98a45671230b9a782134650db86220cca69c56109854a762130b97a81265340e1ad128d0a29b45c00b5a2e7014cb526213148ace2461734f04268ca1b461366294e344a8130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2070d60b42d0a2dc4c8),
(161, .endScan 0x130a94ec426172f5024ca68189a45671230b9a782134650cc522b389185cd3c109a3286e182b6058a8d92e0),
(146, .endScan 0x2152a5d884c2e5ea04994d035128ace2461734f04268ca1),
(145, .endScan 0x4c2a53b10985cbd409329a065c35106a8a2da8c8),
(137, .endScan 0x35c1910558a6a3b08),
(131, .endScan 0x30d60b43d0b294688)]),
(289, .layer 0xc10482068da416e819691298 0x44a2b389185cd3c109a32850a92ec426172f5024ca68144a2b389185cd3c109a328625159c48c2e69e084d194312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c2a4bb10985cc5389329a0625159c48c2e6a1c84d1943128ace24617350e4268ca1 [(145, .endScan 0x4c2a53b10985cbd409329a046a36a688ca70a518),
(137, .endScan 0x36b40504d4a4d92e0),
(131, .endScan 0x2e15616660a2a3708)]),
(273, .layer 0x2104c206c184d6e5012da4c8 0x225159c48c2e69e084d1943128ace2461734f04268ca142a4bb10985cbd409329a0625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8430a92ec42617314e24ca681 [(137, .endScan 0x4c2cd7580a4d92d0)])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_524_checked : valid 2 ((base ++ [578]) ++ [524]) t578_524 = true := by
  simp only [t578_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_532 : Tree := .layer 0x0 0x3b42291885d44bab10a185da1148c42ea25d58850c2ed08a46217512eac42861768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ca90e26417350e8642ca1 [(289, .layer 0x4104c2070b6681cc29691298 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108 [(274, .endScan 0x310a6b4629951b9435036aac04a4dc8c86a06d1580b45b5610b84a305a14cd4dc202ece8a862622e46803d46a660536949484c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1810582075036aab20a523708),
(268, .endScan 0xd46546b01293723201e18a9a829b92d283602a305c5388b760662ea2e08a6644e10a36431829a93723202ed28a8625a31b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864216105020709750ae04a4dc8c8),
(266, .endScan 0x76a26a214ca4dca02ec15d602526e46405983d750532948c831aea3510a29c2e201760ae941293723217094607429aa5b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610502046b059abc0a64a518),
(146, .endScan 0x1b416901e2ab4a42c05c16a3565429c8c843b2a5489905bd4c21893286e128c81d0b54b710),
(145, .endScan 0xa25598c2944bd234182b857812ab90a8c05d82b8ca0a4dc8c8),
(140, .endScan 0x33b351a82917138426146ab404d4d98d0),
(138, .endScan 0x1b3a018262aa70ba804d46b3580a2da4c8),
(137, .endScan 0x6b0599dc0a2da508),
(133, .endScan 0x35036a5580a4dc8c8),
(131, .endScan 0x20b7615680a2da8c8)]),
(274, .layer 0xa1088206d034c9832958b710 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x2d634c06a532e250809a8d4cc0a69b32a0b741841a94cb6942185d4694328a2e4680622cc26a534dd3104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10842085c16a26aca29c8c8),
(261, .endScan 0x18365750532dc8a80d285adc0a65b911002dda6ac188a4dc21700f27a828b9158401585d2e0538da3604c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2076b402c598a694858),
(145, .endScan 0xb6a251314cb7542016c23a2628b2ad8c01d46b23c0a694358),
(140, .endScan 0x185d4655829191b8405d9d12a18945c8d0),
(138, .endScan 0x1a81b555828a91b842d130cc2b0a393708),
(137, .endScan 0x5794c2614a2ab708),
(133, .endScan 0x26b40c4688d4d98d0),
(131, .endScan 0x5c16a1578a323708)]),
(273, .layer 0x2105420691ad6368114cc8d0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xa86b06d4188b713219818a97029c4ed300078abb505332272850f51b508a6644e1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2046545cf504a721518),
(266, .endScan 0x4e61701a94ca72521b2a01a2e2d390a8c03c2e3560533227280ce8bb504a6a42e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141044206a17663414a2d48c8),
(140, .endScan 0x198b90b702999138406945cb504c4d98d0),
(138, .endScan 0x1a3a310352a270ba82ad46804d4a2dc4c8),
(137, .endScan 0x2897661614a2d48c8),
(133, .endScan 0x36540358b8a721518),
(131, .endScan 0x2a1ad63680a2d48c8)]),
(268, .layer 0x610482066146aae8094d98d0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x35831a18c5352b8503a34a36a0a69c2620785176b014cb52221314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502046766a16a0a2e2708),
(138, .endScan 0x12e18878529a95c2818d750b510a2e2708),
(137, .endScan 0x695dc3508a31a8c8),
(133, .endScan 0x2e00e8d6a0a722a58),
(131, .endScan 0x26143d7580b293888)]),
(266, .layer 0x610442045836b355012da4c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1ad016d614cb7222006d6ad282996e4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482074746204d4a4e1750),
(137, .endScan 0x5836b3580a4d92d0),
(133, .endScan 0x26b40d468894d98d0),
(131, .endScan 0x1d1a0d60d4a4cc650)]),
(265, .layer 0x4104c20456363669412936a0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x4d46accc0a4d9950),
(131, .endScan 0x4dad58580a2da8c8)]),
(261, .layer 0x610542066b40d48d114d98d0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x26b40d50d0a2da8c8)]),
(259, .layer 0x410542068d6612ccc1293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_532_checked : valid 2 ((base ++ [577]) ++ [532]) t577_532 = true := by
  simp only [t577_532, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_530 : Tree := .layer 0x0 0x3b42291885d44bab10a185da1148c42ea25d58850c2ed08a46217512eac42861768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ca90e26417350e8624ca1 [(289, .layer 0x41054206502ed66701691298 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108ed308a46217512eac42861 [(268, .endScan 0xa7698452310ba8975621430d3b4c2291885d44bab10a1856170b20c5328b7605bb0108b8a6a16e20a32d81829a937232005d71b832a22e4682629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610442060d46b3580a2da4c8),
(266, .endScan 0xda31454314dc36140319a8d442d16d294288c6bb50532948c85bb0110b8a6626e10d421b594129372321709460b425aa9b842629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c204262ed7520a523708),
(148, .endScan 0x168cc64352a34642c05d806b3a542ac8c843b2a5489905bd4c2190b286e128c42d0b553708),
(145, .endScan 0xb0af5b8145c8546174a064352896e46835086d4ca0a4dc8c8),
(140, .endScan 0xc8d4682c292663d420d46b3580b293688),
(138, .endScan 0x35a80d9d29191b8433142d6e20b521710),
(137, .endScan 0x34185b3580a2da4c8),
(133, .endScan 0x28384a36b0a2da4e0),
(131, .endScan 0x2d232c20d0a4d9ae0)]),
(276, .layer 0xa104c206d7809b0549513708 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x98d7b40534e995001352f6a0a69a90d0d631831a9451b234005d5ed442997128401dac628c534e53104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1050207598068578a2ac8c8),
(259, .endScan 0x2e740d468532d488851b5a1cc0a65a9110a357841714595226005d56d602d14e46436215604c538ea3604c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206d198ca0d4a68c858),
(145, .endScan 0x16b35cc14599546003ca6d602996ad8401c1e520d4a6ac358),
(140, .endScan 0x185d4655828a91b8400baadac0ca29c8c8),
(138, .endScan 0xf1a061a529470ba82dd808c2b89513708),
(137, .endScan 0xdaca9d18a2a3708),
(133, .endScan 0x33946068c8a719950),
(131, .endScan 0x2660dc0688b4e9950)]),
(273, .layer 0x210542068d41cec5814d48c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xc8d1a817169c8546086c287662994e4a403da8568c533227085c06b33a0a2a16e2098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10442068d466a5c0a2d48c8),
(266, .endScan 0xd9d0451314e245d8016b86b283116e2640562ed7205332270800eed7540a6644e1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104c2042c2bd4dc0a721518),
(140, .endScan 0x19bb51a829a90b882bd46804d4b294688),
(138, .endScan 0x2ed4095e29189b8430785b2e40950b710),
(137, .endScan 0x2ad85b0098a2dc4c8),
(133, .endScan 0x2a146cee80a2d48c8),
(131, .endScan 0x32346d40aca721518)]),
(268, .layer 0x410442065184bb5701293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x30946745c532d488801aececa0a65a9110c2e344b814d952261314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104820589ad1b0b0a4cc650),
(138, .endScan 0x351a9d6029b4a42c2dd808c8b8a50b710),
(137, .endScan 0x25184bb580a4d92d0),
(133, .endScan 0x26b40c4688aada8c8),
(131, .endScan 0x35784a05c894e1710)]),
(266, .layer 0xc10882070742d45c614e1710 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x7adc061614d332141b594510629a6c9882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10902086b5019674a323708),
(137, .endScan 0x358d0c18d4a2ac8c8),
(133, .endScan 0x36728a20b8a293708),
(131, .endScan 0x30b93a25c0a68c858)]),
(265, .layer 0x410582074185b33b01293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x59a899d80a2da588),
(131, .endScan 0x18b71836a0a4e1710)]),
(261, .layer 0x410582040d35d64ac1293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x35829d4098a4d98d0)]),
(259, .layer 0xc10502075781940b914e1710 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_530_checked : valid 2 ((base ++ [577]) ++ [530]) t577_530 = true := by
  simp only [t577_530, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_524 : Tree := .layer 0x0 0x1da1148c42ea25d58850c2ed08a46217512eac42861768452310ba8975621430bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(289, .layer 0x410582070ba5835819691298 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108ed308a46217512eac42861 [(274, .endScan 0xa7698452310ba8975621430d3b4c2291885d44bab10a1846832d6504a4dd8c85bb0108b8a6a16e20b950351a14ca8dc2005d71b8429a31b882629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141058206e034cdd80a44ab18),
(266, .endScan 0x570da0a214caadc202e1b55602526e4643502ead605372131048350f614949951d0b760221714cc4dc2130a35d0226a6d4642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542058b7614e10a4e2708),
(148, .endScan 0x198ba857029990b8836162158c556a131843b2a5489905bd4c2190b2866146a7408d4da8c8),
(146, .endScan 0xc1d18c98155385d4185b308352926c97020d46b3580a2da4c8),
(145, .endScan 0x17006e1732a22e46820dad18d10a8da4c8),
(138, .endScan 0x3514e7852a34a42c2dd80888b8b50b710),
(137, .endScan 0x30b660a0d4a4d92e0),
(133, .endScan 0x5c36a8d80a4dc8c8),
(131, .endScan 0x30ba583580a2da4c8)]),
(276, .layer 0x610442066146a6e8114da8c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x6b63c350532e250801b239d80a71ab4c0a35c1bc2945c89421b0b18b462997128400baada885a2a37084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642161050207616216b18a6a1318),
(259, .endScan 0x358310c5c5352a8580968374c0a29b51e07851adcc145489c2181d18a3529a7119400babdac0532d48884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502046765c3540a2e1710),
(146, .endScan 0xce0c431a94d4a6540340755a828a6e47400baadab10a2a3708),
(145, .endScan 0x150cf078428caa5642d18c1b20ca70bb10),
(138, .endScan 0x12e18878529395c2818d750b51094e2708),
(137, .endScan 0x4b41ba60894da8f0),
(133, .endScan 0x2e00e89ea0a723a50),
(131, .endScan 0x6b5ac3580a29c8c8)]),
(274, .layer 0x610442065184bb55012da4c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(265, .endScan 0xb5e1301a94cb894213519118529b8ac2c0d036b858536625185c289acc0a65b4a1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610482065184bb580a4d92d0),
(261, .endScan 0x170b90ba14cb72220341560f528b85c5430746a2e84a4e171001aecad80a65b911098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10882070746a45d0a4e1710),
(145, .endScan 0x2bb5d4829b90a8c287859b580a293708),
(138, .endScan 0x351a9d6029b4a42c2dd808c8b8a50b710),
(137, .endScan 0x25184bb580a4d92d0),
(133, .endScan 0x26b40c4688d4da8c8),
(131, .endScan 0x189ad1b0b0a4cc650)]),
(273, .layer 0x410502060bac18e629893688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(266, .endScan 0x6730d650532917280b86cad80949b9190570da81614da84c61314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050206898dc06aca45c8d0),
(138, .endScan 0x185a31b3029b4a42c2dd80898b8950b710),
(137, .endScan 0x30b66420d4a4d92e0),
(133, .endScan 0x5c3654d80a4dc8c8),
(131, .endScan 0x30566a20b8a2d94e0)]),
(266, .layer 0xa1048206dd8089917150b710 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1a0aaecc14cd722216ec02c2529c6c9502629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610582068d853a3a0a694858),
(137, .endScan 0x351aca2318a691318),
(133, .endScan 0x26b40d468894da8c8),
(131, .endScan 0x18d94a0674a2a5708)]),
(265, .layer 0x610482076160aa4a314d92d0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x6829c83d4a713868),
(131, .endScan 0x341ad83580a2da4c8)]),
(261, .layer 0x610542066b40d48d114da8c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x26b40d50d0a2da8c8)]),
(259, .layer 0x4105820741ad833941293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_524_checked : valid 2 ((base ++ [577]) ++ [524]) t577_524 = true := by
  simp only [t577_524, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_522 : Tree := .layer 0x0 0x1da1148c42ea25d58850c2ed08a46217512eac42861768452310ba8975621430bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(289, .layer 0x410582075106d658c1691298 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210bb4c2291885d44bab10a185da61148c42ea25d58850c2ed308a46217512eac42861 [(148, .endScan 0x640ba513149331ea185bb08252926c97004d46b3580b293688),
(146, .endScan 0x198a16b7029990b883601d96e05469131843b2a5489905bd4c218932873141d6e40b522708),
(145, .endScan 0x146a18d592a2ca46404da8b3580a2da4c8),
(140, .endScan 0x35b865432a34642c00dad99504b513708),
(137, .endScan 0xea2ca30d0a4da2e0),
(133, .endScan 0x35106d6580a2da4c8),
(131, .endScan 0x3662ca20b8a4ca660)]),
(276, .layer 0x410442045836b35701293688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(265, .endScan 0x36940b05c5370a4580ce81add0a65c4a10a35c0bc294dc8942170166133299a528c2d130cc584a58b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610482045836b3580a4d92d0),
(259, .endScan 0x6740d6e8532d48886d28160b8a6e225309851add012936634006d6bd602996a44400376bac0536548984c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181048205d1a0d60d4a4cc650),
(146, .endScan 0x5bb1d6029b4a42c2dd06106a5369131843b2a5489905bd4c21893286d130cc1b0a58b710),
(145, .endScan 0x142d46d4129b90a8c2d636830a8a30b710),
(140, .endScan 0xb0a2ed6029b4642c26146b7404a4d98d0),
(137, .endScan 0x5836b3580a4d92d0),
(133, .endScan 0x26b40d4688a2d98d0),
(131, .endScan 0x1d1a0d60d4a4cc650)]),
(274, .layer 0xc10842070741d45ca14e2708 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0xc1d1b51614e329181b59451062996d2841502cd5e05166651851b0b6098a65b4a1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610942085da812b98a691318),
(261, .endScan 0xba50c61a94d332140341ad7a828a6646826140bac2564da8c802b5134c0a75b465098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10882070742d45d0a2e1710),
(145, .endScan 0x146a3397028a6a46428d85b0398a293708),
(140, .endScan 0x146ce89a82934642c2e035993a09513708),
(137, .endScan 0x4a2eae64094ca8f0),
(133, .endScan 0x36728a20b8a293708),
(131, .endScan 0x2e445a260ca6b4858)]),
(273, .layer 0x410582074146d2d701293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(268, .endScan 0x7acbb504a4e17106605c54c0a75390d05760261294daa4c61314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10842060d43a4578a5168c8),
(140, .endScan 0x2ed42d6029b4642c05da886b18a513708),
(137, .endScan 0x34146d2d80a4d92d0),
(133, .endScan 0x2d5a0070d4a8d94e0),
(131, .endScan 0x7a9976a0a4e1710)]),
(268, .layer 0xa10442045da886a631513708 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0xc251ab1714cb52221b516b02629c689502629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c2046b585b580a68c858),
(137, .endScan 0x3501e568d0a6a1318),
(133, .endScan 0x26b40d4688a2da8c8),
(131, .endScan 0x2d7841b21494e1710)]),
(265, .layer 0x610582075106d645414d92d0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x35106d2d80a2da4c8),
(131, .endScan 0x36958160b8a70a458)]),
(261, .layer 0x410582074146d2b941293688 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x3562cd4098a4ca660)]),
(259, .layer 0xc1050205ea34a26a114ca660 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_522_checked : valid 2 ((base ++ [577]) ++ [522]) t577_522 = true := by
  simp only [t577_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t529_522 : Tree := .layer 0x0 0x3b42291885d44bab10a185da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(265, .layer 0x61048206bd10c451a14d9b10 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x10dab94518a2e1518),
(131, .endScan 0x2d81e98614a70a458)]),
(261, .layer 0xc104c20705667461612994e0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x17701a6b0a4ca760)]),
(259, .layer 0xa1050206bd44c205714ca660 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t529_522_checked : valid 2 ((base ++ [529]) ++ [522]) t529_522 = true := by
  simp only [t529_522, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child580 :
    ∃ cs w, frontier (base ++ [580]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [580]) ++ [b]) t = true := by
  refine ⟨[560, 552, 545, 529, 521, 515, 322, 321, 304, 296, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0x33a291885d44bab10a18419d50c842ea25d950c84222bb10985cd4390b29a048aec42617350e42ca86133a291885d4c3ab10a184, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t580_560_checked⟩
  · exact ⟨_, t580_552_checked⟩
  · exact ⟨_, t580_545_checked⟩
  · exact ⟨_, t580_529_checked⟩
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
  · omega
  · omega
  · omega
  · omega
  · omega



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child578 :
    ∃ cs w, frontier (base ++ [578]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [578]) ++ [b]) t = true := by
  refine ⟨[552, 545, 532, 529, 524, 521, 517, 321, 296, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0x19d148c42ea25d58850c267452310ba897562143099d50c842ea25d950c842cea864217512eca8642100ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t578_552_checked⟩
  · exact ⟨_, t578_545_checked⟩
  · exact ⟨_, t578_532_checked⟩
  · exact ⟨_, t578_529_checked⟩
  · exact ⟨_, t578_524_checked⟩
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
  · omega
  · omega
  · omega



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child577 :
    ∃ cs w, frontier (base ++ [577]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [577]) ++ [b]) t = true := by
  refine ⟨[532, 530, 524, 522, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0xce8a46217512eac4286167452310ba8975621430b3a291885d44bab10a1859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210833a291885d4c3ab10a1859d148c42ea61d58850c2ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t577_532_checked⟩
  · exact ⟨_, t577_530_checked⟩
  · exact ⟨_, t577_524_checked⟩
  · exact ⟨_, t577_522_checked⟩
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
private theorem child532 :
    ∃ cs w, frontier (base ++ [532]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [532]) ++ [b]) t = true := by
  refine ⟨[521, 274, 273, 266, 265], 0x1d9148c42ea61d58850c2ec8a46217530eac428611d9148c42ea61d58850c233aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210bb2291885d4c3ab10a184a8ec26417350e8642ca1, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child530 :
    ∃ cs w, frontier (base ++ [530]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [530]) ++ [b]) t = true := by
  refine ⟨[521, 517, 273, 268, 266, 265, 261, 259], 0x67543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba89765432108a8ec26417350e8624ca1, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
private theorem child529 :
    ∃ cs w, frontier (base ++ [529]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [529]) ++ [b]) t = true := by
  refine ⟨[522, 266, 265, 261, 259], 0xce8a46217512eac4286167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a19084ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t529_522_checked⟩
  · omega
  · omega
  · omega
  · omega



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child522 :
    ∃ cs w, frontier (base ++ [522]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [522]) ++ [b]) t = true := by
  refine ⟨[265], 0x76452310ba9875621430bb2291885d4c3ab10a184cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842ec8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · omega



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child521 :
    ∃ cs w, frontier (base ++ [521]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [521]) ++ [b]) t = true := by
  refine ⟨[259], 0x19d148c42ea25d58850c2cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca86421, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · omega


private theorem all_children : ∀ a ∈ [580, 578, 577, 532, 530, 529, 522, 521],
    ∃ cs w, frontier (base ++ [a]) w = some (0, cs) ∧
      ∀ b ∈ cs, 522 ≤ b → ∃ t, valid 2 ((base ++ [a]) ++ [b]) t = true := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child580
  · exact child578
  · exact child577
  · exact child532
  · exact child530
  · exact child529
  · exact child522
  · exact child521

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem top_frontier : frontier base 0x32291885d4c3ab10a1859148c42ea61d58850c232291885d4c3ab10a18432291885d4c3ab10a1859148c42ea61d58850c2c8a46217530eac428616452310ba98756214308 = some (0, [580, 578, 577, 532, 530, 529, 522, 521]) :=
  by decide +kernel

end E19InsideLow

open E19InsideLow

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  apply finish ?_ all_children
  intro a ha hm
  exact frontier_mem (tail := []) ha (by simpa using hm) top_frontier
