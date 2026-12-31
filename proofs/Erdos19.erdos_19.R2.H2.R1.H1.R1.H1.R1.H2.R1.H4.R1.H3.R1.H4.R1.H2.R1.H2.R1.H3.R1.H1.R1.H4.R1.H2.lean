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
        ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [a]) ++ [b]) t = true) :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro tail hs hm ⟨⟨hout,h2,h4,h5⟩,hlab⟩
  obtain ⟨ts, heq, ht⟩ := prefix_data hs hm hout h2 h4 h5
  have hs' : Shape (base ++ ts) := heq ▸ hs
  have hm' : Maximal (base ++ ts) := heq ▸ hm
  have hlo := Shape.lo hs'
  have hhi := Shape.hi hs'
  simp only [base, List.length_append, List.length_cons, List.length_nil] at hlo hhi
  rcases ts with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try simp at hlo
  have hb : b < 522 := by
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

private def t580_521 : Tree := .layer 0x0 0x1da1148c42ea25d58850c20ed0a864217512eca86421 [(322, .layer 0x41044206d58098652968b660 0x8769452310ba798562143088976543210ba9786543210951da2448c2e269c84d19421d51a608c42e269d9448d02ed128a46217512eac42861 [(289, .endScan 0x36b00b28c5365a4600b30a76a0a6d39110c2cc2e1612994da81b0ac5a463126a46436b00b05c5168b6a05bb01309494ca6d401a5d45c094da7222130ed48a462174f30ac42861b701361294da64a8180971b3029b2d2b018d18c86853a8da604c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca86121050206d9807b074a454858),
(276, .endScan 0x2915da2448c2e269c850d94348aed1224617134e4286ca1a4576891230b89a72143650d22bb4489185c4d390a1b286d1b05a0a5170b710522bb4489185c4d390a1b284583539d05345c9904c3b52291885d3cc2b10a1846ba8b3025345c8d00d4659504a70b91d003578cb81293523a1314eca86421752f0ca864212104820467751660ca2d4888),
(273, .endScan 0x11d751a029b8ca9406941c86a5369c86851b513314950a6d40d8562d8312935232170172b302994e4642a1b0ba025475370808aed0614a2d46cd09876a452310ba7985621430eb051b0b0968b49c01aa1aea095198dc4004cf54e829e464342629d950c842ea5e1950c842eca935042617152e24ca68121048204037697580a6536a0),
(261, .endScan 0x375032d414e1723402ca34d5025389bc436a03421c5171db1001b554e80a6cb9150d40d663418994da80260f2d6028972d68059855b505365c8504c3b52291885d3cc2b10a1845c329ac04b519ad05d40d3504c4ca6d40236a2a8314dc68ca1314eca86421752f0ca86421a105020759403b50ca4d48c8),
(193, .endScan 0x31b516118a6ca915023612ca3145c4daa18474623529b2a45418d46706a512d48a84c3b52291885d3cc2b10a1858bb0b302536548a843b4d2291885d3cc2b10a1850790bb0aca8cc868),
(176, .endScan 0xc681ac6314918dca10ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186ec059a884a6536a0),
(168, .endScan 0x3619d12a2933642c06a33a2645169c8680b8667540a8cc56301b096e8c14cca932035b85c8129c4e4640657516604b45c8d0),
(161, .endScan 0xcd80b858526636a84c06366a0a6d3b110d08c289714998daa034ba8b8129b4e4442d7809b094a453660),
(148, .endScan 0xe606b30a5246372843b2a5489905bd4c2190b284696e17308b29c888),
(146, .endScan 0xe580a358516a372843b2a5489905bd4c218932868da0b88b0a6536a0),
(145, .endScan 0x795030c6951a85ca1a8a86d412a351b840694dc2e10b51a4c8),
(140, .endScan 0x1a8b46d1029b2e42836158b6118a4d48c8),
(138, .endScan 0x34a330b528b4e43430b30b88b0a6536a0),
(133, .endScan 0x3694036b18a4d48c8),
(131, .endScan 0xdd80b3510a6536a0)]),
(321, .layer 0x2104c205d130b9ea214ca460 0x8769452310ba7985621430912eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a184ed128a46217512eac42861 [(296, .endScan 0xd68d441312994da802b062da82538b58c2dc3078585170a5180bb163510a2e54a301a0172d612994dd8146b84d052998d26430ba8328453c9c8c8503612ea8a71325c09876a452310ba79856214308d689b504a70b49c098a76543210ba9786543210cc53b2a19085d4bc32a19085d9522a4c482e2a5cd158482eca915262417152e68ac42141044207614530598a6536a0),
(276, .endScan 0xd28b96a0b4ca90b01a8073d614d466c4146b8498525a8d26406a1e9a82544e1ad0612e14d08a78b91a0a1ec2e1614542dc40341723a82d32a4ac261da9148c42e9e6158850c3467859812aa2e46830a2e5a825385c8d04c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca12105020589750b50ca2d4988),
(274, .endScan 0x1b5d5ca0a68b90a01651aad0129c4de20f52061ac29a8ab8408c33b350514d48e85c05b8ac0a7139190b581361495164dc2185bb042531329b30261da9148c42e9e6158850c236b7094129a2e46805bb0382a546637104c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14104420683a51b0b0a6536a0),
(268, .endScan 0x5db4a2c04a713688414207654a72bd190d40d2d58145c2dc4035a2658525389b8436144b60c4b51a4c80d43d3508a85c55901ae19aa2129c46c6130ed48a462174f30ac42861173842a3145c6acc035c25b8131329b502629d950c842ea5e1950c843314eca86421752f0ca8642181054205897057404a7117a8),
(266, .endScan 0x8c1d782c5386c95021b2c1d1094e3b610d40c6c58145cadc4168983d8425329d501ea80c3585330d71000aeaf50897139310c2dd841292994da8130ed48a462174f30ac42861b708c057145a8ccc036b44a2625329b502629d950c842ea5e1950c843314eca86421752f0ca86421410582070b7610894a6536a0),
(176, .endScan 0x12e7851a1499711a10ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845d289b504a6536a0),
(168, .endScan 0x32033b2e2932e43406c017758527195280b8e74610a4e56a10a35c268294cc6932185d4194229e4e46406d6e42504b45c8d0),
(161, .endScan 0x30b76104a5168b6a061062edc0a2d39150c2dd8482945a2da8184ba874129e4e44430b650b0d0a653660),
(148, .endScan 0x3037509d054c6371043b2a5489905bd4c2190b28509750f508b29c988),
(146, .endScan 0x35036a550546a370843b2a5489905bd4c218932868c2e12634b51a4c8),
(145, .endScan 0xd85560a3145c2dc402ec0d50628b95b8828dae22094a6536a0),
(140, .endScan 0x184193a2e2932e4343083155dc094d48e8),
(138, .endScan 0x1b5a2830629389b8435846168d0b51a4c8),
(133, .endScan 0x5946a8e80a713788),
(131, .endScan 0x35346a2098a6536a0)]),
(304, .layer 0xc10442075c28846b116536a0 0x10ed28a462174f30ac4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864213b4c2291885d44bab10a185da61148c42ea25d58850c2ed308a46217512eac42861 [(259, .endScan 0xa7698452310ba8975621430dc409b0b0a6d58d10a7698452310ba8975621430858e82dc0a6e54e10182d2d1894dca9c21851727a82544e46429da61148c42ea25d58850c34ed308a46217512eac42861a7698452310ba8975621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10942046174ad8d0a45c468),
(168, .endScan 0x1b078415429b46d3000acdd3205469e8685186a7050a6e54e101ad1a6a194cb8942181c2c1ab2997129406b44cf508a8992e0),
(161, .endScan 0x35c06844a5368d6a0601e366a0a8d3b110c3415d8314cb2958035a33d442997128406968cb50ca8992e0),
(148, .endScan 0x30a2e53505166371043b2a5489905bd4c2190b2846b465a50ca29c8c8),
(146, .endScan 0x1ec05390853aa570843b2a5489905bd4c218932868b865a830a6a3708),
(145, .endScan 0x1aaa36a214598dc4146382d0528b95b8806a60d7508a6a3708),
(140, .endScan 0x130770c152a32ec283009eb31a0c4d58c8),
(138, .endScan 0x180a731352934e43434228c358ca4ec4c8),
(133, .endScan 0x34c0546e0cb4d4948),
(131, .endScan 0x31b5528d09453760)]),
(296, .layer 0x4104c204655ea2cc0945c8d0 0x21da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8420 [(276, .endScan 0x357a8b3028a2e4682e1065706518e1ad06a03b82b094d47a10196625c094d396c21702c519c28ab1e881d952a244c82e1ea50c8558385746d443132d230261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac421410442070ba83620cac9c8c8),
(274, .endScan 0x1a8c2cc2529a29b3036a10b58c4c4d48c86b46108d4a68c6e20174c3540969a86c6140d85b9428b31b881d952a244c82e1ea50c4958346946c2c2d32d230261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac241810882040bb59740ca2ca4e0),
(273, .endScan 0x1ec06aa0a516a172831ac43614a2d42e50b7019e161299894602e9a8d4225351b842e1465468516637105c26088d4a2ec6e20170566d414e14d98130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864216104820707691b510a662518),
(261, .endScan 0x6c16744a5165c8a86b446305494d47a10d844c0a714e396a2005cb3ba028b2e45406c1cb7405a32a4c86a221b0aca65c5610c05956d414e18d94130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10942046a0e744c8a69c868),
(259, .endScan 0x26a18d660516998a86b4610538a7146d10174cc6a8129a86c6185da894428b29b5004d6e1ac0532a3688617506c40b5939190a35a26cc14e344a8130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542068d687b440a68c858),
(161, .endScan 0x35a3080ea538a36880d4696e04a7146d101b47458314596958198c1c13128d4ed5028998d70b0a65a460),
(148, .endScan 0x30b28d9d05146371043b2a5489905bd4c2190b2870ba83620cac9c8c8),
(146, .endScan 0x36a28328c526a370843b2a5489905bd4c218932846d651740ca2e24c8),
(145, .endScan 0xb70c18c6149a86c602e998d4129350d8c30bb51288c945a4e0),
(140, .endScan 0x35970b9028b31b8805d331aa04a6a1b18),
(138, .endScan 0xf21461ac28b94b8805c26baa20a6a3708),
(133, .endScan 0x36a1036b18c4d48c8),
(131, .endScan 0x35a3511898945a4e0)]),
(289, .layer 0x2104c20687321ae161453660 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x1b0a1d96025351e4436a21085c538e1ad06c2ca2c18969c4990c2e2258114f386b4004cb53a829a664742e14654685330b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14105020709750eb04ac9c888),
(274, .endScan 0x1b5a2882629a29b303082bbb504a69c8880d48b86b0a6a26e10d850ed231513523217016e23429a89b842e1463468535137084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca14104c20687a51b0b0a28b6a0),
(268, .endScan 0x16615ed4129a722218510bd9029c72d28351750168516637100d29cc0d494d39150c2d8368292d38932185c84b0129e715642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642141050204694676e04a69c888),
(266, .endScan 0xee034ca94e19594004d6e7a82534e444151a61a82546ab7086d68a209894d16d401aa170d614cc2dc4006aeed422634e4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410582070b7610894a68b6a0),
(148, .endScan 0x2e16e12605346365043b2a5489905bd4c2190b28709750eb04ac9c888),
(146, .endScan 0x36b45060c526a370843b2a5489905bd4c21893286e028d2ccca2e24c8),
(145, .endScan 0x636b9082945a85ca002d31ba828b51b9430b6113614a68b6a0),
(140, .endScan 0x184b83b062932d43405d55c310cc4d48c8),
(138, .endScan 0x4d4e7a82934e43434b46101d4b4e24c8),
(133, .endScan 0x3082ba76a0a69c888),
(131, .endScan 0x2e1a8ce580a662458)]),
(276, .layer 0x21050204695dc2e61129c888 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(259, .endScan 0x358310e0a53ca9898282dc3580a2d46f10d44236b0169386b4031426b7029b9518c2d1867a0a5328c8984c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864218104820741750ab80ac63650),
(146, .endScan 0x24c30216a536a995843b2a5489905bd4c21893286d186598b0a30b710),
(145, .endScan 0xb855809a945c4dc2032135b8129b94a8c28d74068c8a70b710),
(140, .endScan 0x2eca097029b3152c30b8895c08ace1ad0),
(138, .endScan 0x16e1880b429b50d8c2e14691e1494e24c8),
(133, .endScan 0x2e2260a8cca8e1ad0),
(131, .endScan 0x3d7562cc0a45c850)]),
(274, .layer 0xa108c20ad030d338694e24c8 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x1751aa1314d972141b00ac0ae25395b8420c1a9a905671da88006e5ae80a6cb915098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810542076b4506218a6a3708),
(145, .endScan 0xb51a03a94dc654a1700b5b3028b89b842d030c73b0a513708),
(140, .endScan 0x185b46d1029b2e42836143b6118a4d48c8),
(138, .endScan 0x34a0e0b529b4e43405c46a1eb0a513708),
(133, .endScan 0x3694216b1894d48c8),
(131, .endScan 0x28c2e12b98a463650)]),
(273, .layer 0x2104c2044d4d786a214e24c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x351621b504a6a370860c42b6a0a71cb4a07808a8b3145dc9c21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502045d62c3504a6a3708),
(266, .endScan 0x25c1c18545398aa586d68a841894d46e10435d451a145a8dc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10902058c2c5b034a6a1728),
(140, .endScan 0x2eaee1a02932e42805d55c340c94d48c8),
(138, .endScan 0x34a19c352934e4342c1adc331094e24c8),
(133, .endScan 0x6943390d4a69c868),
(131, .endScan 0x2d196624c0a663a50)]),
(268, .layer 0x210542045d55c342194d48c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x5a88701994e296961a8ba805e29c2a44c2629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045d5dc3440a65c850),
(138, .endScan 0x8610ed5829c52d2c3517500ad0a663710),
(133, .endScan 0x20c19d3540a71da50),
(131, .endScan 0x59855b3a094d48c8)]),
(266, .layer 0x610582046b85d23a414e24c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x6385c8565385c9504c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1090204694338654a69c868),
(133, .endScan 0x36940aab1894d48c8),
(131, .endScan 0x1cc80bb094a665650)]),
(261, .layer 0x61050207694206d6314d48c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x359430b6a0a65c850)]),
(259, .layer 0xa1058206dd860a0729453660 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_521_checked : valid 2 ((base ++ [580]) ++ [521]) t580_521 = true := by
  simp only [t580_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_515 : Tree := .layer 0x0 0x1da1148c42ea25d58850c20ed0a864217512eca86421 [(322, .layer 0xa10842040ab6aebd014cc850 0x10ed28a462174f30ac42861112eca86421752f0ca86421151da2448c2e269c84d19425476891230b89a721436509d51a608c42e269d9448d02ed128a46217512eac42861 [(289, .endScan 0xb830d7505169c8a8611da36a0a2d19130b83b85d012995226035ab0ae03994e44406b9ea2c05168c8980bb3a358094ca91301a5d45cc14ca7222130ed48a462174f30ac42861a261ae0e94e264a8146946d4829c2d2700e940d43c5389c2a84c53b2a19085d4bc32a19085d9526a084c2e2a5c4994d02eca935042617152e24ca861210582046b9ea2a80a654858),
(273, .endScan 0x31c3542528b4e4740e980a86a5169c8e80173d6cc094ca9130c15a369414ca7232194185c4529c2e2742e630425c543537080c8dd4098a2d391d09876a452310ba7985621430d0f0d6e8094ca9130a33c16a415198ec4042d30a3529c4e1742629d950c842ea5e1950c842eca935042617152e24ca681c10482046b99a2e80a654898),
(265, .endScan 0x3a0ab01a945a723a170970a7029c2d27035168d9c0542e24c80d31540d4a2d391d01767469412995226032b70b903194e46413836a06a5169c8684c3b52291885d3cc2b10a1845d321a905385cad051a51b3a0950a6d405889a81a94e270ba1314eca86421752f0ca8642121048204d19d1b4a0a654898),
(261, .endScan 0xc28716c2945c2ec41300f5174253a9c441ea3200e6518e5b105b8319680a2e17620ba07841a929d4e220350f219928c72d880698e404a5171dad04c3b52291885d3cc2b10a186e14663185aa548985d40d3304c54a6d4021682ec294e568b81314eca86421752f0ca864218104820758183b580a713a88),
(193, .endScan 0x2d0518d18a70b89d0c25629781463532a1b210534629c2e2740695e199051ad48a84c3b52291885d3cc2b10a1860cf094e051715a9843b4d2291885d3cc2b10a1848770d34a0a7132a8),
(176, .endScan 0x876a9452310ba79856214308da88b510aad325c0876a9452310ba7985621430c3b54a291885d3cc2b10a1868d28d9d20a8536a0),
(168, .endScan 0xea06a3285169c8e8518e134a0a6a355909b01660694d16a3a035b85ca02994e46428786b7180a654898),
(161, .endScan 0x33830b88a5265c8a86a2d1b380a6539110ce0a30a71499722a034ba8b982994e4440678ea039494d48a8),
(148, .endScan 0x28d4659c054ae12d043b2a5489905bd4c2190b284697515660b29c888),
(146, .endScan 0x74c051aa28b4e47436840a15c5169c8e843b2a5489905bd4c218932845d9d1a520a654898),
(145, .endScan 0xc10c2e329499723a1720341ac299aca7006b96a2b8094cc8d0),
(140, .endScan 0x6b5617380b29c888),
(138, .endScan 0x181185d1528b4e4742e0ee14e80a654898),
(137, .endScan 0x308ad1b3a094cc8d0),
(133, .endScan 0x2983b867494d4868)]),
(321, .layer 0x21054206d4307a66214caa60 0x8769452310ba7985621430912eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a184ed128a46217512eac42861 [(296, .endScan 0x4c6135d4129c654a03203197429a2ed700ec04b84a5171a4e80d6e42e80a6539190b841a11716994ea80f0a3494625a2a35430b8555606329c8c85c2508e14a71339c09876a452310ba79856214308d287b034a70b4ac098a76543210ba9786543210cc53b2a19085d4bc32a19085d9522a4c482e2a5cd158482eca915262417152e68ac421410442046aee22e80a654898),
(276, .endScan 0xd4098eb0a6a335a01a5a70d416995226070a2ed582a231b8806a1e9aa0542e1ad0612e14dc0a68b91a0a461ac0e95942dc4170b705a02d32a42c261da9148c42e9e6158850c235b88ba02d32a44c30a2e3ac05345c8d04c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1c108c2040d73aae80a2d48c8),
(274, .endScan 0x263518c18d4e32a50d5c184a312994ea8044d6857028b4e47805db512a05329c8c86306c2a14a71385d0b581360a950e4dc216bc3083425329d50261da9148c42e9e6158850c22e7a8d602532a44c2e0f0370454663b104c53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141054206d786108d0a653aa0),
(268, .endScan 0x150043b585351eac80bb6a44a0a68b91a0d41d03b81454adc41a8ba83302d32a44c05db50e90544637100d43d3520a89c5590176d50b016995216130ed48a462174f30ac428611adc45d014d17234146d4177031429b502629d950c842ea5e1950c843314eca86421752f0ca864214105420751750e3c0a2d4888),
(266, .endScan 0x131a8d60c4a7195281cf01aa14a70c4e50782b84d414cca5c41ab1b094425329d501037513505169c8f02c28bb580a6539190c28784ba12994ea8130ed48a462174f30ac428615841acc2945a70ba1469a8d5825429b502629d950c842ea5e1950c843314eca86421752f0ca86421c108820b0a1e10dd0a653aa0),
(176, .endScan 0x876a9452310ba7985621430d1a6a16a0a71325c0876a9452310ba7985621430c3b54a291885d3cc2b10a18689b507560a8536a0),
(168, .endScan 0x26c06a42a546998e84c28d4898a68b51d01a91a4d4145c693a035b90ba02994e46406aee22e80a654898),
(161, .endScan 0x350f6a2c05168c8980bb6ac580a65391101767a8b0145a3226170b707a02994e4442862608cb8a653ba0),
(148, .endScan 0x2e16e11e0544e12d043b2a5489905bd4c2190b2850d70aae80b29c8c8),
(146, .endScan 0x132a062352a34cc740e580d60a5265c8e843b2a5489905bd4c21893285e340d06b0b4546a8),
(145, .endScan 0x39603512945a723a120c15da82994cc742e620d08b8a653aa0),
(140, .endScan 0x351750a2c0b29c8c8),
(138, .endScan 0x34d41b902a34cc740e620d6614b4546a8),
(137, .endScan 0x2d630c60d0a653aa0),
(133, .endScan 0x131a8d4c18a719528)]),
(304, .layer 0xc10442075c28846ae14536a0 0x10ed28a462174f30ac4286144bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217698452310ba89756214309da61148c42ea25d58850c2ed308a46217512eac42861 [(265, .endScan 0xa7698452310ba89756214308c2eb28d0a2cb49c0a7698452310ba89756214308d4d19ea0a71c4a10a2e196a096a28dc21851727a83114e46429da61148c42ea25d58850c34ed308a46217512eac42861a7698452310ba8975621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421810482046b350a898a6992e0),
(168, .endScan 0xe18282cc5169dae00bae07560a71c4a1017616e0c94e38942031c2e35829c7129405da894650a6992e0),
(161, .endScan 0x35828c2cc5165a4e00b989b380a253b540746c20c614da36a8035a33d4829c7128405d289b540a6992e0),
(148, .endScan 0x6b465a505165c8d043b2a5489905bd4c2190b2870a2e4f580a29c8c8),
(146, .endScan 0x1960299852a34ec641d806990a5169d3a043b2a5489905bd4c218932843bb0b7044a8a3708),
(145, .endScan 0x42ed00d61459713a036ac2d282897646806a68cb560a8a3708),
(140, .endScan 0x6b465a980a69c8c8),
(138, .endScan 0x1ad031a342934e46435c288357094536a0),
(137, .endScan 0x35a28d039894536a0),
(133, .endScan 0x2ea05c740cb4d4888)]),
(296, .layer 0xa1044206dc302c47a9454898 0x10ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0xb807a4c2945386b4185a16d282534e46406a2eb9404a69c8c80a13d2e40a65c3660a3662ccc14558cc40eca9512264170f528642ac1b811a097129d6938130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410442070ba8362c0a69c8c8),
(274, .endScan 0x1ad18315e2626a44435185984a4a65a4e05d8503154a70c6e20c2d1b454129a7232180766c2a28b959881d952a244c82e1ea50c4958346985ab03134c970261da9148c42e9e6158850c3314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c842eca953062417152e68ac241810482068d28d8ca0a65a4e0),
(273, .endScan 0x6d42a6e05469c8c80cd09adc0a6e52620c25d451312996938185a16d282534e464321b0b6025372b50851a60b3a0a26c6e20a34c22b814d94e98130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610482044b85c73a0a8e24c8),
(261, .endScan 0xe626085c53665b106b468059894e34990d06500af14cb96a203500e5742ab2e46835a3082cc4b5136885c066a0d4a65c5610a06a32ce94e384c4130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10882086a05c6e50a69c8c8),
(161, .endScan 0x351b086885368baa05c286a614a65c5a10a34a369414596938198c1c12e2894ed502dc30504d4a6992e0),
(148, .endScan 0x697401dc524e92e043b2a5489905bd4c2190b2870ba8362c0a69c8c8),
(146, .endScan 0x2d1a90b42b34e46435185984a526992e043b2a5489905bd4c21893286ec288347494536a0),
(145, .endScan 0x2b0c28d61519713a035770ba02914e46400bb586e80b4536a0),
(140, .endScan 0x6aee17280a29c8c8),
(138, .endScan 0x36a29b902a34e4642ec2883194a65a4e0),
(137, .endScan 0x28d683b440a69c8c8),
(133, .endScan 0x35a3504478b4d4888)]),
(289, .layer 0x8104c206e6251889714536a0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x16e18423429a70d6828788d2c04a6a3ab01c28ba560ac8c6e20c2e2259814d386b4146b463a029a6646829186b83a5450b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14105020709750ebc0a29c888),
(274, .endScan 0x19ca30b462534e44436b45104c4a65a4e05d30a0154accb91a00f5d45d0129a72221460e839529c51e842a186b83a543137084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca18104420683a51b4a0a65a4e0),
(268, .endScan 0xc28c0cb314d38ab202cc29da829a664683507406e05352b71050f42358094d47560176d44ac14518dc4185c84b30299715642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410542045d5dc3380a29c888),
(266, .endScan 0x1751aa1a129a723205e82861629c571b0350b40ae05332b7086146a269494cb49c0ba6140469599723401ea2ed602534e4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181044204eb0518598a65a4e0),
(148, .endScan 0x361650ac053ce12d043b2a5489905bd4c2190b286e142ceb80e29c888),
(146, .endScan 0x2ea352342934e46436b45104c526992e043b2a5489905bd4c21893286e78510434e4536a0),
(145, .endScan 0xb61a5161459713a01694e1a829c74a7000d9eb0d80a662558),
(140, .endScan 0x3d6ac31a0c69c888),
(138, .endScan 0x2ea352342934e4642e78510194e4536a0),
(137, .endScan 0x30b7622580a65a4e0),
(133, .endScan 0x3394606d18a69c888)]),
(276, .layer 0xa1048206e142cee70129c888 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(265, .endScan 0x16a26068c536a1b181c28ba6a0a6cc4a3043519e9414cca546170b7022629b8528c29186ba0a5a50b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a104c206e143d2e80a4e12d0),
(146, .endScan 0x1a2181b0629b54cac05cb4015c5372931843b2a5489905bd4c218932869186ba074a50b710),
(145, .endScan 0x2b0d441714d99546016a70d2829b94a8c291b416e60a50b710),
(140, .endScan 0x30b8895cc0a4e1ad0),
(138, .endScan 0x1311700b429b54cac0e145d3560a463710),
(137, .endScan 0x6769c26a0a463710),
(133, .endScan 0x6a23c46b0a4e1ad0)]),
(274, .layer 0xc104c206e7851068694536a0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8624ca1 [(265, .endScan 0x1a6b501a945a7232185ba8c4329c3128c00baada505169c8c85ac6c08d4a71c4a1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a1058206dd8610294a6992e0),
(261, .endScan 0x1751aa131459723402ea350b42534e46434a10d9c0532e5a8802ae1ae60a71c465098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10942045d46a42d0a69c8c8),
(145, .endScan 0xc9d1803714e3854a174032ac628c6a5643021d9b0a8a72b310),
(140, .endScan 0x3d7515680969c888),
(138, .endScan 0xaea3017428b4e4642e98503154a65c8d0),
(137, .endScan 0x2dd861039494536a0),
(133, .endScan 0x1dd460c5d094d4888)]),
(273, .layer 0x8108c2040776b0dd014536a0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x346019b0a534e5a5021ae62c18a69c2650c18d2d1a1451adc41314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610442042d29c33a0a8e94e0),
(266, .endScan 0x35946405c4a69c8c850d6b8614a71c2620c1dd455814628dc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10582072176801b0a65c4e8),
(140, .endScan 0x3d6ac3580969c888),
(138, .endScan 0x1aca3022e2934e4642e7851069494536a0),
(137, .endScan 0x28dae42510a6992e0),
(133, .endScan 0x6b4058dd0a69c8c8)]),
(268, .layer 0x210482043d6ac3530169c888 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(138, .endScan 0x18418da1629b5642c3507405dc0a52b710),
(137, .endScan 0x6b6e823c0a4e12d0),
(133, .endScan 0x2dc20c7380a4e2ac8)]),
(266, .layer 0xc104c206e7851063294536a0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1eb40ca8c538e13104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482055d46045d0a69c8c8),
(137, .endScan 0x30b7612a10a6992e0),
(133, .endScan 0x35746a047894d4888)]),
(265, .layer 0x810582046ba5c407294536a0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(133, .endScan 0x15d40b8e80a69c8c8)]),
(261, .layer 0x610542075746a088f14d4888 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_515_checked : valid 2 ((base ++ [580]) ++ [515]) t580_515 = true := by
  simp only [t580_515, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_322 : Tree := .layer 0x0 0xed08a462174f30ac428610f0ca86421752f0ca864210151a1c8c42e269d9448d02cf08a46217512eac42861 [(289, .layer 0x2105020689a87b2629454858 0x43b4a291885d3cc2b10a18443cb2a19085d4bc32a1908595225c84c2e2a5c4994d02ca912e42617152e24ca861 [(193, .endScan 0x31a3185d0a2cab5402351989a94cb522a1847460f528b2a4540097354e0532d49a84c3b52291885d3cc2b10a1870303c2e8532d5aa043b4d2291885d3cc2b10a1858d18c85d0a68da60),
(176, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845d05d81b0a65a4e0),
(168, .endScan 0x1b401c0ae29a66d302e1433704538e2d0851a89b414a65949c0d461351114596ab818610e16228b4ed7028d44d9c14a6992a0),
(148, .endScan 0x1b202516629a31b3436168560c538e12d043b2a5489905bd4c2190b284697517304a69c888),
(146, .endScan 0x73c051542b151b9436b40826a526992e043b2a5489905bd4c21893286dd809839494536a0),
(145, .endScan 0xae1a0d2945d65381b216016628baca70289a87b314a28c898),
(140, .endScan 0xb103594629a31b940696e14b08e69c888),
(138, .endScan 0x46d45c1c29151b9430b30b83b094536a0),
(137, .endScan 0x2d9807b074a28c898),
(133, .endScan 0x5d45c7380a69c888),
(131, .endScan 0x36b00b2878a65a460)]),
(276, .layer 0x0 0x25159e048c2e269c850d94328acf024617134e4286ca14a2b3c09185c4d390a1b2865159e048c2e269c850d9429456781230b89a72143650a1da5148c42e9e6158850c221e5950c842ea5e1950c842ca930e42617152e24ca861 [(193, .endScan 0x3558d981499723a1348acf024617134e4286ca16549a872130b87a91265430cc3b52291885d3cc2b10a18461a3ba1053315a9843b4d2291885d3cc2b10a1840d5e32bc094d48a8),
(176, .endScan 0x10ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861),
(168, .endScan 0xd441b0ad1454adc21348acf024617134e4286ca1c08bb581149d72320eca913426416f1528624ac1),
(161, .endScan 0x1348acf024617134e4286ca19a456781230b89a72143650b2a4d4390985c3d48932a18469751720cb454858),
(145, .endScan 0xa9456781230b89a72143650d4a2b3c09185c4d390a1b286d1b05a314a30b710),
(137, .endScan 0x697515e109513688)]),
(273, .layer 0x2104820403769757014536a0 0x21da5148c42e9e6158850c221e5950c842ea5e1950c842ca912e42617152e24ca681 [(193, .endScan 0x31851a3d4a2ca9150026d59d414cb522a005cf23a029c2ad8c0683566e0532d48a84c3b52291885d3cc2b10a1840ce2da9053315b1843b4d2291885d3cc2b10a184099ea9ea0a68c868),
(176, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1846a86bab04a863710),
(168, .endScan 0x2e046970852699ae00d45c6e80a4d39190a06d7434149a7232035b85d012934e46428d43da3149454898),
(161, .endScan 0x307709a0a514636a861055b3a0a2d39290b807a99814d532261b402b06e2994e45404772c3510a2a3668),
(148, .endScan 0x332eca829a98b942e170626453b1931043b2a5489905bd4c2190b286e630425c4a953708),
(146, .endScan 0x1501b3d28299aa42c05d857950538a131843b2a5489905bd4c21893286e02e561c0a69c8c8),
(140, .endScan 0x8317483529a32b380696e17308969c888),
(138, .endScan 0x1a31850ae2a151b3436a20b58d094536a0),
(137, .endScan 0x28c22d68d0a6992e0),
(133, .endScan 0x6742d26a0a2a3668),
(131, .endScan 0x3414a1b4a0a6998e8)]),
(268, .layer 0x0 0x128acf024617134e4268ca19456781230b89a72134650ca2b3c09185c4d3909a32865159e048c2e269c84d19429456781230b89a72134650ca2b3c09185c4d3909a32850ed28a462174f30ac4286110f2ca86421752f0ca86421 [(193, .endScan 0x6549a872130b87a91265340813646e60aaca91d09a456781230b89a72134650cc3b52291885d3cc2b10a1840d9cb31053315a9843b4d2291885d3cc2b10a18585b071614d4cc868),
(176, .endScan 0x876a9452310ba7985621430c3b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861),
(168, .endScan 0x185a368a828b4e464269159e048c2e269c84d194235b85d0228b4e4640ca8f15262416f15268ac421),
(161, .endScan 0xca9350e426170f5224ca6819a456781230b89a72134650cd22b3c09185c4d3909a32845d6e1940cb454858),
(145, .endScan 0x32a4d4390985c3d489329a04696e17210971a4c8)]),
(265, .layer 0x21048204dc25c03ba14536a0 0x10ed28a462174f30ac4286110f2ca86421752f0ca86421 [(193, .endScan 0x126d4ea0a70a6d500357ac3814cb522a184ac663528b2a45430943c46a532d48a84c3b52291885d3cc2b10a1840bb3b310532d48a843b4d2291885d3cc2b10a1840d5ad63c0a68c868),
(176, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186ec059a884b4536a0),
(168, .endScan 0x70ba883229a31b9430b83ba045329c8680dad62e10a6614a30bb012e1114596ab8035b85c812a34e4640657516604a65c8d0),
(161, .endScan 0xcd80b858534636a861287b114a6539150d18c289714518daa170b82b812a34e464109ae0f314a29c868),
(148, .endScan 0x30345d10c5346372843b2a5489905bd4c2190b284696e17308969c888),
(146, .endScan 0xe780a358522a372843b2a5489905bd4c218932868da0b98b094536a0),
(145, .endScan 0x1a91ad9814d44dc20f0d8512929a88b940694dc2e10a71a4c8),
(140, .endScan 0x46a3588629a31b9405d5e1ac04a8e24c8),
(138, .endScan 0x46d45c8429951b9430b7098894a65a4e0),
(133, .endScan 0x339421b074a29c868),
(131, .endScan 0x3634512898a65a4e0)]),
(261, .layer 0x61048205dd40c740e94d4888 0x10ed28a462174f30ac4286110f2ca86421752f0ca86421 [(193, .endScan 0x21b580598a2e329d0380d1dd014cc56a6002d66d482a32e27406a267a1053315a984c3b52291885d3cc2b10a1846c3474c053315a9843b4d2291885d3cc2b10a1848dac08598a71a2e8),
(176, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1875a0697064c4536a0),
(168, .endScan 0xec02a3585265c8e85036874a0a4e35590bb012e0515196ab81a8136a212938d56406a2e77180b454898),
(161, .endScan 0x5d855ac05169c8c869407b110a654b530176156b0145a72321a501ec0c29952d4c05d45cb380a65c850),
(148, .endScan 0x74033b8229a364ac36a01710c53465b1843b2a5489905bd4c2190b2844c1e5ac20a2e5ad0),
(146, .endScan 0x35940da88527192d043b2a5489905bd4c21893287503599d20c4536a0),
(145, .endScan 0xae1a03a951d653818201ec6c29952d8c06b43cae80a2cc8d0),
(140, .endScan 0x1ac01eca829a3642c0cc065ac0ca2e5ad0),
(138, .endScan 0x25d40da8709513688),
(137, .endScan 0x3694056b18a2cc8d0),
(131, .endScan 0xdd40cb510a65c8d0)]),
(193, .layer 0x18996155c194cc868 0x43b4a291885d3cc2b10a184ed128a462174f30ac42861 [(168, .endScan 0x76548a93120b7a983456120bb2a45498905bd4c1a2b10840cf396620a315a98),
(148, .endScan 0x43b2a5489905bd4c2190b2858d46701d4a2d48a8),
(146, .endScan 0x43b2a5489905bd4c218932870958cc1d4a6548a8),
(140, .endScan 0x189b0a6e0ca2d48a8),
(138, .endScan 0x8770d8474a6548a8)]),
(176, .layer 0x0 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []),
(168, .layer 0x0 0x0 [(148, .endScan 0xeca953062416f53068ac421),
(146, .endScan 0xeca953062416f53068ac241),
(145, .endScan 0x281b43a540a71aac8),
(133, .endScan 0x6a2e37280a69c8c8),
(131, .endScan 0x36a04a1a98a463668)]),
(161, .layer 0x289a87b2629454858 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b284697517304a69c888),
(146, .endScan 0x43b2a5489905bd4c218932874630a21b8a4636a8),
(140, .endScan 0x5d6e19c04a69c888),
(138, .endScan 0x3077098c14a4636a8)]),
(148, .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x3616855c18a8e12d0),
(131, .endScan 0xe606b3054a463728)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x2dd8099094a6992e0),
(133, .endScan 0xe780a3550a2a3728)]),
(145, .layer 0x694dc2e42171a4c8 0x0 [(140, .endScan 0x2e40683584a7594e0),
(138, .endScan 0x2ad00c0dd0a7594e0)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x36604b1518a463668)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x3077099094a2a3668)]),
(137, .layer 0x2d9807868e9511298 0x0 []),
(133, .layer 0x359403b50d169c888 0x0 []),
(131, .layer 0xeb80b2e0e14536a0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_322_checked : valid 2 ((base ++ [580]) ++ [322]) t580_322 = true := by
  simp only [t580_322, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_321 : Tree := .layer 0x0 0x768452310ba79856214308f0ca86421752f0ca86421786543210ba978654321083b42291885d44bab10a184cf08a46217512eac42861 [(296, .layer 0x4104c206e628ce0b89454898 0x21da5148c42e9e6158850c2ed128a462174f12ac428618796543210ba9786543210c3cb2a19085d4bc32a19085951e60c482e2a5cd158482ca8f3062417152e68ac421 [(161, .endScan 0x2dc30834a5328b6a05c0677064a72c4a10bb0a20b314596938186c2316128b4ed502e828d05c8a6992e0),
(148, .endScan 0x185d4277028c31b8830d88b2845265c8e843b2a5489905bd4c2190b2870ba832e08a69c8c8),
(146, .endScan 0x180ba977029451b843513502e8526992e043b2a5489905bd4c21893287017592e20a71a4c8),
(145, .endScan 0xb60cc0c6149ac6b8035770d012954e46400bb587580b4536a0),
(140, .endScan 0x35174ca829c31b2806b7217404a69c8c8),
(138, .endScan 0x351715a829c51b8405c359ac20a71a4c8),
(137, .endScan 0x6d6e22508a69c8c8),
(133, .endScan 0x35a30660d4b4d4888),
(131, .endScan 0x28cf0770949454898)]),
(276, .layer 0x410442058d70a6e8194d4888 0x21da5148c42e9e6158850c243cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(176, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1870a2e5ac04a65c8d0),
(168, .endScan 0x1a87a583145395321b0421a262938ed64060b532e05265c8e83b2a44d09905bc54a1892b070ba872e04b454898),
(161, .endScan 0x612ea2e0ca6519130c2e814c0949c76b2003daad48294b1b84309750ae0cb454858),
(146, .endScan 0x13103319529c54cac059b51a86514d48c843b2a5489905bd4c2189328687b0b82b0a30b710),
(145, .endScan 0x1a8ab694145a72321a8c83b8129c50d8c30970a6e08a65c8d0),
(140, .endScan 0x183d0557028b9538406a1e9aa04a8e1ad0),
(138, .endScan 0x1ab18817429394b88361458ea1898e24c8),
(137, .endScan 0x189750b50c94d4988),
(133, .endScan 0x2e806846a8a719ad0),
(131, .endScan 0xd73aae8094d48c8)]),
(274, .layer 0x4104c20687a51b03614536a0 0x21da5148c42e9e6158850c243cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(176, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1845bb038354a863710),
(168, .endScan 0xd41c2583149a66b8035035ba228b4e46405c353a505269c8c83b2a44d09905bc54a190ab06ec28705789454898),
(161, .endScan 0xeed7520a5146e101ad19e82945a72221b0a29b062934e4642e8c5085cce454858),
(148, .endScan 0x3263594629a3642c05403d33a5146c8f043b2a5489905bd4c2190b286d604d82a4a993708),
(145, .endScan 0xc10b83c694e3854a005d56d2828b4e4642e02dc62c0a69c8c8),
(140, .endScan 0x1a31a813529332b2830b7051614969c8c8),
(138, .endScan 0xee40415e28a973841dc1613034a729710),
(137, .endScan 0x2dd861189494536a0),
(133, .endScan 0x5d46a9e8094d48c8),
(131, .endScan 0x2d386110d0a699ae0)]),
(268, .layer 0x410542046b6bc338094d4888 0x10ed28a462174f30ac4286121e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1846ba82f510c4536a0),
(168, .endScan 0xd6e42e80a2d39190c062e55814e29696035075d0228b4e47406b70ba045169c8c832a3c5498905bc549a2b10846b7217404a65c8d0),
(161, .endScan 0x3c35c0d10a4e54e10175d468194ca3226170199d442938d58405d754340cb454858),
(148, .endScan 0xf0b829a828b94b8805d9513065352931843b2a5489905bd4c2190b2846a1e9a908a8e2ac8),
(146, .endScan 0xd98a0ca3149ca5c414618d9a82932e46830b708a614971a4c8),
(145, .endScan 0x1063501732947746406b69c3310c4536a0),
(138, .endScan 0x13103358529c54cac351750ce08a863710),
(137, .endScan 0x5d7522608a65c8d0),
(133, .endScan 0x2e806846a8a71aac8),
(131, .endScan 0x351750e3c094d4888)]),
(266, .layer 0x41044204eb051b07614536a0 0x10ed28a462174f30ac4286121e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(176, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1846d689439894536a0),
(168, .endScan 0x6a3611d10a68d68c01a8b95d0145a72321ac1a81ac28b2d2701951e2a4c482de2a4d158482351add0228b4e46406d459a84ca8e12d0),
(161, .endScan 0xd68c7414a4d39190d40dad6414a28dc2184ba8b812934e4642e8c5185cc9454898),
(148, .endScan 0x785985d01499959402e1a99a82932e468005757ac08969c988),
(146, .endScan 0xee0b098528b94b8806b85d2b05351131843b2a5489905bd4c21893285dc0e13054a72a708),
(145, .endScan 0x18419d1992955646400776b358094536a0),
(140, .endScan 0x1a879097029a3642c351750d604a8a3708),
(137, .endScan 0x30b7611094a6992e0),
(133, .endScan 0x1dd46a068c94d4888),
(131, .endScan 0x3563611510a66a660)]),
(176, .layer 0x5d289b56094536a0 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []),
(168, .layer 0x2e628ce0b89454898 0x0 [(148, .endScan 0x3b2a54c18905bd4c1a2b10870ba832e08a69c8c8),
(146, .endScan 0x3b2a54c18905bd4c1a2b0907017592e20a71a4c8),
(145, .endScan 0x28d31146b0a65a4e0),
(133, .endScan 0x6a2e46e80a69c8c8),
(131, .endScan 0x3b84d7380a45c468)]),
(161, .layer 0x2e8c5190b99454858 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b28709750ee04a69c888),
(146, .endScan 0x43b2a5489905bd4c21893286e9850c578a28c898),
(140, .endScan 0x5d7563404a69c888),
(138, .endScan 0x2dd860c474a28c898)]),
(148, .layer 0x28d7065682969c888 0xeca93026416f5308642ca1 [(137, .endScan 0x3614589d18a8e12d0),
(131, .endScan 0x3037509dc0a863710)]),
(146, .layer 0x28c2e12646971a4c8 0xeca93026416f5308624ca1 [(137, .endScan 0x28c2e12654a7192d0),
(133, .endScan 0x3062ea55c0a8a3708)]),
(145, .layer 0x776b0eb014536a0 0x0 [(140, .endScan 0x24182bb504a6998e8),
(138, .endScan 0x260285b434a6998e8)]),
(140, .layer 0x6945cf1a1169c888 0x0 [(131, .endScan 0x6745d32a0a863650)]),
(138, .layer 0x5d86b1d4418e24c8 0x0 [(133, .endScan 0xdaea5560a8a3708)]),
(137, .layer 0x2dd003a31a94536a0 0x0 []),
(133, .layer 0x1dd46a08d194d4888 0x0 []),
(131, .layer 0x28735196129453660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_321_checked : valid 2 ((base ++ [580]) ++ [321]) t580_321 = true := by
  simp only [t580_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_304 : Tree := .layer 0x0 0x433a291885d44bab10a18619d148c42ea25d58850c2433a291885d44bab10a184433a291885d44bab10a18619d148c42ea25d58850c30ce8a46217512eac42861786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a46217512eac42861867452310ba8975621430c33a291885d44bab10a18619d148c42ea25d58850c30ce8a46217512eac42861 [(148, .layer 0x0 0x4c33a291885d44bab10a184eca93026416f5308642ca1 [(137, .endScan 0x6b465a50ca25c8d0)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x2e0b5026aca25c8d0),
(133, .endScan 0x1dc3033054a6a5708)]),
(145, .layer 0x6a68cb56214a3708 0x112ce8a46217512eac42861 [(138, .endScan 0x6aa8dac0ca25c8d0)]),
(138, .layer 0x0 0x130ce8a46217512eac42861 []),
(137, .layer 0x2ec30b039512536a0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_304_checked : valid 2 ((base ++ [580]) ++ [304]) t580_304 = true := by
  simp only [t580_304, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_296 : Tree := .layer 0x0 0x1da1148c42e9e6158850c2f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8420 [(276, .layer 0x0 0x6549781320b87a94321560a1da5148c42e9e6158850c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e62417152e68ac421 [(161, .endScan 0x617514e10a8d16d406954a873120b87a93456210cb2a53c09905c3d4a190ab068d842f414955a4e0),
(145, .endScan 0x2e1601ac65149ccc834aa54398905c3d49a2b10868d9857310a263b10),
(140, .endScan 0x14ca930e624170f5268ac421),
(138, .endScan 0x3c28c3570a4652e20),
(137, .endScan 0x6af516608949c8c8),
(133, .endScan 0x2e1065708ca2e1ad0),
(131, .endScan 0x6b3515e8094e24c8)]),
(274, .layer 0x0 0x6549781320b87a94312560a1da5148c42e9e6158850c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842ca930e62417152e68ac241 [(161, .endScan 0x34aa54398905c3d49a2b0906e1429856516e2d084b2a53c09905c3d4a1892b06e1682f088c499ce0),
(145, .endScan 0x1a552a1cc482e1ea4d158483701ad13328a4e464281b0b7350a263710),
(140, .endScan 0x617095cc0a54c6ca0),
(138, .endScan 0x14ca930e624170f5268ac241),
(137, .endScan 0x6d651740c94e24c8),
(133, .endScan 0x6a1d233a8e89c888),
(131, .endScan 0x2e16614458a663650)]),
(273, .layer 0x210482046a65c2e8194e24c8 0x10ed28a462174f30ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2dc30834a5168b6a051a87b510a2dc4a101a01999a94cd6958184626d412994ed502dc3088694a653660),
(148, .endScan 0x1ed28b9029994b8806626b7045352931843b2a5489905bd4c2190b2868d3059d04a363710),
(146, .endScan 0x198c25a1629994b8830ae8da88534a131843b2a5489905bd4c21893286d186598b0a263710),
(140, .endScan 0x35970ba029331b2806aee17408949c8c8),
(138, .endScan 0x1b0b4194629351b8406d459740c94e24c8),
(137, .endScan 0x30aa87b510a6e1310),
(133, .endScan 0x29b3a06b0a2e94e0),
(131, .endScan 0x29b3a2e80a2e94e0)]),
(261, .layer 0x4104c2046a1dc6e50149c8c8 0x10ed28a462174f30ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x2ec28705c516e25083c06aee04a7159110b85a14c1945b8b421b021c82e29952d4c281a8cb3b0a6e1310),
(148, .endScan 0x1a0ac6c2229935ca8361016a8c53465b1843b2a5489905bd4c2190b2875110d852ca6e2b08),
(146, .endScan 0xd4bda505348c8e843b2a5489905bd4c218932846a26b5e8094e24c8),
(145, .endScan 0xd44c20b9945266b81a00cec2c29a52d6406a1dcae80a25c8d0),
(140, .endScan 0x1a8ce81162993646836013901b8a6e5a88),
(138, .endScan 0x6a25c34ac94e24c8),
(137, .endScan 0x6a16344cca6cc8a8),
(131, .endScan 0x6a25c8694a663650)]),
(259, .layer 0xa108820a81a8cf455948c858 0x10ed28a462174f30ac428618796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(161, .endScan 0x1b1b0a70a5388c8a85c286a614a2dc5a10a34a369414c9693818421e62e2a14ed50281a8d33b0a6d12a0),
(148, .endScan 0x688d1740534e9ce043b2a5489905bd4c2190b2870ba8362c0b49c8c8),
(146, .endScan 0x2d1a90b429e4e46435185984a534992e043b2a5489905bd4c21893286e16614438a6a3688),
(145, .endScan 0xc06a263614d3a538035770ba028a4e46428d3096e60a2536a0),
(140, .endScan 0x6aee17280949c8c8),
(138, .endScan 0x1a2185b0629974c6806a25c34a4a6a3688),
(137, .endScan 0x28d683b460a6d4888),
(133, .endScan 0x6a25c4694a6a3688)]),
(161, .layer 0x2dc30504d594992e0 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b2873183825c4a29daa0),
(146, .endScan 0x43b2a5489905bd4c21893286dc30826aca25a4e0),
(140, .endScan 0x2e141530aca6e2d08),
(138, .endScan 0x2d1b087094a68b6a0)]),
(148, .layer 0x0 0xeca93026416f5308642ca1 [(137, .endScan 0x697401dc8a4e92e0),
(131, .endScan 0x30b28d9d40a263710)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x35185984aca4992e0),
(133, .endScan 0x35a30318d4a4a3708)]),
(145, .layer 0x6a65c2e8194e24c8 0x0 [(140, .endScan 0x6aee17404a49c8c8),
(138, .endScan 0x3513082e2ca499ae0)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x6b2e17280a663650)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2e14631614a6a3708)]),
(137, .layer 0x635ea2cc1149c8c8 0x0 []),
(133, .layer 0x6a1ac6e701a9c888 0x0 []),
(131, .layer 0x28d3095a1a925a4e0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_296_checked : valid 2 ((base ++ [580]) ++ [296]) t580_296 = true := by
  simp only [t580_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, .layer 0x4105020709750ebc0949c888 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(146, .endScan 0x12618119d29a54cac05cb102e6518ec8d043b2a5489905bd4c21893286e146541d0a70b710),
(145, .endScan 0xab0700b3145e52b2016a70d4329c94a8c3097506e08a6cc8d0),
(140, .endScan 0xc6d05b9828a9538430b8896608a6e1ad0),
(138, .endScan 0x1e18d1ac29394b882e1469321496e24c8),
(137, .endScan 0x309685b50c949c8c8),
(133, .endScan 0x36a2108598a6e1ad0),
(131, .endScan 0x695ea2e60949c888)]),
(274, .layer 0x41050206899d1b035948c898 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(148, .endScan 0x150c35c2329aa642c05c33433a5186c8d043b2a5489905bd4c2190b286e146342d0a713708),
(145, .endScan 0xd50c260e94cca5461700b5b3028b6a4642e02dc42d0a713708),
(140, .endScan 0x1a0a2ed2829331b2800d756f508989c888),
(138, .endScan 0x1b142815e28c95b881e015cf520a929710),
(137, .endScan 0x2899d1b0ac948c898),
(133, .endScan 0x3b45cb380949c988),
(131, .endScan 0x28c2e12c58a663650)]),
(268, .layer 0x410542045d5dc3380949c888 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x198d02b3028b94ba8350a0d98a5352931843b2a5489905bd4c2190b2870b9096604a6e2ac8),
(146, .endScan 0x8f0c0dc2149ca5d4184a464352936647430b709660c94e24c8),
(145, .endScan 0x1b03501732947646405d45cb40c949c8c8),
(138, .endScan 0x18418daf029a5642c3616515318a263710),
(137, .endScan 0x694636e08a6cc8d0),
(133, .endScan 0x28c22c74a0a6e2ac8),
(131, .endScan 0x309750ebc0949c888)]),
(266, .layer 0xc108820a8c2e0ce8e948c898 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x35976b014998d94184b814352936647400d5ddab08989c888),
(146, .endScan 0xf00ae7a828c94b8836ac5105c534a131843b2a5489905bd4c21893285e00dcf540a92a708),
(145, .endScan 0x1b015915e294564642dd860c474948c898),
(140, .endScan 0x1ac18513329a3542c1616e13504a6a3708),
(137, .endScan 0x30b7611094a6d12e0),
(133, .endScan 0x5d43bb380949c888),
(131, .endScan 0x36b4510298a663650)]),
(148, .layer 0x309750ebc0949c888 0xeca93026416f5308642ca1 [(137, .endScan 0x361650ac18a6e12d0),
(131, .endScan 0x341750acc0a663650)]),
(146, .layer 0x2e028d2c3994e24c8 0xeca93026416f5308624ca1 [(137, .endScan 0x2dc16104d4a6e12d0),
(133, .endScan 0x35546060d4a6a3708)]),
(145, .layer 0x2dd860c88e948c898 0x0 [(140, .endScan 0x2d29c3510a6e94e0),
(138, .endScan 0x650578530ace94e0)]),
(140, .layer 0x3d6ac31a1989c888 0x0 [(131, .endScan 0x5d65c3280a663650)]),
(138, .layer 0x6b447ac441ce24c8 0x0 [(133, .endScan 0x5d46a6660a4a3708)]),
(137, .layer 0x288f11ae15948c898 0x0 []),
(133, .layer 0x5d43b8e70149c888 0x0 []),
(131, .layer 0x2e81d19077148c858 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_289_checked : valid 2 ((base ++ [580]) ++ [289]) t580_289 = true := by
  simp only [t580_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8642ca1 [(265, .layer 0xa104c206e143d2e8114e12d0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x34228da06526a995843b2a5489905bd4c21893286d186598b0950b710),
(145, .endScan 0xb855809a94cc4dc2016af0c4429c74ab02e16e044cca70a518),
(140, .endScan 0xc6d05ab02999538410d4678d10a729518),
(138, .endScan 0xee00ec2c29a70d882e14691e14a2e24c8),
(133, .endScan 0x352221b0aca6a1b18),
(131, .endScan 0x2e143d2e80a2e24c8)]),
(259, .layer 0x8104820741750ab981463650 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x1aa00ed4429c4cd7005cb1025c532ec8d043b2a5489905bd4c21893286d1867a034a68c898),
(145, .endScan 0x9e1ae9414ccad42032075b982a394a8c302b0aecc0a72a318),
(140, .endScan 0x35108dac40b4e1ad0),
(138, .endScan 0x12e00ec2c29a74c6800d65d9d80a2a3688),
(137, .endScan 0x4d7582bc0a2a3688),
(133, .endScan 0x358310e0b8a6a9898)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x5cb1025cca2ec8d0),
(133, .endScan 0x34228da04ca6a9958)]),
(145, .layer 0x291b416e61150b710 0x0 [(140, .endScan 0x2d4e1a50ca729518),
(138, .endScan 0x2a1ae1a50ca2d48c8)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x18da0b5660a32a708)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x1e228c3570a529710)]),
(137, .layer 0x676e825c112a3688 0x0 []),
(133, .layer 0x2e2260a8d194e1ad0 0x0 []),
(131, .layer 0x2e143d2e8812e24c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_276_checked : valid 2 ((base ++ [580]) ++ [276]) t580_276 = true := by
  simp only [t580_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8624ca1 [(265, .layer 0x61048206e014d6b9814e12d0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x13dacc414e585561700b5b3029989b842b035c74a0a71a508),
(140, .endScan 0x68a34d6029a31bc830b60d9c14a2e24c8),
(138, .endScan 0x1b142812e29995b8815c1e02634a729518),
(133, .endScan 0x6b45d23c0a2e24c8),
(131, .endScan 0x28c2e12ccca70a458)]),
(261, .layer 0x8104820755460631a94a3708 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xd507809a945ca54618519aa3429951d843021d5b0b0a72a318),
(140, .endScan 0x10619da3429a35c282e4261468ca2e2ac8),
(138, .endScan 0x1e015ce6a09529710),
(137, .endScan 0x36b450a318a263710),
(131, .endScan 0x33b460ac18a65c850)]),
(145, .layer 0x2d030c73561513708 0x0 [(140, .endScan 0x2e02e425cca2d48c8),
(138, .endScan 0x3541e02634a729518)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x34145d9ca0a463650)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x3628502578a32b710)]),
(137, .layer 0x67aca2e8112a3688 0x0 []),
(133, .layer 0x6b4346e701c9c888 0x0 []),
(131, .layer 0x28c2e12b8b1463650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_274_checked : valid 2 ((base ++ [580]) ++ [274]) t580_274 = true := by
  simp only [t580_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x610442042d29c33a214e94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0xae046d0329d5642c3602c41d98a26b710),
(137, .endScan 0x356045b094a6e9310),
(133, .endScan 0x346015b0b0a6e5a50),
(131, .endScan 0x6503d6e8094e94e0)]),
(266, .layer 0xc108c2046505786a614e94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x1b075012e29a3642c360a901dd0a32b710),
(137, .endScan 0x2bc86228d0a719b10),
(133, .endScan 0x6505786b094e94e0),
(131, .endScan 0x30635132b0a66a660)]),
(140, .layer 0x3d6ac3581929c888 0x0 [(131, .endScan 0x5d65c3380a463650)]),
(138, .layer 0x34b46602c698e24c8 0x0 [(133, .endScan 0x35746045d0a4a3708)]),
(137, .layer 0x4d55786a214e12d0 0x0 []),
(133, .layer 0x5d4358eb0149c8c8 0x0 []),
(131, .layer 0x65087add014e94e0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_273_checked : valid 2 ((base ++ [580]) ++ [273]) t580_273 = true := by
  simp only [t580_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x410542045d65c33501463650 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x19818c15629c4ed3000d7574e80a654898),
(137, .endScan 0x10d60d7560a6a1318),
(133, .endScan 0x24c28c73a0a6ab888)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x10c29da3a0a6ac858)]),
(137, .layer 0x6b6e823c114e12d0 0x0 []),
(133, .layer 0x2e022c469594e2ac8 0x0 []),
(131, .layer 0x3416b1b29412e24c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_268_checked : valid 2 ((base ++ [580]) ++ [268]) t580_268 = true := by
  simp only [t580_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xa10482055d46045ce14a3708 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x36b450a318a6e1310),
(131, .endScan 0x3594609d18a65c850)]),
(137, .layer 0x6b85d23a814e12d0 0x0 []),
(133, .layer 0x6b435ae70129c888 0x0 []),
(131, .layer 0x4d40bb3951463650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_266_checked : valid 2 ((base ++ [580]) ++ [266]) t580_266 = true := by
  simp only [t580_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x15d40b8e81949c8c8 0x0 []),
(131, .layer 0x35346a2313145a4e0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_265_checked : valid 2 ((base ++ [580]) ++ [265]) t580_265 = true := by
  simp only [t580_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x4d40b96729463650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_261_checked : valid 2 ((base ++ [580]) ++ [261]) t580_261 = true := by
  simp only [t580_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t580_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t580_259_checked : valid 2 ((base ++ [580]) ++ [259]) t580_259 = true := by
  simp only [t580_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_521 : Tree := .layer 0x0 0x1da1148c42ea25d58850c2768452310ba89756214309da150c842ea25d950c842ed0a864217512eca86421 [(321, .layer 0xa10842085626b86ae14ca460 0x8769452310ba7985621430a1da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a185da25148c42ea25d58850c30ed28a46217512eac42861 [(276, .endScan 0xa8c68da82d390a8c059857b505345c8506d68158d0c29949c01a5b86a095136634144d58d8529a264682d780d84a5150b7106d68150d0c4ca6cc09876a452310ba7985621430cd40d68c4a89b31a09876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca141044206d3809b094a6536a0),
(274, .endScan 0xc5b88da829a90b8808985ab505a6549986130551a0a99bb190b80cee9412d489321b0a13b7029c264682d63418525459370851303aea0b4ca91309876a452310ba7985621430d184d66a0a6a325a09876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141050205d82ec0674a2d4888),
(268, .endScan 0x43517213129c8dd2046b8274629c2e4a8351ad110c5170b7105a067368094ca7540d8d140ba185a4da8034b70d422a16d46436a20b05c4a6536a04c3b52291885d3cc2b10a185506e02e8516a37304c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca86421410442048ba8d3414a6536a0),
(266, .endScan 0xa1e9705814e52998034b86b6025389b440d186b720517237100d2e1958094e26e90980d6e4c150b5632034a35b3025389b4405598d7504a7215184c3b52291885d3cc2b10a1845cc5daa0517223184c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca8642161050204055ebb520a721518),
(168, .endScan 0xc19744d4a4e62a50876a9452310ba79856214308a31776a0a4e46a10876a9452310ba7985621430c3b54a291885d3cc2b10a1868c26566a0b5192d0),
(161, .endScan 0x36a2c106a5168b6a01d060e8b8a2d39150dad8041a945a2da803414e1352998d27430b84154b8a653660),
(148, .endScan 0x3662ca10c5388c66843b2a5489905bd4c2190b28751a51a504a713688),
(146, .endScan 0x2d7a01b0a5285366043b2a5489905bd4c2189328687a519614988b6a0),
(145, .endScan 0x1a8cb594145c2dc4168c0e5a828b91b8828d855a094a64b6a0),
(140, .endScan 0xa8c68da829391b84059adc3404b51a4c8),
(138, .endScan 0x46ba094629329bb036a2c118d494ca4e0),
(133, .endScan 0x353a0a30b0a6536a0),
(131, .endScan 0x15199a36a0a721518)]),
(296, .layer 0x4104c2044cadc2e8094d98d0 0x21da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c8427698452310ba89756214309da61148c42ea25d58850c2ed308a46217512eac42861 [(273, .endScan 0x18356160c516a6728312ec2e10a2d22e501661ae88129aadc202e7701ac2533128c28a36581a5172371051931ae10a2cc762014e166d414e24d98130ed48a462174f30ac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610482045ccdc06b0a662518),
(259, .endScan 0xa7698452310ba8975621430ed5814538a71a9110a7698452310ba8975621430ea26a2614a2ca6d400b5345cc14e352620359a816629989b4429da61148c42ea25d58850c34ed308a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1050207612d12858a68b660),
(161, .endScan 0x5d46831a538a368801ae96e04a7146d10c30a24a7145a8daa186a2674128cad2702d1a07b0b0a65a460),
(148, .endScan 0x351a8984a5268b66043b2a5489905bd4c2190b2846b3502cc8b313688),
(146, .endScan 0x3513518585345366043b2a5489905bd4c218932844d45d7440b2a3688),
(145, .endScan 0xb73030c6149a86c602c730d4129358d8c2e12ac28d094da2e0),
(140, .endScan 0xc5c2ed5028b90b88351591a850a6a3d08),
(138, .endScan 0x3542e1ac28b31b8835c8072838a6a1b18),
(133, .endScan 0x161ad11898945d4e0),
(131, .endScan 0x6b8ea2560b4e2508)]),
(289, .layer 0xa104c206d6340b6161453660 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x170ab0b3025351b8403d45c740535217505835c2e10969c49901a5b84a0959366341b5a0522629a85b882d036584a5330b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca12104c204097697580a2da4c8),
(274, .endScan 0xc57517029a6647830b66130a5a65a46005ae17520a71a9190c2ba368292d4893217042c22629ab9b842d036384a535137084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a104c206d6341b0b0a28b6a0),
(268, .endScan 0x25d9dd4129a722202e1ac1aa29c31b2815136188a546ab7085c06ced8094e34a10c2ea2583129a8da2130b859822a96d4642629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10982085c3563584a71a508),
(266, .endScan 0xd80768ab14e33214184a357a82534e444351ad110c516637106168c269494d16d40176a2ac414e3523202ec2c3a825c49b502629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502076a2c108d4a68b6a0),
(148, .endScan 0x36b40b04c5268b66043b2a5489905bd4c2190b284097697580b293688),
(146, .endScan 0x30b66130a5345366043b2a5489905bd4c218932860b46d3580b293688),
(145, .endScan 0xc1634583145a8dca0c6d60b0628b48b9430b4610e94a68b6a0),
(140, .endScan 0x1b510594629345b3016b40d04d494d94e0),
(138, .endScan 0x1845707852932e43436b48120d4b4e24c8),
(133, .endScan 0x30b660e614a65a460),
(131, .endScan 0x30b5616610a68b660)]),
(276, .layer 0xa10482046b64c26a09693688 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8642ca1 [(259, .endScan 0xe940d46a5365489841b5a28d0a2e26d101a5b84d41293663403156e16029b3a44c05d8d01ea538d48884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502068da096ac0a68b660),
(146, .endScan 0x32b40da0a5365485843b2a5489905bd4c2189328687a8d7088a30b710),
(145, .endScan 0xb84b809a945a4dc2142c35b8129b90a8c2d78418694a44b710),
(140, .endScan 0x35ba88b028b51b840696e13504a4d98d0),
(138, .endScan 0x65a30c2c29331bc830b709889494da4e0),
(133, .endScan 0x4b46a7460a4d9990),
(131, .endScan 0x6b64c26a094da4c8)]),
(274, .layer 0xc10482076105b2b981293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0x570ce8c294e232160341adb882d26a4640697503525369c88803ae0aea0a6e4463098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1050206dda0103d4a453660),
(145, .endScan 0x190d6dc414dc8546170835b3028b49b842a146c7380ab13708),
(140, .endScan 0x4d75ab029b4642c36b4080cd494da4e0),
(138, .endScan 0x1a8175d1029b2a42c06835b7160a4d48c8),
(133, .endScan 0x2dda0103d4a453660),
(131, .endScan 0x6971a06aca4d48c8)]),
(273, .layer 0xc104c207414694eb014da4c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x36b44a20c4a69370851b02ad18a71b90a0d4612853145aadc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210542058dac16118a691728),
(266, .endScan 0x35616a30a538cc8506d651051894d26e10b82d8056145d8dc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10442068d8d82898a693708),
(140, .endScan 0xc8d2883529346bd004c2cd758094da4c8),
(138, .endScan 0x181c2594629329bb0341469758094da4c8),
(133, .endScan 0x30bac23510a693660),
(131, .endScan 0x35426a2614a68b660)]),
(268, .layer 0x8104c2046966a25c094da4c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x38519d1714e152261b0168ace29c6a4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10502076a20b2a18a68b660),
(138, .endScan 0x105c0659d29c2ac2c351ad11118a6a3708),
(133, .endScan 0x6975606a8a65c850),
(131, .endScan 0x3512c1b58094da4c8)]),
(266, .layer 0xc104c2075106b343414da4c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x3542ea3065388c8584c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10902070384b2858a653760),
(133, .endScan 0x351069758094da4c8),
(131, .endScan 0x20d71a3050a713748)]),
(261, .layer 0xc1050206dda00a07a9453660 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x3542ea2610a68b660)]),
(259, .layer 0x8104c204590ed46b014da4c8 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_521_checked : valid 2 ((base ++ [578]) ++ [521]) t578_521 = true := by
  simp only [t578_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_517 : Tree := .layer 0x0 0x1da1148c42ea25d58850c2768452310ba89756214309da150c842ea25d950c842ed0a864217512eca86421 [(321, .layer 0xa104c206e360c10d614da2e0 0x8769452310ba7985621430a1da5148c42e9e6158850c312eca86421752f0ca864218976543210ba9786543210843b4a291885d44bab10a185da25148c42ea25d58850c30ed28a46217512eac42861 [(276, .endScan 0x3216e7a825391a84059857b504a6548980bb0b9d40a8546e101a878688955c86b4001d758b029c4e1742d634182a5198b7100bb0b9d8094ca91309876a452310ba7985621430db80ca0ccb46236309876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca14105020459857b520a654898),
(274, .endScan 0x3314eb7029a90b880697057505a64c8986130551c0a95bb1903ad180d294d17234031b86b6029a2e4682d634182254b937086a3037580b4ca91309876a452310ba7985621430e185aa5c0b4e226309876a452310ba7985621430cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca141050206d833c18d4a2d4888),
(268, .endScan 0x5ad033d4129c85460f01a0baa29c2539418d42a15c5332670801b5b9ca094ca9130d9d0254314622dd80350f0d0a2ab91564351857ac04a6548984c3b52291885d3cc2b10a1866a06ba84542d98d04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca86421410582040dadce1a0a654898),
(266, .endScan 0x7a0d68d014d43594043c20da529a353b00e146b7305446371060a8d6098b4c96ac0c2616b58150b5632034a2ed4829a2e46806b70cac05a6548584c3b52291885d3cc2b10a1875d0502e8514da2e04c3b52291885d3cc2b10a186629d950c842ea5e1950c843314eca86421752f0ca86421c104c2050daca06b0a2d94e0),
(168, .endScan 0x876a9452310ba7985621430cc2962898a68e51d0876a9452310ba7985621430c3b54a291885d3cc2b10a1840d657a6a0a711298),
(161, .endScan 0x6b70cec05168c8986d6805d18a2e44a301adc33b0145a3226031a357a828b9128c35181af580a654898),
(148, .endScan 0x1321467a82a345c3400dabca505264c8e843b2a5489905bd4c2190b2846945cb520b45c8d0),
(146, .endScan 0x6b70d1d0528d12e043b2a5489905bd4c218932846b70d1560988b6a0),
(145, .endScan 0x900b9ed414ca463a1b415902e28b4a47430546b1898a64b560),
(140, .endScan 0x133170ab02a345c340e146aae80b45c8d0),
(138, .endScan 0x18daca06b0b2916a0),
(137, .endScan 0x858419e94a66b560),
(131, .endScan 0x11635d4418a70b528)]),
(296, .layer 0xc10842046945cc6561691318 0x10ed28a462174f30ac428618976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864217698452310ba89756214309da61148c42ea25d58850c2ed308a46217512eac42861 [(273, .endScan 0xa7698452310ba89756214308a2ecd6a0a6e42620828daeb012936a3214ed308a46217512eac42861b70430ce944c8dc41b50c514e2a34a46429da61148c42ea25d58850c34ed308a46217512eac4286198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864214104c2060a36a7580a4da8c8),
(161, .endScan 0x30a3598d05388b6a00c2e76e04a6e44a10b70831c2146b6938025173d082b3312ac2dc2059610aad92e0),
(148, .endScan 0x351731aa2a34642c06a1ea3545464c8d043b2a5489905bd4c2190b2843a2e5a320e45c950),
(146, .endScan 0x351351858524d92e043b2a5489905bd4c2189328469ad03570c293688),
(145, .endScan 0xbae020d2948b6538170cc5b812a34a46428c22d68d0b44b6a0),
(140, .endScan 0x30b73b902a34642c06baa03584a4dc8c8),
(138, .endScan 0x3517418294a2dc4c8),
(137, .endScan 0x4d4636cc0a4da8c8),
(131, .endScan 0x1e1a8aae0cc4cc850)]),
(289, .layer 0xc104c2040d35b16b014d92d0 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864210 [(276, .endScan 0x171a306352539128c36b40ae0c4a6625186d6816058a6546e1013079694145996b414ec2042e29ca5b882d636181454b0b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8642ca1810542044d45cf420a662558),
(274, .endScan 0x18c17518529a6646803d3097505a64a5286130b55c0a65a9190c2d036b1945172340161ac30529ac5b942d636182254b137084c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c8430eca95226417152e8624ca1a104c20683741b0b0a2da4e0),
(268, .endScan 0xb9d1981a929c8942035ba501629c25b8833b80b50c5332171051a819eb094cc4a30470c2ea214ca8dca00e0d49a828bd2d682629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c109420a8d40cf1b0a662518),
(266, .endScan 0xc25785c294d3321403594623429aa5b8836b40b08c534637106420d2ea0b4c96a50176a2ad014cb523201ea2ece028a2e4a82629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2075106b3580a2da4c8),
(148, .endScan 0x34a2e62a2b34642c02833d7505264c8e843b2a5489905bd4c2190b2843d45cb380945c950),
(146, .endScan 0x34ba81a88534e12d043b2a5489905bd4c2189328683741b0b0b2936a0),
(145, .endScan 0xb5c2cd4146365381b4158b0628b48c7402a3473614a64d4e0),
(140, .endScan 0xb0a356342ab4642c30b405b58c945c8d0),
(138, .endScan 0x35106b3580b293688),
(137, .endScan 0x2d0267a614a64a4e0),
(131, .endScan 0x28d720ee10a68c858)]),
(276, .layer 0x610542043d45cb464145c950 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba97865432108eca93026417152e8642ca1 [(265, .endScan 0x2e82bc2e0516948c8016e7b4a0a2d29190d408363594e246c6035a2663529c2528c29034b7045a98b7104c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482076b43084b8a64c8d0),
(259, .endScan 0x6945cc6a516548980d28b86aca65a9110130786b1129a96b200c1b519d29c6a1542e82e1466532d48884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10902046945cc6a8a68c858),
(146, .endScan 0x2e82e14665145c8d043b2a5489905bd4c218932869034b7068a98b710),
(145, .endScan 0xa85cc0d2945e52321b5103a4629c48d8c06b43c8694a64c8d0),
(140, .endScan 0x130183ab428b55ca436a1854c18a721ad0),
(138, .endScan 0x6745c3550a2a3708),
(137, .endScan 0x3d45cb460945c950),
(131, .endScan 0x24d40cb50c94da948)]),
(274, .layer 0xc10482075106b34ac1293688 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(265, .endScan 0x5a1168a314dad2161b006d72829e8d28400d73ba50516948c850e8d8e14a6e44a1098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c2075106b34a0a4d92d0),
(145, .endScan 0xb5c2e3414dc8546006b9dd6028b4a46428d4177440a713d08),
(140, .endScan 0x34ba819529b4642c30b40d8d8ca45c8d0),
(138, .endScan 0x30985a9dc0a2d48c8),
(137, .endScan 0x3660da20b8a463710),
(131, .endScan 0x6973a0674a4cc850)]),
(273, .layer 0x8108c20457a8530d2944b6a0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x35983a05c4a6948c807b598054a7094e50c1e12d581462adc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1044206dc3323094a6948c8),
(266, .endScan 0x3562ea308534cc8502605d8694a6a326506e8b851a145199c41314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c104c206e57010694a2d94e0),
(140, .endScan 0x144c33b462934642c28d40cb4ac945c8d0),
(138, .endScan 0x30766a30b0b2916a0),
(137, .endScan 0x30bac63510a6912e0),
(131, .endScan 0x285850f5d0a68c858)]),
(268, .layer 0xc109420b0b405b1b1945c8d0 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x7851ac1714e344a8184d68a1e2996a4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10882056146ac5d0a68c858),
(138, .endScan 0x36b40b1a18a2a3708),
(137, .endScan 0x35983a0558a64c8d0),
(131, .endScan 0x30942bb09494da8c8)]),
(266, .layer 0xc10482074146973941293688 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x3510697580a4d92d0),
(131, .endScan 0x1e970a06aca4cc850)]),
(265, .layer 0xc104c2046635565d0144b6a0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x16b70c1894a68c858)]),
(259, .layer 0xc1050205e835155c194cc850 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_517_checked : valid 2 ((base ++ [578]) ++ [517]) t578_517 = true := by
  simp only [t578_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_321 : Tree := .layer 0x0 0x768452310ba79856214309da1148c42e9e6158850c2f0ca86421752f0ca86421786543210ba978654321083b42291885d44bab10a1859e1148c42ea25d58850c2ed08a46217512eac42861 [(276, .layer 0x4104c206d7809b03294536a0 0x21da5148c42e9e6158850c28769452310ba7985621430c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(168, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1876a05505ccb511318),
(161, .endScan 0x1b5bac0ca65191301add4680949a7232033a35a7029451b84289a87b3149454898),
(146, .endScan 0x34a35b9829a2a42c0543513565145c8f043b2a5489905bd4c21893286d780d8294a30b710),
(145, .endScan 0xb40cf694145a52320321a877129c70a94289ab1b214a64c8d0),
(140, .endScan 0x35ba859828c51b840696e1aa04a8d98d0),
(138, .endScan 0xf1a06c2529390ba806626a70b096946a8),
(137, .endScan 0x2d7809b09494536a0),
(133, .endScan 0x6945cf540a65c850),
(131, .endScan 0x1518d1b580c4d94e0)]),
(274, .layer 0x41044206d631c20ce94d4888 0x21da5148c42e9e6158850c28769452310ba7985621430c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(168, .endScan 0x21daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a1870c2d52e60b511318),
(161, .endScan 0x41b057520a51bb190b809ae94145c693219d1a006e29cad28435181bac60b454898),
(148, .endScan 0x1310e819529c58cac05982dab0514ec8c843b2a5489905bd4c2190b286d634182a4a993708),
(145, .endScan 0xd460e5c414e246c617019dd2828b4a4643614276cc0a64c8d0),
(140, .endScan 0xc1d465a829390b940662e8709496946a8),
(138, .endScan 0x2ed4599828a89b8430982a8ea0a8dd8c8),
(137, .endScan 0x1d82ec067494d4888),
(133, .endScan 0x2d833c18d494d4888),
(131, .endScan 0x35781a05c8a721710)]),
(268, .layer 0x4104c206e620d711614536a0 0x10ed28a462174f30ac4286143b4a291885d3cc2b10a1861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186ea0699094a2dc2d0),
(161, .endScan 0x3171186b0a4d4ae10c2ea338294ca32261b0b41b062934e4642d9805b0acb454858),
(148, .endScan 0x33b70d5028c51b840657517065352131843b2a5489905bd4c2190b284696e1a908a8da8c8),
(146, .endScan 0xd9d00d83149c85d4146c1d9a829326468063751ab10c2936a0),
(145, .endScan 0x1301a8d4b2944ec640662a9689894736a0),
(138, .endScan 0x16ec068c529a2a42c06a0eab3a0a8a3708),
(137, .endScan 0x10ba8d3414a6992e0),
(133, .endScan 0x2e940cf214a65c850),
(131, .endScan 0x15385c04d4c4d94e0)]),
(266, .layer 0xc104c2076560148ba14d94e0 0x10ed28a462174f30ac4286143b4a291885d3cc2b10a1861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(168, .endScan 0x43b54a291885d3cc2b10a1861daa5148c42e9e6158850c30ed528a462174f30ac42861876a9452310ba7985621430c3b54a291885d3cc2b10a186eb8098454a2da2e0),
(161, .endScan 0xd46858b8a72b4a10c2616dc414a36a3202cc359a828b8d26405da8ab460b454858),
(148, .endScan 0xc1e22a1a949c85ca02ec1d9a82932646805986ae6a09513688),
(146, .endScan 0x183c2d97028a89b843601db2e05351131843b2a5489905bd4c218932870981ad6a0a8d58c8),
(145, .endScan 0x106a2915e2946b46406b7057380c44b6a0),
(140, .endScan 0x106c055ab29c45c3406a16a73a0a863710),
(137, .endScan 0x78cd1614a66a760),
(133, .endScan 0x10daca06b094d94e0),
(131, .endScan 0x3078da02d0a715708)]),
(168, .layer 0x36ac0aa0b99511318 0xed308a462174f30ac428617698452310ba7985621430bb4c2291885d3cc2b10a185da61148c42e9e6158850c2ed308a462174f30ac42861 []),
(161, .layer 0x2d998190d59454858 0x0 [(148, .endScan 0x43b2a5489905bd4c2190b287616506518a71a4c8),
(146, .endScan 0x43b2a5489905bd4c21893286d9831b0aca28c898),
(140, .endScan 0x682dc25c4a71a4c8),
(138, .endScan 0x28d850f474a28c898)]),
(148, .layer 0x251a51b5609513688 0xeca93026416f5308642ca1 [(137, .endScan 0x351a51a508a7192d0),
(131, .endScan 0x1e42616614a68c668)]),
(146, .layer 0x2d78419616128b6a0 0xeca93026416f5308624ca1 [(137, .endScan 0x28da511e14a4d12e0),
(133, .endScan 0x287741b0b0a453660)]),
(145, .layer 0x662952d1314736a0 0x0 [(140, .endScan 0x26033174a4a6918e8),
(138, .endScan 0x2402e7b520a6918e8)]),
(140, .layer 0x36740b29131694688 0x0 [(131, .endScan 0x1e828d7210a68c668)]),
(138, .layer 0x18daca06a61694688 0x0 [(133, .endScan 0x2e77013094a453660)]),
(137, .layer 0x2dc3450317144b6a0 0x0 []),
(133, .layer 0x357a01551a1453660 0x0 []),
(131, .layer 0x10385ba0ba14d94e0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_321_checked : valid 2 ((base ++ [578]) ++ [321]) t578_321 = true := by
  simp only [t578_321, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_296 : Tree := .layer 0x0 0x433a291885d44bab10a18619d148c42ea25d58850c2433a291885d44bab10a184433a291885d44bab10a18619d148c42ea25d58850c2f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a46217512eac42861867452310ba8975621430c33a291885d44bab10a18619d148c42ea25d58850c30ce8a46217512eac42861 [(148, .layer 0x0 0x4c33a291885d44bab10a184eca93026416f5308642ca1 [(137, .endScan 0x35c288c4b8a4992e0)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x3513518550a4d92e0),
(133, .endScan 0x3513518550a653660)]),
(145, .layer 0x20d4d1ae8114da8c8 0x112ce8a46217512eac42861 [(138, .endScan 0x2eb8083434a4d94e0)]),
(138, .layer 0x0 0x130ce8a46217512eac42861 []),
(137, .layer 0x4c6dc2e8114da8c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_296_checked : valid 2 ((base ++ [578]) ++ [296]) t578_296 = true := by
  simp only [t578_296, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_289 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca864210 [(276, .layer 0x2104c20761641652314da4c8 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8642ca1 [(146, .endScan 0x35a3319529c2a42c05d9503565185c8d043b2a5489905bd4c21893286d03658194a70b710),
(145, .endScan 0xab6100b3145b52b2015da8b8329990a8c36b40a4298a70b710),
(140, .endScan 0x35ba899828a51b840696e12a04acd98d0),
(138, .endScan 0x166a06c2c29331b2836b40844d496936a0),
(137, .endScan 0x9769758094da4c8),
(133, .endScan 0x3d45c7540a721710),
(131, .endScan 0x29d809469494da4e0)]),
(274, .layer 0xa104c206d6341b036148b6a0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c842eca93026417152e8624ca1 [(148, .endScan 0x2ece81a529a4642c06b46433a518cc8d043b2a5489905bd4c2190b286d03638294a713708),
(145, .endScan 0xb5c2eac14cc854616ec0212e28b6a4642d4811b094a733708),
(140, .endScan 0x1b4a2812e29385b2836b40860d496936a0),
(138, .endScan 0x2ed4559828c89b8402d70bac20a6d48c8),
(137, .endScan 0x2d6341b0b0948b6a0),
(133, .endScan 0x329a8168d094dc4c8),
(131, .endScan 0x3681da2858a6cc850)]),
(268, .layer 0xc104c2068da416e8094da4c8 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x33b7095028e51b8406b751306534a131843b2a5489905bd4c2190b2866170b3108aada8c8),
(146, .endScan 0xd851609714998d941847464352932647436b40860d496936a0),
(145, .endScan 0x1b0a681732944e46420d45d358094da4c8),
(138, .endScan 0x1b5143a8629c2a42c36a08b50d0a6a3708),
(137, .endScan 0x6b2cc02d4a64b710),
(133, .endScan 0x28d40c72b0a6a3708),
(131, .endScan 0xd64d758094da4c8)]),
(266, .layer 0x4109820a8d8510e72948b6a0 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(148, .endScan 0x8f5140b3149c39941b41414352936647436b40844d496936a0),
(146, .endScan 0x183c2d57028c89b8435086b9d05352131843b2a5489905bd4c218932845da8ab420a6d48c8),
(145, .endScan 0x146a06d592946a46428d7413314948b6a0),
(140, .endScan 0xae1a8d4329c4642c0dc351a850a663710),
(137, .endScan 0x36a2c110d4a6d12e0),
(133, .endScan 0x35106b358094da4c8),
(131, .endScan 0x24c33a3214a6cd850)]),
(148, .layer 0x36164165231693688 0xeca93026416f5308642ca1 [(137, .endScan 0x30ba0898b8a5592e0),
(131, .endScan 0x28da096e60a48b660)]),
(146, .layer 0x36105b2c381693688 0xeca93026416f5308624ca1 [(137, .endScan 0x28d8512c58a6e12d0),
(133, .endScan 0x32ba8104d4a653660)]),
(145, .layer 0x2910699eac154a518 0x0 [(140, .endScan 0x2d4309b094a2d94e0),
(138, .endScan 0x2ac3513094a2d94e0)]),
(140, .layer 0x28da416e809693688 0x0 [(131, .endScan 0x15c30b3414a68b660)]),
(138, .layer 0x2e105d2e841693688 0x0 [(133, .endScan 0x30bac110d4a653660)]),
(137, .layer 0x2d10699e74144a518 0x0 []),
(133, .layer 0xd35b0eb014da4c8 0x0 []),
(131, .layer 0x28d7212e0e148b660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_289_checked : valid 2 ((base ++ [578]) ++ [289]) t578_289 = true := by
  simp only [t578_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8642ca1 [(265, .layer 0xa104c2046b64c26a114d92d0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x6b46626a5265485843b2a5489905bd4c2189328687a8d7088950b710),
(145, .endScan 0xb84b809a94ca4dc2016b5807429cccab02e02e06ccca70a518),
(140, .endScan 0x35ba88b029951b8410d46b8d0ca721518),
(138, .endScan 0x1a81abd2829a2e42830b7098894a2da4e0),
(133, .endScan 0x6b464c4d4a654858),
(131, .endScan 0x6b64c26a0a2da4c8)]),
(259, .layer 0xc10502068da096acc148b660 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x1ab184d4229c29d303583518545325c8d043b2a5489905bd4c218932845d8d01e94a6d4888),
(145, .endScan 0xa16a35d014ca7232182a2ed5828b90a8c30350bb560a722318),
(140, .endScan 0x696e1354094d98d0),
(138, .endScan 0x75a061ac29a2e4681a1ad0358ca2d4988),
(137, .endScan 0x28da096bc0a2536a0),
(133, .endScan 0xe940d46aca654898)]),
(146, .layer 0x0 0xeca93026416f5308624ca1 [(137, .endScan 0x358351854ca25c8d0),
(133, .endScan 0x32b40da074a654858)]),
(145, .layer 0x2d78418652944b710 0x0 [(140, .endScan 0x28586b7304a721518),
(138, .endScan 0x2a17303474a3948c8)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x6b7511660a2a3708)]),
(138, .layer 0x0 0x0 [(133, .endScan 0xcb4618570a463790)]),
(137, .layer 0x976973b01293688 0x0 []),
(133, .layer 0x4d41d758814d98d0 0x0 []),
(131, .layer 0x6b64c26ac1293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_276_checked : valid 2 ((base ++ [578]) ++ [276]) t578_276 = true := by
  simp only [t578_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8624ca1 [(265, .layer 0xc104c2075106b34a814d92d0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xd951003a94e36558170835b3029949b842e141d5cc0a71a508),
(140, .endScan 0x185ac6d2829a6642836b4080cd4a2da4e0),
(138, .endScan 0x1a8175d1029989b843600dae5c0a71a508),
(133, .endScan 0x35106b34a0a2da4c8),
(131, .endScan 0x35816a30aca68c858)]),
(261, .layer 0xc1048206ac35133829453660 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x150bb6ac145c854617019dba02994a46401d7057560a722318),
(140, .endScan 0xee1a8c2c29a6642828d407a3a4ac9c888),
(138, .endScan 0x6835b7140b4d48c8),
(137, .endScan 0x2dda0103d4a28b6a0),
(131, .endScan 0x15c33a30b0a68c858)]),
(145, .layer 0x2a146c73b01513708 0x0 [(140, .endScan 0x2d183c3474a2948c8),
(138, .endScan 0x2d70b8d60a721518)]),
(140, .layer 0x0 0x0 [(131, .endScan 0x19ad17460a50b790)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x5da8aa660a313708)]),
(137, .layer 0x20b46d33b01293688 0x0 []),
(133, .layer 0x35106b34ac1293688 0x0 []),
(131, .layer 0x6971a06a994d48c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_274_checked : valid 2 ((base ++ [578]) ++ [274]) t578_274 = true := by
  simp only [t578_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x2104c204642e9699814d94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x168c3313529a2a42c28d40d9d88a30b710),
(137, .endScan 0x28d44d7088a6d9310),
(133, .endScan 0x2d1864c4d4a65c850),
(131, .endScan 0x305ad128d094d94e0)]),
(266, .layer 0xc104c206ac351311294d94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x1b0ae812e29a4642c1bc3518550a265710),
(137, .endScan 0x35616a30b0a6e1310),
(133, .endScan 0x30566a30b094d94e0),
(131, .endScan 0x35616a3094a6cc850)]),
(140, .layer 0x2c184d6e701293688 0x0 [(131, .endScan 0x10d70b3560a88b660)]),
(138, .layer 0x2c1859ae701293688 0x0 [(133, .endScan 0x2dc3413314a453660)]),
(137, .layer 0x34146956b014d92d0 0x0 []),
(133, .layer 0x562ed16b01453660 0x0 []),
(131, .layer 0x28d7212e70148b660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_273_checked : valid 2 ((base ++ [578]) ++ [273]) t578_273 = true := by
  simp only [t578_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0xc10482056a30b2e0e148b660 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x16e0c6d1029c2a52c18d751a1a0a6d4888),
(137, .endScan 0x36a20b2b18a6d12a0),
(133, .endScan 0xe146745d0a654898)]),
(138, .layer 0x0 0x0 [(133, .endScan 0x2d186622d4a654858)]),
(137, .layer 0x6966a25c114d92d0 0x0 []),
(133, .layer 0x30b403b2b1949c8c8 0x0 []),
(131, .layer 0x3092d1b3941293688 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_268_checked : valid 2 ((base ++ [578]) ++ [268]) t578_268 = true := by
  simp only [t578_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xc1050206dd84113c29453660 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x30584b2878a699360),
(131, .endScan 0x16970a0674a68c858)]),
(137, .layer 0x35106b345414d92d0 0x0 []),
(133, .layer 0x34146973941293688 0x0 []),
(131, .layer 0x1e831a2e4194d4948 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_266_checked : valid 2 ((base ++ [578]) ++ [266]) t578_266 = true := by
  simp only [t578_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x562eca6b01453660 0x0 []),
(131, .layer 0x15da01607a948b660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_265_checked : valid 2 ((base ++ [578]) ++ [265]) t578_265 = true := by
  simp only [t578_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x15da0160b9948b660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_261_checked : valid 2 ((base ++ [578]) ++ [261]) t578_261 = true := by
  simp only [t578_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t578_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t578_259_checked : valid 2 ((base ++ [578]) ++ [259]) t578_259 = true := by
  simp only [t578_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_289 : Tree := .layer 0x0 0x219d148c42ea25d58850c30ce8a46217512eac42861219d148c42ea25d58850c21e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421867452310ba8975621430c33a291885d44bab10a18619d148c42ea25d58850c30ce8a46217512eac42861 [(148, .layer 0x30b6680cc29693688 0x4c33a291885d44bab10a184eca93026416f5308642ca1 [(137, .endScan 0x30b7611094a4d92e0)]),
(146, .layer 0x2502ed663014da4c8 0xeca93026416f5308624ca1 [(137, .endScan 0x350c6d6540a7212d0),
(133, .endScan 0x3a34c44d4a695660)]),
(145, .layer 0x4da8b31b014da4c8 0x112ce8a46217512eac42861 [(138, .endScan 0x2ad44c20d4a2d94e0)]),
(138, .layer 0x35106d658414da4c8 0x130ce8a46217512eac42861 []),
(137, .layer 0x26035b8cb014da4c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_289_checked : valid 2 ((base ++ [577]) ++ [289]) t577_289 = true := by
  simp only [t577_289, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_276 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8642ca1 [(265, .layer 0x610482068d66114c294d92d0 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x36b402c5c5469485843b2a5489905bd4c21893286d034c9894958b710),
(145, .endScan 0xb84a98c214cd4f42190c23c4529c94aac2e02cc0ccca74a518),
(140, .endScan 0x35b161a829951b8416145cf504a721518),
(138, .endScan 0x6d59d2829a4e43405836b3580a2da4c8),
(133, .endScan 0x9a96b6a0a6d4868),
(131, .endScan 0x4dad58580a2da8c8)]),
(259, .layer 0x8104c20457a057682948b660 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(146, .endScan 0x16e0f103429c49d303057616505329c8c843b2a5489905bd4c2189328688b617074a64c898),
(145, .endScan 0xa1e506d414c98ec4182b8577028b90a8c31584628d4a6e2328),
(140, .endScan 0x26146aae8094d98d0),
(138, .endScan 0x174a0623529a4e46428d66118b8a2536a0),
(137, .endScan 0x45adcc580a2da988),
(133, .endScan 0x6740d4dd0a6d4888)]),
(146, .layer 0x2d034c9832958b710 0xeca93026416f5308624ca1 [(137, .endScan 0x5c16a26aca29c8c8),
(133, .endScan 0x36b402c598a694858)]),
(145, .layer 0x291ad83661150b710 0x0 [(140, .endScan 0x6545cf504a721518),
(138, .endScan 0x2a17663414a2d48c8)]),
(140, .layer 0x26146aae8094d98d0 0x0 [(131, .endScan 0x6766a16a0a2e2708)]),
(138, .layer 0x5836b355012da4c8 0x0 [(133, .endScan 0x34746204d4a4e1750)]),
(137, .layer 0x28d6611cc29691298 0x0 []),
(133, .layer 0x26b40d48d114d98d0 0x0 []),
(131, .layer 0x26148d5dd01691898 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_276_checked : valid 2 ((base ++ [577]) ++ [276]) t577_276 = true := by
  simp only [t577_276, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8624ca1 [(265, .layer 0x610582075106d64a814d92d0 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xb56353814e48556170816b30299a9b842b106b8ca0a79a508),
(140, .endScan 0xcd13098529a46bd025184bb580a2da4c8),
(138, .endScan 0x35a80cb529991b8410d43d4dc0a721518),
(133, .endScan 0x59a899d80a2da588),
(131, .endScan 0x3578417094a6ca460)]),
(261, .layer 0x8108c204562ec66829493660 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x190d6eac145c8546016d43b062992a474015a89acc0a6da328),
(140, .endScan 0x184a3562e29a4642c36940a84b8a2da8c8),
(138, .endScan 0x30742d45d094e1710),
(137, .endScan 0x4435af580a2ca8f0),
(131, .endScan 0x357a815418a6cc850)]),
(145, .layer 0x28746d0eb01493708 0x0 [(140, .endScan 0x28d466a5c0a2d48c8),
(138, .endScan 0x2c2bd4dc0a721518)]),
(140, .layer 0x25184bb5701293688 0x0 [(131, .endScan 0x2dc3611c14a48b660)]),
(138, .layer 0x30742d45c614e1710 0x0 [(133, .endScan 0x6b5019674a323708)]),
(137, .layer 0x35106d64ac1691298 0x0 []),
(133, .layer 0xd35d64ac1293688 0x0 []),
(131, .layer 0x285a5a33d0148b660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_274_checked : valid 2 ((base ++ [577]) ++ [274]) t577_274 = true := by
  simp only [t577_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084 [(268, .layer 0x610442042c2e32d9814d94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x3414dd8329aaa42c18d44a8598a2ce710),
(137, .endScan 0x10dad19d10a6a1318),
(133, .endScan 0x3302e2acc0a69c868),
(131, .endScan 0x30566a20b894d94e0)]),
(266, .layer 0x61050206ad44c211a94d94e0 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x144cee03529a6642828795c06b0a2a3708),
(137, .endScan 0x15c33d40b0a6a1318),
(133, .endScan 0x30566d40b094d94e0),
(131, .endScan 0x67311aca0a691728)]),
(140, .layer 0x30b66163c11313688 0x0 [(131, .endScan 0x1e02dc24b8a4cc650)]),
(138, .layer 0x34146d2d5012da4c8 0x0 [(133, .endScan 0x30b44c6bc0a893660)]),
(137, .layer 0x34146d2ab014d92d0 0x0 []),
(133, .layer 0x28574c451a14d94e0 0x0 []),
(131, .layer 0x3222ed441614d94e0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_273_checked : valid 2 ((base ++ [577]) ++ [273]) t577_273 = true := by
  simp only [t577_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_268 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(259, .layer 0x81048205e940cadc214cc650 0x21e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(138, .endScan 0x16e0f113029c4a52c350aea23c0a64c898),
(137, .endScan 0x36a2d62098a6d12a0),
(133, .endScan 0x1e940b8ea0a6d4888)]),
(138, .layer 0x2dd8089917150b710 0x0 [(133, .endScan 0x28d853a3a0a694858)]),
(137, .layer 0x36160aa4a314d92d0 0x0 []),
(133, .layer 0x26b40d48d114da8c8 0x0 []),
(131, .layer 0x20dad19d119291898 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_268_checked : valid 2 ((base ++ [577]) ++ [268]) t577_268 = true := by
  simp only [t577_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0x810582045c34c6d8c1493660 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x36a2ca8098a6d92a0),
(131, .endScan 0x1eb70190b0a6cc850)]),
(137, .layer 0x35106d645414d92d0 0x0 []),
(133, .layer 0x34146d2b941293688 0x0 []),
(131, .layer 0x3662cb054314cc650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_266_checked : valid 2 ((base ++ [577]) ++ [266]) t577_266 = true := by
  simp only [t577_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x30784a56b014d1760 0x0 []),
(131, .layer 0x5d31d10b014d9ad0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_265_checked : valid 2 ((base ++ [577]) ++ [265]) t577_265 = true := by
  simp only [t577_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x1dda01721614ca660 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_261_checked : valid 2 ((base ++ [577]) ++ [261]) t577_261 = true := by
  simp only [t577_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t577_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t577_259_checked : valid 2 ((base ++ [577]) ++ [259]) t577_259 = true := by
  simp only [t577_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t532_521 : Tree := .layer 0x0 0x768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(274, .layer 0xa1088206d034cb312928b710 0x225d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084eca93026417152e8624ca1 [(261, .endScan 0xba0ab0a314d97222005ba6ce831229b843401ada885171da8803b0aa0b8a6e346c098a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c10882042d46345cca8d4858),
(145, .endScan 0xb61289714d9754203417297028b89ba401d46b04cca4d4358),
(140, .endScan 0x185d468a829331b8405d9d11d1894e2508),
(138, .endScan 0x5b8ed2829b4e4282d130d98b0a453708),
(133, .endScan 0x6b41cc4d4a4d4858),
(131, .endScan 0x35216a20b8a663710)]),
(273, .layer 0x81054206e12dc089994ca518 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x59dd2e04a719560478158614a72b50d01a899598145d2dc41314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421210542042d75601d0a719560),
(266, .endScan 0xd5b97505388cc506a0646ea0c4e26cc0a3583642945a8dc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181044206e12ac04d4a653708),
(140, .endScan 0x6b16ba829331b843616315d1894e2508),
(138, .endScan 0x1b4a0530629389ba43598076078952a4c8),
(133, .endScan 0x32b8037510a713660),
(131, .endScan 0x2e12dc1098a653708)]),
(268, .layer 0x210502050d60d71a194e1518 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x1a83a0af14e28e94006aeece829c2a4442629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421410502058d60d72a0a662708),
(138, .endScan 0x2e10ece829c51d2800d55d9510a663708),
(133, .endScan 0x6a0e62ad0a71aa60),
(131, .endScan 0x3519d1a3a094e2508)]),
(266, .layer 0xc10842040d64bb4a1945a4c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x6b4059ea5385c8884c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10482040b71cf4a0a69c850),
(133, .endScan 0xb71cb4a0b4d4858),
(131, .endScan 0x26160ba6a0a68b650)]),
(261, .layer 0xc108c2046b41c989a94d4858 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x2e82b585c0a65c888)]),
(259, .layer 0x610542068d6612b98145a4c8 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t532_521_checked : valid 2 ((base ++ [532]) ++ [521]) t532_521 = true := by
  simp only [t532_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t532_274 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba97865432108ca90e26417152e8624ca1 [(265, .layer 0x210502075816a10b9945c8c8 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0xb519cb814e18d52005ca63a02996ad8c0622cc1cd4a69d310),
(140, .endScan 0x185d468a829a31b8405985c750ca29c8d0),
(138, .endScan 0x1b5a200ae29951b842dd060e0d4a65a508),
(133, .endScan 0x1c2ea2ccca29c8d0),
(131, .endScan 0x3521ea20b8a662518)]),
(261, .layer 0xc10882042d46345d194d4858 0x8796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(145, .endScan 0x98da3d4151956c2014cf01742998ad6401d8550578a71a360),
(140, .endScan 0x43d4b2291885d4bc2b10a1873a32158d0a2e2b08),
(138, .endScan 0xb74d9d40c453708),
(137, .endScan 0x6b42cc4d4a2cc898),
(131, .endScan 0x2e82ac28cca65c888)]),
(145, .layer 0x1d46b045994d4358 0xf12c8a4621752f0ac42861 [(138, .endScan 0x2d06ae5c0a65d508)]),
(140, .layer 0x0 0x12f0c8a4621752f0ac42861 []),
(138, .layer 0x0 0x0 [(133, .endScan 0x1d46b1ea0a2a3710)]),
(137, .layer 0x6b42cc4ca92cc898 0x0 []),
(133, .layer 0x6940c65cd1699950 0x0 []),
(131, .layer 0x5c16a22af1463708 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t532_274_checked : valid 2 ((base ++ [532]) ++ [274]) t532_274 = true := by
  simp only [t532_274, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t532_273 : Tree := .layer 0x0 0x786452310ba9785621430bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084f0c8a46217530eac42861 [(266, .layer 0x41044206a1766068e94548c8 0x21e59148c42ea5e158850c30f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x2e74418654a662708),
(133, .endScan 0x2a3636e80b4d4858),
(131, .endScan 0x2bc2e82898a68c650)]),
(138, .layer 0x2ad8581897145c4c8 0xf12c8a4621752f0ac42861 []),
(137, .layer 0x2dcc66109a94548c8 0x0 []),
(133, .layer 0x32946228b994d4858 0x0 []),
(131, .layer 0x28d2e8150f1453708 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t532_273_checked : valid 2 ((base ++ [532]) ++ [273]) t532_273 = true := by
  simp only [t532_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t532_266 : Tree := .layer 0x0 0x43b2291885d4c3ab10a1861d9148c42ea61d58850c2786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ec8a46217530eac42861 [(137, .layer 0xd64bb4a194992d0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t532_266_checked : valid 2 ((base ++ [532]) ++ [266]) t532_266 = true := by
  simp only [t532_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t532_265 : Tree := .layer 0x0 0xf0c8a4621752f0ac42861786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x28d6612b98145a4c8 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t532_265_checked : valid 2 ((base ++ [532]) ++ [265]) t532_265 = true := by
  simp only [t532_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_521 : Tree := .layer 0x0 0xed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(273, .layer 0x8104c206b106b8e9414da508 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0x5ca86b506270bc606a05676a0a71390a0b8416057145acdc21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181044206e102d6cc0a653708),
(266, .endScan 0x33b60c02c5394a66000abdacc094e42ab0776100ab145d89c21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421610542042d58d61c0a721558),
(140, .endScan 0x3596e02629385b2806b2dc04cc951a4c8),
(138, .endScan 0x2ed44a2629329b8428d85b189894da508),
(133, .endScan 0x2a185b34c0a653708),
(131, .endScan 0x28d05c1598a70b650)]),
(268, .layer 0x81044207092d1b581945a4c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(259, .endScan 0x29da61148c42ea25d58850c33542807529c78c4c2629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642181048207092d1b580a68b650),
(138, .endScan 0x6d6957029c6a42c1d036b3520a6a1710),
(133, .endScan 0xd73374a0a69c850),
(131, .endScan 0x3092d1b580b4ca458)]),
(266, .layer 0x8104c2055c2bc211a94e1518 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842 [(261, .endScan 0x1eae81a8c5388c8504c53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421a10502076b50802b8a663708),
(133, .endScan 0x36b28a1c1894da508),
(131, .endScan 0x1ea68a02d0a732660)]),
(261, .layer 0x610542076a2cb0313145a4c8 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x6a34b04d4a68b650)]),
(259, .layer 0xa10582074a2ed051194ca458 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_521_checked : valid 2 ((base ++ [530]) ++ [521]) t530_521 = true := by
  simp only [t530_521, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_517 : Tree := .layer 0x0 0xed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421768543210ba8976543210bb42a19085d44bb2a19085da150c842ea25d950c842ed0a864217512eca86421 [(273, .layer 0x810542069d85a840f14e2318 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a19084 [(268, .endScan 0xa6789452310ba8975621430e0f08ad18a70d4e1002eb357814622dc41314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca86421c1044206e03276e80a6548c8),
(266, .endScan 0x33905c05c5350d6506af502c18a68c4e10d98b44a314d189c21314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca8642198a76543210ba9786543210cc53b2a19085d4bc32a19086629d950c842ea5e1950c843314eca86421752f0ca864216109020685469b074a2e1518),
(140, .endScan 0x43b54a291885d3cc2b10a1874540bb0acc45a8c8),
(138, .endScan 0x28746d16a09893708),
(137, .endScan 0x2da88e8b8a663508),
(131, .endScan 0x2a7461ae10a70b460)]),
(268, .layer 0x410442074540bb095945a8c8 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c842ed308a46217512eac42861 [(138, .endScan 0x36740b03b8a2a1710),
(137, .endScan 0x3598160558a74c8d0),
(131, .endScan 0x33a2e42c1894dc888)]),
(266, .layer 0x8104820767421607712a1710 0x44bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(137, .endScan 0x6b50784d4a64c8d0),
(131, .endScan 0x2e943198d4a4cc850)]),
(265, .layer 0xa104c204562e5a6b0144b6a0 0x8976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [(131, .endScan 0x266a81ac18a68b868)]),
(259, .layer 0x4104c20665431acb814ca858 0x112eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca864218976543210ba9786543210c4bb2a19085d4bc32a1908625d950c842ea5e1950c84312eca86421752f0ca86421 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_517_checked : valid 2 ((base ++ [530]) ++ [517]) t530_517 = true := by
  simp only [t530_517, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_273 : Tree := .layer 0x0 0x3c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19084cf08a46217512eac42861 [(266, .layer 0x8104c206ad83a211714e1518 0x10f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(140, .endScan 0x43b54a291885d3cc2b10a1873a2e150d0a662708),
(137, .endScan 0x357a816058a662708),
(133, .endScan 0x285469b07494e1518),
(131, .endScan 0x2bd44c02b8a70a660)]),
(140, .layer 0x2bd468109a9654688 0xed308a462174f30ac42861 []),
(138, .layer 0x28785990d29293708 0x0 [(133, .endScan 0x5da894478a453708)]),
(137, .layer 0x2a985630ce94548c8 0x0 []),
(133, .layer 0x28d85b140f1453708 0x0 []),
(131, .layer 0x323859451994e1518 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_273_checked : valid 2 ((base ++ [530]) ++ [273]) t530_273 = true := by
  simp only [t530_273, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_268 : Tree := .layer 0x0 0x433a291885d44bab10a18619d148c42ea25d58850c23c32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c8430ce8a46217512eac42861 [(138, .layer 0x0 0x130ce8a46217512eac42861 []),
(137, .layer 0x3092d1b58194992d0 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_268_checked : valid 2 ((base ++ [530]) ++ [268]) t530_268 = true := by
  simp only [t530_268, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842 [(261, .layer 0xa10502076b50802af1463708 0x43cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca864218796543210ba9786543210c3cb2a19085d4bc32a190861e5950c842ea5e1950c8430f2ca86421752f0ca86421 [(137, .endScan 0x36b58803b8a6a1310),
(131, .endScan 0x1eae81a8d0a68c850)]),
(137, .layer 0x358d0c131a946c8c8 0x0 []),
(133, .layer 0x30baca23191313688 0x0 []),
(131, .layer 0x3682ba221714ca858 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_266_checked : valid 2 ((base ++ [530]) ++ [266]) t530_266 = true := by
  simp only [t530_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x562e3a6b01493660 0x0 []),
(131, .layer 0x30bac83570148b650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_265_checked : valid 2 ((base ++ [530]) ++ [265]) t530_265 = true := by
  simp only [t530_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_261 : Tree := .layer 0x0 0xf0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x5c2cd04b9948b650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_261_checked : valid 2 ((base ++ [530]) ++ [261]) t530_261 = true := by
  simp only [t530_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t530_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t530_259_checked : valid 2 ((base ++ [530]) ++ [259]) t530_259 = true := by
  simp only [t530_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t529_266 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842cf08a46217512eac42861 [(137, .layer 0x30baca238314992d0 0x0 []),
(133, .layer 0x562e3a6b01493660 0x0 []),
(131, .layer 0x5dac134ac148b650 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t529_266_checked : valid 2 ((base ++ [529]) ++ [266]) t529_266 = true := by
  simp only [t529_266, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t529_265 : Tree := .layer 0x0 0x786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(133, .layer 0x30bac646a214da460 0x0 []),
(131, .layer 0x2e1631359814ca458 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t529_265_checked : valid 2 ((base ++ [529]) ++ [265]) t529_265 = true := by
  simp only [t529_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t529_261 : Tree := .layer 0x0 0x219d148c42ea25d58850c2f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t529_261_checked : valid 2 ((base ++ [529]) ++ [261]) t529_261 = true := by
  simp only [t529_261, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t529_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t529_259_checked : valid 2 ((base ++ [529]) ++ [259]) t529_259 = true := by
  simp only [t529_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t522_265 : Tree := .layer 0x0 0xf0c8a4621752f0ac42861786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 [(131, .layer 0x35928c20af14ca458 0x0 [])]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t522_265_checked : valid 2 ((base ++ [522]) ++ [265]) t522_265 = true := by
  simp only [t522_265, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private def t521_259 : Tree := .layer 0x0 0x1e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421786543210ba9786543210bc32a19085d4bc32a19085e1950c842ea5e1950c842f0ca86421752f0ca86421 []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem t521_259_checked : valid 2 ((base ++ [521]) ++ [259]) t521_259 = true := by
  simp only [t521_259, valid, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child580 :
    ∃ cs w, frontier (base ++ [580]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [580]) ++ [b]) t = true := by
  refine ⟨[560, 552, 545, 529, 521, 515, 322, 321, 304, 296, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0x33a291885d44bab10a18419d50c842ea25d950c84222bb10985cd4390b29a048aec42617350e42ca86133a291885d4c3ab10a184, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, t580_521_checked⟩
  · exact ⟨_, t580_515_checked⟩
  · exact ⟨_, t580_322_checked⟩
  · exact ⟨_, t580_321_checked⟩
  · exact ⟨_, t580_304_checked⟩
  · exact ⟨_, t580_296_checked⟩
  · exact ⟨_, t580_289_checked⟩
  · exact ⟨_, t580_276_checked⟩
  · exact ⟨_, t580_274_checked⟩
  · exact ⟨_, t580_273_checked⟩
  · exact ⟨_, t580_268_checked⟩
  · exact ⟨_, t580_266_checked⟩
  · exact ⟨_, t580_265_checked⟩
  · exact ⟨_, t580_261_checked⟩
  · exact ⟨_, t580_259_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child578 :
    ∃ cs w, frontier (base ++ [578]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [578]) ++ [b]) t = true := by
  refine ⟨[552, 545, 532, 529, 524, 521, 517, 321, 296, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0x19d148c42ea25d58850c267452310ba897562143099d50c842ea25d950c842cea864217512eca8642100ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, t578_521_checked⟩
  · exact ⟨_, t578_517_checked⟩
  · exact ⟨_, t578_321_checked⟩
  · exact ⟨_, t578_296_checked⟩
  · exact ⟨_, t578_289_checked⟩
  · exact ⟨_, t578_276_checked⟩
  · exact ⟨_, t578_274_checked⟩
  · exact ⟨_, t578_273_checked⟩
  · exact ⟨_, t578_268_checked⟩
  · exact ⟨_, t578_266_checked⟩
  · exact ⟨_, t578_265_checked⟩
  · exact ⟨_, t578_261_checked⟩
  · exact ⟨_, t578_259_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child577 :
    ∃ cs w, frontier (base ++ [577]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [577]) ++ [b]) t = true := by
  refine ⟨[532, 530, 524, 522, 289, 276, 274, 273, 268, 266, 265, 261, 259], 0xce8a46217512eac4286167452310ba8975621430b3a291885d44bab10a1859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210833a291885d4c3ab10a1859d148c42ea61d58850c2ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · exact ⟨_, t577_289_checked⟩
  · exact ⟨_, t577_276_checked⟩
  · exact ⟨_, t577_274_checked⟩
  · exact ⟨_, t577_273_checked⟩
  · exact ⟨_, t577_268_checked⟩
  · exact ⟨_, t577_266_checked⟩
  · exact ⟨_, t577_265_checked⟩
  · exact ⟨_, t577_261_checked⟩
  · exact ⟨_, t577_259_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child532 :
    ∃ cs w, frontier (base ++ [532]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [532]) ++ [b]) t = true := by
  refine ⟨[521, 274, 273, 266, 265], 0x1d9148c42ea61d58850c2ec8a46217530eac428611d9148c42ea61d58850c233aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210bb2291885d4c3ab10a184a8ec26417350e8642ca1, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t532_521_checked⟩
  · exact ⟨_, t532_274_checked⟩
  · exact ⟨_, t532_273_checked⟩
  · exact ⟨_, t532_266_checked⟩
  · exact ⟨_, t532_265_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child530 :
    ∃ cs w, frontier (base ++ [530]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [530]) ++ [b]) t = true := by
  refine ⟨[521, 517, 273, 268, 266, 265, 261, 259], 0x67543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba89765432108a8ec26417350e8624ca1, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, t530_521_checked⟩
  · exact ⟨_, t530_517_checked⟩
  · exact ⟨_, t530_273_checked⟩
  · exact ⟨_, t530_268_checked⟩
  · exact ⟨_, t530_266_checked⟩
  · exact ⟨_, t530_265_checked⟩
  · exact ⟨_, t530_261_checked⟩
  · exact ⟨_, t530_259_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child529 :
    ∃ cs w, frontier (base ++ [529]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [529]) ++ [b]) t = true := by
  refine ⟨[522, 266, 265, 261, 259], 0xce8a46217512eac4286167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a19084ce8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨_, t529_266_checked⟩
  · exact ⟨_, t529_265_checked⟩
  · exact ⟨_, t529_261_checked⟩
  · exact ⟨_, t529_259_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child522 :
    ∃ cs w, frontier (base ++ [522]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [522]) ++ [b]) t = true := by
  refine ⟨[265], 0x76452310ba9875621430bb2291885d4c3ab10a184cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842ec8a46217530eac42861, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact ⟨_, t522_265_checked⟩



set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem child521 :
    ∃ cs w, frontier (base ++ [521]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [521]) ++ [b]) t = true := by
  refine ⟨[259], 0x19d148c42ea25d58850c2cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca8642167543210ba8976543210b3aa19085d44bb2a190859d50c842ea25d950c842cea864217512eca86421, by decide +kernel, ?_⟩
  intro b hb hhigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl
  · exact ⟨_, t521_259_checked⟩


private theorem all_children : ∀ a ∈ [580, 578, 577, 532, 530, 529, 522, 521],
    ∃ cs w, frontier (base ++ [a]) w = some (0, cs) ∧
      ∀ b ∈ cs, b < 522 → ∃ t, valid 2 ((base ++ [a]) ++ [b]) t = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  apply finish ?_ all_children
  intro a ha hm
  exact frontier_mem (tail := []) ha (by simpa using hm) top_frontier
