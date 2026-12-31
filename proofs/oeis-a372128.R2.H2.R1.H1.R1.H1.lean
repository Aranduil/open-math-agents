import OMAReductions.R_oeis_a372128_R2_H2_R1_H1_R1

open OMA.S_oeis_a372128

private inductive BitTrie
  | leaf (b : Bool)
  | node (l r : BitTrie)

private def BitTrie.empty : ℕ → BitTrie
  | 0 => .leaf false
  | d + 1 =>
    let sub := BitTrie.empty d
    .node sub sub

private def BitTrie.mem : BitTrie → ℕ → Bool
  | .leaf b, _ => b
  | .node l r, k => if k % 2 == 0 then l.mem (k / 2) else r.mem (k / 2)

private def BitTrie.ins : BitTrie → ℕ → BitTrie
  | .leaf _, _ => .leaf true
  | .node l r, k => if k % 2 == 0 then .node (l.ins (k / 2)) r else .node l (r.ins (k / 2))

private def BitTrie.depthOK : ℕ → BitTrie → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.depthOK d ∧ r.depthOK d
  | _, _ => False

private lemma BitTrie.depthOK_empty : ∀ d, (BitTrie.empty d).depthOK d
  | 0 => trivial
  | d + 1 => ⟨BitTrie.depthOK_empty d, BitTrie.depthOK_empty d⟩

private lemma BitTrie.depthOK_ins : ∀ {d} {t : BitTrie}, t.depthOK d → ∀ k, (t.ins k).depthOK d
  | 0, .leaf _, _, _ => trivial
  | d + 1, .node l r, ⟨hl, hr⟩, k => by
    simp only [BitTrie.ins]
    split_ifs
    · exact ⟨BitTrie.depthOK_ins hl _, hr⟩
    · exact ⟨hl, BitTrie.depthOK_ins hr _⟩

private lemma BitTrie.mem_empty : ∀ d k : ℕ, (BitTrie.empty d).mem k = false
  | 0, _ => rfl
  | d + 1, k => by
    simp only [BitTrie.empty, BitTrie.mem]
    split_ifs <;> exact BitTrie.mem_empty d _

private lemma BitTrie.mem_ins_iff : ∀ {d} {t : BitTrie}, t.depthOK d →
    ∀ k1 k2 : ℕ, k1 < 2 ^ d → k2 < 2 ^ d →
      ((t.ins k1).mem k2 = true ↔ k2 = k1 ∨ t.mem k2 = true)
  | 0, .leaf b, _, k1, k2, h1, h2 => by
    simp only [BitTrie.ins, BitTrie.mem]
    have : k2 = k1 := by omega
    simp [this]
  | d + 1, .node l r, ⟨hl, hr⟩, k1, k2, h1, h2 => by
    have hk1 : k1 / 2 < 2 ^ d := by rw [pow_succ] at h1; omega
    have hk2 : k2 / 2 < 2 ^ d := by rw [pow_succ] at h2; omega
    simp only [BitTrie.ins]
    split_ifs with c1
    · simp only [BitTrie.mem]
      split_ifs with c2
      · rw [BitTrie.mem_ins_iff hl _ _ hk1 hk2]
        simp only [beq_iff_eq] at c1 c2
        constructor
        · rintro (he | hm)
          · exact Or.inl (by omega)
          · exact Or.inr hm
        · rintro (rfl | hm)
          · exact Or.inl rfl
          · exact Or.inr hm
      · simp only [beq_iff_eq] at c1 c2
        constructor
        · intro hm
          exact Or.inr hm
        · rintro (rfl | hm)
          · exact absurd c1 c2
          · exact hm
    · simp only [BitTrie.mem]
      split_ifs with c2
      · simp only [beq_iff_eq] at c1 c2
        constructor
        · intro hm
          exact Or.inr hm
        · rintro (rfl | hm)
          · exact absurd c2 c1
          · exact hm
      · rw [BitTrie.mem_ins_iff hr _ _ hk1 hk2]
        simp only [beq_iff_eq] at c1 c2
        constructor
        · rintro (he | hm)
          · exact Or.inl (by omega)
          · exact Or.inr hm
        · rintro (rfl | hm)
          · exact Or.inl rfl
          · exact Or.inr hm

private def UsedInv (u : BitTrie) (l : List ℕ) : Prop :=
  u.depthOK 11 ∧ ∀ m, m < 2048 → (u.mem m = true ↔ m ∈ l)

private lemma UsedInv_ins {u : BitTrie} {l : List ℕ} (hu : UsedInv u l)
    {x : ℕ} (hx : x < 2048) : UsedInv (u.ins x) (x :: l) := by
  refine ⟨BitTrie.depthOK_ins hu.1 x, fun m hm => ?_⟩
  rw [BitTrie.mem_ins_iff hu.1 x m (by omega) (by omega), hu.2 m hm, List.mem_cons]

private lemma lor_lt_two_pow {a b : ℕ} (ha : a < 2048) (hb : b < 2048) : (a ||| b) < 2048 := by
  exact Nat.or_lt_two_pow (n := 11) (by omega) (by omega)

private def allBad (u : BitTrie) (x : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 =>
    (u.mem start || u.mem (start ||| x) || (start ||| x) == start) &&
      allBad u x (start + 1) cnt

private lemma allBad_spec {u : BitTrie} {x : ℕ} {l : List ℕ} (hu : UsedInv u l) (hx : x < 2048) :
    ∀ start cnt : ℕ, allBad u x start cnt = true →
      ∀ v, start ≤ v → v < start + cnt → v < 2048 →
        ¬ (0 < v ∧ v ∉ l ∧ (v ||| x) ∉ l ∧ (v ||| x) ≠ v)
  | _, 0, _, _, _, _, _ => by omega
  | start, cnt + 1, hb, v, hlo, hhi, hvlt => by
    simp only [allBad, Bool.and_eq_true] at hb
    by_cases heq : v = start
    · subst heq
      intro ⟨_, h1, h2, h3⟩
      have hb1 := hb.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hb1
      rcases hb1 with (hm1 | hm2) | he
      · exact h1 ((hu.2 v hvlt).mp hm1)
      · exact h2 ((hu.2 (v ||| x) (lor_lt_two_pow hvlt hx)).mp hm2)
      · exact h3 he
    · exact allBad_spec hu hx (start + 1) cnt hb.2 v (by omega) (by omega) hvlt

private lemma pick_eq_of_cert {l : List ℕ} {u : BitTrie} {x v : ℕ}
    (hu : UsedInv u l) (hx : x < 2048) (hv0 : 0 < v) (hvlt : v < 2048)
    (h1 : u.mem v = false) (h2 : u.mem (v ||| x) = false) (h3 : (v ||| x) ≠ v)
    (hbad : allBad u x 1 (v - 1) = true) : pick l x = v := by
  have hv_nmem : v ∉ l := fun hm => by
    have := (hu.2 v hvlt).mpr hm; rw [h1] at this; exact Bool.noConfusion this
  have hwx_nmem : (v ||| x) ∉ l := fun hm => by
    have := (hu.2 (v ||| x) (lor_lt_two_pow hvlt hx)).mpr hm; rw [h2] at this; exact Bool.noConfusion this
  have hmem : v ∈ {w : ℕ | 0 < w ∧ w ∉ l ∧ (w ||| x) ∉ l ∧ (w ||| x) ≠ w} :=
    ⟨hv0, hv_nmem, hwx_nmem, h3⟩
  unfold pick
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · have hs := Nat.sInf_mem (⟨v, hmem⟩ : {w : ℕ | 0 < w ∧ w ∉ l ∧ (w ||| x) ∉ l ∧ (w ||| x) ≠ w}.Nonempty)
    have hs1 : 0 < sInf {w : ℕ | 0 < w ∧ w ∉ l ∧ (w ||| x) ∉ l ∧ (w ||| x) ≠ w} := hs.1
    by_contra hlt
    exact allBad_spec hu hx 1 (v - 1) hbad _ (by omega) (by omega) (by omega) hs

private def runSteps : BitTrie → List ℕ → ℕ → List ℕ → Option (List ℕ)
  | _, revSeq, _, [] => some revSeq
  | u, revSeq, k, v :: rest =>
    let x := revSeq.getD (revSeq.length - 1 - k) 0
    if 0 < v && v < 2048 && x < 2048 && !u.mem v && !u.mem (v ||| x) &&
        (v ||| x) != v && allBad u x 1 (v - 1) then
      runSteps ((u.ins v).ins (v ||| x)) ((v ||| x) :: v :: revSeq) (k + 1) rest
    else none

private lemma reverse_getD_eq (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.reverse.getD k 0 = l.getD (l.length - 1 - k) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by omega), List.getElem_reverse]

private lemma terms_length : ∀ k : ℕ, (terms k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp [terms, terms_length k]; omega

private lemma runSteps_spec : ∀ (vs : List ℕ) (k : ℕ) (u : BitTrie) (revSeq out : List ℕ),
    terms k = revSeq → UsedInv u revSeq →
    runSteps u revSeq k vs = some out →
    terms (k + vs.length) = out
  | [], k, _, revSeq, out, htk, _, hrun => by
    simp only [runSteps, Option.some.injEq] at hrun
    subst hrun
    simpa using htk
  | v :: rest, k, u, revSeq, out, htk, hu, hrun => by
    simp only [runSteps] at hrun
    split_ifs at hrun with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
        beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hv0, hvlt⟩, hxlt⟩, hmv⟩, hmwx⟩, hne⟩, hbad⟩
      have hlen : revSeq.length = 2 * k + 1 := by rw [← htk, terms_length]
      have hx_eq : revSeq.reverse.getD k 0 = revSeq.getD (revSeq.length - 1 - k) 0 :=
        reverse_getD_eq revSeq k (by omega)
      have hpick : pick revSeq (revSeq.reverse.getD k 0) = v := by
        rw [hx_eq]
        exact pick_eq_of_cert hu hxlt hv0 hvlt hmv hmwx hne hbad
      have htk1 : terms (k + 1) =
          (v ||| revSeq.getD (revSeq.length - 1 - k) 0) :: v :: revSeq := by
        simp only [terms, htk]
        rw [hpick, hx_eq]
      have hu1 : UsedInv (u.ins v) (v :: revSeq) := UsedInv_ins hu hvlt
      have hu2 : UsedInv ((u.ins v).ins (v ||| revSeq.getD (revSeq.length - 1 - k) 0))
          ((v ||| revSeq.getD (revSeq.length - 1 - k) 0) :: v :: revSeq) :=
        UsedInv_ins hu1 (lor_lt_two_pow hvlt hxlt)
      have ih := runSteps_spec rest (k + 1) _ _ out htk1 hu2 hrun
      simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using ih

private lemma reverse_getD_add : ∀ d k i : ℕ, i < (terms k).length →
    (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0
  | 0, _, _, _ => rfl
  | d + 1, k, i, hi => by
    have hstep : (terms (k + d + 1)).reverse.getD i 0 = (terms (k + d)).reverse.getD i 0 := by
      simp only [terms, List.reverse_cons]
      have hlen : i < (terms (k + d)).reverse.length := by
        rw [List.length_reverse, terms_length]; rw [terms_length] at hi; omega
      rw [List.append_assoc]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
          List.getD_eq_getElem _ _ hlen, List.getElem_append_left hlen]
    calc (terms (k + (d + 1))).reverse.getD i 0
        = (terms (k + d + 1)).reverse.getD i 0 := by rw [Nat.add_assoc]
      _ = (terms (k + d)).reverse.getD i 0 := hstep
      _ = (terms k).reverse.getD i 0 := reverse_getD_add d k i hi

private lemma a_succ_eq_terms_getD {K i : ℕ} (hi : i < (terms K).length) :
    a (i + 1) = (terms K).reverse.getD i 0 := by
  unfold a
  simp only [Nat.add_sub_cancel]
  by_cases hle : i + 1 ≤ K
  · have hlen : i < (terms (i + 1)).length := by rw [terms_length]; omega
    have h := reverse_getD_add (K - (i + 1)) (i + 1) i hlen
    rw [show i + 1 + (K - (i + 1)) = K by omega] at h
    exact h.symm
  · have h := reverse_getD_add (i + 1 - K) K i hi
    rw [show K + (i + 1 - K) = i + 1 by omega] at h
    exact h

private def stepVs : List ℕ := [2, 4, 5, 8, 9, 16, 17, 18, 10, 19, 20, 13, 32, 24, 33, 28, 34, 35, 36, 40, 37, 38, 64, 39, 41, 65, 66, 44, 48, 50, 72, 42, 68, 67, 70, 69, 71, 73, 74, 75, 80, 81, 128, 82, 129, 22, 130, 131, 132, 84, 133, 49, 56, 76, 134, 88, 136, 83, 137, 90, 138, 85, 135, 96, 140, 11, 142, 89, 139, 98, 144, 100, 141, 143, 256, 104, 145, 146, 160, 147, 152, 52, 257, 148, 149, 45, 258, 112, 150, 77, 259, 153, 151, 120, 260, 154, 192, 92, 261, 157, 262, 108, 264, 161, 162, 168, 169, 164, 194, 156, 263, 172, 265, 163, 266, 193, 272, 195, 267, 268, 270, 166, 320, 269, 271, 196, 273, 165, 170, 200, 322, 274, 321, 275, 276, 201, 280, 281, 288, 176, 198, 224, 512, 180, 277, 284, 289, 323, 513, 87]

private def fullSeq : List ℕ := [1, 2, 3, 4, 6, 5, 7, 8, 12, 9, 15, 16, 21, 17, 23, 18, 26, 10, 14, 19, 27, 20, 31, 13, 29, 32, 53, 24, 25, 33, 55, 28, 30, 34, 58, 35, 43, 36, 46, 40, 59, 37, 63, 38, 54, 64, 95, 39, 47, 41, 61, 65, 97, 66, 119, 44, 60, 48, 57, 50, 51, 72, 127, 42, 62, 68, 94, 67, 99, 70, 126, 69, 103, 71, 111, 73, 109, 74, 110, 75, 107, 80, 123, 81, 117, 128, 191, 82, 118, 129, 183, 22, 86, 130, 223, 131, 167, 132, 175, 84, 125, 133, 189, 49, 113, 56, 121, 76, 78, 134, 247, 88, 124, 136, 188, 83, 115, 137, 185, 90, 122, 138, 187, 85, 93, 135, 255, 96, 106, 140, 190, 11, 79, 142, 222, 89, 91, 139, 235, 98, 102, 144, 254, 100, 101, 141, 239, 143, 207, 256, 367, 104, 105, 145, 253, 146, 218, 160, 238, 147, 219, 152, 251, 52, 116, 257, 379, 148, 213, 149, 245, 45, 173, 258, 447, 112, 114, 150, 246, 77, 205, 259, 439, 153, 159, 151, 215, 120, 250, 260, 479, 154, 155, 192, 231, 92, 220, 261, 431, 157, 221, 262, 383, 108, 237, 264, 445, 161, 177, 162, 243, 168, 184, 169, 249, 164, 236, 194, 206, 156, 158, 263, 503, 172, 252, 265, 381, 163, 171, 266, 446, 193, 211, 272, 371, 195, 203, 267, 443, 268, 350, 270, 382, 166, 174, 320, 507, 269, 349, 271, 351, 196, 199, 273, 511, 165, 229, 170, 234, 200, 204, 322, 510, 274, 283, 321, 335, 275, 415, 276, 478, 201, 217, 280, 347, 281, 411, 288, 491, 176, 242, 198, 230, 224, 240, 512, 766, 180, 244, 277, 373, 284, 413, 289, 495, 323, 463, 513, 719, 87, 343]

private def initUsed : BitTrie := (BitTrie.empty 11).ins 1

private lemma run_ok : runSteps initUsed [1] 0 stepVs = some fullSeq.reverse := by
  decide +kernel

private def posTab : List (ℕ × ℕ) := [(1, 0), (2, 1), (3, 2), (4, 3), (5, 5), (6, 4), (7, 6), (8, 7), (9, 9), (10, 17), (11, 131), (12, 8), (13, 23), (14, 18), (15, 10), (16, 11), (17, 13), (18, 15), (19, 19), (20, 21), (21, 12), (22, 91), (23, 14), (24, 27), (25, 28), (26, 16), (27, 20), (28, 31), (29, 24), (30, 32), (31, 22), (32, 25), (33, 29), (34, 33), (35, 35), (36, 37), (37, 41), (38, 43), (39, 47), (40, 39), (41, 49), (42, 63), (43, 36), (44, 55), (45, 171), (46, 38), (47, 48), (48, 57), (49, 103), (50, 59), (51, 60), (52, 163), (53, 26), (54, 44), (55, 30), (56, 105), (57, 58), (58, 34), (59, 40), (60, 56), (61, 50), (62, 64), (63, 42), (64, 45), (65, 51), (66, 53), (67, 67), (68, 65), (69, 71), (70, 69), (71, 73), (72, 61), (73, 75), (74, 77), (75, 79), (76, 107), (77, 179), (78, 108), (79, 132), (80, 81), (81, 83), (82, 87), (83, 115), (84, 99), (85, 123), (86, 92), (87, 299), (88, 111), (89, 135), (90, 119), (91, 136), (92, 195), (93, 124), (94, 66), (95, 46), (96, 127), (97, 52), (98, 139), (99, 68), (100, 143), (101, 144), (102, 140), (103, 72), (104, 151), (105, 152), (106, 128), (107, 80), (108, 203), (109, 76), (110, 78), (111, 74), (112, 175), (113, 104), (114, 176), (115, 116), (116, 164), (117, 84), (118, 88), (119, 54), (120, 187), (121, 106), (122, 120), (123, 82), (124, 112), (125, 100), (126, 70), (127, 62), (128, 85), (129, 89), (130, 93), (131, 95), (132, 97), (133, 101), (134, 109), (135, 125), (136, 113), (137, 117), (138, 121), (139, 137), (140, 129), (141, 145), (142, 133), (143, 147), (144, 141), (145, 153), (146, 155), (147, 159), (148, 167), (149, 169), (150, 177)]

private def checkPos : Bool :=
  (List.range 150).all fun idx =>
    let m := 1 + idx
    match posTab.lookup m with
    | none => false
    | some i => i < fullSeq.length && fullSeq.getD i 0 == m

private lemma checkPos_ok : checkPos = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a372128_R2_H2_R1_H1_R1.H1 := by
  intro m hlo hhi _
  have hu00 : UsedInv (BitTrie.empty 11) [] := ⟨BitTrie.depthOK_empty 11, fun _ _ => by simp [BitTrie.mem_empty]⟩
  have hu0 : UsedInv initUsed [1] := UsedInv_ins hu00 (by omega)
  have hfinal : terms stepVs.length = fullSeq.reverse := by
    simpa using runSteps_spec stepVs 0 initUsed [1] fullSeq.reverse rfl hu0 run_ok
  have h := List.all_eq_true.mp checkPos_ok (m - 1) (List.mem_range.mpr (by omega))
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hm_eq] at h
  dsimp only at h
  cases hl : posTab.lookup m with
  | none => rw [hl] at h; simp at h
  | some i =>
    rw [hl] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨i, ?_⟩
    have hi_len : i < (terms stepVs.length).length := by
      rw [hfinal, List.length_reverse]; exact h.1
    rw [a_succ_eq_terms_getD hi_len, hfinal, List.reverse_reverse]
    exact h.2
