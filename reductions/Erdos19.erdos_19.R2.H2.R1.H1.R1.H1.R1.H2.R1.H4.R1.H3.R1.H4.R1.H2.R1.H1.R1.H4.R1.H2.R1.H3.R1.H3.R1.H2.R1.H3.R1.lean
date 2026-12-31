import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-! Split P4.H3.R1.H3.R1.H2.R1.H3 (17 C_4 #15 leaves) by further splitting leaves 4, 9, 10 into memory-safe sub-leaves. -/

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo
  State.rdLo State.rdHi State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStates checkStream c4HiLeaves
  unpackChunk unpackStream runStep
  runBranchAW runBranchE runBranchTC runBranchTX runBranchTY
  runMatchRemA runMatchRemAC runMatchRemAW
  vUpdAll get3 get6 get12 or6 or12 setRdLo setRdHi popc6 popc12
  sumCap getAEdge applyL3All addAEdge setRNoSameW setANoSameC hasDupW
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open E19K6Cert

namespace E19K6Split

private abbrev withRYes (s : State) (v : Nat) : State :=
  State.mk (State.m s) v (State.rNo s) (State.uYes s) (State.uNo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private abbrev withUYes (s : State) (v : Nat) : State :=
  State.mk (State.m s) (State.rYes s) (State.rNo s) v (State.uNo s) (State.rdLo s) (State.rdHi s)
    (State.aMask s) (State.aNo s) (State.aNbr s) (State.aForb s) (State.acCnt s) (State.cap8 s) (State.aEdges s)

private lemma and_fffff_eq_mod (x : Nat) : x &&& 0xfffff = x % 1048576 := by
  have h : (0xfffff : Nat) = 2 ^ 20 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private lemma pack_extract_lo {t w : Nat} (ht : t < 1048576) :
    (t + (w <<< 20)) &&& 0xfffff = t := by
  rw [and_fffff_eq_mod, Nat.shiftLeft_eq]
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  rw [h20, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

private lemma pack_extract_hi {t w : Nat} (ht : t < 1048576) :
    (t + (w <<< 20)) >>> 20 = w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
  rw [h20, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

private def packChunk : List Nat -> Nat
  | [] => 0
  | t :: ts => t + (packChunk ts <<< 20)

private lemma unpackChunk_succ (k w : Nat) (acc : List Nat) :
    unpackChunk (k + 1) w acc = (w &&& 0xfffff) :: unpackChunk k (w >>> 20) acc := rfl

private lemma unpackChunk_packChunk :
    ∀ (xs acc : List Nat), (∀ t ∈ xs, t < 1048576) →
      unpackChunk xs.length (packChunk xs) acc = xs ++ acc
  | [], _, _ => rfl
  | t :: ts, acc, hxs => by
    have ht : t < 1048576 := hxs t (by simp)
    have hts : ∀ x ∈ ts, x < 1048576 := fun x hx => hxs x (by simp [hx])
    change unpackChunk (ts.length + 1) (t + (packChunk ts <<< 20)) acc = t :: (ts ++ acc)
    rw [unpackChunk_succ, pack_extract_lo ht, pack_extract_hi ht, unpackChunk_packChunk ts acc hts]

private def packWords : List Nat -> List Nat
  | [] => []
  | t :: ts => packChunk ((t :: ts).take 32) :: packWords ((t :: ts).drop 32)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]; omega

private lemma unpackStream_packWords :
    ∀ (xs : List Nat), (∀ t ∈ xs, t < 1048576) →
      unpackStream xs.length (packWords xs) = xs
  | [], _ => by simp [packWords, unpackStream]
  | t :: ts, hxs => by
    conv_lhs => rw [packWords]
    have hlen : (t :: ts).length = ts.length + 1 := rfl
    rw [hlen]
    simp only [unpackStream]
    have hk : min 32 (ts.length + 1) = ((t :: ts).take 32).length := by
      rw [List.length_take]; simp
    have hrem : ts.length + 1 - ((t :: ts).take 32).length = ((t :: ts).drop 32).length := by
      rw [List.length_take, List.length_drop]; simp; omega
    rw [hk, hrem]
    rw [unpackChunk_packChunk _ _ (fun x hx => hxs x (List.mem_of_mem_take hx))]
    rw [unpackStream_packWords ((t :: ts).drop 32) (fun x hx => hxs x (List.mem_of_mem_drop hx))]
    exact List.take_append_drop 32 (t :: ts)
termination_by xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]; omega

private lemma unpackChunk_lt (k w : Nat) (acc : List Nat) (hacc : ∀ t ∈ acc, t < 1048576) :
    ∀ t ∈ unpackChunk k w acc, t < 1048576 := by
  induction k generalizing w with
  | zero => exact hacc
  | succ k ih =>
    intro t ht
    rw [unpackChunk_succ, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rw [and_fffff_eq_mod]; exact Nat.mod_lt _ (by omega)
    · exact ih (w >>> 20) t ht

private lemma unpackStream_lt : ∀ (n : Nat) (ws : List Nat), ∀ t ∈ unpackStream n ws, t < 1048576
  | 0, _, _, ht => by simp [unpackStream] at ht
  | _ + 1, [], _, ht => by simp [unpackStream] at ht
  | m + 1, w :: ws, t, ht => by
    unfold unpackStream at ht
    exact unpackChunk_lt _ _ _ (unpackStream_lt _ ws) t ht

-- Tiny helper combinators for refining Option expressions without splitting non-Option `if`s
private lemma ite_none_l {α β : Type} {P : Prop} [Decidable P] {a : Option α} {b : Option β} {x : α} {y : β}
    (h : (if P then none else a) = some x) (hf : ¬ P → a = some x → b = some y) :
    (if P then none else b) = some y := by
  by_cases hP : P
  · rw [if_pos hP] at h; cases h
  · rw [if_neg hP] at h ⊢; exact hf hP h

private lemma ite_none_r {α β : Type} {P : Prop} [Decidable P] {a : Option α} {b : Option β} {x : α} {y : β}
    (h : (if P then a else none) = some x) (hf : P → a = some x → b = some y) :
    (if P then b else none) = some y := by
  by_cases hP : P
  · rw [if_pos hP] at h ⊢; exact hf hP h
  · rw [if_neg hP] at h; cases h

private lemma ite_some_l {α β : Type} {P : Prop} [Decidable P] {a1 : α} {b1 : β} {a2 : Option α} {b2 : Option β}
    {x : α} {y : β}
    (h : (if P then some a1 else a2) = some x)
    (ht : P → a1 = x → b1 = y) (hf : ¬ P → a2 = some x → b2 = some y) :
    (if P then some b1 else b2) = some y := by
  by_cases hP : P
  · rw [if_pos hP] at h ⊢; injection h with heq; rw [ht hP heq]
  · rw [if_neg hP] at h ⊢; exact hf hP h

private lemma ite_leaf_r {P : Prop} [Decidable P] {rs rest tail : List Nat}
    (h : (if P then some rs else none) = some rest) :
    (if P then some (rs ++ tail) else none) = some (rest ++ tail) :=
  ite_none_r h (fun _ heq => by injection heq with h1; subst h1; rfl)

private lemma runBranchAW_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (s : State) (a c : Nat) :
    ∀ (rem seenW : Nat) (ts rest : List Nat),
      runBranchAW step1 s a c rem seenW ts = some rest →
      runBranchAW step2 s a c rem seenW (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runBranchAW] using h
  | rem + 1, seenW, ts, rest, h => by
    unfold runBranchAW at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runBranchAW_ref hstep s a c rem seenW ts rest h
    · exact runBranchAW_ref hstep s a c rem seenW ts rest h
    · cases hadd : addAEdge s a (11 - rem) c with
      | none => rw [hadd] at h; cases h
      | some ns =>
        rw [hadd] at h; dsimp only at h ⊢
        cases hs1 : step1 ns ts with
        | none => rw [hs1] at h; cases h
        | some ts' =>
          rw [hs1] at h; dsimp only at h ⊢
          rw [hstep ns ts ts' hs1]; dsimp only
          exact runBranchAW_ref hstep s a c rem (seenW ||| (1 <<< (11 - rem))) ts' rest h

private lemma runBranchE_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (a : Nat) :
    ∀ (rem : Nat) (cur : State) (ts rest : List Nat),
      runBranchE step1 a rem cur ts = some rest →
      runBranchE step2 a rem cur (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runBranchE] using h
  | rem + 1, cur, ts, rest, h => by
    unfold runBranchE at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runBranchE_ref hstep a rem cur ts rest h
    · cases hs1 : step1 (State.mk (State.m cur) (or12 (State.rYes cur) a (11 - rem)) (State.rNo cur)
          (State.uYes cur) (State.uNo cur) (State.rdLo cur) (State.rdHi cur) (State.aMask cur)
          (State.aNo cur) (State.aNbr cur) (State.aForb cur) (State.acCnt cur) (State.cap8 cur) (State.aEdges cur)) ts with
      | none => rw [hs1] at h; cases h
      | some ts' =>
        rw [hs1] at h; dsimp only at h ⊢
        rw [hstep _ ts ts' hs1]; dsimp only
        exact runBranchE_ref hstep a rem (setRNoSameW cur a (11 - rem)) ts' rest h

private lemma runMatchRemAC_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {rec1 rec2 : State -> Nat -> Nat -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hrec : ∀ s rV rC ts rest, rec1 s rV rC ts = some rest → rec2 s rV rC (ts ++ tail) = some (rest ++ tail))
    (s : State) (v w0 remV remC : Nat) :
    ∀ (rem seenC : Nat) (ts rest : List Nat),
      runMatchRemAC step1 s v w0 remV remC rec1 rem seenC ts = some rest →
      runMatchRemAC step2 s v w0 remV remC rec2 rem seenC (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runMatchRemAC] using h
  | rem + 1, seenC, ts, rest, h => by
    unfold runMatchRemAC at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runMatchRemAC_ref hrec s v w0 remV remC rem seenC ts rest h
    · exact runMatchRemAC_ref hrec s v w0 remV remC rem seenC ts rest h
    · exact runMatchRemAC_ref hrec s v w0 remV remC rem seenC ts rest h
    · cases hadd : addAEdge s v w0 (5 - rem) with
      | none => rw [hadd] at h; dsimp only at h ⊢; exact runMatchRemAC_ref hrec s v w0 remV remC rem (seenC ||| (1 <<< (5 - rem))) ts rest h
      | some ns =>
        rw [hadd] at h; dsimp only at h ⊢
        cases hr : rec1 ns (remV - (1 <<< w0)) (remC - (1 <<< (5 - rem))) ts with
        | none => rw [hr] at h; cases h
        | some ts' =>
          rw [hr] at h; dsimp only at h ⊢
          rw [hrec _ _ _ ts ts' hr]; dsimp only
          exact runMatchRemAC_ref hrec s v w0 remV remC rem (seenC ||| (1 <<< (5 - rem))) ts' rest h

private lemma runMatchRemAW_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {rec1 rec2 : State -> Nat -> Nat -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hrec : ∀ s rV rC ts rest, rec1 s rV rC ts = some rest → rec2 s rV rC (ts ++ tail) = some (rest ++ tail))
    (s : State) (v c remV nextC : Nat) :
    ∀ (rem seenW : Nat) (ts rest : List Nat),
      runMatchRemAW step1 s v c remV nextC rec1 rem seenW ts = some rest →
      runMatchRemAW step2 s v c remV nextC rec2 rem seenW (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runMatchRemAW] using h
  | rem + 1, seenW, ts, rest, h => by
    unfold runMatchRemAW at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runMatchRemAW_ref hrec s v c remV nextC rem seenW ts rest h
    · exact runMatchRemAW_ref hrec s v c remV nextC rem seenW ts rest h
    · exact runMatchRemAW_ref hrec s v c remV nextC rem seenW ts rest h
    · cases hadd : addAEdge s v (11 - rem) c with
      | none => rw [hadd] at h; dsimp only at h ⊢; exact runMatchRemAW_ref hrec s v c remV nextC rem (seenW ||| (1 <<< (11 - rem))) ts rest h
      | some ns =>
        rw [hadd] at h; dsimp only at h ⊢
        cases hr : rec1 ns (remV - (1 <<< (11 - rem))) nextC ts with
        | none => rw [hr] at h; cases h
        | some ts' =>
          rw [hr] at h; dsimp only at h ⊢
          rw [hrec _ _ _ ts ts' hr]; dsimp only
          exact runMatchRemAW_ref hrec s v c remV nextC rem (seenW ||| (1 <<< (11 - rem))) ts' rest h

private lemma runMatchRemA_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (v : Nat) :
    ∀ (fuel : Nat) (s : State) (remV remC : Nat) (ts rest : List Nat),
      runMatchRemA step1 v fuel s remV remC ts = some rest →
      runMatchRemA step2 v fuel s remV remC (ts ++ tail) = some (rest ++ tail)
  | 0, s, _, remC, ts, rest, h => by
    unfold runMatchRemA at h ⊢
    exact ite_none_r h (fun _ h1 => hstep s ts rest h1)
  | fuel + 1, s, remV, remC, ts, rest, h => by
    unfold runMatchRemA at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact hstep s ts rest h
    · exact runMatchRemAC_ref (fun ns rV rC ts' rest' hr => runMatchRemA_ref hstep v fuel ns rV rC ts' rest' hr)
        s v _ remV remC 6 0 ts rest h
    · exact runMatchRemAW_ref (fun ns rV rC ts' rest' hr => runMatchRemA_ref hstep v fuel ns rV rC ts' rest' hr)
        s v _ remV _ 12 0 ts rest h

private lemma runBranchTY_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (s : State) (v c x remV remC : Nat) :
    ∀ (rem seenY : Nat) (ts rest : List Nat),
      runBranchTY step1 s v c x remV remC rem seenY ts = some rest →
      runBranchTY step2 s v c x remV remC rem seenY (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runBranchTY] using h
  | rem + 1, seenY, ts, rest, h => by
    unfold runBranchTY at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runBranchTY_ref hstep s v c x remV remC rem seenY ts rest h
    · exact runBranchTY_ref hstep s v c x remV remC rem seenY ts rest h
    · exact runBranchTY_ref hstep s v c x remV remC rem seenY ts rest h
    · cases hr : runMatchRemA step1 v 4 _ _ _ ts with
      | none => rw [hr] at h; cases h
      | some ts' =>
        rw [hr] at h; dsimp only at h ⊢
        rw [runMatchRemA_ref hstep v 4 _ _ _ ts ts' hr]; dsimp only
        exact runBranchTY_ref hstep s v c x remV remC rem (seenY ||| (1 <<< (11 - rem))) ts' rest h

private lemma runBranchTX_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (s : State) (v c remV remC : Nat) :
    ∀ (rem seenX : Nat) (ts rest : List Nat),
      runBranchTX step1 s v c remV remC rem seenX ts = some rest →
      runBranchTX step2 s v c remV remC rem seenX (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runBranchTX] using h
  | rem + 1, seenX, ts, rest, h => by
    unfold runBranchTX at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runBranchTX_ref hstep s v c remV remC rem seenX ts rest h
    · exact runBranchTX_ref hstep s v c remV remC rem seenX ts rest h
    · exact runBranchTX_ref hstep s v c remV remC rem seenX ts rest h
    · cases hr : runBranchTY step1 s v c (11 - rem) remV remC 12 0 ts with
      | none => rw [hr] at h; cases h
      | some ts' =>
        rw [hr] at h; dsimp only at h ⊢
        rw [runBranchTY_ref hstep s v c (11 - rem) remV remC 12 0 ts ts' hr]; dsimp only
        exact runBranchTX_ref hstep s v c remV remC rem (seenX ||| (1 <<< (11 - rem))) ts' rest h

private lemma runBranchTC_ref {step1 step2 : State -> List Nat -> Option (List Nat)}
    {tail : List Nat}
    (hstep : ∀ s ts rest, step1 s ts = some rest → step2 s (ts ++ tail) = some (rest ++ tail))
    (s : State) (v remV remC : Nat) :
    ∀ (rem seenC : Nat) (ts rest : List Nat),
      runBranchTC step1 s v remV remC rem seenC ts = some rest →
      runBranchTC step2 s v remV remC rem seenC (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, h => by simpa [runBranchTC] using h
  | rem + 1, seenC, ts, rest, h => by
    unfold runBranchTC at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢
    · exact runBranchTC_ref hstep s v remV remC rem seenC ts rest h
    · exact runBranchTC_ref hstep s v remV remC rem seenC ts rest h
    · cases hr : runBranchTX step1 s v (5 - rem) remV remC 12 0 ts with
      | none => rw [hr] at h; cases h
      | some ts' =>
        rw [hr] at h; dsimp only at h ⊢
        rw [runBranchTX_ref hstep s v (5 - rem) remV remC 12 0 ts ts' hr]; dsimp only
        exact runBranchTC_ref hstep s v remV remC rem (seenC ||| (1 <<< (5 - rem))) ts' rest h

private lemma runStep_mono_append (okLeaf : State -> Bool) (tail : List Nat) :
    ∀ (f f' : Nat) (s : State) (ts rest : List Nat),
      f ≤ f' → runStep okLeaf f s ts = some rest →
      runStep okLeaf f' s (ts ++ tail) = some (rest ++ tail)
  | 0, _, _, _, _, _, h => by simp [runStep] at h
  | _ + 1, _, _, [], _, _, h => by simp [runStep] at h
  | f + 1, 0, _, _ :: _, _, hle, _ => by omega
  | f + 1, f' + 1, s, tok :: rs, rest, hle, h => by
    have hff : f ≤ f' := by omega
    have ih : ∀ s' ts' rest', runStep okLeaf f s' ts' = some rest' →
        runStep okLeaf f' s' (ts' ++ tail) = some (rest' ++ tail) :=
      fun s' ts' rest' hr => runStep_mono_append okLeaf tail f f' s' ts' rest' hff hr
    simp only [List.cons_append]
    rw [runStep] at h ⊢; dsimp only at h ⊢
    generalize hop : (tok &&& 31) = op at h ⊢
    split at h
    · exact ite_none_l h fun _ h1 => ite_leaf_r h1
    · exact ite_leaf_r h
    · exact ite_leaf_r h
    · exact ite_none_l h fun _ h1 => ite_leaf_r h1
    · exact ite_none_l h fun _ h1 => ite_leaf_r h1
    · exact ite_leaf_r h
    · exact ih _ _ _ h
    · exact ite_none_l h fun _ h1 => ih _ _ _ h1
    · exact ite_none_l h fun _ h1 => ite_none_r h1 fun _ h2 => ih _ _ _ h2
    · exact ite_none_l h fun _ h1 => ite_none_r h1 fun _ h2 => ih _ _ _ h2
    · exact ite_none_l h fun _ h1 => ih _ _ _ h1
    · exact ite_none_l h fun _ h1 => ite_none_r h1 fun _ h2 => ih _ _ _ h2
    · refine ite_none_l h fun _ h1 => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => rw [hge] at h1; cases h1
      | some e => rw [hge] at h1; rcases e with ⟨eu, ev, col⟩; dsimp only at h1 ⊢; exact ite_none_l h1 fun _ h2 => ih _ _ _ h2
    · refine ite_none_l h fun _ h1 => ite_none_l h1 fun _ h2 => ?_
      cases haw : runBranchAW (fun t ts => runStep okLeaf f t ts) s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15) 12 0 rs with
      | none => rw [haw] at h2; cases h2
      | some ts' =>
        rw [haw] at h2; dsimp only at h2 ⊢
        rw [runBranchAW_ref ih _ _ _ 12 0 rs ts' haw]; dsimp only
        exact ih _ _ _ h2
    · exact ite_none_l h fun _ h1 => runBranchE_ref ih _ 12 s rs rest h1
    · exact ite_none_l h fun _ h1 => ite_none_l h1 fun _ h2 =>
        ite_none_l h2 fun _ h3 => ite_none_l h3 fun _ h4 => ih _ _ _ h4
    · exact ite_none_l h fun _ h1 => ite_none_l h1 fun _ h2 =>
        ite_some_l h2 (fun _ heq => by subst heq; rfl) fun _ h3 =>
          ite_none_l h3 fun _ h4 => ite_none_l h4 fun _ h5 => ite_leaf_r h5
    · refine ite_none_l h fun _ h1 => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => rw [hge] at h1; cases h1
      | some e => rw [hge] at h1; rcases e with ⟨eu, ev, col⟩; dsimp only at h1 ⊢; exact ite_none_l h1 fun _ h2 => ite_none_l h2 fun _ h3 => ite_leaf_r h3
    · refine ite_none_l h fun _ h1 => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => rw [hge] at h1; cases h1
      | some e => rw [hge] at h1; rcases e with ⟨eu, ev, col⟩; dsimp only at h1 ⊢; exact ite_none_l h1 fun _ h2 => ite_none_l h2 fun _ h3 => ite_none_l h3 fun _ h4 => ih _ _ _ h4
    · refine ite_none_l h fun _ h1 => ?_
      cases hr1 : runStep okLeaf f (setRdLo s ((tok >>> 5) &&& 15) 6) rs with
      | none => rw [hr1] at h1; cases h1
      | some ts' =>
        rw [hr1] at h1; dsimp only at h1 ⊢
        rw [ih _ rs ts' hr1]; dsimp only
        exact ih _ ts' rest h1
    · exact ite_none_l h fun _ h1 => runBranchTC_ref ih s _ _ _ 6 0 rs rest h1
    · exact ite_leaf_r h
    · cases h

private def CanRefute (s : State) : Prop :=
  ∃ ts : List Nat, (∀ t ∈ ts, t < 1048576) ∧
    ∀ f tail, ts.length ≤ f → runStep (fun _ => false) f s (ts ++ tail) = some tail

private lemma canRefute_of_checkStream {s : State} {ps : PackedStream}
    (h : checkStream s ps = true) : CanRefute s := by
  unfold checkStream at h; dsimp only at h
  set ts := unpackStream ps.1 ps.2
  cases hr : runStep (fun _ => false) ts.length s ts with
  | none => rw [hr] at h; cases h
  | some rest =>
    rw [hr] at h
    cases rest with
    | cons _ _ => cases h
    | nil =>
      refine ⟨ts, unpackStream_lt ps.1 ps.2, fun f tail hle => ?_⟩
      simpa using runStep_mono_append (fun _ => false) tail ts.length f s ts [] hle hr

private lemma exists_checkStream_of_canRefute {s : State} (h : CanRefute s) :
    ∃ ps : PackedStream, checkStream s ps = true := by
  obtain ⟨ts, hlt, hrun⟩ := h
  refine ⟨(ts.length, packWords ts), ?_⟩
  unfold checkStream; dsimp only
  rw [unpackStream_packWords ts hlt]
  have hr := hrun ts.length [] (le_refl _)
  simp only [List.append_nil] at hr
  rw [hr]

private def collectBranchE (recStep : State -> List Nat -> Option (List State × List Nat)) (a : Nat) :
    Nat -> State -> List Nat -> Option (List State × List Nat)
  | 0, _, ts => some ([], ts)
  | rem + 1, cur, ts =>
    let w := 11 - rem
    if ((get12 (State.rYes cur) a ||| get12 (State.rNo cur) a) &&& (1 <<< w)) != 0 then
      collectBranchE recStep a rem cur ts
    else
      match recStep (withRYes cur (or12 (State.rYes cur) a w)) ts with
      | none => none
      | some (ls1, ts') =>
        match collectBranchE recStep a rem (setRNoSameW cur a w) ts' with
        | none => none
        | some (ls2, ts'') => some (ls1 ++ ls2, ts'')

private def collectBranchAW (recStep : State -> List Nat -> Option (List State × List Nat))
    (s : State) (a c : Nat) : Nat -> Nat -> List Nat -> Option (List State × List Nat)
  | 0, _, ts => some ([], ts)
  | rem + 1, seenW, ts =>
    let w := 11 - rem
    let rya := get12 (State.rYes s) a
    let ana := get12 (State.aNbr s) a
    let afa := get12 (State.aForb s) a
    let bitw := get6 (State.aMask s) w ||| get6 (State.aNo s) w ||| get6 (State.uNo s) w
    let cbit := 1 <<< c
    if w == a || (rya &&& (1 <<< w)) != 0 || (ana &&& (1 <<< w)) != 0 || (afa &&& (1 <<< w)) != 0 ||
       (bitw &&& cbit) != 0 then
      collectBranchAW recStep s a c rem seenW ts
    else if hasDupW s seenW w then
      collectBranchAW recStep s a c rem seenW ts
    else
      match addAEdge s a w c with
      | none => none
      | some ns =>
        match recStep ns ts with
        | none => none
        | some (ls1, ts') =>
          match collectBranchAW recStep s a c rem (seenW ||| (1 <<< w)) ts' with
          | none => none
          | some (ls2, ts'') => some (ls1 ++ ls2, ts'')

private def collectStep : Nat -> State -> List Nat -> Option (List State × List Nat)
  | 0, _, _ => none
  | _, _, [] => none
  | fuel + 1, s, tok :: rest =>
    match tok &&& 31 with
    | 24 => some ([s], rest)
    | 6 => collectStep fuel (vUpdAll s) rest
    | 8 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      let c := (tok >>> 13) &&& 15
      if State.m s < 4 || a >= 12 || b >= 12 || c >= 12 then none else
      if get3 (State.rdLo s) a == 6 && get3 (State.rdLo s) b == 6 &&
         (get12 (State.rYes s) a &&& (1 <<< b)) != 0 && (get12 (State.rYes s) a &&& (1 <<< c)) != 0 &&
         (get12 (State.rYes s) b &&& (1 <<< c)) != 0
      then collectStep fuel (setRdHi s c 5) rest else none
    | 10 =>
      let a := (tok >>> 5) &&& 15
      let b := (tok >>> 9) &&& 15
      if a >= 12 || b >= 12 || (get12 (State.rYes s) a &&& (1 <<< b)) == 0 then none else
      let ov := popc6 (get6 (State.uYes s) a &&& get6 (State.uYes s) b)
      let lim := sumCap s a + sumCap s b - 6
      let s1 := withUYes s (or6 (or6 (State.uYes s) a (get6 (State.uNo s) b)) b (get6 (State.uNo s) a))
      let s2 := if lim >= ov + get3 (State.rdLo s1) b then setRdHi s1 a (lim - ov - get3 (State.rdLo s1) b) else s1
      let s3 := if lim >= ov + get3 (State.rdLo s2) a then setRdHi s2 b (lim - ov - get3 (State.rdLo s2) a) else s2
      collectStep fuel s3 rest
    | 12 =>
      let k := (tok >>> 5) &&& 31
      let dir := (tok >>> 10) &&& 1
      let u := (tok >>> 11) &&& 15
      if u >= 12 then none else
      match getAEdge (State.aEdges s) k with
      | none => none
      | some (eu, ev, col) =>
        let v := if dir == 0 then eu else ev
        let w := if dir == 0 then ev else eu
        if u == v || u == w || (get12 (State.rYes s) v &&& (1 <<< u)) == 0 || (get6 (State.uNo s) u &&& (1 <<< col)) == 0 then none
        else
          let s1 := withUYes s (or6 (or6 (State.uYes s) w (get6 (State.uNo s) v)) v (get6 (State.uNo s) w))
          let rlu := get3 (State.rdLo s1) u
          let s2 := if rlu > 0 then setRdLo s1 w (rlu - 1) else s1
          let s3 := applyL3All s2 u v w col
          collectStep fuel s3 rest
    | 16 =>
      let a := (tok >>> 5) &&& 15
      let c := (tok >>> 9) &&& 15
      if a >= 12 || c >= 6 then none else
      if ((get6 (State.uNo s) a ||| get6 (State.aMask s) a ||| get6 (State.aNo s) a) &&& (1 <<< c)) != 0 then none
      else
        match collectBranchAW (collectStep fuel) s a c 12 0 rest with
        | none => none
        | some (ls1, ts') =>
          match collectStep fuel (setANoSameC s a c) ts' with
          | none => none
          | some (ls2, ts'') => some (ls1 ++ ls2, ts'')
    | 17 =>
      let a := (tok >>> 5) &&& 15
      if a >= 12 || popc12 (get12 (State.rYes s) a) >= get3 (State.rdLo s) a then none
      else collectBranchE (collectStep fuel) a 12 s rest
    | _ => none

private lemma collectBranchE_sound {recStep : State -> List Nat -> Option (List State × List Nat)}
    (hrec : ∀ s script ls rest, (∀ t ∈ script, t < 1048576) →
      recStep s script = some (ls, rest) → (∀ s' ∈ ls, CanRefute s') →
      CanRefute s ∧ (∀ t ∈ rest, t < 1048576))
    (a : Nat) :
    ∀ (rem : Nat) (cur : State) (script : List Nat) (ls : List State) (rest : List Nat),
      (∀ t ∈ script, t < 1048576) →
      collectBranchE recStep a rem cur script = some (ls, rest) →
      (∀ s' ∈ ls, CanRefute s') →
      (∃ out : List Nat, (∀ t ∈ out, t < 1048576) ∧
        ∀ f tail, out.length ≤ f →
          runBranchE (fun t ts => runStep (fun _ => false) f t ts) a rem cur (out ++ tail) = some tail) ∧
      (∀ t ∈ rest, t < 1048576)
  | 0, _, _, _, _, hsc, h, _ => by
    unfold collectBranchE at h
    injection h with heq
    have hrest : _ = _ := congrArg Prod.snd heq
    subst hrest
    exact ⟨⟨[], by simp, fun _ _ _ => rfl⟩, hsc⟩
  | rem + 1, cur, script, ls, rest, hsc, h, hcr => by
    unfold collectBranchE at h; dsimp only at h
    split_ifs at h with hskip
    · obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectBranchE_sound hrec a rem cur script ls rest hsc h hcr
      refine ⟨⟨out, hout, fun f tail hle => ?_⟩, hrest⟩
      unfold runBranchE; dsimp only; rw [if_pos hskip]; exact hrun f tail hle
    · cases hr1 : recStep (withRYes cur (or12 (State.rYes cur) a (11 - rem))) script with
      | none => rw [hr1] at h; cases h
      | some p1 =>
        rw [hr1] at h; rcases p1 with ⟨ls1, ts'⟩; dsimp only at h
        cases hr2 : collectBranchE recStep a rem (setRNoSameW cur a (11 - rem)) ts' with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; rcases p2 with ⟨ls2, ts''⟩; dsimp only at h
          injection h with heq
          have hls : ls1 ++ ls2 = ls := congrArg Prod.fst heq
          have hts : ts'' = rest := congrArg Prod.snd heq
          subst hls; subst hts
          obtain ⟨⟨out1, hout1, hrun1⟩, hts'⟩ := hrec _ script ls1 ts' hsc hr1
            (fun s' hs' => hcr s' (List.mem_append_left _ hs'))
          obtain ⟨⟨out2, hout2, hrun2⟩, hts''⟩ := collectBranchE_sound hrec a rem _ ts' ls2 ts'' hts' hr2
            (fun s' hs' => hcr s' (List.mem_append_right _ hs'))
          refine ⟨⟨out1 ++ out2, fun t ht => ?_, fun f tail hle => ?_⟩, hts''⟩
          · rcases List.mem_append.mp ht with ht | ht; exact hout1 t ht; exact hout2 t ht
          · simp only [List.length_append] at hle
            unfold runBranchE; dsimp only; rw [if_neg hskip, List.append_assoc]
            change (match runStep (fun _ => false) f (withRYes cur (or12 (State.rYes cur) a (11 - rem))) (out1 ++ (out2 ++ tail)) with
              | none => none
              | some ts' => runBranchE (fun t ts => runStep (fun _ => false) f t ts) a rem (setRNoSameW cur a (11 - rem)) ts') = some tail
            rw [hrun1 f (out2 ++ tail) (by omega)]
            exact hrun2 f tail (by omega)

private lemma collectBranchAW_sound {recStep : State -> List Nat -> Option (List State × List Nat)}
    (hrec : ∀ s script ls rest, (∀ t ∈ script, t < 1048576) →
      recStep s script = some (ls, rest) → (∀ s' ∈ ls, CanRefute s') →
      CanRefute s ∧ (∀ t ∈ rest, t < 1048576))
    (s : State) (a c : Nat) :
    ∀ (rem seenW : Nat) (script : List Nat) (ls : List State) (rest : List Nat),
      (∀ t ∈ script, t < 1048576) →
      collectBranchAW recStep s a c rem seenW script = some (ls, rest) →
      (∀ s' ∈ ls, CanRefute s') →
      (∃ out : List Nat, (∀ t ∈ out, t < 1048576) ∧
        ∀ f tail, out.length ≤ f →
          runBranchAW (fun t ts => runStep (fun _ => false) f t ts) s a c rem seenW (out ++ tail) = some tail) ∧
      (∀ t ∈ rest, t < 1048576)
  | 0, _, _, _, _, hsc, h, _ => by
    unfold collectBranchAW at h
    injection h with heq
    have hrest : _ = _ := congrArg Prod.snd heq
    subst hrest
    exact ⟨⟨[], by simp, fun _ _ _ => rfl⟩, hsc⟩
  | rem + 1, seenW, script, ls, rest, hsc, h, hcr => by
    unfold collectBranchAW at h; dsimp only at h
    split_ifs at h with hskip1 hskip2
    · obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectBranchAW_sound hrec s a c rem seenW script ls rest hsc h hcr
      refine ⟨⟨out, hout, fun f tail hle => ?_⟩, hrest⟩
      unfold runBranchAW; dsimp only; rw [if_pos hskip1]; exact hrun f tail hle
    · obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectBranchAW_sound hrec s a c rem seenW script ls rest hsc h hcr
      refine ⟨⟨out, hout, fun f tail hle => ?_⟩, hrest⟩
      unfold runBranchAW; dsimp only; rw [if_neg hskip1, if_pos hskip2]; exact hrun f tail hle
    · cases hadd : addAEdge s a (11 - rem) c with
      | none => rw [hadd] at h; cases h
      | some ns =>
        rw [hadd] at h; dsimp only at h
        cases hr1 : recStep ns script with
        | none => rw [hr1] at h; cases h
        | some p1 =>
          rw [hr1] at h; rcases p1 with ⟨ls1, ts'⟩; dsimp only at h
          cases hr2 : collectBranchAW recStep s a c rem (seenW ||| (1 <<< (11 - rem))) ts' with
          | none => rw [hr2] at h; cases h
          | some p2 =>
            rw [hr2] at h; rcases p2 with ⟨ls2, ts''⟩; dsimp only at h
            injection h with heq
            have hls : ls1 ++ ls2 = ls := congrArg Prod.fst heq
            have hts : ts'' = rest := congrArg Prod.snd heq
            subst hls; subst hts
            obtain ⟨⟨out1, hout1, hrun1⟩, hts'⟩ := hrec ns script ls1 ts' hsc hr1
              (fun s' hs' => hcr s' (List.mem_append_left _ hs'))
            obtain ⟨⟨out2, hout2, hrun2⟩, hts''⟩ := collectBranchAW_sound hrec s a c rem _ ts' ls2 ts'' hts' hr2
              (fun s' hs' => hcr s' (List.mem_append_right _ hs'))
            refine ⟨⟨out1 ++ out2, fun t ht => ?_, fun f tail hle => ?_⟩, hts''⟩
            · rcases List.mem_append.mp ht with ht | ht; exact hout1 t ht; exact hout2 t ht
            · simp only [List.length_append] at hle
              unfold runBranchAW; dsimp only; rw [if_neg hskip1, if_neg hskip2, hadd]; dsimp only
              rw [List.append_assoc, hrun1 f (out2 ++ tail) (by omega)]
              exact hrun2 f tail (by omega)

private lemma collectStep_sound :
    ∀ (fuel : Nat) (s : State) (script : List Nat) (ls : List State) (rest : List Nat),
      (∀ t ∈ script, t < 1048576) →
      collectStep fuel s script = some (ls, rest) →
      (∀ s' ∈ ls, CanRefute s') →
      CanRefute s ∧ (∀ t ∈ rest, t < 1048576)
  | 0, _, _, _, _, _, h, _ => by simp [collectStep] at h
  | _ + 1, _, [], _, _, _, h, _ => by simp [collectStep] at h
  | fuel + 1, s, tok :: rs, ls, rest, hsc, h, hcr => by
    have htok : tok < 1048576 := hsc tok (by simp)
    have hrs : ∀ t ∈ rs, t < 1048576 := fun t ht => hsc t (by simp [ht])
    rw [collectStep] at h; dsimp only at h
    generalize hop : (tok &&& 31) = op at h
    split at h
    · injection h with heq
      have hls : [s] = ls := congrArg Prod.fst heq
      have hrest : rs = rest := congrArg Prod.snd heq
      subst hls; subst hrest
      exact ⟨hcr s (by simp), hrs⟩
    · obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectStep_sound fuel (vUpdAll s) rs ls rest hrs h hcr
      refine ⟨⟨tok :: out, fun t ht => ?_, fun f tail hle => ?_⟩, hrest⟩
      · rcases List.mem_cons.mp ht with rfl | ht; exact htok; exact hout t ht
      · cases f with
        | zero => simp at hle
        | succ f' =>
          simp only [List.cons_append, List.length_cons] at hle ⊢
          rw [runStep]; dsimp only; rw [hop]; simp only
          exact hrun f' tail (by omega)
    · by_cases h1 : (decide (State.m s < 4) || decide (tok >>> 5 &&& 15 ≥ 12) ||
          decide (tok >>> 9 &&& 15 ≥ 12) || decide (tok >>> 13 &&& 15 ≥ 12)) = true
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        by_cases h2 : (get3 (State.rdLo s) (tok >>> 5 &&& 15) == 6 &&
            get3 (State.rdLo s) (tok >>> 9 &&& 15) == 6 &&
            get12 (State.rYes s) (tok >>> 5 &&& 15) &&& 1 <<< (tok >>> 9 &&& 15) != 0 &&
            get12 (State.rYes s) (tok >>> 5 &&& 15) &&& 1 <<< (tok >>> 13 &&& 15) != 0 &&
            get12 (State.rYes s) (tok >>> 9 &&& 15) &&& 1 <<< (tok >>> 13 &&& 15) != 0) = true
        · rw [if_pos h2] at h
          obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectStep_sound fuel _ rs ls rest hrs h hcr
          refine ⟨⟨tok :: out, fun t ht => ?_, fun f tail hle => ?_⟩, hrest⟩
          · rcases List.mem_cons.mp ht with rfl | ht; exact htok; exact hout t ht
          · cases f with
            | zero => simp at hle
            | succ f' =>
              simp only [List.cons_append, List.length_cons] at hle ⊢
              rw [runStep]; dsimp only; rw [hop]; simp only
              rw [if_neg h1, if_pos h2]
              exact hrun f' tail (by omega)
        · rw [if_neg h2] at h; cases h
    · by_cases h1 : (decide (tok >>> 5 &&& 15 ≥ 12) || decide (tok >>> 9 &&& 15 ≥ 12) ||
          get12 (State.rYes s) (tok >>> 5 &&& 15) &&& 1 <<< (tok >>> 9 &&& 15) == 0) = true
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectStep_sound fuel _ rs ls rest hrs h hcr
        refine ⟨⟨tok :: out, fun t ht => ?_, fun f tail hle => ?_⟩, hrest⟩
        · rcases List.mem_cons.mp ht with rfl | ht; exact htok; exact hout t ht
        · cases f with
          | zero => simp at hle
          | succ f' =>
            simp only [List.cons_append, List.length_cons] at hle ⊢
            rw [runStep]; dsimp only; rw [hop]; simp only
            rw [if_neg h1]
            exact hrun f' tail (by omega)
    · by_cases h1 : (tok >>> 11 &&& 15) ≥ 12
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
        | none => rw [hge] at h; cases h
        | some e =>
          rw [hge] at h; rcases e with ⟨eu, ev, col⟩; dsimp only at h
          set v := if (tok >>> 10 &&& 1) == 0 then eu else ev
          set w := if (tok >>> 10 &&& 1) == 0 then ev else eu
          by_cases h2 : ((tok >>> 11 &&& 15 == v || tok >>> 11 &&& 15 == w ||
              get12 (State.rYes s) v &&& 1 <<< (tok >>> 11 &&& 15) == 0 ||
              get6 (State.uNo s) (tok >>> 11 &&& 15) &&& 1 <<< col == 0) = true)
          · rw [if_pos h2] at h; cases h
          · rw [if_neg h2] at h
            obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectStep_sound fuel _ rs ls rest hrs h hcr
            refine ⟨⟨tok :: out, fun t ht => ?_, fun f tail hle => ?_⟩, hrest⟩
            · rcases List.mem_cons.mp ht with rfl | ht; exact htok; exact hout t ht
            · cases f with
              | zero => simp at hle
              | succ f' =>
                simp only [List.cons_append, List.length_cons] at hle ⊢
                rw [runStep]; dsimp only; rw [hop]; simp only
                rw [if_neg h1, hge]; dsimp only; rw [if_neg h2]
                exact hrun f' tail (by omega)
    · by_cases h1 : (decide (tok >>> 5 &&& 15 ≥ 12) || decide (tok >>> 9 &&& 15 ≥ 6)) = true
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        by_cases h2 : (((get6 (State.uNo s) (tok >>> 5 &&& 15) ||| get6 (State.aMask s) (tok >>> 5 &&& 15) |||
            get6 (State.aNo s) (tok >>> 5 &&& 15)) &&& 1 <<< (tok >>> 9 &&& 15) != 0) = true)
        · rw [if_pos h2] at h; cases h
        · rw [if_neg h2] at h
          cases haw : collectBranchAW (collectStep fuel) s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15) 12 0 rs with
          | none => rw [haw] at h; cases h
          | some p1 =>
            rw [haw] at h; rcases p1 with ⟨ls1, ts'⟩; dsimp only at h
            cases hno : collectStep fuel (setANoSameC s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15)) ts' with
            | none => rw [hno] at h; cases h
            | some p2 =>
              rw [hno] at h; rcases p2 with ⟨ls2, ts''⟩; dsimp only at h
              injection h with heq
              have hls : ls1 ++ ls2 = ls := congrArg Prod.fst heq
              have hts : ts'' = rest := congrArg Prod.snd heq
              subst hls; subst hts
              obtain ⟨⟨out1, hout1, hrun1⟩, hts'⟩ := collectBranchAW_sound (collectStep_sound fuel) s _ _ 12 0 rs ls1 ts' hrs haw
                (fun s' hs' => hcr s' (List.mem_append_left _ hs'))
              obtain ⟨⟨out2, hout2, hrun2⟩, hts''⟩ := collectStep_sound fuel _ ts' ls2 ts'' hts' hno
                (fun s' hs' => hcr s' (List.mem_append_right _ hs'))
              refine ⟨⟨tok :: (out1 ++ out2), fun t ht => ?_, fun f tail hle => ?_⟩, hts''⟩
              · rcases List.mem_cons.mp ht with rfl | ht
                · exact htok
                · rcases List.mem_append.mp ht with ht | ht; exact hout1 t ht; exact hout2 t ht
              · cases f with
                | zero => simp at hle
                | succ f' =>
                  simp only [List.cons_append, List.length_cons, List.length_append] at hle ⊢
                  rw [runStep]; dsimp only; rw [hop]; simp only
                  rw [if_neg h1, if_neg h2, List.append_assoc]
                  rw [hrun1 f' (out2 ++ tail) (by omega)]
                  exact hrun2 f' tail (by omega)
    · by_cases h1 : (decide (tok >>> 5 &&& 15 ≥ 12) ||
          decide (popc12 (get12 (State.rYes s) (tok >>> 5 &&& 15)) ≥ get3 (State.rdLo s) (tok >>> 5 &&& 15))) = true
      · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h
        obtain ⟨⟨out, hout, hrun⟩, hrest⟩ := collectBranchE_sound (collectStep_sound fuel) _ 12 s rs ls rest hrs h hcr
        refine ⟨⟨tok :: out, fun t ht => ?_, fun f tail hle => ?_⟩, hrest⟩
        · rcases List.mem_cons.mp ht with rfl | ht; exact htok; exact hout t ht
        · cases f with
          | zero => simp at hle
          | succ f' =>
            simp only [List.cons_append, List.length_cons] at hle ⊢
            rw [runStep]; dsimp only; rw [hop]; simp only
            rw [if_neg h1]
            exact hrun f' tail (by omega)
    · cases h

private lemma exists_checkStream_of_collectStep {s : State} {script : List Nat} {ls : List State}
    (hsc : ∀ t ∈ script, t < 1048576)
    (hcol : collectStep script.length s script = some (ls, []))
    {certs : List PackedStream} (hchk : checkStates ls certs = true) :
    ∃ ps : PackedStream, checkStream s ps = true := by
  have hcr : ∀ s' ∈ ls, CanRefute s' := by
    intro s' hs'
    unfold checkStates at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨hlen, hall⟩ := hchk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs'
    have hi' : i < certs.length := hlen ▸ hi
    have hmem : (ls[i], certs[i]) ∈ ls.zip certs := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi, hi'], ?_⟩
      simp
    exact canRefute_of_checkStream (hall _ hmem)
  exact exists_checkStream_of_canRefute (collectStep_sound script.length s script ls [] hsc hcol hcr).1

private lemma checkStates_append {s1 s2 : List State} {c1 c2 : List PackedStream}
    (h1 : checkStates s1 c1 = true) (h2 : checkStates s2 c2 = true) :
    checkStates (s1 ++ s2) (c1 ++ c2) = true := by
  unfold checkStates at h1 h2 ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  rw [List.zip_append h1.1, List.all_append, h1.2, h2.2]; rfl

private lemma checkStates_singleton {s : State} {ps : PackedStream}
    (h : checkStream s ps = true) : checkStates [s] [ps] = true := by
  unfold checkStates; simp [h]

private lemma checkStates_split_append {s1 s2 : List State} {c : List PackedStream}
    (h : checkStates (s1 ++ s2) c = true) :
    checkStates s1 (c.take s1.length) = true ∧ checkStates s2 (c.drop s1.length) = true := by
  unfold checkStates at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  have hlen : c.length = s1.length + s2.length := by rw [← h.1, List.length_append]
  have h1 : s1.length = (c.take s1.length).length := by rw [List.length_take]; omega
  have h2 : s2.length = (c.drop s1.length).length := by rw [List.length_drop]; omega
  have hc : c = c.take s1.length ++ c.drop s1.length := (List.take_append_drop s1.length c).symm
  have hall := h.2
  rw [hc, List.zip_append h1, List.all_append, Bool.and_eq_true] at hall
  exact ⟨⟨h1, hall.1⟩, ⟨h2, hall.2⟩⟩

private def script4 : List Nat := [6, 2124, 369, 24, 6, 2124, 369, 6, 2124, 1072, 24, 24, 24, 108, 49, 24, 24, 24, 24, 24, 24, 24, 6, 2124, 49, 6, 33288, 2090, 1072, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]
private def script9 : List Nat := [6, 2124, 369, 24, 6, 2124, 369, 6, 2124, 49, 6, 33288, 2090, 1072, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]
private def script10 : List Nat := [6, 2124, 6, 49, 6, 33288, 2090, 1072, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24]

private lemma c4HiLeaves_len : c4HiLeaves.length = 17 := by decide +kernel
private def st4 : State := c4HiLeaves[4]'(by rw [c4HiLeaves_len]; omega)
private def st9 : State := c4HiLeaves[9]'(by rw [c4HiLeaves_len]; omega)
private def st10 : State := c4HiLeaves[10]'(by rw [c4HiLeaves_len]; omega)

private def subLeaves4 : List State :=
  match collectStep script4.length st4 script4 with
  | some (ls, []) => ls
  | _ => []

private def subLeaves9 : List State :=
  match collectStep script9.length st9 script9 with
  | some (ls, []) => ls
  | _ => []

private def subLeaves10 : List State :=
  match collectStep script10.length st10 script10 with
  | some (ls, []) => ls
  | _ => []

private def isOk (o : Option (List State × List Nat)) : Bool :=
  match o with | some (_, []) => true | _ => false

private lemma eq_of_isOk {o : Option (List State × List Nat)} (h : isOk o = true) :
    o = some (match o with | some (ls, []) => ls | _ => [], []) := by
  cases o with
  | none => cases h
  | some p =>
    rcases p with ⟨ls, rs⟩
    cases rs with
    | nil => rfl
    | cons _ _ => cases h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma col4_ok : collectStep script4.length st4 script4 = some (subLeaves4, []) :=
  eq_of_isOk (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma col9_ok : collectStep script9.length st9 script9 = some (subLeaves9, []) :=
  eq_of_isOk (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma col10_ok : collectStep script10.length st10 script10 = some (subLeaves10, []) :=
  eq_of_isOk (by decide +kernel)

private lemma sc4_lt : ∀ t ∈ script4, t < 1048576 := by decide +kernel
private lemma sc9_lt : ∀ t ∈ script9, t < 1048576 := by decide +kernel
private lemma sc10_lt : ∀ t ∈ script10, t < 1048576 := by decide +kernel

private lemma take_append_getElem {α : Type} (L : List α) (n : Nat) (hn : n < L.length) :
    L.take n ++ [L[n]] = L.take (n + 1) := by
  rw [List.take_succ_eq_append_getElem hn]

private lemma c4HiLeaves_decomp :
    c4HiLeaves = c4HiLeaves.take 4 ++ [st4] ++ (c4HiLeaves.drop 5).take 4 ++ [st9] ++ [st10] ++ c4HiLeaves.drop 11 := by
  have hlen := c4HiLeaves_len
  have h4 : c4HiLeaves.take 4 ++ [st4] = c4HiLeaves.take 5 := List.take_succ_eq_append_getElem (by omega) |>.symm
  have h5 : c4HiLeaves.take 5 ++ (c4HiLeaves.drop 5).take 4 = c4HiLeaves.take 9 := by
    have := List.take_append_drop 5 (c4HiLeaves.take 9)
    simpa [List.take_take, List.drop_take] using this
  have h9 : c4HiLeaves.take 9 ++ [st9] = c4HiLeaves.take 10 := List.take_succ_eq_append_getElem (by omega) |>.symm
  have h10 : c4HiLeaves.take 10 ++ [st10] = c4HiLeaves.take 11 := List.take_succ_eq_append_getElem (by omega) |>.symm
  rw [h4, h5, h9, h10, List.take_append_drop]

end E19K6Split

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∃ certs : List PackedStream, checkStates (c4HiLeaves.take 4) certs = true

def H2 : Prop :=
  ∃ certs : List PackedStream, checkStates E19K6Split.subLeaves4 certs = true

def H3 : Prop :=
  ∃ certs : List PackedStream, checkStates E19K6Split.subLeaves9 certs = true

def H4 : Prop :=
  ∃ certs : List PackedStream,
    checkStates (((c4HiLeaves.drop 5).take 4) ++ E19K6Split.subLeaves10 ++ c4HiLeaves.drop 11) certs = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩ ⟨c3, h3⟩ ⟨c4, h4⟩
  obtain ⟨ps4, hps4⟩ := E19K6Split.exists_checkStream_of_collectStep E19K6Split.sc4_lt E19K6Split.col4_ok h2
  obtain ⟨ps9, hps9⟩ := E19K6Split.exists_checkStream_of_collectStep E19K6Split.sc9_lt E19K6Split.col9_ok h3
  obtain ⟨h4a, h4bc⟩ := E19K6Split.checkStates_split_append (s1 := (c4HiLeaves.drop 5).take 4)
    (s2 := E19K6Split.subLeaves10 ++ c4HiLeaves.drop 11) (by simpa [List.append_assoc] using h4)
  obtain ⟨h4b, h4c⟩ := E19K6Split.checkStates_split_append h4bc
  obtain ⟨ps10, hps10⟩ := E19K6Split.exists_checkStream_of_collectStep E19K6Split.sc10_lt E19K6Split.col10_ok h4b
  refine ⟨c1 ++ [ps4] ++ c4.take ((c4HiLeaves.drop 5).take 4).length ++ [ps9] ++ [ps10] ++
    (c4.drop ((c4HiLeaves.drop 5).take 4).length).drop E19K6Split.subLeaves10.length, ?_⟩
  rw [E19K6Split.c4HiLeaves_decomp]
  exact E19K6Split.checkStates_append
    (E19K6Split.checkStates_append
      (E19K6Split.checkStates_append
        (E19K6Split.checkStates_append
          (E19K6Split.checkStates_append h1 (E19K6Split.checkStates_singleton hps4))
          h4a)
        (E19K6Split.checkStates_singleton hps9))
      (E19K6Split.checkStates_singleton hps10))
    h4c

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
