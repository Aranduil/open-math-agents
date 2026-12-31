import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  c4HiLeaves checkStates
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open E19K6Cert

/- Each long certificate stream is cut into subtree streams. A cut state is a leaf of the stream above it (token 24).
   Every part has its own kernel check, because Lean frees the memory only between checks.
   `run_sub` puts the parts together again: it gives one stream for the start state. -/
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

private def CanRefute (s : State) : Prop :=
  ∃ ts : List Nat, (∀ t ∈ ts, t < 1048576) ∧
    ∀ f tail, ts.length ≤ f → runStep (fun _ => false) f s (ts ++ tail) = some tail

/-- `b` can finish on some stream, and the tokens that `a` did not use are good. -/
private def Good (a : Option (List Nat)) (b : Nat → List Nat → Option (List Nat)) : Prop :=
  ∀ rest, a = some rest →
    (∃ out : List Nat, (∀ t ∈ out, t < 1048576) ∧ ∀ f tail, out.length ≤ f → b f (out ++ tail) = some tail) ∧
    ∀ t ∈ rest, t < 1048576

private lemma good_nl {P : Prop} [Decidable P] {a : Option (List Nat)} {b : Nat → List Nat → Option (List Nat)}
    (h : ¬ P → Good a b) : Good (if P then none else a) (fun f ts => if P then none else b f ts) := by
  by_cases hP : P
  · intro rest hr; rw [if_pos hP] at hr; cases hr
  · simpa only [if_neg hP] using h hP

private lemma good_nr {P : Prop} [Decidable P] {a : Option (List Nat)} {b : Nat → List Nat → Option (List Nat)}
    (h : P → Good a b) : Good (if P then a else none) (fun f ts => if P then b f ts else none) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h hP
  · intro rest hr; rw [if_neg hP] at hr; cases hr

private lemma good_ite {P : Prop} [Decidable P] {a1 a2 : Option (List Nat)} {b1 b2 : Nat → List Nat → Option (List Nat)}
    (h1 : P → Good a1 b1) (h2 : ¬ P → Good a2 b2) :
    Good (if P then a1 else a2) (fun f ts => if P then b1 f ts else b2 f ts) := by
  by_cases hP : P
  · simpa only [if_pos hP] using h1 hP
  · simpa only [if_neg hP] using h2 hP

private lemma good_leaf {rs : List Nat} (hrs : ∀ t ∈ rs, t < 1048576) :
    Good (some rs) (fun _ ts => some ts) := by
  intro rest hr; injection hr with hr; subst hr
  exact ⟨⟨[], by simp, fun _ _ _ => rfl⟩, hrs⟩

private lemma good_none {b : Nat → List Nat → Option (List Nat)} : Good none b := by
  intro rest hr; cases hr

private lemma good_seq {x : Option (List Nat)} {k : List Nat → Option (List Nat)}
    {b1 b2 b : Nat → List Nat → Option (List Nat)} (h1 : Good x b1)
    (h2 : ∀ ts', (∀ t ∈ ts', t < 1048576) → Good (k ts') b2)
    (hb : ∀ f ts ts', b1 f ts = some ts' → b f ts = b2 f ts') {a : Option (List Nat)}
    (ha : ∀ rest, a = some rest → ∃ ts', x = some ts' ∧ k ts' = some rest) : Good a b := by
  intro rest hr
  obtain ⟨ts', hx, hk⟩ := ha rest hr
  obtain ⟨⟨o1, l1, r1⟩, g1⟩ := h1 ts' hx
  obtain ⟨⟨o2, l2, r2⟩, g2⟩ := h2 ts' g1 rest hk
  refine ⟨⟨o1 ++ o2, fun t ht => (List.mem_append.mp ht).elim (l1 t) (l2 t), fun f tail hle => ?_⟩, g2⟩
  rw [List.length_append] at hle
  rw [List.append_assoc, hb f _ _ (r1 f (o2 ++ tail) (by omega))]
  exact r2 f tail (by omega)

private abbrev noL : State → Bool := fun _ => false

private lemma good_AW {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
    (s : State) (a c : Nat) : ∀ (rem seenW : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchAW step s a c rem seenW ts)
        (fun f ts => runBranchAW (fun t ts => runStep noL f t ts) s a c rem seenW ts)
  | 0, _, _, h => by simpa only [runBranchAW] using good_leaf h
  | rem + 1, seenW, ts, h => by
    unfold runBranchAW; dsimp only
    refine good_ite (fun _ => good_AW hs s a c rem seenW ts h) fun _ =>
      good_ite (fun _ => good_AW hs s a c rem seenW ts h) fun _ => ?_
    cases hadd : addAEdge s a (11 - rem) c with
    | none => exact good_none
    | some ns =>
      dsimp only
      refine good_seq (hs ns ts h) (fun ts' h' => good_AW hs s a c rem (seenW ||| (1 <<< (11 - rem))) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        cases hx : step ns ts with
        | none => rw [hx] at hr; cases hr
        | some ts' => rw [hx] at hr; exact ⟨ts', rfl, hr⟩

private lemma good_E {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
    (a : Nat) : ∀ (rem : Nat) (cur : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runBranchE step a rem cur ts) (fun f ts => runBranchE (fun t ts => runStep noL f t ts) a rem cur ts)
  | 0, _, _, h => by simpa only [runBranchE] using good_leaf h
  | rem + 1, cur, ts, h => by
    unfold runBranchE; dsimp only
    refine good_ite (fun _ => good_E hs a rem cur ts h) fun _ => ?_
    refine good_seq (hs (State.mk (State.m cur) (or12 (State.rYes cur) a (11 - rem)) (State.rNo cur)
      (State.uYes cur) (State.uNo cur) (State.rdLo cur) (State.rdHi cur) (State.aMask cur) (State.aNo cur)
      (State.aNbr cur) (State.aForb cur) (State.acCnt cur) (State.cap8 cur) (State.aEdges cur)) ts h)
      (fun ts' h' => good_E hs a rem (setRNoSameW cur a (11 - rem)) ts' h') ?_ ?_
    · intro f ts ts' hr; simp only [hr]
    · intro rest hr
      split at hr
      · cases hr
      · rename_i ts' hx; exact ⟨ts', hx, hr⟩

private lemma good_bind {x : Option (List Nat)} {k : List Nat → Option (List Nat)} {b1 b2 b : Nat → List Nat → Option (List Nat)}
    (h1 : Good x b1) (h2 : ∀ ts', (∀ t ∈ ts', t < 1048576) → Good (k ts') b2)
    (hb : ∀ f ts ts', b1 f ts = some ts' → b f ts = b2 f ts') :
    Good (match x with | none => none | some ts' => k ts') b :=
  good_seq h1 h2 hb fun rest hr => by
    cases x with
    | none => cases hr
    | some ts' => exact ⟨ts', rfl, hr⟩

private lemma good_AC {st1 : State → List Nat → Option (List Nat)} {st2 : Nat → State → List Nat → Option (List Nat)}
    {r1 : State → Nat → Nat → List Nat → Option (List Nat)} {r2 : Nat → State → Nat → Nat → List Nat → Option (List Nat)}
    (hr : ∀ s x y ts, (∀ t ∈ ts, t < 1048576) → Good (r1 s x y ts) (fun f ts => r2 f s x y ts))
    (s : State) (v w0 rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runMatchRemAC st1 s v w0 rv rc r1 rem seen ts) (fun f ts => runMatchRemAC (st2 f) s v w0 rv rc (r2 f) rem seen ts)
  | 0, _, _, h => by simpa only [runMatchRemAC] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runMatchRemAC; dsimp only
    refine good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ => good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_AC hr s v w0 rv rc rem _ ts h) fun _ => ?_
    cases addAEdge s v w0 (5 - rem) with
    | none => exact good_AC hr s v w0 rv rc rem _ ts h
    | some ns =>
      exact good_bind (hr ns (rv - (1 <<< w0)) (rc - (1 <<< (5 - rem))) ts h) (fun ts' h' => good_AC (st2 := st2) hr s v w0 rv rc rem (seen ||| (1 <<< (5 - rem))) ts' h')
        (fun f ts ts' hx => by simp only [hx])

private lemma good_AWm {st1 : State → List Nat → Option (List Nat)} {st2 : Nat → State → List Nat → Option (List Nat)}
    {r1 : State → Nat → Nat → List Nat → Option (List Nat)} {r2 : Nat → State → Nat → Nat → List Nat → Option (List Nat)}
    (hr : ∀ s x y ts, (∀ t ∈ ts, t < 1048576) → Good (r1 s x y ts) (fun f ts => r2 f s x y ts))
    (s : State) (v c rv nc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runMatchRemAW st1 s v c rv nc r1 rem seen ts) (fun f ts => runMatchRemAW (st2 f) s v c rv nc (r2 f) rem seen ts)
  | 0, _, _, h => by simpa only [runMatchRemAW] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runMatchRemAW; dsimp only
    refine good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ => good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ =>
      good_ite (fun _ => good_AWm hr s v c rv nc rem _ ts h) fun _ => ?_
    cases addAEdge s v (11 - rem) c with
    | none => exact good_AWm hr s v c rv nc rem _ ts h
    | some ns =>
      exact good_bind (hr ns (rv - (1 <<< (11 - rem))) nc ts h) (fun ts' h' => good_AWm (st2 := st2) hr s v c rv nc rem (seen ||| (1 <<< (11 - rem))) ts' h')
        (fun f ts ts' hx => by simp only [hx])

section
variable {step : State → List Nat → Option (List Nat)}
    (hs : ∀ s ts, (∀ t ∈ ts, t < 1048576) → Good (step s ts) (fun f ts => runStep noL f s ts))
include hs

private lemma good_A (v : Nat) : ∀ (fuel : Nat) (s : State) (rv rc : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runMatchRemA step v fuel s rv rc ts) (fun f ts => runMatchRemA (fun t ts => runStep noL f t ts) v fuel s rv rc ts)
  | 0, s, _, rc, ts, h => by unfold runMatchRemA; exact good_nr fun _ => hs s ts h
  | fuel + 1, s, rv, rc, ts, h => by
    unfold runMatchRemA; dsimp only
    exact good_ite (fun _ => hs s ts h) fun _ => good_ite
      (fun _ => good_AC (r2 := fun f ns rV rC ts' => runMatchRemA (fun t ts => runStep noL f t ts) v fuel ns rV rC ts')
        (st2 := fun f t ts => runStep noL f t ts) (fun ns x y ts' h' => good_A v fuel ns x y ts' h') s v _ rv rc 6 0 ts h)
      (fun _ => good_AWm (r2 := fun f ns rV rC ts' => runMatchRemA (fun t ts => runStep noL f t ts) v fuel ns rV rC ts')
        (st2 := fun f t ts => runStep noL f t ts) (fun ns x y ts' h' => good_A v fuel ns x y ts' h') s v _ rv _ 12 0 ts h)

private lemma good_TY (s : State) (v c x rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTY step s v c x rv rc rem seen ts) (fun f ts => runBranchTY (fun t ts => runStep noL f t ts) s v c x rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTY] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTY; dsimp only
    refine good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_TY s v c x rv rc rem _ ts h) fun _ => ?_
    generalize hq : runMatchRemA step v 4 _ _ _ ts = q
    refine good_bind (k := fun ts' => runBranchTY step s v c x rv rc rem (seen ||| (1 <<< (11 - rem))) ts')
      (hq ▸ good_A hs v 4 _ _ _ ts h) (fun ts' h' => good_TY s v c x rv rc rem _ ts' h') (fun f ts ts' hx => by simp only [hx])

private lemma good_TX (s : State) (v c rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTX step s v c rv rc rem seen ts) (fun f ts => runBranchTX (fun t ts => runStep noL f t ts) s v c rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTX] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTX; dsimp only
    refine good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ =>
      good_ite (fun _ => good_TX s v c rv rc rem _ ts h) fun _ => ?_
    exact good_bind (good_TY hs s v c (11 - rem) rv rc 12 0 ts h) (fun ts' h' => good_TX s v c rv rc rem (seen ||| (1 <<< (11 - rem))) ts' h')
      (fun f ts ts' hx => by simp only [hx])

private lemma good_TC (s : State) (v rv rc : Nat) : ∀ (rem seen : Nat) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
    Good (runBranchTC step s v rv rc rem seen ts) (fun f ts => runBranchTC (fun t ts => runStep noL f t ts) s v rv rc rem seen ts)
  | 0, _, _, h => by simpa only [runBranchTC] using good_leaf h
  | rem + 1, seen, ts, h => by
    unfold runBranchTC; dsimp only
    refine good_ite (fun _ => good_TC s v rv rc rem _ ts h) fun _ => good_ite (fun _ => good_TC s v rv rc rem _ ts h) fun _ => ?_
    exact good_bind (good_TX hs s v (5 - rem) rv rc 12 0 ts h) (fun ts' h' => good_TC s v rv rc rem (seen ||| (1 <<< (5 - rem))) ts' h')
      (fun f ts ts' hx => by simp only [hx])
end

private lemma run_sub {ok : State → Bool} (hok : ∀ s, ok s = true → CanRefute s) :
    ∀ (f : Nat) (s : State) (ts : List Nat), (∀ t ∈ ts, t < 1048576) →
      Good (runStep ok f s ts) (fun f ts => runStep noL f s ts)
  | 0, _, _, _ => by intro rest hr; simp [runStep] at hr
  | _ + 1, _, [], _ => by intro rest hr; simp [runStep] at hr
  | f + 1, s, tok :: rs, h => by
    have htok := h tok (by simp)
    have hrs : ∀ t ∈ rs, t < 1048576 := fun t ht => h t (by simp [ht])
    have ih := fun s' => run_sub hok f s' rs hrs
    by_cases h24 : (tok &&& 31) = 24
    · intro rest hr
      rw [runStep] at hr; dsimp only at hr; rw [h24] at hr
      by_cases ho : ok s = true
      · rw [if_pos ho] at hr; injection hr with hr; subst hr
        exact ⟨hok s ho, hrs⟩
      · rw [if_neg ho] at hr; cases hr
    -- a step that is not a leaf: keep the token
    suffices hb : Good (runStep ok (f + 1) s (tok :: rs)) (fun g ts => runStep noL (g + 1) s (tok :: ts)) by
      intro rest hr
      obtain ⟨⟨out, hl, hrun⟩, hg⟩ := hb rest hr
      refine ⟨⟨tok :: out, fun t ht => ?_, fun g tail hle => ?_⟩, hg⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact htok
        · exact hl t ht
      · cases g with
        | zero => simp at hle
        | succ g => exact hrun g tail (by simpa using hle)
    simp only [runStep]
    generalize (tok &&& 31) = op at h24 ⊢
    have hL := good_leaf hrs
    split
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nl fun _ => good_nr fun _ => hL
    · exact good_nr fun _ => hL
    · exact ih _
    · exact good_nl fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · exact good_nl fun _ => ih _
    · exact good_nl fun _ => good_nr fun _ => ih _
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => ih _
    · refine good_nl fun _ => good_nl fun _ => ?_
      refine good_seq (good_AW (run_sub hok f) s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15) 12 0 rs hrs) (fun ts' h' => run_sub hok f (setANoSameC s ((tok >>> 5) &&& 15) ((tok >>> 9) &&& 15)) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        split at hr
        · cases hr
        · rename_i ts' hx; exact ⟨ts', hx, hr⟩
    · exact good_nl fun _ => good_E (run_sub hok f) _ 12 s rs hrs
    · exact good_nl fun _ => good_nl fun _ => good_nl fun _ => good_nl fun _ => ih _
    · exact good_nl fun _ => good_nl fun _ => good_ite (fun _ => hL) fun _ =>
        good_nl fun _ => good_nl fun _ => good_nr fun _ => hL
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => good_nl fun _ => good_nr fun _ => hL
    · refine good_nl fun _ => ?_
      cases hge : getAEdge (State.aEdges s) ((tok >>> 5) &&& 31) with
      | none => exact good_none
      | some e => rcases e with ⟨eu, ev, col⟩; exact good_nl fun _ => good_nl fun _ => good_nl fun _ => ih _
    · refine good_nl fun _ => ?_
      refine good_seq (ih (setRdLo s ((tok >>> 5) &&& 15) 6)) (fun ts' h' => run_sub hok f (setRdHi s ((tok >>> 5) &&& 15) 5) ts' h') ?_ ?_
      · intro f ts ts' hr; simp only [hr]
      · intro rest hr
        split at hr
        · cases hr
        · rename_i ts' hx; exact ⟨ts', hx, hr⟩
    · exact good_nl fun _ => good_TC (run_sub hok f) s _ _ _ 6 0 rs hrs
    · exact absurd rfl h24
    · exact good_none

private def okL (l : List State) (s : State) : Bool := l.any fun t => decide (s = t)

/-- the check of one part: stream `(n, w)` refutes `s`, and its leaves are in `l` -/
private def chkP (s : State) (n : Nat) (w : List Nat) (l : List State) : Bool :=
  let ts := unpackStream n w
  match runStep (okL l) ts.length s ts with
  | some [] => true
  | _ => false

private lemma chkP_sound {s : State} {n : Nat} {w : List Nat} {l : List State}
    (h : chkP s n w l = true) (hl : ∀ t ∈ l, CanRefute t) : CanRefute s := by
  unfold chkP at h; dsimp only at h
  have hok : ∀ t, okL l t = true → CanRefute t := by
    intro t ht
    obtain ⟨u, hu, he⟩ := List.any_eq_true.mp ht
    have he' : t = u := of_decide_eq_true he
    exact he' ▸ hl u hu
  cases hr : runStep (okL l) (unpackStream n w).length s (unpackStream n w) with
  | none => rw [hr] at h; cases h
  | some rest => exact (run_sub hok _ s _ (unpackStream_lt n w) rest hr).1

private lemma exists_stream {s : State} (h : CanRefute s) : ∃ ps : PackedStream, checkStream s ps = true := by
  obtain ⟨ts, hlt, hrun⟩ := h
  refine ⟨(ts.length, packWords ts), ?_⟩
  unfold checkStream; dsimp only
  rw [unpackStream_packWords ts hlt]
  have hr := hrun ts.length [] (le_refl _)
  simp only [List.append_nil] at hr
  rw [hr]

private lemma exists_states : ∀ l : List State, (∀ s ∈ l, CanRefute s) →
    ∃ certs : List PackedStream, checkStates l certs = true
  | [], _ => ⟨[], rfl⟩
  | s :: l, h => by
    obtain ⟨ps, hp⟩ := exists_stream (h s (by simp))
    obtain ⟨cs, hc⟩ := exists_states l fun t ht => h t (by simp [ht])
    refine ⟨ps :: cs, ?_⟩
    unfold checkStates at hc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hp, hc.1, hc.2]

private def s0 : State := State.mk 4 19347536633520259789246714 11157179742330425178324480287807475636285189 2379666295780531975155 12635148 3510 58902408630 2379666014305551122482 281474976714753 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 1), (0, 10, 4), (0, 11, 5)]
private def w0 : List Nat := [
  0x86c0085000a2a0a20800006000310082a0820800006000310084c00006001710084c00006001710084c00006001710084c0000600171001710184c0084c0182c0082c00e0a00c0a00a0a0080a00006,
  0x4000045000060124a0005200001000060188c0088c000010122a0102a12428000060188c0088c0124a000520002000c8c0188c0088c0124a0005200a5000006016ca0186c0086c0002000c6c0186c,
  0x8c00045016ea016ca016aa0168a00007000060008c000010008c00e2a00c2a0e2080c20800006000000048c0108c0008c0102a00e2a0e20800006000000148c0048c0108c0008c004300186c0086c,
  0x46c0106c0006c000000146c0046c0106c0006c00430000060007100a2a0a20800006000310082a0820800006000310084c00006000200002000020000200004000020000000148c0008c00045,
  0x88c000250122a00c2a0c208000060188c0088c0002500006016ca0122a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c,
  0x188c0088c000520000100006008ac0188c0088c0005200020008ac00c8c0188c0088c0005200020008ac01c8c00c8c0188c0088c00052008500006c000400000100e2a00c2a0e2080c208000060188c,
  0xc8c0188c0088c000520002001c8c00c8c0188c0088c0005200a500006c0004000001000060088c0006c0152a012ea012ca012aa0000600006016ca016aa0168a00007000060088c0000100006008ac,
  0x16ca016aa0168a00007000060188c0088c000520002001ccc00ccc018cc008cc0005200006016ca016aa0168a00007000060188c0088c00052016c4016aa0168a00007000060188c0088c0005200020,
  0x25000006018ac008ac0124a000520004500006016ca00006018ac008ac0124a000520002000cac018ac008ac0124a000520002001cac00cac018ac008ac0124a000520085000120000060172b0152b,
  0x2001c6c0186c0086c0002000c6c0186c0086c008500126a0106a00e6a00c6a0e6080c6080000600020000000146c0006c000400004000045018ac008ac00040000450000600045000060004500006,
  0xc8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00e2a0e20800006000600006000060000400002001c6c0186c0086c0002001c6c0186c0086c,
  0x186c0086c008500082a0820800006000310084c00006000200002000020000200002000020000000146c0006c000400002000c8c0188c0088c0002000c8c0188c0088c0002500006016aa0088c00020,
  0xc2a124280c208000060188c0088c0124a00052000010122a0102a00e2a124280e208000060188c0088c0124a000520002000c8c0188c0088c0124a0005200a5000006016aa0186c0086c0002000c6c,
  0x108c0008c0122a0102a00c2a0c20800006000000148c0048c0108c0008c004300186c0086c0004000045000060124a00052000010102a00e2a00c2a0e2080c208000060188c0088c000010122a0102a,
  0x45000060124a0005200006002500008c0000100006008ac000520008c0102a00c2a00a2a0c2080a20800006000250008c0122a00c2a00a2a0c2080a20800006000000048c0108c0008c000000048c,
  0x84c0082c000060002000020000200004001724016ca016aa0168a0164a00007000060186c0086c00020000000148c0008c0004000045016ca016aa0168a000070000600045000060124a0005200006,
  0x2001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00430000060007100a2a0a20800006000310082a0820800006000310174a,
  0x8ac01c8c00c8c0188c0088c00052008500006c0004000001000060188c0088c000010122a00c2a0c208000060188c0088c000010122a00e2a0e208000060188c0088c016ca0002000c8c0188c0088c,
  0xc8c0188c0088c0005200a500006c00040016840148b00007000060088c0000100006008ac0188c0088c000520000100006008ac0188c0088c016ca0005200020008ac00c8c0188c0088c0005200020,
  0x1cac00cac018ac008ac0124a00052008500168400007000060188c0088c000520168400007000060188c0088c000520168400007000060188c0088c000520002000c8c0188c0088c000520002001c8c,
  0x6000450000600045000060025000006018ac008ac0124a00052000400004500006000450000600045000060025000006018ac008ac016ca0124a000520002000cac018ac008ac0124a0005200020,
  0x2001c6c0186c0086c0002001c6c0186c0086c0002000c6c0186c0086c008500126a0106a00e6a00c6a0e6080c6080000600020000000146c000750006c000400004000045018ac008ac0004000045,
  0x2500088c016aa0002000c8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00e2a0e20800006000600006000060000400002001c6c0186c0086c,
  0x2000c8c0188c0088c0002000c8c0188c0088c00040016a4014ab0168a000070000600025000060124a12428000520000600025000060124a12428000520000600025000060124a124280005200006,
  0x102a00e2a00c2a124280e2080c208000060188c0088c0124a0005200a50000060168a0186c0086c008500084c00006001710084c00006000200002000020000200002000020000000146c0006c00040,
  0x86c0004000045000060124a00052000010102a00e2a00c2a00a2a0e2080c2080a208000060188c0088c000010122a0102a00e2a00a2a124280e2080a208000060188c0088c0124a00052000010122a,
  0x48c0108c0008c0122a0102a00a2a0082a0a2080820800006000000048c0108c0008c000000048c0108c0008c0122a0102a00e2a00a2a0e2080a20800006000000148c0048c0108c0008c004300186c,
  0x600045000060124a0005200006002500008c0000100006008ac000520008c0102a00e2a00a2a0082a0e2080a2080820800006000250008c0122a00e2a00a2a0082a0e2080a208082080000600000,
  0x188c0088c016aa00850002500174a0084c0082c000060004001724016aa0168a0164a00007000060186c0086c00020000000148c0008c0004000045016aa0168a000070000600045000060124a00052,
  0x600000004ac010ac000ac0122a0102a00e2a0082a0e208082080000600000004ac010ac00000004ac010ac000ac0122a0102a00e2a00c2a0e2080c2080000600000014ac004ac010ac000ac00430,
  0x188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00e2a00c2a0082a0e2080c208082080000600025000ac0122a00e2a00c2a0082a0e2080c20808208,
  0x4ac010ac000ac00000004ac010ac000ac0122a0102a00e2a0082a0e208082080000600000004ac010ac000ac0122a0102a00e2a00a2a0e2080a2080000600000014ac004ac010ac000ac00430,
  0x100006000ac0102a00e2a00a2a0082a0e2080a208082080000600025000ac0122a00e2a00a2a0082a0e2080a208082080000600000004ac010ac000ac0122a0102a00a2a0082a0a2080820800006,
  0xe2a00c2a0e2080c2080000600000004ac010ac00000014ac004ac010ac000ac004300188c0088c0168a0085000040000450188c0088c0002000000014ac000ac00045000060124a0005200006000ac,
  0xe2080c2080a2080000600000004ac010ac000ac0122a0102a00c2a00a2a0c2080a2080000600000004ac010ac000ac0122a0102a00e2a00a2a0e2080a2080000600000004ac010ac000ac0122a0102a,
  0x10ac000ac004300188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00e2a00c2a00a2a0e2080c2080a2080000600025000ac0122a00e2a00c2a00a2a,
  0xa208082080000600000004ac010ac000ac00000004ac010ac000ac0122a0102a00a2a0082a0a208082080000600000004ac010ac000ac0122a0102a00c2a00a2a0c2080a2080000600000014ac004ac,
  0x40000450188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00c2a00a2a0082a0c2080a208082080000600025000ac0122a00c2a00a2a0082a0c208,
  0x4ac010ac000ac0122a0102a00e2a00c2a0e2080c2080000600000014ac004ac010ac000ac004300188c0088c016aa00850002500174a0084c0082c000060004001744016aa0168a0000700006,
  0x102a00e2a00c2a0082a0e2080c208082080000600001000ac0122a00e2a00c2a0082a0e2080c208082080000600000004ac010ac000ac0122a0102a00e2a0082a0e208082080000600000004ac010ac,
  0x4ac010ac000ac0122a0102a00e2a00a2a0e2080a2080000600000014ac004ac010ac000ac004300188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac,
  0xa2a0082a0e2080a208082080000600000004ac010ac000ac0122a0102a00a2a0082a0a208082080000600000004ac010ac000ac00000004ac010ac000ac0122a0102a00e2a0082a0e2080820800006,
  0x16aa0168a0080a00007000060188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00e2a00a2a0082a0e2080a208082080000600001000ac0122a00e2a,
  0xe2a00a2a0e2080a2080000600000004ac010ac000ac0122a0102a00e2a00c2a0e2080c2080000600000004ac010ac00000014ac004ac010ac000ac004300188c0088c0168a0085000040017240152b,
  0xa2a0e2080c2080a2080000600001000ac0122a00e2a00c2a00a2a0e2080c2080a2080000600000004ac010ac000ac0122a0102a00c2a00a2a0c2080a2080000600000004ac010ac000ac0122a0102a,
  0xac0122a0102a00c2a00a2a0c2080a2080000600000014ac004ac010ac000ac004300188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00e2a00c2a,
  0xc2080a208082080000600001000ac0122a00c2a00a2a0082a0c2080a208082080000600000004ac010ac000ac00000004ac010ac000ac0122a0102a00a2a0082a0a208082080000600000004ac010ac,
  0x4001744016aa0168a000070000600040017240152b016aa0168a00007000060188c0088c0002000000014ac000ac00045000060124a0005200006000ac0000100006000ac0102a00c2a00a2a0082a,
  0x172a0168a0000700006017440172a0168a000070000600370017440170a0168a0000700006017440170a0168a0000700006017440170a0168a0000700006001700174a000060084c0082c0000600160,
  0xc2080000600000004ac010ac00000014ac004ac010ac000ac004300188c0088c0168a0085000970000000046c0106c000000046c0106c000000046c0106c00570017440172a0168a000070000601744,
  0x600025000ac00c6c0122a00e2a00c2a00a2a0e2080c2080a2080000600000004ac010ac000ac0122a0102a00e2a00a2a0e2080a2080000600000004ac010ac000ac0122a0102a00e2a00c2a0e208,
  0x88c0002000040016840148b000070000600045000060124a000520000600045000060124a000520000600250000ac0000100006008cc00052000ac00c6c0102a00e2a00c2a00a2a0e2080c2080a208,
  0x10ac000ac00000004ac010ac000ac0122a0102a00e2a0082a0e208082080000600000004ac010ac000ac00c6c0122a0102a00e2a00a2a0e2080a2080000600000014ac004ac010ac000ac004300188c,
  0x102a00e2a00a2a0082a0e2080a208082080000600025000ac00c6c0122a00e2a00a2a0082a0e2080a208082080000600000004ac010ac000ac0122a0102a00a2a0082a0a208082080000600000004ac,
  0x60188c0088c0002000040017440168a000070000600045000060124a000520000600045000060124a000520000600045000060124a000520000600250000ac0000100006008cc00052000ac00c6c,
  0x186c0086c00052008500084c00006001710084c00006001710084c00006001710084c00006001710084c0000600160001600000600160000060016000160000060016000040017240152b0168a00007,
  0x4000025000060124a00052000250188c0088c0002500855000060168a000060188c0088c0124a0005200a50016ea016ca016aa0168a0086c000450186c0086c00052016840148b0080a0000700006,
  0x60184c008550168a000060188c0088c0124a0005200a50016ea016ca016aa0168a0086c00002000060186c0086c00052016840148b0080a00007000060186c0086c00052008500084c0000600040,
  0x168a00052000070000600854016ea016ca016aa000060088c00052002500174a0084c0082c00006000400004000025000060124a0005201724016ea016ca016aa0168a00007000060188c0088c00160,
  0x7000060186c0086c000520002000c6c0186c0086c00052008500082a0820800006000310084c00006001710084c000060004001744016ea016ca016aa0168a000070000601744016ea016ca016aa,
  0x122a00c2a00a2a0c2080a2080000600000004ac010ac000ac00000004ac010ac000ac0122a0102a00c2a0c2080000600000014ac004ac010ac000ac004300186c0086c00052016a4014ab0168a00a0a,
  0x86c0082c0106b0102b00006008550172a014eb016ca016aa0168a0000700006000ac00025000060172a0124a0005200006000ac0000100006000ac0102a00c2a00a2a0c2080a2080000600025000ac,
  0x60188c0088c0124a00052000250085500006016aa000060188c0088c0124a000520002000c8c0188c0088c0124a0005200a50016ca016aa0086c00002000060186c0086c0005200020000e000006,
  0x16840148b00007000060186c0086c0168a00052008500174a0084c0082c00006000200002000020000400004000025000060124a00052017240170a016ca016aa0168a00007000060188c0088c00025,
  0x25000060188c0088c0124a0005200a5000855016ca016aa0168a0086c017440152b016ca016aa0168a00007000060186c0086c0005201744014eb016ca016aa0168a00007000060186c0086c00052,
  0x6018ac008ac00052000060124b00855016ca016aa000060088c00052002500174a0084c0082c00006000400004000025000060124a00052000250188c0088c00025000060188c0088c0124a00052,
  0x82c000060016000040017440172a016ca016aa0168a000070000601744016ca016aa0168a0005200007000060012000006018ac008ac00052000060124b00855016ca016aa0168a0088c0005200120,
  0x5200a50016aa0168a0086c00002000060186c0086c00052017440172a014cb016aa0168a00007000060186c0086c00052016840148b00007000060186c0086c0168a00052008500174a000060084c,
  0x160001600000600040000400002500006008550124a00052017240152b0170a016aa0168a00007000060188c0088c00025000060188c0088c008550124a0005200025000060188c0088c008550124a,
  0x160001600000600160000060016000160000060016000006
]
private def s1 : State := State.mk 4 283114929278220820951426066605712426946810 11211638296434730824751837603263724898004741 3278927108624537826291 12635148 48320818614 58902408630 2379629985508532166706 18295873486192653 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 1), (0, 10, 4), (0, 11, 5)]
private def w1 : List Nat := [
  0x188c0088c0002000c8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c0043000a2a0a20800006000310082a0820800006000310084c00006001710084c0000600171,
  0x188c0088c00a500000100e2a00c2a0e2080c208000060188c0088c00160000060088c000750170a00112016ea016ca016aa0168a0011200007000060088c0002500006016ca0122a00e2a0e20800006,
  0x4500006000500000100e2a00c2a0e2080c208000060188c0088c01074000750150a00112016ea016ca016aa0168a0011200007000060088c000250122a00e2a0e208000060188c0088c0002000c8c,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006001510006c00040000400004500006,
  0x8ac00a5000025018ac008ac0004500006016ca018ac008ac0002000cac018ac008ac0002000cac018ac008ac00850000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c,
  0x16ca016aa0168a0148a000070000600025018ac008ac00040016c4016aa0168a0148a000070000600045000060004500006000450000600050018ac008ac0002000cac018ac008ac0002000cac018ac,
  0x5c0c016ea016ca016aa000060168a0148a0000600290000000200c0168a0148a00006000000200c0168a0148a00006000000200c0168a0148a00006000000200c0168a0148a000060009000006016ea,
  0x5c0c016ea016ca016aa000060168a0148a000060000005ccc058cc050cc05c0c016ea016ca016aa000060168a0148a000060000005ccc058cc050cc05c0c016ea016ca000060168a0148a0000600000,
  0x102a00006008cc000c000006008cc000800000600ccc008cc0089000053000cc00080004cc000cc00080004cc000cc0069000053000cc00080004cc000cc00080004cc000cc0049000000058cc050cc,
  0x16ea014ea016ca014ca016aa0168a00007000060006c0082c016ea016ca0000600060000000148c0008c0004000080010440102a00006008cc000c000006008cc000800000600ccc008cc00a9001044,
  0x106c0006c000000146c0046c0106c0006c00430000060007100a2a0a20800006000310082a0820800006000310084c00006000200002000020000000146c0006c001400014000006017440152a0150a,
  0x122a00c2a0c208000060188c0088c0002500006016ca0122a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c,
  0x250122a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500000100e2a00c2a0e2080c208000060188c0088c016840164a0011200007000060088c00025,
  0xe2080c208000060188c0088c004b40088c000750150a010ea016ca010ca016aa010aa0168a00112000060170a016ca016aa0168a0011200007000060088c000250122a00c2a0c208000060188c0088c,
  0x11300007000060071000002000060011300007000060011300007000060011300007000060000200006001130000700006003100000600051000060007100c2a0c20800006000310000100e2a00c2a,
  0x18ac000060002000cac018ac000060002000cac018ac00006001600000600cac0168a0000600cac00910001130000700006001130000700006001130000700006001130000700006001130000700006,
  0x60004000040000450124a00006001000000100006018ac000060002000cac018ac000060002000cac018ac0000600001000060088c010750082c0000600cac0000600cac0000600b100000100006,
  0x6016ca0102a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c0004000020000250122a00e2a0e208000060006000060000250126a00e6a0e608,
  0x88c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500016000006016ca016aa0168a0013200007000060088c00001000060188c0088c000250102a00c2a0c208000060188c0088c00001,
  0x6000500016000006016ca016aa0168a0013200007000060088c0000100e2a00c2a0e2080c208000060188c0088c000250102a00c2a0c208000060188c0088c000250102a00e2a0e208000060188c,
  0x450188c0088c0004500006016ca0168a0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500148a00006001510006c000400004000045000060004500006000450000600045,
  0x14840000700006000500188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5000001000060088c010750084c016ca000060188c0088c014840164a0011200007000060188c0088c,
  0x10ac000ac0047000001000060088c010750082c016ca000060188c0088c014840011200007000060088c0082c000060188c0088c000450188c0088c0004001484000070000600053000060005300006,
  0x14ac000ac00045000ac00040000250124a0005200006000250124a0005200006000250124a000520000601484000070000600050000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x250124a0005200006000250124a000520000601484000070000600050000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0x188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00850014ca0082c000060015100006000400006000000014ac000ac01484000070000600045000ac00040000250124a0005200006,
  0x88c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000250188c0088c016840164a0011200007000060188c0088c000450188c0088c00025000060006c0082c0000600006016ca014ca,
  0x14ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470000250188c0088c000250188c0088c000450188c0088c00045014ca0188c,
  0x88c0006c0082c0015200006014ca014aa0168a000070000600025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x1400000600140000060168400007000060006c0082c016ca0000600140001400000600140000060168400007000060006c0082c016ca00006000400006000000014ac000ac00834014ea00006000ac,
  0x86c0002001c6c0186c0086c0002001c6c0186c0086c0002001c6c0186c0086c0002000c6c0186c0086c008500126a0106a00e6a00c6a0e6080c6080000600020000000146c0006c001400014000006,
  0x108c0008c000000148c0048c0108c0008c004300002001c6c0186c0086c0002001c6c0186c0086c0002001c6c0186c0086c0002001c6c0186c0086c0002000c6c0186c0086c00a500002001c6c0186c,
  0x16aa0168a000070000600000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac00470000250008c000250008c000000048c0108c0008c000000048c,
  0x14ac000ac0004000040010940182c008350124a0104a1264810648000060000100006000ac0008c014ea0015200006016ca000060000100006000ac0008c014ea00152000060168a0000600051016ca,
  0x88c0002000c8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00e2a0e208000060006000060000600004000020000000148c0008c0006000000,
  0x16a40168a0000700006000450000600045000060004500006000500088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002500006016aa,
  0x25000060002500006000250000600050000ac00000004ac010ac000ac00000004ac010ac000ac0047000006000710002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00040,
  0x600025000ac0004000025000060002500006000250000600050000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00040,
  0xc6a0c6080000600000004ac010ac000ac0000600000004ac010ac000ac0047000a6a0a608000060006000000014ac000ac0000100006000ac0006c0082c014ea0015200006016ca016aa0168a00007,
  0x4ac010ac000ac0000600000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00c6a0c6080000600025000ac00c6a0c6080000600000004ac010ac000ac,
  0x6000ac0006c0082c014ea00152000060168a0000600051016ca016aa0168a000070000600025000ac00c6a0c6080000600025000ac00c6a0c6080000600000004ac010ac000ac00c6a0c60800006,
  0x60000003c0c0380c00006000f0000060000100006000ac0006c014ea0015200006016ca00c6a00006000710000600051000060000100006000ac0006c0082c014ea0015200006016aa0000600001,
  0x16aa0168a001520000600065000060006500006000650000600065000060006500006002f0018340083505c0c0380c0170a016ca016aa0168a00152000060000003c0c0380c000060000003c0c0380c,
  0x14cc000cc0000100006000cc00006008340170a0124a1242800006000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004f00000100006000ac0006c016ca,
  0x18cc008cc008f000000014cc000cc0000100006000cc00006008340170a0124a1242800006000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006f000000,
  0x60002000ccc018cc008cc0000600af0018340083505c0c0170a016ca016aa0168a000060002001ccc00ccc018cc008cc0002001ccc00ccc018cc008cc000c0008cc0002001ccc008cc0002000ccc,
  0x104280000600040010740182c008350124a0104a1242810428000060006000060000e00002001ccc00ccc018cc008cc000060002001ccc00ccc018cc008cc00006000c0008cc000060002001ccc008cc,
  0x820800006000310174a0084c0082c00006000200002000020000200002000020000000146c0006c000400006000060000600006000000014ac000ac0004000040010740182c008350124a0104a12428,
  0x88c000250122a00e2a00c2a0e2080c208000060188c0088c016aa0002000c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a,
  0x88c00a500089400e2a00c2a00a2a0e2080c2080a208000060188c0088c01504010ea016ca010ca016aa010aa0168a0108a0011200007000060088c000250122a00c2a00a2a0c2080a208000060188c,
  0x10ea016ca010ca016aa010aa0168a0108a0011200007000060088c000250122a00c2a00a2a0c2080a208000060188c0088c000250122a00e2a00c2a0e2080c208000060188c0088c0002000c8c0188c,
  0x48c0108c0008c00470000060015100a2a0a20800006000310006c000400004000045000060004500006000450000600050008940082c00e2a00c2a00a2a0e2080c2080a208000060188c0088c01504,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c000950008c000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00000,
  0x6008ac00006018ac008ac00045018ac008ac00045018ac008ac016ca0002000cac018ac008ac0002000cac018ac008ac00850000450008c000000048c0108c0008c000000048c0108c0008c00000,
  0x18ac008ac00045018ac008ac00040016840148a000070000600045000060004500006000450000600050018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a500000100006008b5016ca,
  0x4700122a0102a00e2a0e208000060014000006001400000600025014ca000060006c0082c0000600060000000148c000950008c00040016840148a0000700006001130000700006008ac0082c00006,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x70000600033000060003300006002300002001744016ca016aa0168a0003200007000060003300006002300003000000014ac000ac00000004ac010ac000ac00630000250008c000000048c0108c,
  0x6c000000146c0046c0106c0006c004300084c00006001710084c00006000200002000020000000146c0006c0002000060000000148c0008c0002001744016ca016aa0168a00007000060002000033,
  0x122a00e2a00a2a0082a0e2080a20808208000060188c0088c00025000060168a0122a00e2a00c2a00a2a0e2080c2080a208000060188c0088c008500006c000000046c0106c0006c000000046c0106c,
  0xc2080a208000060188c0088c00a5001704016aa0168a0164a00e2a00c2a00a2a0082a0e2080c2080a208082080013200007000060188c0088c01704016aa0168a0164a0011200007000060088c00025,
  0x1400088c0172a0150a016aa0168a00112000060170a016aa0168a0011200007000060088c000250122a00e2a00a2a0082a0e2080a20808208000060188c0088c000250122a00e2a00c2a00a2a0e208,
  0x500122a000060002500e2a0e208000060003100c2a0c208000060003100a2a0a20800006000310082a0820800006000310002500e2a00c2a00a2a0082a0e2080c2080a20808208000060188c0088c,
  0x148a0188c0088c00850014aa0082c00006001510148a0082c00006001510006c00040000200002000020000250122a00e2a00c2a0e2080c208000060002000040000250000600025000060002500006,
  0x4ac010ac000ac00470000450188c0088c000450188c0088c000450148a0188c0088c00a50017040150b014aa0148a0164a0011200007000060188c0088c000450188c0088c00045000060168a,
  0x82c0000600151014aa0148a000070000600045000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00045000ac00000004ac010ac000ac,
  0x8c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700082c00006000400006000000014ac000ac00140017440172a0170a016aa0168a0000600045014ca000060088c,
  0x450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000450008c000000048c0108c,
  0x700006018ac008ac00045018ac008ac00025000060008c0006c0082c0000600006016aa018ac008ac00025000060008c0006c0082c00006000060168a0148a018ac008ac008500082c0000600151,
  0x6c0082c016aa000060004000045014ea014ca008ac014ea014ca016aa0148a000070000600025018ac008ac00045014ca018ac008ac014ca00045018ac008ac000450148a018ac008ac00a5000113,
  0x150a014ea014ca016aa0168a00007000060006c0082c016aa0168a0000600140001400000600060000000148c0008c00140017440172a0152a0170a0150a014ca016aa0168a0148a00007000060008c,
  0x106c0006c00470000060007100c2a0c208000060003100a2a0a20800006000310082a0820800006000310174a0084c0082c0000600020000000146c0006c001400014000006017440172a0152a0170a,
  0x188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c,
  0x126a000060188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5000001000060188c0088c016840148b0011200007000060188c0088c000010126a00006,
  0x40000250122a0000600040000650000600065000060006500006000650000600050000060002500e2a0e208000060003100001000060188c0088c016840148b0011200007000060188c0088c00001,
  0xa50016840148b0128a0013200007000060188c0088c00001000060188c0088c00001000060188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c,
  0x250000600050016840148b0128a0013200007000060188c0088c00001000060188c0088c00001000060188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c,
  0x7000060188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0085000006001510006c0004000040000250000600025000060002500006,
  0x188c0088c0000100006008950088c0082c000060188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50001200188c0088c0148400112,
  0x14ac000b5000ac000250000600006000ac00040000250124a0005200006000250124a0005200006000250124a000520000601484000070000600050000ac00000004ac010ac000ac0043000120,
  0x60006c00006000ac00040000250124a0005200006000250124a0005200006000250124a000520000601484000070000600050000ac00000004ac010ac000ac00000014ac004ac010ac000ac00630,
  0x60188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0085000006000400002000000014ac000b5000ac0148400007000060013300007,
  0x188c0088c000450188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500000100006008950088c000060188c0088c016840011200007,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0063000000014ac000b5000ac00025000ac00045000ac00000004ac010ac000ac0043000006001510000100006008950088c0082c00006,
  0x14000006001400000600025000060006c0082c00006000400014000006001400000600025014ea000060088c0006c0082c000060002000000014ac000b5000ac01684000070000600025000ac00045,
  0x2000c8c0188c0088c008500006c000250006c000250006c000000046c0106c0006c000000146c0046c0106c0006c004300126a0106a00e6a0e6080000600060000000146c000750006c0014000006,
  0x88c0002001c8c0188c0088c0002001c8c00c8c0188c0088c0002000c8c0188c0088c00a500002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c,
  0x17440170a016aa0168a000070000600000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00000004ac010ac000ac004700002001c8c0188c0088c0002001c8c0188c,
  0x88c0085000006001510006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a0000600060000600006000020000000146c000750006c000400006000000014ac000b5000ac,
  0x2000c8c0188c0088c000450088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c0002000c8c0188c,
  0xac00000014ac004ac010ac000ac0067000000014ac000b5000ac00045000ac00065000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700002000c8c0188c0088c,
  0x1400000600025000060006c0082c00006000400006000000014ac000b5000ac016840148a000070000600045000ac00065000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x122a00e2a0e20800006000000046c0106c0006c0122a0102a00006000000046c0106c0006c000000146c0046c0106c0006c0043000c2a0c208000060002000020000000146c000750006c0014000006,
  0x88c017040150b016aa0168a0011200007000060088c0002000c8c0188c0088c000250088c016aa0002000c8c0188c0088c00850017040150b016aa0168a0000700006000250002500025000500006c,
  0x8c0102a00006000250008c0122a00006000000048c0108c0008c000000148c0048c0108c0008c0063000e2a0e20800006000310006c000250006c0102a00e2a0e20800006000400002000c8c0188c,
  0x14cc000cc001330000700006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700102a000320000600031000060023000030000000148c0008c00025,
  0x2000cec018ec008ec016a4014ab0168a0000700006008ec000060002000cec018ec008ec0085000025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000,
  0x8ec0002000cec018ec008ec00040016a40168a00a0a00007000060002500006000250000600050008ec0002000cec018ec008ec00a50000a000006008f5008ec00006008ec0002000cec018ec008ec,
  0x8ac008500002001744016aa0168a00007000060003300006000330000600033000060006000040017440170a016aa0168a00a0a00007000060000100006008f50082c00006008ec0002000cec018ec,
  0x45008cc0000600a5000050000a000006008b5008ac0102a00006018ac008ac001130000700006018ac008ac0002000cac018ac008ac016a4014ab0168a0000700006008ac000060002000cac018ac,
  0xec00000004ec010ec000ec00000004ec010ec000ec0047000006008d40006c008350082c012aa0102a00006018cc008cc00006000250122a00006018cc008cc000060002000ccc018cc008cc00006,
  0x168a00a0a0080a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x102a00006018cc008cc00006000250122a00006018cc008cc000060002000ccc018cc008cc0000600045008cc000060002000ccc018cc008cc0000600a50000400006000000014ec000ec01744016aa,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006008d40006c008350082c012aa,
  0x6000400006000000014ec000ec01744016aa0168a00c0a00a0a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x250088c0002000c8c0188c0088c000450088c016aa0002000c8c0188c0088c0085000006001510122a0102a0000600020017440170a016aa0168a00007000060004001744016aa0168a00a0a00007,
  0x10ac000ac004700002000c8c0188c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c000650088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x48c0108c0008c00470014aa0082c00006000400006000000014ac000ac016840148a000070000600025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c000950008c000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x170a014ea014ca016aa014aa0168a000070000600025000250002500025000500082c00006001510000600151000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c,
  0x82c00006001400000600834000060008c0006c00006000400002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac0085001744,
  0x200002000020000000146c0006c0002000140000060014000006001400000600025000060006c0082c0000600060000000148c000950008c001400000600140000060007400835000060008c0006c,
  0x8c000000048c0108c0008c000000048c0108c0008c004700148a0082c00006001510006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00e2a00c2a0e2080c20800006,
  0x250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000250008c000000048c0108c,
  0x7000060002000ccc018cc008cc000060002000ccc018cc008cc000060002000ccc018cc008cc000060002500006008cc0000600a500148400007000060002500006000250000600050008ac00850,
  0x18ac008ac00025008ac000400148400007000060002500006000250000600050008ac00a500002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac016aa0004001484,
  0x146c0006c0014000006001400000600025000060006c0000600060000000148c0008c00040017440170a016aa0168a0148a00007000060002000cac018ac008ac0002000cac018ac008ac0002000cac,
  0x16000020000200002000000
]
private def s2 : State := State.mk 4 2003582576592744978722868002089309552267514 11930314655371792473667741906328450492313349 3278927110823561081843 12635148 48321080758 58902408630 2379629985508532166706 18295873486192653 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 1), (0, 10, 4), (0, 11, 5)]
private def w2 : List Nat := [
  0x146c0046c0106c0006c004300015100006016840148b00007000060084c0082c016ca0000600176000060007100a2a0a20800006000310082a0820800006000310084c00006001710084c00006,
  0xc2a0c208000060188c0088c00001016ca0122a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c,
  0x88c000250122a00e2a0e208000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5000025016ca0088c00001000060188c0088c016840011200007000060088c000250122a,
  0x60188c0088c004b40088c000750172a0150a010ea016ca010ca016aa010aa0168a0124b0011200006008550170a016ca016aa0168a0011200007000060088c000250122a00c2a0c208000060188c,
  0x188c0088c00850000250188c0088c000250188c0088c000450188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500006c000000146c0006c000400000100e2a00c2a0e2080c208,
  0xac00000004ac010ac000ac00000004ac010ac000ac00470016ca0088c016840011200007000060188c0088c000250188c0088c000450188c0088c016ca0002000c8c0188c0088c0002001c8c00c8c,
  0xac0000100006000ac008550000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000004ac010ac,
  0x6000000200c016ca0168a0148a00a0a0000700006000000200c016ca016aa0168a0148a00007000060009000006000200004000060008540172a0170a016ca016aa0168a000070000600000014ac,
  0x148a00c0a0000700006008540182c008350172a0170a016ca0168a0148a00a0a000070000600290000000200c016ca016aa0168a0148a0000700006000000200c016ca016aa0168a0148a00c0a00007,
  0x6c00490008540182c008350172a0170a016ca016aa0168a0148a0000700006008540182c008350172a0170a016ca016aa0168a0148a0000700006008540182c008350172a0170a016ca016aa0168a,
  0x45016ca0186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00890000250124a000060006c000250124a0104a000060006c000250124a0104a000060006c000450124a0104a00006,
  0x106c0006c000000146c0046c0106c0006c004300126a0106a00e6a00c6a0e6080c6080000600140000060014000006001400000600025000060082c0000600080000250186c0086c000450186c0086c,
  0x1c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c008500002500025016ca016aa0168a0000700006000250002500025000500006c000250006c000000046c0106c0006c000000046c,
  0xc8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00e2a0e20800006000600006000020000250006c00040000250002001c8c0188c0088c00020,
  0x2000c8c0188c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a5000025016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0002500006016aa0088c00020,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470,
  0xc8c0188c0088c008500006c000400006000025000ac0014000140000060014000006000450082c0000600045000060168a0000600151016ca016aa0168a000070000600025000ac00000004ac010ac,
  0xc8c0188c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a5000025016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0002500006016aa0088c016aa00020,
  0x60002500e2a0e20800006000310085500c2a0c2080000600031000060007100a2a0a20800006000310082a0820800006000310174a0084c0082c0000600020000200002000020000400002500020,
  0x86c0002000c6c0186c0086c00854104290086c00855016ca0002000c6c0186c0086c0002001c6c00c6c0186c0086c008500102a000060003100e2a0e20800006000250122a00006008540102a10429,
  0x6000450000600045000060004500006000500086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00a500087400855016ca0086c0000100006008750086c000060086c0002000c6c0186c,
  0x148c0048c0108c0008c004700000100006008750082c000060086c0002000c6c0186c0086c0002000c6c0186c0086c00040017440170a016ca014cb016aa0168a0148b00007000060168400007,
  0x14cc004cc010cc000cc00630000ac00025000ac00000004ac010ac000ac00430000010000600095000060008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x16aa0168a0148b0102a00c0a00007000060002500006008540083500006000250000600025000060005000032000060023000030016840102a000070000600025000cc00000004cc010cc000cc00000,
  0x60005000020016840102a00032000070000600040017440170a016ca016aa0168a0148b0102a0000700006000450000600045000060004500006000450000600050000320000600040017440170a,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0063000020016840102a000070000600040017440170a016ca016aa0168a0148b0102a00c0a00007000060004500006000450000600045,
  0x2000020016840102a000070000600020000330000700006000330000600033000060023000020016840102a000320000700006000330000600033000060023000030000ac01684000070000600025,
  0x600025000060005000032000060023000030000940085500006000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc0063000025000ac00000004ac010ac000ac004300008c,
  0x1744016ca016aa0168a0148b0102a000320000700006000330000600040017440170a016aa0168a0148b0102a00c0a00172000070000600025000060000100006000ac0186c00875008550000600025,
  0x10ac000ac0063000020017440170a016ca016aa0168a0148b0102a000070000600040017440170a016ca016aa0168a0148b0102a00c0a00007000060004500006000450000600045000060005000020,
  0x70000600033000060003300006002300002001744016ca016aa0168a0148b0102a00032000070000600033000060003300006002300003000025000ac00000004ac010ac000ac00000014ac004ac,
  0x16ca0002000c6c0186c0086c0002001c6c00c6c0186c0086c008500122a00006000400006000020000940085500006000ac00020017440170a016ca016aa0168a0148b0102a00007000060002000033,
  0x86c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00a50000250104b00855016ca0086c0002000c6c0186c0086c016840148b00007000060086c0002000c6c0186c0086c000250086c00855,
  0x148c0048c0108c0008c004700002000c6c0186c0086c000250086c0002000c6c0186c0086c00020000250008c000250008c000250008c000000048c0108c0008c000000148c0048c0108c0008c00430,
  0x45000060004500006000450000600050000ac00025000ac00000004ac010ac000ac00430000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00000,
  0x4500006000450000600050000ac01684000070000600025000ac00000004ac010ac000ac00000014ac004ac010ac000ac0063000040017440170a016ca016aa0168a0148b00007000060004500006,
  0x17440170a016ca016aa0168a0148b00007000060004500006000450000600045000060004500006000500008c0002000040017440170a016ca016aa0168a0148b000070000600045000060004500006,
  0x16ca0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0102a00006000400006000040,
  0x250088c000450088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500089400855016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c000250088c00854104290088c00855,
  0xa0a0000700006000900000600051000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700002000c8c0188c0088c0002000c8c0188c0088c,
  0x16840102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006002900000200006016840102a0000700006016840102a00c0a0000700006016840102a,
  0x18cc008cc00890016840102a000070000600025000cc000b4008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006900000200006016840122a0102a0000700006,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004900002000ccc018cc008cc0002000ccc018cc008cc00025008cc10423001120000700006008cc00855016ca0002000ccc,
  0x45000450004500045002b0016840102a00a0a000070000600045000450004500045000b0000060008000025000cc00040016840102a000070000600053000060005300006000530000600050000cc,
  0x8550104a1042800006000cc000250124a1242800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004b0016840102a00a0a000070000600045000b40085500006,
  0x16840102a0000700006000b4008550104a1042800006000cc000b4008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006b0000b4,
  0xc6a0e6080c6080000600ccc008cc000010000600cd5008950085500e6a00c6a0e6080c6080000600ccc008cc00025008cc10423001120000700006008cc00855016ca0002001ccc00ccc008cc008b0,
  0xa00000600ccc008cc00006000a00000600ccc008cc00006018540085500c6a0c60800006008cc000060002500e6a0e60800006008cc000060002001ccc00ccc008cc0000600ab0018540085500e6a,
  0x25000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700004000040000400107400075008550124a0104a124281042800006000a0,
  0x6016840102a00a0a0000700006002900000200006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006000900000600051000ac01684000070000600025000ac,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004900000200006016840122a0102a0000700006016840102a0000700006016840102a0000700006016840102a00c0a00007,
  0x4cc010cc000cc006900002000ccc018cc008cc0002000ccc018cc008cc00025008cc10423001120000700006008cc00855016ca0002000ccc018cc008cc0089000025000cc000b40085500006,
  0x4500045000b00000600080016840102a000070000600025000cc00040016840102a000070000600053000060005300006000530000600050000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc004b0016840102a00a0a000070000600045000b4008550000600045000450004500045002b0016840102a00a0a00007000060004500045,
  0x1042800006000cc000250124a1242800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006b0000b4008550104a1042800006000cc000b4008550000600000004cc,
  0x600cd5008950085500e6a00c6a0e6080c6080000600ccc008cc00025008cc10423001120000700006008cc00855016ca0002001ccc00ccc008cc008b0016840102a0000700006000b4008550104a,
  0xccc008cc00006018540085500c6a0c60800006008cc000060002500e6a0e60800006008cc000060002001ccc00ccc008cc0000600ab0018540085500e6a00c6a0e6080c6080000600ccc008cc00001,
  0x2000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c00040000600004000040000400107400075008550124a0104a124281042800006000a0000a00000600ccc008cc00006000a000006,
  0xc8c0188c0088c0002001c8c00c8c0188c0088c00a500089400855016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c000250088c016840148b00c8b1042900007000060088c00855016ca,
  0x188c0088c0002000c8c0188c0088c000250088c00040017440170a016ca014cb016aa0168a0148b0102a0000700006016840102a0000700006000250000600025000060002500006000500088c00020,
  0x16840102a00c0a0000700006016840102a00a0a000070000600090000060005100025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700002000c8c,
  0x200006016840122a0102a0000700006016840102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006002900000200006016840102a0000700006,
  0x700006008cc00855016ca0002000ccc018cc008cc00890016840102a000070000600025000cc00074008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00690,
  0x60005300006000530000600050000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004900002000ccc018cc008cc0002000ccc018cc008cc00025008cc1042300112,
  0xa0a00007000060004500074008550000600045000450004500045002b0016840102a00a0a000070000600045000450004500045000b0000060008000025000cc00040016840102a000070000600053,
  0x14cc004cc010cc000cc006b000074008550104a1042800006000cc000250124a1242800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004b0016840102a,
  0x855016ca0002001ccc00ccc008cc008b0016840102a000070000600074008550104a1042800006000cc00074008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x8cc0000600ab0018540085500e6a00c6a0e6080c6080000600ccc008cc000010000600cd5000ac008950085500e6a00c6a0e6080c6080000600ccc008cc00025008cc10423001120000700006008cc,
  0x124a0104a124281042800006000a0000a00000600ccc008cc00006000a00000600ccc008cc00006018540085500c6a0c60800006008cc000060002500e6a0e60800006008cc000060002001ccc00ccc,
  0x600090000060005100025000ac00074008550000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700004000040000400007400855,
  0x700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006002900000200006016840102a0000700006016840102a00c0a0000700006016840102a00a0a00007,
  0x2000ccc018cc008cc0089000025000cc00074008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006900000200006016840122a0102a0000700006016840102a,
  0x50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004900002000ccc018cc008cc0002000ccc018cc008cc00025008cc10423001120000700006008cc00855016ca,
  0x4500045002b0016840102a00a0a000070000600045000450004500045000b00000600080016840102a000070000600025000cc00040016840102a0000700006000530000600053000060005300006,
  0x1042800006000cc000250124a1242800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004b0016840102a00a0a0000700006000450007400855000060004500045,
  0xccc008cc008b000074008550104a1042800006000cc00074008550000600000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006b0016840102a000070000600074008550104a,
  0x85500e6a00c6a0e6080c6080000600ccc008cc001000000600cd5000ac008950085500e6a00c6a0e6080c6080000600ccc008cc00025008cc10423001120000700006008cc00855016ca0002001ccc,
  0x6000a0000a00000600ccc008cc00006000a00000600ccc008cc00006018540085500c6a0c60800006008cc000060002500e6a0e60800006008cc000060002001ccc00ccc008cc0000600ab001854,
  0xe2a0e2080000600060000600006001854008550126a0106a00e6a00c6a0e6080c6080000600020000200004000060000740085500006000ac00040000400004000074008550124a0104a1242810428,
  0x2000c6c0186c0086c00a500087400855016ca016aa0086c0002000c6c0186c0086c0002000c6c0186c0086c0002000c6c0186c0086c000250086c016aa0002000c6c0186c0086c008500122a0102a,
  0x2000c6c0186c0086c0002000c6c0186c0086c0002000c6c0186c0086c00020000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004300086c,
  0x6000450000600050000ac00000004ac010ac000ac00430000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470,
  0x600050000ac017440170a016ca016aa0168a000070000600000004ac010ac000ac00000014ac004ac010ac000ac0063000040017440170a016ca016aa0168a0102a0000700006000450000600045,
  0x40017440170a016ca016aa0168a0102a0000700006000450000600045000060004500006000500008c0002000040017440170a016ca016aa0168a0102a00007000060004500006000450000600045,
  0x20000200002000020000200004000060
]
private def s3 : State := State.mk 4 261336857795280759289770091730044901675258 11233416367917670886413493578139392423276293 3278927108590178087923 12635148 48320785846 58902408630 2379629985508532166706 18295873486192653 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 1), (0, 10, 4), (0, 11, 5)]
private def w3 : List Nat := [
  0x46c0106c0006c00430001510000600071000060007100c2a0c208000060003100a2a0a20800006000310082a0820800006000310084c00006001710084c00006001710084c00006001710084c00006,
  0x60188c0088c016840011200007000060088c0000100006016ea0122a000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000146c,
  0x188c0088c01074000750170a016ea016ca016aa0168a0011200007000060088c000250122a000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5000025016ea0088c00001,
  0x16840011200007000060188c0088c000250085500006016ea0188c0088c016ea0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c000000146c0006c000250006c000400000100006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00470016ea0088c000250188c0088c,
  0xc8c0188c0088c0002001c8c00c8c0188c0088c00a5000060008540170a016ea016ca016aa0168a000070000600000014ac000ac00025000ac01684001120000700006000ac0000600000004ac010ac,
  0x16aa0168a0148a000070000600090000060002000040000250188c0088c000250188c0088c00040008540170a016ea016ca016aa0168a000070000600045000060004500006000500188c0088c00020,
  0x16ca016aa0168a0148a00e0a0000700006000000200c0174b016ea016aa0168a0148a00c0a0000700006000000200c0174b016ea016ca0168a0148a00a0a0000700006000000200c0174b016ea016ca,
  0x8550182c008350174b0170a016ea016aa0168a0148a00c0a000070000600160000060184c008550182c008350174b0170a016ea016ca0168a0148a00a0a000070000600290000000200c0174b016ea,
  0x184c008550182c008350174b0170a016ea016ca016aa0168a0148a000070000600160000060184c008550182c008350174b0170a016ea016ca016aa0168a0148a00e0a000070000600160000060184c,
  0x124a0104a000060006c000250124a0104a000060006c000250124a0104a000060006c0049000120000060184c008550182c008350174b0170a016ea016ca016aa0168a0148a00007000060016000006,
  0x86c000250085500006016ea0168a0186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00890000010104a000060006c000250124a000060006c00025,
  0x146c0046c0106c0006c004300126a0106a00e6a0e60800006001400014000006001400000600140000060168400007000060084c0082c016ea0000600080000250186c0086c00025000060168a0186c,
  0x188c0088c0002001c8c00c8c0188c0088c0085000025018540085500006016ea016ca016aa0168a0000700006000250002500025000500006c000250006c000250006c000000046c0106c0006c00000,
  0xa50008540170a016ea016ca016aa0168a0106a000070000600025000250002500025000500006c00040000250002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002000c8c,
  0x122a0102a0000600060000600006000060000600002000040000250002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c,
  0x25016ea016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c0002500006016ca0088c0002000c8c0188c0088c008500006c000000046c0106c0006c000000146c0046c0106c0006c00430,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000006000510002000c8c0188c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a50,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000040008540170a016ea016ca016aa0168a0148b0102a00007000060002500006000250000600050000ac00025000ac00025,
  0x2500006000250000600050000ac0010000006000ac008950006c008550082c0015200006016ea016ca016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac,
  0x8500002000c8c0188c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a50001510006c000400004000040000250124a0104a1242810428000060006000040001730000700006,
  0x102a0000700006000450000600040000400002500006000250000600050016ea016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c0002500006016ca0088c016ca0002000c8c0188c0088c,
  0x7100a2a0a20800006000310082a0820800006000310174a0084c0082c000060002000020000200002000020000200014000140000060014000006017440170a016ea014ea016ca014ca016aa0168a,
  0x5000854016ea016ca0086c00854016ea016ca000060086c000060186c0086c000010122a0102a000060e6090e2090186c0086c00855016ca0002001c6c00c6c0186c0086c00850000060007100006,
  0x854014ea014ca000060088c0082c000060005300006014840000700006001510000600002000060082c000060188c0088c00006000450188c0088c000060002001c8c00c8c0188c0088c0000600a50,
  0x14ea000060088c0082c00006000530000600151000060000100006008550082c010ca000060188c0088c00006000450188c0088c000060002001c8c00c8c0188c0088c0000600a50000400014000006,
  0xc6080000600060000250126a0106a000060e6090e2090085500c6a0c608000060004001744016ea016ca016aa014ab0168a0148b0000700006016840000700006000400014000006001400000600854,
  0xe2a0e208000060003100c2a0c208000060003100a2a0a20800006000310082a0820800006000310174a000060084c0082c000060016000018000200002000060008540126a0106a00e6a00c6a0e608,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700086c017040150b016aa0168a00007000060086c0002000c6c0186c0086c0002000c6c0186c0086c00850,
  0x7000060017000006000500000600051000250086c0002000c6c0186c0086c0002000c6c0186c0086c00a5000060000250008c001400000600025000060008c000060002500006001510008c00025,
  0x168a0148b00a0a000070000600370017440172a0170a016aa0168a0148b00c0a00a0a0000700006017440172a0170a016aa0168a0148b00a0a0000700006017440172a0170a016aa0168a0148b00a0a,
  0x168a0148b00c0a00007000060017000006001600002500cac0097000025004ac00025004ac00025004ac00570017440168a0148b00c0a00a0a0000700006017440168a0148b00a0a000070000601744,
  0x601744016aa0168a0148b00c0a000070000600370017440172a0170a016aa0168a0148b00e0a00c0a0000700006017440172a0170a016aa0168a0148b00c0a0000700006017440172a0170a016aa,
  0xcac0097000025004ac00025004ac00025004ac00025004ac0057001744016aa0168a0148b00e0a00c0a000070000601744016aa0168a0148b00c0a000070000601744016aa0168a0148b00c0a00007,
  0x250086c0002000c6c0186c0086c0002000c6c0186c0086c008500102a000060004000040000250124a0104a0000600040017440172a0170a016aa0168a0148b0000700006001600002500cac00025,
  0x8c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700086c017240152b0170a016aa0168a00007000060086c0002000c6c0186c0086c,
  0xa0a0000700006014840000700006002900148400007000060148400c0a00007000060148400a0a0000700006014840000700006000900000600151000060005100006000510008c000250008c00025,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00490014840000700006014840102a00007000060148400007000060148400c0a000070000601484,
  0x6008ac0002500e6a0e60800006008ac0089000025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025,
  0x10428000060005100006000510000600140000060014000006001400000600025000060008c0082c00006000800000100006008ac0000100e6a0e60800006008ac0000100006008ac0000100e6a0e608,
  0x40008540182c008350124a0104a10428000060004000040008540182c008350124a0104a104280000600040008540182c008350124a0104a104280000600874008550124a0000600001008550104a,
  0x14ac000ac00874008550000600000004ac010ac000ac00000014ac004ac010ac000ac0063000000014ac000ac00025000ac00000004ac010ac000ac004300015100006000710008c0004000040,
  0xa50000600006000060000600002500e6a0e6080000600140000060014000006001400000600025000060082c000060002500006000250000600020017440172a016aa0168a0148b0102a0000700006,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004700000600051000250086c0002000c6c0186c0086c000250086c0002000c6c0186c0086c0002000c6c0186c0086c,
  0x148b0102a000070000600045000060004500006000450000600050000ac00025000ac00000004ac010ac000ac00430000250008c000250008c000000048c0108c0008c000000048c0108c0008c00000,
  0x102a000070000600045000060004500006000450000600050000ac01684000070000600025000ac00000004ac010ac000ac00000014ac004ac010ac000ac0063000040017440172a0170a016aa0168a,
  0x8550124a0104a10428000060006000040017440172a0170a016aa0168a0148b0102a0000700006000450000600045000060004500006000500008c0002000040017440172a0170a016aa0168a0148b,
  0x510006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300000600051000060005100006000510122a0102a00006000400004000040000400000100006,
  0xcc004700000600151000060002000cac018ac008ac00152000520000600a500002000c8c0188c0088c00850017440172a0170a016aa014ab0168a0148b00007000060168400007000060005000006,
  0x67000065000cc018340083500e6a00c6a0e6080c6080000600000014cc004cc010cc000cc00e6a0e6080000600000014cc004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc,
  0xc6a0e6080c6080000600000014cc004cc010cc000cc00e6a0e6080000600000014cc004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x104a1042800006000510005000006000710006c00854008550104a1042800006000400004000140000060000100006008ac0006c0082c000060006000065000cc014840000700006018340083500e6a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470000010000600855,
  0x122a0102a0000700006016840122a0102a0000700006000600085400006000ac00000014ac000ac0000100006000ac008550000600000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x700006016840122a0102a0000700006016840122a0102a00a0a000070000600090000060002000cac018ac008ac0000600025008ac0000600a500002000c8c0188c0088c000250088c0085001684,
  0x18cc008cc008900000200006016840122a0102a0000700006016840122a0102a0000700006016840122a0102a0000700006016840122a0102a00a0a0000700006002900000200006016840122a0102a,
  0x4cc010cc000cc00000014cc004cc010cc000cc006900002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc00a900002000ccc018cc008cc00025008cc00025008cc0002000ccc,
  0x670016840122a0102a000070000600025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0047000894008550000600000004cc010cc000cc00000014cc,
  0x600040000400008000060016840122a0102a000070000600894008550000600000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x106c0006c000000146c0046c0106c0006c0043000854008550104a104280000600051000060005100006000400085412429008550104a10428000060002000060000600000100e6a00c6a0e6080c608,
  0x148c0048c0108c0008c00670000000148c0008c000450008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700006c000000146c0006c000000146c0046c,
  0x8550104a1042800006000200006000854000060008c000000148c0008c00001000060008c0085500006000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x124a0104a1242810428000060006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300000600040008540124a0104a124281042800006000400085412429,
  0x1242810428000060008c017040150b016aa0168a0122a0000700006008550124a12428000060008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700006c00854,
  0x104a1242810428000060008c00002000060008c0085500006000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670008540124a0104a,
  0xe2a0e20800006000000046c0106c0006c0122a0102a00006000000046c0106c0006c000000146c0046c0106c0006c0043000c2a0c208000060004000040000200006000854000060008c008540124a,
  0x16aa0168a0122a00e2a0e2080011200007000060188c0088c000250122a0102a000060188c0088c0002000c8c0188c0088c000450088c016aa0002000c8c0188c0088c008500006c000250006c0122a,
  0x52000070000600050000060005100006000510000600051000060005100006001400000600025000060006c00006000250000600025000060015100e2a0e2080000600031016aa0088c017040150b,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060002000cac018ac008ac00152000520000600a5001684,
  0x14ec004ec010ec000ec00490016840122a0102a0080a00007000060089400855000060002500025000250002500290016840122a0102a0080a00007000060002500025000250002500090000cc00025,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000,
  0x600cec008ec000060000100006008ec0000600a90000010000600cec008ec00025008ec000010000600cec008ec00025008ec00890016840122a0102a000070000600894008550000600000014ec,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000080000800000600cec008ec000060000100006008ec0000600080,
  0x7000060089400855000060002500025000250002500290016840122a0102a0080a00007000060002500025000250002500090000cc01684000070000600025000cc00000014cc004cc010cc000cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec0069000894008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840122a0102a0080a,
  0x100006008ec0000600a90000010000600cec008ec00025008ec000010000600cec008ec00025008ec00890016840122a0102a000070000600025000ec00000014ec004ec010ec000ec00000014ec,
  0x12428104280000600894008550104a1042800006000510000600894008550104a1042800006000400006000080000800000600cec008ec000060000100006008ec00006000800000600cec008ec00006,
  0x600040008540182c008350124a0104a124281042800006008540182c008350124a0104a12428104280000600894008550104a104280000600051000060005100006008540182c008350124a0104a,
  0x124a0104a12428104280000600040008540182c008350124a0104a124281042800006008540182c008350124a0104a12428104280000600894008550104a10428000060005100006000510000600051,
  0x10ac000ac00470000250122a00e2a0e208000060188c0088c000250122a0102a000060188c0088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00a500004000040008540182c00835,
  0x172a0170a016aa0168a0000700006000450000600045000060004500006000450000600050000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0xac01744016aa0168a000070000600045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700004001744,
  0x2000c8c0188c0088c000450088c016aa0002000c8c0188c0088c008500006c000400006000040017440172a0170a016aa0168a0000700006000450000600045000060004500006000450000600050,
  0x4ac010ac000ac0047000151000060002500e2a0e2080000600031016aa0088c017040150b016aa0168a0122a00e2a0e2080011200007000060188c0088c000250122a0102a000060188c0088c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x6001400000600025000060082c00006000250000600025000060006001744016aa0168a0122a0102a000070000600000014ac000ac00894008550000600000004ac010ac000ac00000004ac010ac,
  0x45000060004500006000450000600050000250122a00e2a0e208000060188c0088c000250122a0102a000060188c0088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00a5000140,
  0x106c0006c000000046c0106c0006c000000146c0046c0106c0006c004700122a0102a00e2a00c2a0e2080c2080000600020000200004000040017440172a0170a016aa0168a00007000060004500006,
  0x600025000060006c000060002500006000250000600151016aa0168a0088c0002000c8c0188c0088c0002000c8c0188c0088c000250088c016aa0085000006000510006c000250006c000000046c,
  0x122a0102a00007000060002500006000250000600050000ac00000004ac010ac000ac00000014ac004ac010ac000ac004300002000c8c0188c0088c0002000c8c0188c0088c000250088c00a5000140,
  0x250000600050000ac017440172a0170a016aa0168a000070000600000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0063000040017440172a0170a016aa0168a,
  0x188c0088c0002000c8c0188c0088c000250088c0168a008500006c00040000250124a0104a124281042800006000400002000040017440172a0170a016aa0168a0122a0102a00007000060002500006,
  0x40017440172a0170a016aa0168a0122a0102a000070000600025000060002500006000500002000c8c0188c0088c0002000c8c0188c0088c000250088c00a5000025016aa0168a0088c0002000c8c,
  0x160000200006000040
]
private def s4 : State := State.mk 4 19347536633520259789246714 11157179825447422821438968627792932935610117 2379648281382022493171 12635148 3510 58902408630 2379629985508532166706 18295873486192641 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 1), (0, 10, 4), (0, 11, 5)]
private def w4 : List Nat := [
  0x168a0000700006017440172a0170a0168a0000700006001700174a000060084c0082c00006000180084c00006001710084c0000600171001710184c0084c0182c0082c00e0a00c0a00a0a0080a00006,
  0x46c0106c000000046c0106c000000046c0106c00570017440168a0000700006017440168a0000700006017440168a000070000600370017440172a0170a0168a0000700006017440172a0170a,
  0x122a00e2a00c2a00a2a0e2080c2080a20800006018ac008ac0168a008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0043000970,
  0xe2a00c2a00a2a0082a0e2080c2080a20808208001320000700006018ac008ac017040150b0168a001120000700006008ac000250122a00e2a00a2a0082a0e2080a2080820800006018ac008ac00025,
  0x820800006018ac008ac000250122a00e2a00c2a0082a0e2080c2080820800006018ac008ac000250168a00c6c0122a00e2a00c2a00a2a0e2080c2080a20800006018ac008ac00a50017040150b0168a,
  0x82a082080000600031000010000600c6c00e2a00c2a00a2a0082a0e2080c2080a2080820800006018ac008ac017040150b0168a001120000700006008ac000250122a00e2a00a2a0082a0e2080a208,
  0xe2080c2080a2080000600020000250122a00e2a00c2a0e2080c20800006000200004000025000060002500006000250000600025000060005000c2a0c208000060003100c6c00a2a0a2080000600031,
  0xc6080a60800006018cc008cc0168a00850000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700008c000400002000020000250168a00c6c0122a00e2a00c2a00a2a,
  0xa60808608001320000700006018cc008cc017040150b0168a001120000700006018cc008cc000250126a00e6a00a6a0086a0e6080a6080860800006018cc008cc000250126a00e6a00c6a00a6a0e608,
  0xe6a00c6a0086a0e6080c6080860800006018cc008cc000250168a01c6c0126a00e6a00c6a00a6a0e6080c6080a60800006018cc008cc00a50017040150b0168a00e6a00c6a00a6a0086a0e6080c608,
  0xe6a00c6a00a6a0086a0e6080c6080a6080860800006018cc008cc017040150b0168a001120000700006018cc008cc000250126a00e6a00a6a0086a0e6080a6080860800006018cc008cc000250126a,
  0x10ec000ec0126a00e6a00c6a0086a0e6080c608086080000600000004ec010ec000ec01c6c0126a00e6a00c6a00a6a0e6080c6080a6080000600000014ec004ec010ec000ec00670000010000601c6c,
  0x27000070017040168a000070000600001000ec01c6c00e6a00c6a00a6a0086a0e6080c6080a608086080000600000004ec010ec000ec0126a00e6a00a6a0086a0e6080a608086080000600000004ec,
  0x126a00e6a00c6a0086a0e6080c6080860800006000250000601c6c0126a00e6a00c6a00a6a0e6080c6080a6080000600060017040168a00007000060007300006000730000600073000060007300006,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700004000060017040150b0168a0000700006000250126a00e6a00a6a0086a0e6080a608086080000600025,
  0x700006018cc008cc000250126a00e6a00a6a0086a0e6080a6080860800006018cc008cc000250126a00e6a00c6a00a6a0e6080c6080a60800006018cc008cc0168a00850000ac00000004ac010ac,
  0x8cc000250126a00e6a00c6a0086a0e6080c6080860800006018cc008cc000250168a01c6c0126a00e6a00c6a00a6a0e6080c6080a60800006018cc008cc00a50000730000700006018cc008cc00033,
  0x60027000070000010000601c6c00e6a00c6a00a6a0086a0e6080c6080a6080860800006018cc008cc000330000700006018cc008cc000250126a00e6a00a6a0086a0e6080a6080860800006018cc,
  0x250126a00e6a00c6a0086a0e6080c6080860800006000250000601c6c0126a00e6a00c6a00a6a0e6080c6080a6080000600060017040168a000070000600073000060007300006000730000600073,
  0xa500148400007000060004500006000450000600050018cc008cc008500148a0082c00006001510004000060017040150b0168a0000700006000250126a00e6a00a6a0086a0e6080a6080860800006,
  0xe2a00c2a00a2a0e2080c2080a20800006018ec008ec00006000010122a0102a00e2a00a2a0e2080a20800006018ec008ec00006000010122a0102a00e2a00c2a0e2080c20800006018ec008ec00006,
  0x8cc00045018cc008cc000400148400007000060004500006000450000600050018cc008cc00a50000730000700006018cc008cc00045018cc008cc00040014840000700006000010000600c6c0122a,
  0xa50000730000700006018cc008cc00045018cc008cc00045018cc008cc0168a008500082c00006001510082c00006001510000600040017440168a0148a000070000600045018cc008cc00045018cc,
  0x82c0000600140000060002500006000ac0008c0082c000060004001744014ea014ca014aa0168a000070000600025018cc008cc00045018cc008cc014ca00045018cc008cc014aa00045018cc008cc,
  0x160001600000600160001600000600018001710084c000060016000160000060016000160000200006000140000060002500006000ac0008c
]
private def s5 : State := State.mk 4 19347536633520259789246714 11157179825447422821438968627792932935610117 2363507380317526635507 12635148 3510 58902408630 2363489084444036366386 18295873486192641 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 4), (0, 10, 1), (0, 11, 5)]
private def w5 : List Nat := [
  0x184c0084c01c0c00c0c0180c0080c00e0a00c0a00a0a0080a00006
]
private def s6 : State := State.mk 4 631564073005261817209328221532876473127162 11211624921037775332478620225137296046862085 3248955373828433720307 12635148 42952371638 58902408630 2363507098842545782819 4503599627436060 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 0), (0, 10, 1), (0, 11, 5)]
private def w6 : List Nat := [
  0x144a0005200a500005000c2a0c20800006000310006c000000046c0106c0006c000000146c0046c0106c0006c00430000060005100a2a0a20800006000310082a0820800006000310084c0000600171,
  0x14cc000cc0000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006018ac008ac0144a000520002000cac018ac008ac,
  0xcc0000100006000cc0004500000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000,
  0x2000cac018ac008ac0144a0005200a5000040000400002500006000250124a00006000250124a0000600250018ac008ac0002500006018ac008ac0144a000520006000000014cc000cc00000014cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00470018ac008ac0002000cac018ac008ac00a5000040000400002500006000250124a0000600250018ac008ac0002500006018ac008ac0144a00052,
  0x10cc000cc00000014cc004cc010cc000cc0067000000014cc000cc016e4016ca016aa0168a0000700006000cc016e4016ca016aa0168a00007000060005200006000cc00000004cc010cc000cc00000,
  0x16ca016aa0168a00007000060005200006000cc000e0000e000025008ac000060004500006000250146a0126a0000600006000f100000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x4700088c0002000c8c0188c0088c00a500142a0122a000060004000040000400002500006000250000600250018ac008ac0006000000014cc000cc016e4016ca016aa0168a0000700006000cc016e4,
  0x16aa0168a00007000060142a00052000ac016c4016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0xe608000060108a000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016c4,
  0x16c4016aa0168a00007000060142a00052000ac016c4016aa0168a00007000060122a00052000ac00100001000010000100000060000100006000ac0006c016ea016ca0000600045000060002500e6a,
  0x7000060088c016c4016aa0168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c00020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac,
  0x14ca014aa000060174b016ea016ca016aa0168a00007000060188c0088c000520007402c0c0200c0168a00052000060088c0006c04c2c0130a012ea012ca012aa0000600006016ea016ca016aa0168a,
  0x172b016ea016ca016aa0168a00007000060188c0088c00052016c4016aa0168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c0004000000008950088c0540c0150a014ea,
  0x400007402c2c0202c0168a00052000060088c0006c0540c0150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c00000008950088c04c2c0130a012ea012ca012aa00006,
  0xa0a0080a0000700006000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00430018ac008ac0144a0000600a50002500005000006000510000600020000000146c0006c,
  0xec00000014ec004ec000ec0069000000014ec000ec00025000ec00000014ec004ec000ec00080004ec000ec00000014ec004ec000ec0049000045000060004500006000450000600290016ea016ca,
  0x8ac0506c0084c0142b00006008ec0000600080008ec00006000c0008ec000800000600cec008ec0089000000014ec000ec0007300006000ec0000600025000ec00000014ec004ec000ec00080004ec,
  0x8ac0124a000060002000000014cc000cc00000014cc000cc000800012000006008ec000060010000006008ec00006000c000006008ec00006000800000600cec008ec0000600a90016840128b00006,
  0x4b0000450000600045000060004500006000b0016ea016ca00a0a0080a0000700006000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00430018ac,
  0x14ec000ec00025000ec00000014ec004ec000ec00080004ec000ec00000014ec004ec000ec006b000000014ec000ec00025000ec00000014ec004ec000ec00080004ec000ec00000014ec004ec000ec,
  0x800000600cec008ec0000600ab0000a0008ec00006016a4014ab0128a00006008ac0488c0084c0122b00006008ec00006000c0008ec000800000600cec008ec008b00007300006000ec0000600000,
  0x18ac008ac00052002500124a00006000400002000cac018ac008ac0144a0005200006000400002000000014cc000cc000a00014000006008ec000060010000006008ec00006000c000006008ec00006,
  0x52000500188c0088c0002000c8c0188c0088c00a500006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a0000600040000400002000cac,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a0000600040000400004000020000000146c0006c000000146c0006c000000146c0006c00040000400004500006,
  0xa20800006000310006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a0820800006000310084c00006000200002000020000200002000020000000146c,
  0x8cc0144a0124a0000600a500004000025018cc008cc0124a0000600025018cc008cc0144a0000600045018cc008cc0144a0124a0000600a500025000050000060005100c2a0c208000060003100a2a,
  0x6000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006000510004000025018cc008cc0124a0000600025018cc008cc0144a000060002000ccc018cc,
  0x10cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00160000060170a016ca0168a00a0a0000700006018ec008ec0005200006000cc0012000006000060170a016ca0168a00a0a00007,
  0x160000060006c0170a016ca0168a00a0a0000700006000cc0004000025018ec008ec0000600045018ec008ec0144a0000600a5000000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x8cc0144a0124a0000600a500025000040000400002000ccc018cc008cc0144a00052000060006000000014cc000cc00160000060170a016ca0168a00a0a0000700006018ec008ec0005200006000cc,
  0x10ec000ec00000014ec004ec010ec000ec00470018cc008cc000060002000ccc018cc008cc0144a0000600a500004000025018cc008cc0124a0000600025018cc008cc0144a000060002000ccc018cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00140000060170a016ca016aa0168a0000700006000ec0000100006000ec00000004ec,
  0x14cc004cc010cc000cc00470018ac008ac0002000cac018ac008ac00a5000040000400006000000014ec000ec00140000060170a016ca016aa0168a0000700006000ec0000100006000ec00025,
  0x14cc000cc000e000006000060170a016ca016aa0168a0000700006000cc000e0000060170a016ca016aa0168a00007000060005200006000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x6000cc000e0000e0000e00004500006000250146a0126a0000600006000f100000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670,
  0x14cc004cc010cc000cc00470018ac008ac0006000000014cc000cc000e000006000060006c0170a016ca016aa0168a0000700006000cc000e0000060006c0170a016ca016aa0168a000070000600052,
  0x16ca016aa0168a0000700006000cc0000100006008ac04c2c0130a012ea012ca012aa00006000060170a016ca016aa0168a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc008b4008ac0007504c2c0150b0130a012ea012ca012aa000060172b0170a,
  0x12aa000060006c0172b0170a016ca016aa0168a0000700006000cc0010000006000cc008ac04c2c0130a012ea012ca012aa00006000060170a016ca016aa0168a0000700006000cc0004500000004cc,
  0x88c00a500122a000060003100e2a0e208000060004000040000400002000c8c0188c0088c00a500144a0124a0000600040000400006000000014cc000cc008b4008ac0007504c2c0130a012ea012ca,
  0x16c4016aa0168a000070000600052000ac016c4016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c,
  0x250000600052000060144a00052000500000600051000060005100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0x60004000025000060124a124280005200006000250000600052000060144a00052000500000600040001000010000100000060002500006000ac0006c00006000250146a000060108a0000600111,
  0x88c0006000000014ac000ac016c4016aa0168a000070000600052000ac016c4016aa0168a00007000060122a00052000ac0004000040000250144a0124a124280000600040000250144a0124a12428,
  0xac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a000060004000040000250002500025000500088c0002000c8c0188c0088c0002000c8c0188c,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016c4016aa0168a00007000060142a00052000ac016c4016aa0168a000070000600052000ac00000004ac010ac,
  0x100000060002500006000ac0006c00006000250126a000060108a0000600111000250000600052000060144a1442800052000500000600051000060005100000004ac010ac000ac00000004ac010ac,
  0xac0004000040000250144a0124a144280000600040000250144a0124a14428000060004000025000060124a0005200006000250000600052000060144a14428000520005000006000400010000100,
  0x144a144280005200025000060144a1442800052000500088c0002000c8c0188c0088c0006000000014ac000ac016c4016aa0168a00007000060142a00052000ac016c4016aa0168a000070000600052,
  0x4ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00006000400002000c8c0188c0088c000400002500025000060144a14428000520002500006,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016c4016aa0168a00007000060142a00052000ac016c4016aa0168a00007000060122a00052000ac00000004ac010ac000ac,
  0x6000ac0006c000060002500e6a0e608000060108a0000600111000250000600052000060144a1442800052000500000600051000060005100000004ac010ac000ac00000004ac010ac000ac00000,
  0x14428124280000600040000250144a0124a1442812428000060004000025000060124a124280005200006000250000600052000060144a14428000520005000006000400010000100001000000600025,
  0xac00000004ac010ac000ac004700088c0006000000014ac000ac016c4016aa0168a00007000060142a00052000ac016c4016aa0168a00007000060122a00052000ac0004000040000250144a0124a,
  0x14ac000ac00025000060170a016ca016aa0168a00007000060142a00052000ac00025000060170a016ca016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac,
  0x168a00007000060122a00052000ac000e0000e0000e000025000060004500006000f100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x20000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000060006c0170a016ca016aa0168a00007000060142a00052000ac00025000060006c0170a016ca016aa,
  0x60122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00e2a0e20800006,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007,
  0x250124a1242800006000250124a1242800006000250124a12428000060025000025000060144a144280005200025000060144a144280005200025000060144a14428000520005000000004ac010ac,
  0x14ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a00052000ac0004000040000a0000a0000250000600025000060002500006000010000600006000b100006,
  0x88c00052016a40168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c0002000020000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00060,
  0xac00000004ac010ac000ac00470016ca016aa0168a00007000060088c0004000045000060168a0000600045000060168a0144a00006000450144a0000600050016ca016aa0168a00007000060188c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0005300006000ac00045000060170a000ac0170a00000004ac010ac000ac00000004ac010ac,
  0x60013300006016aa012aa000060016004ccc0240c0168a00052000060168a0128a00006001310000600133000060168a00006000510000600045000060170a000ac0170a00000004ac010ac000ac,
  0x16ca016aa0168a00007000060188c0088c000520006000000014ac000ac0005300006000ac0004000040001200012000120000060012000006017240170a0130a012ea016ca012ca016aa0168a00132,
  0x124a00006000450124a0000600250016ca016aa0168a00007000060188c0088c00052016a40168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c0004000045000060174b,
  0x10ac000ac00000004ac010ac000ac00470016ca016aa0168a00007000060088c00045000060172b016ca016aa0168a00007000060188c0088c000520004000045000060168a0000600045000060168a,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0005300006000ac00045000060170a000ac0170a00000004ac010ac000ac00000004ac,
  0x6016aa014aa0000600160054cc0242c0168a00052000060168a0148a00006001510000600153000060168a0000600051000060005300006000ac00045000060170a000ac0170a00000004ac010ac,
  0xe2a0e2080000600020000000146c0006c000400006000000014ac000ac000400004000140001400000600140000060014000006017440170a0150a014ea016ca014ca016aa0168a001520000600153,
  0x6c000000146c0046c0106c0006c004300082a0820800006000310084c0000600020000200002000020000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a,
  0x188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000060011100c2a0c208000060003100006001110011100a2a0a20800006000310006c000000046c0106c0006c000000046c0106c,
  0x250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500006c0000600040000250188c0088c000450188c0088c000400004500025000060144a0005200025000060144a0005200050,
  0xac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000e2a0e20800006001000010000040000250188c0088c000250188c0088c,
  0x14ac004ac010ac000ac0067000000014ac000ac016c4016aa0168a0108a000070000600052000ac016c4016aa0168a0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac,
  0x16c4016aa0168a0108a000070000600052000ac016c4016aa0168a0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c00a500142a0122a0000600040000250122a000060188c0088c000250142a000060188c0088c0002000c8c0188c0088c0006000000014ac000ac,
  0x108a00007000060142a00052000ac016c4016aa0168a0108a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470,
  0x60122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016c4016aa0168a,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0006000000014ac000ac016c4016aa0168a0108a00007000060142a00052000ac016c4016aa0168a0108a00007,
  0x14ac000ac000a0000060005200006016ca016aa0168a0108a00007000060142a00052000ac000a0000060005200006016ca016aa0168a0108a00007000060122a00052000ac00000004ac010ac000ac,
  0x16ca016aa0168a0108a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0x400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac000a00000600052000060006c016ca016aa0168a0108a00007000060142a00052000ac000a00000600052000060006c,
  0x40000250188c0088c000450188c0088c000450188c0088c000400004500045000060144a0005200045000060144a00052000500188c0088c0002000c8c0188c0088c00a50000060006c0000600020,
  0x100001000000600045000060006c0000600040000250188c0088c000450188c0088c000450188c0088c000450188c0088c0002000c8c0188c0088c00a5000006001110000600100001000010000006,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00e2a0e2080000600100001000010000006001000000600100,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a00052000ac00000004ac010ac,
  0xac016a40168a00007000060122a00052000ac0010000100001000000600100000060002500006000ac0006c0000600045000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x80a0000700006008ac00052002500006c0002000020000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060142a00052,
  0x16ca016aa0168a0000700006008ac000520004505c0c016ca016aa0168a000060172a016ca016aa0168a00a0a0000700006008ac00052000450000605c0c016ca016aa0168a000060172a016ca016aa,
  0x4cc010cc000cc00000004cc010cc000cc00470018ac008ac000a0018ac008ac0002000cac018ac008ac00a50016ca016aa0168a0000700006000450000605c0c016ca016aa0168a000060172a,
  0x45000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0005300006000cc00045000cc00000004cc010cc000cc,
  0x88c00052016a40168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c000400004000045000060174b00006018ac008ac000600000004ccc014cc000cc0005300006000cc,
  0x88c01724016ca016aa0168a00007000060188c0088c000520004000045000060168a0000600045000060172a0168a0124a00006000450172a0124a0000600250016ca016aa0168a00007000060188c,
  0x14ac004ac010ac000ac0067000000014ac000ac0005300006000ac0172a00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470016ca016aa0168a0000700006,
  0x52000060168a0148a00006001510000600153000060168a0000600051000060005300006000ac0172a00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x6000000014ac000ac000400004000140001400000600140000060014000006017440172a0150a014ea016ca014ca016aa0168a00152000060015300006016aa014aa0000600160054cc0242c0168a,
  0x6000310084c0000600020000200002000020000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a00e2a0e2080000600020000000146c0006c00040,
  0x88c00a50000060011100c2a0c208000060003100006001110011100a2a0a20800006000310006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a08208,
  0x188c0088c00a500006c0000600040000450188c0088c000250188c0088c000400004500025000060144a0005200025000060144a00052000500188c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x4700088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000e2a0e20800006001000010000040000250188c0088c000250188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c,
  0x14ac000ac016c4016aa0108a000070000600052000ac016c4016aa0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x52000ac016c4016aa0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0x2000c8c0188c0088c00a500142a0122a0000600040000250122a000060188c0088c000250142a000060188c0088c0002000c8c0188c0088c0006000000014ac000ac016c4016aa0108a0000700006,
  0x52000ac016c4016aa0108a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016c4016aa0108a00007000060142a,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0006000000014ac000ac016c4016aa0108a00007000060142a00052000ac016c4016aa0108a00007000060122a00052,
  0x14ac000ac000a0000060005200006016ca016aa0108a00007000060142a00052000ac000a0000060005200006016ca016aa0108a00007000060122a00052000ac00000004ac010ac000ac00000,
  0x60006c016ca016aa0108a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x20000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac000a00000600052000060006c016ca016aa0108a00007000060142a00052000ac000a000006000ac0152a00052,
  0x600040000450188c0088c000250188c0088c000450188c0088c000400004500045000060144a0005200045000060144a00052000500188c0088c0002000c8c0188c0088c00a50000060006c00006,
  0x10000100001000000600045000060006c0000600040000450188c0088c000250188c0088c000450188c0088c000450188c0088c0002000c8c0188c0088c00a50000060011100006001000010000100,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00e2a0e20800006001000010000100000060010000006,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a00052000ac00000004ac,
  0x52000ac016a40168a00007000060122a00052000ac0010000100001000000600100000060002500006000ac0006c0000600045000060011100000004ac010ac000ac00000004ac010ac000ac00000,
  0x520002000c8c0188c0088c0005200a500006c0002000020000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060142a,
  0x16ca016aa0168a00007000060088c000400004500006000450174a0144a00006000450174a0144a0000600050016ca016aa0168a00007000060188c0088c00052016a40168a00007000060188c0088c,
  0x16aa0168a00007000060188c0088c000520012000120000060012000006000740174a000060088c0006c04c2c0130a012ea012ca012aa000060016004cac0240c0168a00052000060128a0000600131,
  0x16aa0168a000060174a016ca016aa0168a00a0a0000700006008ac00052000450000605c2c016ca016aa0168a000060174a016ca016aa0080a0000700006008ac00052000500006c0004001744016ca,
  0x8ac000a0018ac008ac0002000cac018ac008ac00a50016ca016aa0168a0000700006000450000605c2c016ca016aa0168a000060174a016ca016aa0168a0000700006008ac000520004505c2c016ca,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00670000d4000cc0005300006000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470018ac,
  0x4300142a0122a0102a00e2a0e2080000600020000000146c0006c00040000400004500006018ac008ac00060000d4000cc0005300006000cc00045000cc00000004cc010cc000cc00000004cc010cc,
  0x20000200002000020000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c
]
private def s7 : State := State.mk 4 1676911504348644044126621822037813031358714 12256972352218937915990770708253518162079493 3248964378828665205747 12635148 42968886710 58902408630 2363507098842545782819 4503599627436060 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 0), (0, 10, 1), (0, 11, 5)]
private def w7 : List Nat := [
  0x88c00a5000c2a0c208000060003100a2a0a20800006000310006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a0820800006000310084c0000600171,
  0xac00025000060170a016aa0168a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x144a000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000060170a016aa0168a000070000600052,
  0x16aa0168a000070000600052000ac00025000060006c0170a016aa0168a000070000600052000ac00040000e0000e0000e0000250088c000060004500006000f100045000060144a000520004500006,
  0x168a000060172a0170a016aa0168a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0006000000014ac000ac00025000060006c0170a,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac017240170a016aa0168a000070000600052000ac000250130b0000605c0c0170a016aa,
  0xac017240170a016aa0168a000070000600052000ac001330130b0000605c0c0170a016aa0168a000060172a0170a016aa0168a0000700006000ac000400004500045000450025000000004ac010ac,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000025000060124a0005200025000060124a0005200025000060124a00052002500188c0088c0006000000014ac,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00045000060170a016aa0168a0000700006000cc0000100006000d50188c00895000060174b0170a016aa0168a0000700006,
  0x45000060170a016aa0168a0000700006000cc0000100006000d50188c00895000060006c0174b0170a016aa0168a0000700006000cc0002500000004cc010cc000cc00000004cc010cc000cc00000,
  0x60122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a0000600040000400006000000014cc000cc,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000060170a016aa0168a00007000060142a00052000ac00025000060170a016aa0168a00007,
  0x16aa0168a00007000060142a00052000ac00025000060006c0170a016aa0168a00007000060122a00052000ac000c0000c0000c0000250088c000060006500006000d100000004ac010ac000ac00000,
  0xc8c0188c0088c00a500122a000060003100e2a0e208000060003100c2a0c2080000600020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000060006c0170a,
  0x67000000014ac000ac016a40168a000070000600052000ac016a40168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c00020,
  0x124a124280000600250000250000600052000060144a00052000500000600051000060005100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x110c00490016a4010aa0168a0122a0080a0011200007000060002500025000010146a0000600290016a4010aa0168a0122a0080a0011200007000060002500025000010146a00006000900000600025,
  0x168a0108b00007000060010c00006000000150c0050c0110c0010c000000050c0110c00690000010010c016a4010ab0168a0108b00007000060010c00006000000150c0050c0110c0010c000000050c,
  0x6000d0c0090c00006000010146a00006000060006000d0c0090c0000600a9000001000060090c0006000d0c0090c0006000d0c0090c00025000060170a016aa0090c00890000010010c016a4010ab,
  0x25000060144a0124a124280005200006000400002500006000250124a124280000600250000060144a00052000500000600040000250144a0124a1242800006000400004000080000600090c00006,
  0x188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a000070000600052000ac016a40168a00007000060122a00052000ac00040000400004000025000060124a124280005200006,
  0x52000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a000060004000040000250002500025000500088c0002000c8c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a0000700006,
  0xac0004000040000a0000a000025000060002500006000010000600006000b100006000250124a00006000250124a000060025000025000060144a144280005200025000060144a144280005200050,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060142a00052000ac016a40168a000070000600052,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac017240170a016aa0168a00007000060142a00052000ac00140000ac008950172a0170a016aa0168a0000700006000ac00000004ac,
  0x14ac000ac017240170a016aa0168a00007000060142a00052000ac00140000ac008950172a0170a016aa0168a0000700006000ac0002500000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00006000400002000c8c0188c0088c0006000000,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a00052000ac00000,
  0x250000100e6a0e608000060009000006000250124a124280000600250000250000600052000060144a1442800052000500000600051000060005100000004ac010ac000ac00000004ac010ac000ac,
  0x50c0110c00490016a4010aa0168a0142a0122a0080a0011200007000060002500025000250000100e6a0e6080000600290016a4010aa0168a0142a0122a0080a0011200007000060002500025,
  0x50c0110c00690016a4010ab0168a0108b0122a00007000060010c00006016a4010ab0168a0108b0142a00007000060010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c,
  0x170a016aa0090c00890016a4010ab0168a0108b0122a00007000060010c00006016a4010ab0168a0108b0142a00007000060010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c,
  0x60006000d0c0090c000060000100e6a0e6080000600006000600090c000060006000d0c0090c0000600a900006000d0c0090c0006000d0c0090c00001000060090c0006000d0c0090c0002500006,
  0x52000500000600040000250144a0124a1442812428000060004000025000060124a124280005200006000250000600052000060144a144280005200050000060004000040000800006000d0c0090c,
  0x250144a0124a1442812428000060004000025000060124a12428000520000600025000060144a0124a14428124280005200006000400002500006000250124a124280000600250000060144a14428,
  0x10ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a00052000ac0004000040,
  0x14ac000ac00025000060170a016aa0168a00007000060142a00052000ac00025000060170a016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x144a144280005200025000060144a14428000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0x170a016aa0168a00007000060122a00052000ac00040000400002500006000250124a1242800006000250124a1242800006000250124a12428000060025000025000060144a14428000520002500006,
  0x2500006c000200002000020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000060006c0170a016aa0168a00007000060142a00052000ac00025000060006c,
  0x700006008ac000520004505c0c0170a016aa0168a000060172a016aa0168a00a0a0000700006008ac00052000450000605c0c0170a016aa0168a000060172a016aa0080a0000700006008ac00052,
  0x4cc010cc000cc00000004cc010cc000cc00470018ac008ac000a0018ac008ac0002000cac018ac008ac00a50016aa0168a0000700006000450000605c0c0170a016aa0168a000060172a016aa0168a,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0005300006000cc00045000060170a000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000,
  0x6000450000600050000060174b00006018ac008ac000600000004ccc014cc000cc0005300006000cc00045000060170a000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x188c0088c000520002000c8c0188c0088c0005200a500006c00040000400004000000054cc008b5008ac0540c0150a014ea014ca014aa0000600000054cc008b5008ac0540c0150a014ea014ca014aa,
  0x60170a000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470016aa0168a00007000060188c0088c00052016a40168a0000700006,
  0xcc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0005300006000cc0172a00045,
  0x242c0168a00052000060168a0148a0000600151016aa0168a00007000060088c01724016aa0168a00007000060188c0088c000520006000000014cc000cc0005300006000cc0172a00045000060170a,
  0x740442c0172a0170a000060088c0540c0150a014ea014ca00006000060170a000ac0170a00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470014aa0000600160054ac,
  0x14ea014ca00006000060170a000ac0170a00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0005300006000ac0172a,
  0x124a000060015300006016aa0000600153000060168a000060005100c2a0c20800006001530005200006016aa00a2a0000600031000060005300006000ac0172a00100000060088c0006c0540c0150a,
  0x14000140000060014000006017440172a0170a0150a014ea014ca016aa0168a000060006000000014ac000ac00020000200004000040000400015300006054cc00052000450000600052000500172a,
  0x7000060088c0005200a500006c0142a00006000000046c0106c0006c000000146c0046c0106c0006c00430000060003100e2a0e208000060003100c2a0c2080000600020000000146c0006c00040,
  0x60088c0005200a500006c0122a00006000400002000c8c0188c0088c00052000250000605c0c0170a016aa0168a000060172a016aa0168a00007000060088c0002000c8c0188c0088c0005201684,
  0x8940106c000750170a000ac0170a00000004ac010ac000ac00000004ac010ac000ac00470016aa0168a00007000060088c0002000c8c0188c0088c000520002000c8c0188c0088c000520168400007,
  0x60005300006000ac00006008940106c000750170a000ac0170a00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0005300006000ac00006,
  0x6008940106c000750170a016aa0168a00006054ec00006000500000600025000060124a12428000520000600025000060124a124280005200025000060124a1242800052002500148a0000600151,
  0x6c000400006000000014ac000ac0014000140000060014000006017440172a0170a0150a014ea014ca016aa0168a00152000060004000040008940106c000750168a00006008940106c000750168a,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c00a500006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000000146c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac,
  0x4000080000800002500006000250000600025000060009100006000250124a1242800006000250124a12428000060025000025000060144a144280005200025000060144a14428000520005000000,
  0x146c0006c000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac00040,
  0x310084c00006000200002000020000200002000020000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a00006000200002000000,
  0x88c0002000c8c0188c0088c00a5000c2a0c208000060003100a2a0a20800006000310006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a0820800006,
  0x16aa0168a000070000600052000ac000250170a016aa0168a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c,
  0x45000060144a0005200045000060144a000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250170a,
  0x6000000014ac000ac000250006c0170a016aa0168a000070000600052000ac000250006c0170a016aa0168a000070000600052000ac00040000e0000e0000e0000250088c000060004500006000f1,
  0x168a0000700006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000025000060144a0005200025000060144a0005200025000060144a00052000500188c0088c,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0000100006000d50188c00895000060170a016aa0168a0000700006000cc000450170a016aa,
  0x188c0088c000400006000000014cc000cc0000100006000d50188c00895000060006c0170a016aa0168a0000700006000cc000450170a016aa0168a0000700006000cc0002500000004cc010cc000cc,
  0x170a016aa0168a000060174a0170a016aa0168a0000700006000ac017440170a016aa0168a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470,
  0x52000ac000400004500045000450005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250150b0000605c2c,
  0x188c0088c00a500142a0122a00006000400006000000014ac000ac001530150b0000605c2c0170a016aa0168a000060174a0170a016aa0168a0000700006000ac017440170a016aa0168a0000700006,
  0x16aa0168a00007000060142a00052000ac000250170a016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c,
  0xc0000c0000c0000250088c000060006500006000d100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250170a,
  0x2000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac000250006c0170a016aa0168a00007000060142a00052000ac000250006c0170a016aa0168a00007000060122a00052000ac,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500122a000060003100e2a0e208000060003100c2a0c208000060002000040,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a000070000600052000ac016a40168a00007000060122a00052,
  0x4000040000a0000a000025000060002500006000010000600006000b100006000250124a1242800006000250124a12428000060025000025000060144a0005200025000060144a000520005000000,
  0xac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a000070000600052000ac016a40168a00007000060122a00052000ac,
  0x10ac000ac0067000000014ac000ac00120000ac008950174a0170a016aa0168a0000700006000ac017440170a016aa0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac,
  0x174a0170a016aa0168a0000700006000ac017440170a016aa0168a00007000060122a00052000ac0002500000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a00006000400006000000014ac000ac00120000ac00895,
  0x5100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007,
  0x126a0000600290016a4010aa0142a0080a0011200007000060002500025000010126a000060009000006000250124a0000600250000250000600052000060144a144280005200050000060005100006,
  0x50c0110c00690016a4010ab0168a0108b00007000060010c00006000010010c000000150c0050c0110c0010c000000050c0110c00490016a4010aa0142a0080a001120000700006000250002500001,
  0x600a900006000d0c0090c00001000060090c0006000d0c0090c000250170a016aa0090c00890016a4010ab0168a0108b00007000060010c00006000010010c000000150c0050c0110c0010c00000,
  0x124a0000600250000060144a1442800052000500000600040000250144a0124a14428000060004000040000800006000d0c0090c00006000600090c00006000010126a00006000060006000d0c0090c,
  0x16a40168a00007000060142a00052000ac016a40168a000070000600052000ac00040000400004000025000060124a000520000600025000060144a0124a14428000520000600040000250000600025,
  0x400002000c8c0188c0088c000400002500025000060144a144280005200025000060144a144280005200025000060144a1442800052000500088c0002000c8c0188c0088c0006000000014ac000ac,
  0x168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00006,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a4,
  0x122a0080a0011200007000060002500025000250000100e6a0e608000060009000006000250124a124280000600250000250000600052000060144a1442800052000500000600051000060005100000,
  0x150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c00490016a4010aa0142a0122a0080a0011200007000060002500025000250000100e6a0e6080000600290016a4010aa0142a,
  0x150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c00690016a4010ab0168a0108b0122a00007000060010c00006016a4010ab0168a0108b0142a00007000060010c0000600000,
  0xd0c0090c00001000060090c0006000d0c0090c000250170a016aa0090c00890016a4010ab0168a0108b0122a00007000060010c00006016a4010ab0168a0108b0142a00007000060010c0000600000,
  0x144280005200050000060004000040000800006000d0c0090c000060006000d0c0090c000060000100e6a0e6080000600006000600090c000060006000d0c0090c0000600a900006000d0c0090c00060,
  0x2500006000250124a124280000600250000060144a1442800052000500000600040000250144a0124a1442812428000060004000025000060124a124280005200006000250000600052000060144a,
  0xac016a40168a00007000060122a00052000ac0004000040000250144a0124a1442812428000060004000025000060124a12428000520000600025000060144a0124a1442812428000520000600040,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060142a00052,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250170a016aa0168a00007000060142a00052000ac000250170a016aa0168a00007000060122a00052000ac,
  0x250124a12428000060025000025000060144a144280005200025000060144a144280005200025000060144a14428000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x250006c0170a016aa0168a00007000060142a00052000ac000250006c0170a016aa0168a00007000060122a00052000ac00040000400002500006000250124a1242800006000250124a1242800006,
  0x88c00052016a40168a00007000060188c0088c000520002000c8c0188c0088c0005200a500006c000200002000020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac,
  0x14cc000cc0005300006000cc0174a00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470016aa0168a00007000060188c,
  0x14cc000cc0005300006000cc0174a00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670,
  0x520012000120000060012000006000740174a000060088c0006c04c2c0130a012ea012ca012aa000060016004cac0240c0168a00052000060128a0000600131016aa0168a00007000060088c00060,
  0x174a016aa0168a00a0a0000700006008ac00052000450000605c2c0170a016aa0168a000060174a016aa0080a0000700006008ac00052000500006c0004001744016aa0168a00007000060188c0088c,
  0xa0018ac008ac0002000cac018ac008ac00a50016aa0168a0000700006000450000605c2c0170a016aa0168a000060174a016aa0168a0000700006008ac000520004505c2c0170a016aa0168a00006,
  0x10cc000cc0067000000014cc000d5000cc0005300006000cc00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470018ac008ac,
  0x8ac0006000000054cc014cc000d5000cc0005300006000cc00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x20000000146c0006c0004000040000400000004ccc008b5008ac04c2c0130a012ea012ca012aa000060000004ccc008b5008ac04c2c0130a012ea012ca012aa0000600045000060025000006018ac,
  0xc8c0188c0088c000520168400007000060088c0005200a500006c0142a00006000000046c0106c0006c000000146c0046c0106c0006c00430000060003100e2a0e208000060003100c2a0c20800006,
  0x6000400002000c8c0188c0088c0005200040008940106c0007500006008940106c000750144a144280005200006008940106c000750144a144280005200050016aa0168a00007000060088c00020,
  0x40000250000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c000520002000c8c0188c0088c000520168400007000060088c0005200a500006c0122a,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c00a500006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000000146c0006c,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac00000,
  0x80000800002500006000250000600025000060009100006000250124a1242800006000250124a12428000060025000025000060144a144280005200025000060144a14428000520005000000004ac,
  0x6c000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac0004000040,
  0x200002000020000200002000020000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a000060002000020000000146c
]
private def s8 : State := State.mk 4 108890357414700327655817084359212280074490 11211624921037775332478620225137296046862085 3248955371595050726387 12635148 42952076726 58902408630 2363507098842545782819 4503599627436060 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 0), (0, 10, 1), (0, 11, 5)]
private def w8 : List Nat := [
  0x6c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a082080000600031000060084c00006000180084c00006000180084c00006001710084c0000600171,
  0xac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000006001110011100c2a0c208000060003100a2a0a2080000600031,
  0xac000a0000060005200006016aa0108a000070000600052000ac000a0000060005200006016aa0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x60006c016aa0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0006000000014ac000ac000a00000600052000060006c016aa0108a000070000600052000ac000a00000600052,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac01724016aa0108a000070000600052000ac000b40188c008950174a0172a016aa0108a0000700006000ac00000004ac010ac000ac00000,
  0x1724016aa0108a000070000600052000ac000b40188c008950174a0172a016aa0108a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x6000ac01744016aa0108a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0006000000014ac000ac,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000b40188c0089505c2c0172a016aa0168a000060174a016aa0108a00007,
  0x6000400006000000014ac000ac000b40188c0089505c2c0172a016aa0168a000060174a016aa0108a0000700006000ac01744016aa0108a000070000600052000ac00000004ac010ac000ac00000,
  0x88c0002000c8c0188c0088c00a50000060010000100001000000600040000250188c0088c000250188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000060006c,
  0x600040000450188c0088c000450188c0088c000400004500025000060144a0005200025000060144a0005200025000060144a00052000500188c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x7000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a000060010000100001000000600100,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025016aa0168a00007000060142a00052000ac00025016aa0168a,
  0x88c0006000000014ac000ac000250006c016aa0168a00007000060142a00052000ac000250006c016aa0168a00007000060122a00052000ac000c0000c0000c0000250088c000060004500006000d1,
  0x10ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500122a000060003100e2a0e208000060003100c2a0c2080000600020000400002000c8c0188c0088c0002000c8c0188c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a000070000600052000ac016a40168a00007000060122a00052000ac00000004ac010ac000ac00000004ac,
  0x168a000070000600052000ac016a40168a00007000060122a00052000ac001000010000100000060002500006000ac0006c0000600045000060011100000004ac010ac000ac00000004ac010ac000ac,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c00a500142a000060004000040000250002500025000500088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a4,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x142a00052000ac016a40168a000070000600052000ac001000010000100000060002500006000ac0006c0000600045000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x88c000400002500025000060144a144280005200025000060144a144280005200025000060144a1442800052000500088c0002000c8c0188c0088c0006000000014ac000ac016a40168a0000700006,
  0x52000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500142a0122a00006000400002000c8c0188c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac016a40168a00007000060142a00052000ac016a40168a00007000060122a,
  0x168a00007000060142a00052000ac016a40168a00007000060122a00052000ac0010000100001000000600100000060002500006000ac0006c0000600065000060011100000004ac010ac000ac00000,
  0xcc00000004cc010cc000cc0047000025000060144a144280005200025000060144a144280005200025000060144a1442800052000500088c0002000c8c0188c0088c0006000000014ac000ac016a4,
  0x14cc004cc010cc000cc0067000000014cc000cc00025016aa0168a0000700006000cc0000600001000060122a0005200006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc,
  0x250006c016aa0168a0000700006000cc0000600001000060122a0005200006000cc0002500000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x5c0c0174a016aa0168a000060174a0172a016aa0080a0000700006008ac00052002500006c000200002000020000400002000c8c0188c0088c0002000c8c0188c0088c000400006000000014cc000cc,
  0x450000605c0c0174a016aa0168a000060174a0172a016aa0168a0000700006008ac000520004505c0c0174a016aa0168a000060174a0172a016aa0168a00a0a0000700006008ac000520004500006,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470018ac008ac000a0018ac008ac0002000cac018ac008ac00a50016aa0168a0000700006,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000d5000cc0005300006000cc0174a00045,
  0x605c2c0172a016aa0168a000060174a016aa0080a0000700006008ac00052000500006c00040000400174400006018ac008ac000600000004ccc014cc000d5000cc0005300006000cc0174a00045,
  0x168a0000700006000450000605c2c0172a016aa0168a000060174a016aa0168a0000700006008ac000520004505c2c0172a016aa0168a000060174a016aa0168a00a0a0000700006008ac0005200045,
  0xcc0172a00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470018ac008ac000a0018ac008ac0002000cac018ac008ac00a50016aa,
  0xcc0172a00045000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000d5000cc0005300006,
  0x46c0106c0006c004300102a000060003100e2a0e208000060003100c2a0c2080000600020000000146c0006c00040000400172400006018ac008ac0006000000054cc014cc000d5000cc0005300006,
  0x88c00052008940106c000750174a0172a016aa0168a00007000060088c0002000c8c0188c0088c000520168400007000060088c0005200a500006c0142a00006000000046c0106c0006c000000146c,
  0x16aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c000520002000c8c0188c0088c000520168400007000060088c0005200a500006c0122a00006000400002000c8c0188c,
  0xac00000004ac010ac000ac004700088c00a500006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000000146c0006c00040008940106c0007505c2c0172a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac00000004ac010ac000ac00000004ac010ac,
  0x40000400002500006000250124a1242800006000250124a12428000060025000025000060144a144280005200025000060144a14428000520005000000004ac010ac000ac00000004ac010ac000ac,
  0x146c0006c000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac,
  0x60016000006000200002000020000200002000020000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a000060002000020,
  0x188c0088c0002000c8c0188c0088c00a5000c2a0c20800006000310006c000000046c0106c0006c000000146c0046c0106c0006c0043000a2a0a20800006000310082a082080000600031000060084c,
  0xac000250170a0168a000070000600052000ac000250170a0168a000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c,
  0x124a000060025000025000060144a0005200025000060144a000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x14ac000ac000250006c0170a0168a000070000600052000ac000250006c0170a0168a000070000600052000ac0004000040000250142a00006000250122a000060003100006000250124a0000600025,
  0x168a000070000600052000ac000b40188c008950174a0172a0170a0168a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0006000000,
  0x168a0000700006000ac000400004500045000450025000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac017240170a,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0006000000014ac000ac017240170a0168a000070000600052000ac000b40188c008950174a0172a0170a,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000b40188c0089505c2c0172a0170a0168a000060174a0170a0168a0000700006000ac017440170a0168a000070000600052000ac,
  0x172a0170a0168a000060174a0170a0168a0000700006000ac017440170a0168a000070000600052000ac000400004500045000450005000000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0xac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500142a0122a00006000400006000000014ac000ac000b40188c0089505c2c,
  0x14ac004ac010ac000ac0067000000014ac000ac000250170a0168a00007000060142a00052000ac000250170a0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac,
  0x25000060144a144280005200025000060144a144280005200025000060144a14428000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x60122a00052000ac0004000040000c0000c0000c0000250088c000060002500006000010000600006000d100006000250124a1242800006000250124a1242800006000250124a124280000600250,
  0x8ac00052002500006c00020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac000250006c0170a0168a00007000060142a00052000ac000250006c0170a0168a00007,
  0x168a0000700006008ac00052000250000605c0c0174a0170a0168a000060174a0172a0168a00a0a0000700006008ac00052000250000605c0c0174a0170a0168a000060174a0172a0080a0000700006,
  0x4cc010cc000cc00000004cc010cc000cc00470018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a500168a0000700006000250000605c0c0174a0170a0168a000060174a0172a,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0005300006000cc0174a00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc,
  0x700006008ac00052000500006c00040000400174400006018ac008ac000600000004ccc014cc000cc0005300006000cc0174a00045000cc0170a00000004cc010cc000cc00000004cc010cc000cc,
  0x170a0168a000060174a0168a0000700006008ac00052000250000605c2c0172a0170a0168a000060174a0168a00a0a0000700006008ac00052000250000605c2c0172a0170a0168a000060174a0080a,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a500168a0000700006000250000605c2c0172a,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0005300006000cc0172a00045000cc0170a00000004cc010cc,
  0x46c0106c0006c004300142a0122a0000600020000000146c0006c00040000400172400006018ac008ac0006000000054cc014cc000cc0005300006000cc0172a00045000cc0170a00000004cc010cc,
  0x46c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0043000c2a0c208000060003100a2a0a20800006000200002000020000000146c0006c000000046c0106c0006c000000146c,
  0xac01684000070000600052000ac0168400007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac004700088c00a500122a000060003100e2a0e20800006000310006c00000,
  0x250000600025000060009100006000250124a12428000060025000025000060144a000520005000000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac01684000070000600052000ac0168400007000060122a00052000ac00040000400008000080,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00120000ac008950174a0170a0168a0000700006000ac017440170a0168a00007000060122a00052000ac00000004ac010ac000ac00000,
  0x142a00006000400006000000014ac000ac00120000ac008950174a0170a0168a0000700006000ac017440170a0168a00007000060122a00052000ac0002500000004ac010ac000ac00000004ac010ac,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac0168400007000060142a00052000ac01684000070000600052000ac00000004ac010ac000ac00000004ac010ac000ac004700088c00a50,
  0x1684000070000600052000ac00040000400008000080000250000600025000060009100006000250124a000060025000025000060144a14428000520005000000004ac010ac000ac00000004ac010ac,
  0x750174a0172a0170a0168a0000700006000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0006000000014ac000ac0168400007000060142a00052000ac,
  0x170a0168a0000700006000ac0002500000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac017240170a0168a00007000060142a00052000ac00894,
  0xac00000004ac010ac000ac004700088c00a500142a0122a00006000400002000c8c0188c0088c0006000000014ac000ac017240170a0168a00007000060142a00052000ac00894000750174a0172a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac00000004ac010ac000ac00000004ac010ac,
  0x250002500025000b0000060007100006000250124a124280000600250000250000600052000060144a1442800052000500000600051000060005100000004ac010ac000ac00000004ac010ac000ac,
  0x10c000000150c0050c0110c0010c000000050c0110c004b000025016840108a0142a0122a00a0a001120000700006000250002500025002b000025016840108a0142a0122a00a0a001120000700006,
  0x110c0010c000000150c0050c0110c0010c000000050c0110c006b0000000150c0010c016840108b0122a00007000060010c00006016840108b0142a00007000060010c00006000000150c0050c0110c,
  0x1000060090c0002000d0c0190c0090c000250170a0168a0090c008b0000000150c0010c016840108b0122a00007000060010c00006016840108b0142a00007000060010c00006000000150c0050c,
  0x2d00002500001000060002500025000d000006000710000600001000060090c000060002000d0c0190c0090c0000600ab0000250168a0090c0170a0002000d0c0190c0090c0002000d0c0190c0090c,
  0x52c0112c0012c000000052c0112c006d0000000152c0012c00001000060012c0000600001000060012c00006000000152c0052c0112c0012c000000052c0112c004d00002500001000060002500025,
  0x168a0092c0170a0002000d2c0192c0092c0002000d2c0192c0092c00001000060092c000250170a0168a0092c008d0000000152c0012c00001000060012c0000600001000060012c00006000000152c,
  0x600060000600000100e6a0e60800006000c00002000d2c0192c0092c0090c000ac0006c000060002000d2c0192c0092c0090c000ac0006c0000600001000060092c000ac0006c0000600ad000025,
  0x60004000025000060124a124280005200006000250000600052000060144a144280005200050000060004000040000600006000060000a00002000d0c0190c0090c000060002000d0c0190c0090c,
  0x188c0088c0006000000014ac000ac0168400007000060142a00052000ac0168400007000060122a00052000ac0004000040000250144a0124a14428124280000600040000250144a0124a1442812428,
  0x250170a0168a00007000060142a00052000ac000250170a0168a00007000060122a00052000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c,
  0x25000060144a144280005200025000060144a14428000520005000000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0xac000250006c0170a0168a00007000060142a00052000ac000250006c0170a0168a00007000060122a00052000ac00040000400002500006000250124a1242800006000250124a124280000600250,
  0x8ac00052000250000605c0c0174a0170a0168a000060174a0172a0168a0080a0000700006008ac00052002500006c00020000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac,
  0x168a0000700006001000106c000750000605c0c0174a0170a0168a000060174a0172a0168a0000700006008ac00052000250000605c0c0174a0170a0168a000060174a0172a0168a00a0a0000700006,
  0xcc0005300006000cc0000600025000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700142a00006018ac008ac0002000cac018ac008ac00080008ac00a50,
  0x600000004ccc014cc000cc0005300006000cc0000600025000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc,
  0x60174a0168a00a0a0000700006008ac00052000250000605c2c0172a0170a0168a000060174a0168a0080a0000700006008ac00052000500006c00040000400174400e2a0e20800006018ac008ac,
  0x8ac0002000cac018ac008ac00080008ac00a500168a0000700006001000106c000750000605c2c0172a0170a0168a000060174a0168a0000700006008ac00052000250000605c2c0172a0170a0168a,
  0x14cc004cc010cc000cc0067000000014cc000cc0005300006000cc0000600025000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700122a00006018ac,
  0x40000400172400e2a0e20800006018ac008ac0006000000054cc014cc000cc0005300006000cc0000600025000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x16000006000200002000020000200002000020000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000000146c0006c,
  0x16000006
]
private def s9 : State := State.mk 4 609786001522321755547672246657208947855610 11233402992520715394140276200012963572133637 3248955373828433720307 12635148 42952371638 58902408630 2363507098842545782819 4503599627436060 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 0), (0, 10, 1), (0, 11, 5)]
private def w9 : List Nat := [
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000510000600051000060005100a2a0a20800006000310082a0820800006000310084c00006001710084c0000600171,
  0x16000006016ea016ca016aa0168a00e0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0124a0000600025018cc008cc0144a0000600a50000ac00000004ac010ac000ac00000,
  0x14ac004ac010ac000ac004300005200020008540170a016ca016aa0168a00e0a0000700006000ac00140000060174b016ea016ca016aa0168a00e0a0000700006008cc0124a0005200006000ac,
  0x14ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470018cc008cc0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00670008540170a016ea016ca016aa0168a0000700006000ec0000100006000ec00000,
  0x168a0000700006008cc0005200006000ac0004000025018cc008cc000060006001704016ea010eb016ca016aa010ab0168a0108b0000700006000ec0000100006000ec00000014ec000ec0004500000,
  0x43000020008540170a016ea016ca016aa0168a0000700006000ac0000100006008550170a016ea016ca016aa0168a00006016ea016ca016aa0168a0000700006000ac0016000006016ea016ca016aa,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00670008540170a016ea016ca016aa0168a0000700006000ec00000014ec000ec0000100006000ec00000004ec010ec000ec00000014ec,
  0x18ac008ac0144a000520006001704016ea010eb016ca016aa010ab0168a0108b0000700006000ec00000014ec000ec0000100006000ec0004500000004ec010ec000ec00000014ec004ec010ec000ec,
  0x168a00006016ea016ca016aa0168a000070000600120000060172b016ea016ca016aa0168a00e0a0000700006008cc0144a0005200006002500008c0004000045018ac008ac00025000060005200006,
  0x124a000060004000020008540170a016ea016ca016aa0168a00007000060008c0016000006016ea016ca016aa0168a0000700006008ac000520008c000400000100006008550170a016ea016ca016aa,
  0x148c0008c000000148c0008c00040000450000600052000450000600052000500008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004300186c0086c00a500144a,
  0x4ac010ac000ac0043000052000500000600040000400002000040008540170a016ca016aa0168a00e0a000520000700006008540170a016ca016aa0168a00e0a000070000600052000500008c00000,
  0x6000ac0004000025018cc008cc0124a0000600025018cc008cc0144a0000600045018cc008cc0144a0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x168a000060174b016ea016ca0168a00a0a0000700006008cc0124a0005200006000ac000010000605c6c008550170a016ea016ca0168a00006016ea016ca0168a00a0a0000700006008cc0144a00052,
  0x124a00052000060002000cac018ac008ac000520144a0124a000520000600020008540170a016ea016ca0168a00a0a0000700006000ac0010000006008cc000ac008550150a016ea014ea016ca014ca,
  0x8cc0144a0000600045018cc008cc0144a0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430002500002000cac018ac008ac00052,
  0x10000006008cc000ac008550130a016ea012ea016ca012ca0168a000060172b016ea016ca0168a00a0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0124a0000600025018cc,
  0x520000600020008540170a016ea016ca0168a00a0a0000700006000ac000010000605c8c008550170a016ea016ca0168a00006016ea016ca0168a00a0a0000700006008cc0124a0005200006000ac,
  0x4300142a0122a000060004000040000400002000c6c0186c0086c00a500144a0124a00006000400004000040000400002000cac018ac008ac0144a00052000060002000cac018ac008ac0144a0124a,
  0x70000600052008540170a016ea016ca0168a00a0a000070000600052008540170a016ea016ca016aa0080a000070000600052000500006c000000046c0106c0006c000000146c0046c0106c0006c,
  0xa2a0a20800006000310082a0820800006000310084c0000600020000200002000020000200002000040008540170a016ea016ca016aa0168a0000700006008540170a016ea016ca016aa0168a0142a,
  0x124a0000600025018cc008cc0144a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004300005200050000060005100006000510000600051,
  0x124a00e0a0000700006008cc0124a0005200006000ac0014000006008cc010b504c8c0184c00855016ea016ca016aa0168a00e0a0000700006008cc0144a0005200006000ac0004000025018cc008cc,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520002000120000060085505c0c016ca016aa0168a00e0a0000700006000ac008540174b0172a016ea016ca016aa0168a,
  0x6000ac001600000604c8c0184c00855016ea016ca016aa0168a0000700006008cc0005200006000ac0004000025018cc008cc0000600045018cc008cc0124a0000600a50000ac00000004ac010ac,
  0x48c0108c0008c004300002000120000060085505c0c016ea016ca016aa0168a0000700006000ac001200000605c0c0172a016ea016ca016aa0168a0124b0000600855016ea016ca016aa0168a00007,
  0x18ac008ac00025000060172a0005200006018ac008ac0144a0005200045000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x700006008ac000520008c0004000160000060184c00855016ea016ca016aa0168a000070000601724016ea016ca016aa0168a00e0a0000700006008cc0144a0005200006002500008c0004000025,
  0x48c0108c0008c000000148c0048c0108c0008c004300186c0086c00a500144a0124a000060004000020008540172a016ea016ca016aa0168a00007000060008c008540172a016ea016ca016aa0168a,
  0x16ca016aa0168a0124a00e0a00052000070000600854016ca016aa0168a0124a00e0a000070000600052000500008c000000148c0008c000000148c0008c000450008c000000048c0108c0008c00000,
  0x25018cc008cc0144a0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0043000052000500000600040000400002000040008540172a,
  0x5200006000ac0014000006008cc010b504c8c0184c00855016ea016ca0168a00a0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0124a0000600025018cc008cc0144a00006,
  0xcac018ac008ac000520144a0124a00052000060002000120000060085505c0c016ea016ca0168a00a0a0000700006000ac008540174b0172a016ea016ca0168a0124a00a0a0000700006008cc0124a,
  0x8cc0172a0144a0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430002500002000cac018ac008ac000520124a000520000600020,
  0x124a0005200006000ac01724016ea016ca0168a00a0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0172a0124a0000600025000060172a018cc008cc0144a0000600025018cc,
  0x144a00052000060002000cac018ac008ac0172a0144a0124a000520000600020008540172a016ea016ca0168a00a0a0000700006000ac008540172a016ea016ca0168a00a0a0000700006008cc0172a,
  0x46c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a000060004000040000400002000c6c0186c0086c00a500144a0124a00006000400004000040000400002000cac018ac008ac,
  0x16ea016ca016aa0168a0142a0122a0000700006000520085405c0c016ea016ca0168a0122a00a0a0000700006000520085405c0c016ea016ca016aa0122a0080a000070000600052000500006c00000,
  0x600051000060005100a2a0a20800006000310082a0820800006000310084c0000600020000200002000020000200002000040008540172a016ea016ca016aa0168a0122a00007000060085405c0c,
  0x174a018cc008cc0124a0000600025018cc008cc0174a0144a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0043000052000500000600051,
  0x6000ac01744016ea016ca016aa0168a00e0a0000700006008cc0124a0005200006000ac008540174a016ea016ca016aa0168a00e0a0000700006008cc0174a0144a0005200006000ac0004000025,
  0x600045018cc008cc0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004300005200020008540174a016ca016aa0168a00e0a00007,
  0x174a016ea016ca016aa0168a0000700006000ac00854016ea016ca016aa0168a0000700006000ac008540174a016ea016ca016aa0168a0000700006008cc0005200006000ac0004000025018cc008cc,
  0x6018ac008ac0144a0005200045000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300002000854,
  0x144b0000600855016ea016ca016aa0168a0000700006008540174a016ea016ca016aa0168a0144a00e0a0000700006008cc0144a0005200006002500008c0004000045018ac008ac000250000600052,
  0x6000400002000140000060085505c2c016ea016ca016aa0168a00007000060008c00854016ea016ca016aa0168a0000700006008ac000520008c00040017440152a0130a016ea016ca016aa0168a,
  0x60174a00052000500008c000000148c0008c000000148c0008c000450008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004300186c0086c00a500144a0124a,
  0x4ac010ac000ac00000014ac004ac010ac000ac004300005200050000060004000040000200004000854016ca016aa0168a0144a00e0a000520000700006008540174a016ca016aa0168a00e0a00007,
  0x144a0005200006000ac00040000250174a018cc008cc0124a0000600025018cc008cc0174a0144a0000600025018cc008cc0174a0144a0124a0000600a50000ac00000004ac010ac000ac00000014ac,
  0x20008540174a016ea016ca0168a00a0a0000700006000ac01744016ea016ca0168a00a0a0000700006008cc0124a0005200006000ac008540174a016ea016ca0168a00a0a0000700006008cc0174a,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430002500002000cac018ac008ac000520124a00052000060002000cac018ac008ac000520174a0144a0124a0005200006,
  0x16ca0168a0144a00a0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0124a0000600025018cc008cc0144a0000600025018cc008cc0144a0124a0000600a50000ac00000004ac,
  0x8ac0144a0124a00052000060002000140000060085505c2c016ea016ca0168a00a0a0000700006000ac00854016ea016ca0168a00a0a0000700006008cc0124a0005200006000ac008540174a016ea,
  0x106c0006c004300142a0122a0102a000060004000040000400002000c6c0186c0086c00a500144a0124a00006000400004000040000400002000cac018ac008ac0144a00052000060002000cac018ac,
  0x60005200006008540174a016ea016ca0168a00a0a00007000060174a00052008540174a016ea016ca016aa0080a00007000060174a00052000500006c000000046c0106c0006c000000146c0046c,
  0x60005100006000510084c00006001710084c00006000200002000020000200002000020000400085405c2c016ea016ca016aa0168a0142a000070000600854016ea016ca016aa0168a0142a00007,
  0x124a0000600045018cc008cc0144a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000510082a082080000600031,
  0x6008550174b0172a016ca016aa0168a0124a0000700006008cc0124a0005200006000ac016840000604c8c016ca016aa0168a0000700006008cc0144a0005200006000ac0004000025018cc008cc,
  0x10ac000ac00000014ac004ac010ac000ac00430000520002000120000060085505c0c0170a016ca016aa0168a0000700006000ac0010000006008cc000ac0172a0150a016ca014ca016aa014aa0168a,
  0xac016840000604c8c016ca016aa0168a0000700006008cc0005200006000ac0004000045018cc008cc0000600045018cc008cc0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac,
  0x108c0008c004300002000120000060085505c0c0170a016ca016aa0168a0000700006000ac000000208c008550202c0000605c0c0172a0170a016ca016aa0168a00006016ca016aa0168a0000700006,
  0x8ac00045000060172a0005200006018ac008ac0144a0005200045000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x8ac000520008c000400004005cac008550170a016ca016aa0168a00006016ca016aa0168a000070000601724016ca016aa0168a0000700006008cc0144a0005200006002500008c0004000045018ac,
  0x52002500124a0000600051000060004000020008540172a0170a016ca016aa0168a00007000060008c00001000060172a0170a016ca016aa0168a00006008550172a016ca016aa0168a0000700006,
  0x6000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0043000006018ac008ac000520172a,
  0x148c0048c0108c0008c0043000020008540172a0170a016aa0168a00c0a0000700006000cc000010000605c6c0172a0170a016ca016aa0168a00006008550172a016ca016aa0168a00c0a00007,
  0xec00000014ec004ec010ec000ec0047000006018cc008cc000520002500006018cc008cc00052000500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x5c0c0170a016ca016aa0168a0124a0000700006000ec016c4016aa0168a0124a0000700006000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0x6000ec00000014ec000ec0004500000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000854,
  0x172a016ca016aa0168a0124a00c0a0000700006008cc00052000500008c000000148c0008c000400006001704016ca010cb016aa0168a0108b0124a0000700006000ec016c4016aa0168a0124a00007,
  0x124a00007000060008c00040000c000006018cc008cc008550172a016ca016aa0168a0124a0005200007000060010000006008cc0008c0172a0150a014ea016ca016aa014aa0168a00006008550174b,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0043000006018ac008ac0005200052000500144a0000600040000200085405c0c0170a016ca016aa0168a,
  0x8c00430000200085405c0c0172a0170a016aa0168a00c0a0000700006000cc00000014cc000cc016840000604c8c016ca016aa0168a00c0a0000700006000cc00045000cc00000014cc004cc010cc,
  0x47000006018cc008cc0005200045000060172a00006018cc008cc00052002500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x168a0000700006000ec00000014ec000ec016c4016aa0168a0000700006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0xec0004500000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00670008540172a0170a016ca016aa,
  0x70000601724016ca016aa0168a00c0a0000700006008cc00052002500008c000400006001704016ca010cb016aa0168a0108b0000700006000ec00000014ec000ec016c4016aa0168a0000700006,
  0x146c0046c0106c0006c004300144a0124a000060004000020008540172a0170a016ca016aa0168a00007000060008c000000148c0008c00040000c000006018cc008cc016ca016aa0168a00052,
  0x18cc008cc00052002500172a0004500006018cc008cc00052000520002500006018cc008cc0005200052000500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c,
  0x520000700006000520085405c0c0170a016aa0168a0124a00c0a00052000070000600052000500006c000000146c0006c000000146c0006c00040000400004500006018cc008cc000520002500006,
  0x186c0086c0002000c6c0186c0086c00a5000e2a0e208000060003100c2a0c20800006000400002000040008540172a0170a016ca016aa0168a0124a0000700006008540170a016ca016aa0168a0124a,
  0x85505c0c0170a016ca016aa0168a00052000060172a016ca016aa0168a00007000060008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300142a000060186c0086c0002000c6c,
  0x16ca016aa0168a0142a00e0a00007000060144a1442800052000060085405c0c0172a0170a016aa0168a0142a00c0a00007000060144a144280005200006000500008c001000000604cac0008c00875,
  0x500122a000060186c0086c0002000040017240170a016ca016aa0168a0144a144280005200007000060085405c0c0172a0170a016ca016aa0168a0142a00007000060005200006008540172a0170a,
  0x168a000060172a016ca016aa0168a0000700006000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0043000025000060124a12428000520000600025000060124a124280005200006,
  0x146c0046c0106c0006c000000146c0046c0106c0006c004300142a0122a00006000400004000020008540172a0170a016ca016aa0168a0122a0000700006000ac00874008550172a0170a016ca016aa,
  0x142a0122a0000700006000520085405c0c0170a016ca016aa0168a0122a0000700006000520085405c0c0170a016aa0168a0122a00c0a000070000600052000500006c000000046c0106c0006c00000,
  0x106c0006c000000146c0046c0106c0006c004300142a0122a00e2a0e2080000600020000200002000040008540172a0170a016ca016aa0168a0122a00007000060085405c0c0170a016ca016aa0168a,
  0x6000520085405c0c0170a016ca016aa0168a0122a00e0a0000700006000520085405c0c0170a016aa0168a0122a00c0a000070000600052000500006c000000046c0106c0006c000000146c0046c,
  0x108c0008c004300186c0086c00a500144a0124a000060002000020000200002000040008540172a0170a016ca016aa0168a0122a00007000060085405c0c0170a016ca016aa0168a0142a0122a00007,
  0x8c0004000045000060172a00052000450000600052000500008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x4000040000400002000040008540172a0170a016aa0168a0124a00c0a0005200007000060085405c0c0170a016aa0168a0124a00c0a000070000600052000500008c000000148c0008c000000148c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000510082a082080000600031000060005100006000510084c00006000400004000040,
  0x16aa012aa0168a00006008550174a016ca016aa0168a0000700006008cc0174a0144a0005200006000ac00040000450174a018cc008cc0124a0000600025018cc008cc0174a0144a0000600a50000ac,
  0x14ac004ac010ac000ac004300005200020008540174a0170a016ca016aa0168a0000700006000ac01744016ca016aa0168a0000700006008cc0124a0005200006000ac017040130a012ea016ca012ca,
  0x174a016ca016aa0168a0000700006008cc0005200006000ac0004000045018cc008cc0000600045018cc008cc0124a0000600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x174a0170a016ca016aa0168a0000700006000ac0004005c6c0170a016ca016aa0168a0000600855016ca016aa0168a0000700006000ac017040130a012ea016ca012ca016aa012aa0168a0000600855,
  0x6018ac008ac0144a0005200045000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300002000854,
  0x12ca016aa012aa0168a00006008550174a016ca016aa0168a0144a0000700006008cc0144a0005200006002500008c00040000400004500006000450124a0000600250018ac008ac000250000600052,
  0x16aa0168a0000700006008ac000520008c00040000000206c008550200c0000605c2c0174a0170a016ca016aa0168a00006016ca016aa0168a00007000060010000006008cc0008c0174a0130a016ca,
  0x4cc010cc000cc0043000006018ac008ac0005200052002500124a000060005100006000400002000140000060085505c2c0170a016ca016aa0168a00007000060008c01684000060546c00855016ca,
  0x1684000060548c00855016ca016aa0168a00c0a0000700006000cc00000014cc000cc00045000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x8c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00430000200085405c2c0174a0170a016aa0168a00c0a0000700006000cc,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0047000006018cc008cc00052000450174a00006018cc008cc0005200050,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00670008540174a0170a016ca016aa0168a0000700006000ec016c4016aa0168a0000700006000ec00000014ec,
  0x8c000400006001704016ca010cb016aa0168a0108b0000700006000ec016c4016aa0168a0000700006000ec00000014ec000ec0004500000014ec004ec010ec000ec00000004ec010ec000ec00000,
  0x170a016ca016aa0168a00007000060008c00040000c000006018cc008cc00855016ca016aa0168a00052000070000601744016ca016aa0168a00c0a0000700006008cc00052000500008c000000148c,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0043000006018ac008ac000520174a00052000500144a000060004000020008540174a,
  0x174a0170a016aa0168a00c0a0000700006000cc00000014cc000cc017040130a012ea016ca012ca016aa012aa0168a00006008550174a016ca016aa0168a00c0a0000700006000cc00025000cc00000,
  0x18cc008cc000520002500006018cc008cc00052002500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300002000854,
  0xec00000014ec000ec016c4016aa0168a0144a0000700006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0047000006,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006700085405c2c0170a016ca016aa0168a0144a0000700006,
  0xc0a0000700006008cc00052002500008c000400006001704016ca010cb016aa0168a0108b0144a0000700006000ec00000014ec000ec016c4016aa0168a0144a0000700006000ec0004500000014ec,
  0x40000c000006018cc008cc008550174a016ca016aa0168a0144a0005200007000060010000006008cc0008c0174a0130a012ea016ca016aa012aa0168a00006008550174a016ca016aa0168a0144a,
  0x46c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a0000600040000200085405c2c0170a016ca016aa0168a0144a00007000060008c000000148c0008c,
  0x4500006018cc008cc000520002500006018cc008cc00052002500004500006018cc008cc000520174a000520002500006018cc008cc000520174a00052000500006c000000046c0106c0006c00000,
  0x8540174a0170a016ca016aa0168a0005200007000060174a00052008540174a0170a016aa0168a00c0a0005200007000060174a00052000500006c000000146c0006c000000146c0006c0004000040,
  0x142a000060186c0086c0002000c6c0186c0086c0002000c6c0186c0086c00a5000e2a0e208000060003100c2a0c208000060004000020000400085405c2c0170a016ca016aa0168a0144a0000700006,
  0x8550174a016ca016aa0168a0000700006000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0043000025000060144a14428000520000600025000060144a14428000520000600250,
  0x168a00007000060008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300122a000060186c0086c0004000020008540174a0170a016ca016aa0168a0142a0000700006000ac00874,
  0x122a00e0a00007000060174a0124a124280005200006017440170a016aa0168a0122a00c0a00007000060174a0124a124280005200006000500008c00120000060008c00875008550174a016ca016aa,
  0x6c000000146c0046c0106c0006c000000146c0046c0106c0006c004300142a0122a000060004000020000400085405c2c0174a0170a016ca016aa0168a0000700006017440170a016ca016aa0168a,
  0x16aa0168a0142a00007000060005200006008540174a0170a016ca016aa0168a00007000060174a00052008540174a0170a016aa0168a00c0a00007000060174a00052000500006c000000046c0106c,
  0x146c0046c0106c0006c000000146c0046c0106c0006c004300142a0122a00e2a0e20800006000200002000020000400085405c2c0170a016ca016aa0168a0142a0000700006008540170a016ca,
  0x142a00007000060005200006008540174a0170a016ca016aa0168a00e0a00007000060174a00052008540174a0170a016aa0168a00c0a00007000060174a00052000500006c000000046c0106c0006c,
  0x8c000000148c0048c0108c0008c004300186c0086c00a500144a0124a0000600020000200002000020000400085405c2c0170a016ca016aa0168a0142a0000700006008540170a016ca016aa0168a,
  0x148c0008c000000148c0008c0004000045000060005200045000060174a00052000500008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x600040000400004000040000400004000020000400085405c2c0170a016aa0168a0144a00c0a000520000700006008540174a0170a016aa0168a00c0a00007000060174a00052000500008c00000,
  0x600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000510082a08208000060003100006000510000600051000060084c,
  0x700006008cc0124a0005200006000ac008540174a016ca016aa0168a0000700006008cc0174a0144a0005200006000ac00040000250174a018cc008cc0124a0000600025018cc008cc0174a0144a,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520002000120000060085505c0c0174a016ca016aa0168a0000700006000ac017440172a016ca016aa0168a0124a,
  0x855016ca016aa0168a0000700006000ac008540174a016ca016aa0168a0000700006008cc0005200006000ac0004000045018cc008cc0000600025018cc008cc0124a0000600a50000ac00000004ac,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0043000020001200000605c6c0085505c0c0174a016ca016aa0168a0000700006000ac0004005c6c05c0c0172a016ca016aa0168a0124b00006,
  0x5200006002500008c0004000045018ac008ac00025000060172a0005200006018ac008ac0144a0005200025000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c00000,
  0x16aa0168a0000700006008ac000520008c000400004005cac05c2c0174a016ca016aa0168a0144b0000600855016ca016aa0168a000070000601724016ca016aa0168a0144a0000700006008cc0144a,
  0x14cc004cc010cc000cc0043000006018ac008ac000520172a00052002500124a000060005100006000400002000140000060085505c2c0172a016ca016aa0168a00007000060008c008540172a016ca,
  0x700006000cc008540172a016ca016aa0168a00c0a0000700006000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x8cc00052000500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00430000200085405c2c0174a0172a016aa0168a00c0a,
  0x16aa0168a0124a000520000700006017440172a016ca016aa0168a0124a00c0a0000700006008cc00052000500008c000000148c0008c000400004500006018cc008cc00052000250174a00006018cc,
  0xcc00000014cc004cc010cc000cc0043000006018ac008ac000520174a00052000500144a0000600040000200085405c0c0174a016ca016aa0168a0124a00007000060008c00040008540172a016ca,
  0x168a00c0a0000700006000cc00000014cc000cc008540174a016ca016aa0168a00c0a0000700006000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x6018cc008cc00052002500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00430000200085405c0c0174a0172a016aa,
  0x148c0008c00040008540174a016ca016aa0168a0144a00052000070000601724016ca016aa0168a0144a00c0a0000700006008cc00052002500008c000400004500006018cc008cc00052000250172a,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300144a0124a0000600040000200085405c2c0172a016ca016aa0168a0144a00007000060008c00000,
  0x85405c0c0174a016aa0168a0124a00c0a0005200007000060174a00052000500006c000000146c0006c000000146c0006c00040000250188c0088c000450188c0088c00a500006c000000046c0106c,
  0xa5000e2a0e208000060003100c2a0c208000060004000020000400085405c2c0172a016ca016aa0168a0144a0124a0000700006008540174a016ca016aa0168a0124a0005200007000060174a00052,
  0x174a0172a016ca016aa0168a00007000060008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300142a0102a000060186c0086c0002000c6c0186c0086c0002000c6c0186c0086c,
  0x6008540174a0172a016ca016aa0168a00e0a00007000060174a0144a1442800052000060085405c0c0174a0172a016aa0168a00c0a00007000060174a0144a144280005200006000500008c00854,
  0x148c0048c0108c0008c004300122a0102a000060186c0086c000200004001724016ca016aa0168a0144a144280005200007000060085405c0c0172a016ca016aa0168a0142a000070000600052,
  0x601744016aa0168a0122a00c0a00007000060174a0124a124280005200006000500008c00120000060008c00875008550174a016ca016aa0168a00007000060008c000000148c0048c0108c0008c,
  0x106c0006c004300142a0122a0102a000060004000020000400085405c2c0174a0172a016ca016aa0168a0122a000070000601744016ca016aa0168a0122a00e0a00007000060174a0124a1242800052,
  0x16aa0168a0122a00007000060174a000520085405c0c0174a016aa0168a0122a00c0a00007000060174a00052000500006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c,
  0xe2a0e20800006000200002000020000400085405c2c0172a016ca016aa0168a0142a0122a00007000060085405c0c016ca016aa0168a0142a0122a000070000600052000060085405c0c0174a016ca,
  0x520085405c0c0174a016aa0168a0122a00c0a00007000060174a00052000500006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004300142a0122a0102a,
  0x85405c2c0172a016ca016aa0168a0142a0122a00007000060085405c0c016ca016aa0168a0142a0122a000070000600052000060085405c0c0174a016ca016aa0168a0122a00e0a00007000060174a,
  0x108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004300186c0086c00a500144a0124a000060002000020000200002000040,
  0x16aa0168a0144a0124a00c0a0005200007000060085405c0c0174a016aa0168a0124a00c0a00007000060174a00052000500008c000000148c0008c000000148c0008c000450008c000000148c0048c,
  0x1600000600040000400004000040000400004000020000400085405c2c0172a
]
private def s10 : State := State.mk 4 19347536633520259789246714 11157179742330425178324480287807475636285189 2363511602442177295347 12635148 3510 58902408630 2363507098842545782819 4503599627436048 5445847423249353989713624309124592307712 396140812571321687972031496452 9797894147 0 [(0, 9, 0), (0, 10, 1), (0, 11, 5)]
private def w10 : List Nat := [
  0x600031000060084c00006000180084c00006001710084c00006001710084c00006001600000600160000060016000006000180084c0000600171001710184c0084c00e0a00c0a00a0a0080a00006,
  0x600a50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000510000600051000060005100a2a0a20800006000310082a08208,
  0x8cc0124a0005200006000ac000010000604c8c008550174a016aa0168a0000700006008cc0174a0144a0005200006000ac00040000250174a018cc008cc0124a0000600025018cc008cc0174a0144a,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520002000120000060085505c0c0174a0170a016aa0168a0000700006000ac017440172a016aa0168a0124a0000700006,
  0x168a0000700006000ac016840000604c8c008550174a016aa0168a0000700006008cc0005200006000ac0004000045018cc008cc0000600045018cc008cc0124a0000600a50000ac00000004ac010ac,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0043000020001200000605c6c0085505c0c0174a0170a016aa0168a0000700006000ac0004005c6c05c0c0172a0170a016aa0168a00006016aa,
  0x6000250172a0124a0000600250018ac008ac00025000060172a0005200006018ac008ac0144a0005200045000060005200006018ac008ac0144a0005200a500008c000000048c0108c0008c00000,
  0x6008ac000520008c000400004005cac05c2c0174a0170a016aa0168a00006016aa0168a000070000601724016aa0168a0144a0000700006008cc0144a0005200006002500008c000400004000045,
  0x148c0048c0108c0008c004300186c0086c00a500144a0124a00006000400002000140000060085505c2c0172a0170a016aa0168a00007000060008c01684000060546c008550172a016aa0168a00007,
  0x7000060085405c0c0174a0170a016aa0168a0124a00007000060174a00052000500008c000000148c0008c000000148c0008c000450008c000000048c0108c0008c000000048c0108c0008c00000,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430000520005000006000400004000020000400085405c2c0172a0170a016aa0168a0144a0124a00052,
  0x174a0168a00a0a0000700006008cc0174a0144a0005200006000ac00040000250174a018cc008cc0124a0000600025018cc008cc0174a0144a0000600025018cc008cc0174a0144a0124a0000600a50,
  0x144a0124a00052000060002000120000060085505c0c0174a0170a0168a00a0a0000700006000ac017440172a0168a0124a00a0a0000700006008cc0124a0005200006000ac016840000604c8c00855,
  0xa50000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00430002500002000cac018ac008ac000520124a00052000060002000cac018ac008ac000520174a,
  0xac017240168a0144a00a0a0000700006008cc0144a0005200006000ac0004000025018cc008cc0172a0124a00006000250172a018cc008cc0144a0000600025018cc008cc0172a0144a0124a00006,
  0x8ac0172a0144a0124a00052000060002000140000060085505c2c0172a0170a0168a00a0a0000700006000ac01684000060546c008550172a0168a00a0a0000700006008cc0172a0124a0005200006,
  0xe2a0e208000060003100c2a0c208000060004000040000400002000c6c0186c0086c00a500144a0124a00006000400004000040000400002000cac018ac008ac0144a00052000060002000cac018ac,
  0x25000060174a0144a0124a000520000600025000060174a0144a0124a0005200006000500008c000000048c0108c0008c000000148c0048c0108c0008c004300086c0002000c6c0186c0086c00a50,
  0x8c016a40168a0144a0005200007000060144a00052000060008c00040000400002500006000250172a0124a00006000250172a0124a0000600250000060144a0005200025000060124a0005200006,
  0x7000060174a0144a0124a00052000060085405c0c0174a0170a016aa0124a0080a00007000060174a0144a0124a0005200006000500008c016a40168a0124a0005200007000060124a0005200006,
  0x20000400085405c2c0172a0170a016aa0168a0144a0005200007000060085405c0c0174a0170a016aa0168a0124a00007000060124a00052000060085405c0c0174a0170a016aa0168a0124a00c0a,
  0x52000060008c00875008550174a0172a016aa0168a00007000060008c000250008c0142a00006000000048c0108c0008c000000148c0048c0108c0008c004300186c0086c0002000c6c0186c0086c,
  0x174a0144a00052000060085405c0c0174a0172a0170a016aa0080a00007000060174a0144a0005200006000500008c01724016aa0168a00052000070000600052000060008c0000601304016aa0168a,
  0x174a0172a0170a016aa0168a000070000600052000060085405c0c0174a0172a0170a016aa0168a00c0a00007000060174a0144a00052000060085405c0c0174a0172a0170a0168a00a0a0000700006,
  0x52000060008c00006000250008c0122a00006000000048c0108c0008c000000148c0048c0108c0008c004300186c0086c0002000040017240170a016aa0168a0144a0005200007000060085405c0c,
  0x7000060174a0124a0005200006000500008c00100000060008c008750085505c2c0172a0170a016aa0168a00052000060174a016aa0168a00007000060008c01744016aa0168a000520000700006,
  0x16aa0168a0000700006017440170a016aa0168a0124a00c0a00007000060174a0124a0005200006017440170a0168a0124a00a0a00007000060174a0124a0005200006017440170a016aa0124a0080a,
  0x124a124280005200006000500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0000600031000060004000020000400085405c2c0174a0172a0170a,
  0x601744016aa0168a0122a00c0a0000700006008ac0124a12428000520000601744016aa0168a0122a00a0a0000700006008ac0124a12428000520000601744016aa0122a0080a0000700006008ac,
  0x18ac008b5008550172a016aa0168a0000700006008ac000520004005c8c05c0c0170a016aa0168a00006016aa0168a00052000070000601744016aa0168a0122a0000700006008ac0124a1242800052,
  0x6000520085405c0c0174a0170a0168a0122a00a0a0000700006000520085405c0c0174a0170a016aa0122a0080a000070000600052000500006c00040014e4010eb016aa0168a0e6090005200006,
  0x122a00007000060085405c0c0174a0170a016aa0168a0122a0000700006000520085405c0c0174a0170a016aa0168a0122a0000700006000520085405c0c0174a0170a016aa0168a0122a00c0a00007,
  0x144a144280005200006002500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a00006000200004000140000060085505c2c0172a0170a016aa0168a,
  0x601724016aa0168a0142a00c0a0000700006008ac0144a14428000520000601724016aa0168a0142a00a0a0000700006008ac0144a14428000520000601724016aa0142a0080a0000700006008ac,
  0x18ac008b5008550174a016aa0168a0000700006008ac000520004005c8c05c2c0170a016aa0168a00006016aa0168a00052000070000601724016aa0168a0142a0000700006008ac0144a1442800052,
  0x85505c0c0174a0170a0168a00a0a00007000060174a0005200120000060085505c0c0174a0170a016aa0080a00007000060174a00052000500006c00040012e4010eb016aa0168a0e6090005200006,
  0x168a0142a0000700006000520000600120000060085505c0c0174a0170a016aa0168a00007000060174a00052001200085505c0c0174a0170a016aa0168a00c0a00007000060174a000520012000006,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000400085405c2c0172a0170a016aa0168a0142a0000700006001200000605c8c0085505c0c0170a016aa,
  0x124a1442812428000520000600025000060144a0124a1442812428000520000600025000060144a0124a14428124280005200006000500088c0002000c8c0188c0088c00a500006c000000046c0106c,
  0x188c0088c00040000400002500006000250124a1242800006000250124a1242800006000250124a124280000600250000060144a144280005200025000060124a12428000520000600025000060144a,
  0x124a12428000520000600001000060144a0124a1442812428000520000600001000060144a0124a1442812428000520000600001000060144a0124a14428124280005200006000500088c0002000c8c,
  0x174a000520085405c0c0174a0170a016aa0122a0080a00007000060174a00052000500006c000400002000c8c0188c0088c0002000c8c0188c0088c0004000025000060144a14428000520002500006,
  0x85405c0c0174a0170a016aa0168a0122a00007000060174a000520085405c0c0174a0170a016aa0168a0122a00c0a00007000060174a000520085405c0c0174a0170a0168a0122a00a0a0000700006,
  0x146c0046c0106c0006c004300142a0122a000060002000020000400085405c2c0172a0170a016aa0168a0142a0122a00007000060085405c0c0170a016aa0168a0142a0122a00007000060005200006,
  0x5c0c0174a0170a0168a0122a00a0a00007000060174a000520085405c0c0174a0170a016aa0122a0080a00007000060174a00052000500006c000000046c0106c0006c000000046c0106c0006c00000,
  0x5c2c0172a0170a016aa0168a0142a0122a00007000060085405c0c0170a016aa0168a0142a0122a000070000600052000060085405c0c0174a0170a016aa0168a0122a00007000060174a0005200854,
  0x124280005200006000500006c000000046c0106c0006c000000146c0046c0106c0006c004300122a0000600031000060003100e2a0e208000060003100c2a0c208000060002000020000200004000854,
  0x5c8c05c0c0170a016aa0168a00006016aa0168a00052000070000601744016aa0168a0122a00c0a0000700006008ac0124a12428000520000601744016aa0168a0122a0080a0000700006008ac0124a,
  0x16aa0168a0122a00c0a0000700006000520085405c0c0174a0170a016aa0122a0080a000070000600052000500006c00040008b40106c00075008550172a016aa0168a0000700006008ac0005200040,
  0x106c0006c004300142a00006000200004000140000060085505c2c0172a0170a016aa0168a0122a00007000060085405c0c0174a0170a016aa0168a0122a0000700006000520085405c0c0174a0170a,
  0x16aa0168a0142a00c0a0000700006008ac0144a14428000520000601724016aa0168a0142a0080a0000700006008ac0144a144280005200006002500006c000000046c0106c0006c000000146c0046c,
  0x80a00007000060174a00052000500006c00040008b40106c00075008550174a016aa0168a0000700006008ac000520004005c8c05c2c0170a016aa0168a00006016aa0168a00052000070000601724,
  0x605c8c0085505c0c0170a016aa0168a0142a0000700006000520000600120000060085505c0c0174a0170a016aa0168a00c0a00007000060174a0005200120000060085505c0c0174a0170a016aa,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004300086c00a500142a0122a0000600020000400085405c2c0172a0170a016aa0168a0142a000070000600120,
  0x6000500008c0004000025000060144a144280005200025000060124a12428000520000600001000060144a0124a1442812428000520000600001000060144a0124a1442812428000520000600050,
  0x85405c0c0174a0170a016aa0168a0122a00c0a00007000060174a0144a0124a144281242800052000060085405c0c0174a0170a0168a0122a00a0a00007000060174a0144a0124a144281242800052,
  0x86c0002000c6c0186c0086c00020000400085405c2c0172a0170a016aa0168a0144a0122a144280005200007000060085405c0c0170a016aa0168a0142a0122a00007000060124a124280005200006,
  0x7000060174a00052000500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000400002000c6c0186c0086c0002000c6c0186c,
  0x52000060085405c0c0174a0170a016aa0168a0122a00007000060174a000520085405c0c0174a0170a016aa0168a0122a00c0a00007000060174a000520085405c0c0174a0170a016aa0122a0080a,
  0x1600000600160000060016000006000200002000020000200002000020000400085405c2c0172a0170a016aa0168a0142a0122a00007000060085405c0c0170a016aa0168a0142a0122a0000700006,
  0x160000060016000006001600000600160000060016000006
]
set_option maxHeartbeats 0 in
private lemma start0 : c4HiLeaves.take 4 = [s0, s4, s5, s10] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (c4HiLeaves.take 4) certs = true := by
  have h0 : chkP s0 2218 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 3781 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2695 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 2980 w3 [s2] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_cons.mpr ⟨r2, List.forall_mem_nil _⟩)
  have h4 : chkP s4 791 w4 [s1, s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩)
  have h5 : chkP s5 12 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 3984 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 3870 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 3202 w8 [s6, s7] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩⟩)
  have h9 : chkP s9 5101 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 1930 w10 [s8, s9] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩⟩)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 :=
  out0
