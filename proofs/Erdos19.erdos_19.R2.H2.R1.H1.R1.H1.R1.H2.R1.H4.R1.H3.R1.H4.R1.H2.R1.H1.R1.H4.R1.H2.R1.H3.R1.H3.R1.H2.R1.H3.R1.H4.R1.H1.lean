import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  c4HiLeaves checkStates
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private subLeaves10 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open E19K6Cert E19K6Split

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

private def s0 : State := State.mk 4 9868189306132509736398851133735443236344058 12431197007199931460061579844179174759116549 3286705672921919992819 12635148 44244221366 50312175030 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w0 : List Nat := [
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00850001110000600051000060005100006,
  0x400000100006008cc00052000060002000ccc018cc008cc000060002001ccc008cc000060002000ccc018cc008cc0144a000520000600a5000025000060002500006000250144a000520000600250,
  0x600250000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac,
  0x25000ac000400000100006008cc00052000060002000ccc018cc008cc000060002001ccc008cc000060002000ccc018cc008cc0144a000520000600a5000025000060002500006000250144a00052,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a500168400007000060088c0006000000014ac000ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0004000025000060002500006000250144a0000600250000ac00000,
  0x88c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00025000ac0004000025000060002500006000250144a0000600250000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x5c2c0172a0170a0168a000060174a0170a0168a0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006,
  0x2001c8c00c8c0188c0088c0085000e6a0e60800006000710000600071000060007100006000400006000000014ac000ac000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006,
  0x8c004700146a000060004000025000060088c0002000c8c0188c0088c000250106c000750108a0088c0002001c8c0088c0002001c8c00c8c0188c0088c00a5000001000060088c0002001c8c0088c,
  0x18ac008ac0085000006001110108a000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c,
  0x18b40008c0106c0007500006000510014000006008ac0008c0106c00075000060002001cac00cac018ac008ac00a500002001cac008ac0014000006008ac0008c0106c00075000060002001cac00cac,
  0x2001cac008ac0002001cac00cac018ac008ac000740144a1464800006018b40008c0106c000750124a124280000600040010740007500006000520000601074000750000600052000060025000006,
  0x88c00a500002001c8c0088c0002001c8c0088c0002000c8c0188c0088c008500146a00e6a0e608000060006000060000000148c0008c0010000100000060009400075000060008c0006c0000600040,
  0x2001c8c00c8c0188c0088c008500146a00e6a0e608000060006000060000400002001c8c0088c0002001c8c00c8c0188c0088c018940106c000750108a0088c0002001c8c0088c0002000c8c0188c,
  0x600006000060000400002001c8c0088c0002001c8c00c8c0188c0088c018940106c000750108a0088c0002001c8c0088c0002001c8c00c8c0188c0088c00a500002001c8c0088c0002001c8c0088c,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac004700088c000250088c0002000c8c0188c0088c00a500168400007000060088c000250088c0002000c8c0188c0088c00850000060006c00006,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x88c0002000c8c0188c0088c0006000000014ac000ac001530000700006000ac00025000ac0004000025000060002500006000250000600250000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x4cc010cc000cc0047000006002500088c0002000c8c0188c0088c00a500168400007000060088c0124a12428000060002000c8c0188c0088c008500000600100001000000600100000060004000025,
  0x10cc000cc0067000000014cc000cc000250124a124280005200006000cc000450144a0005200006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0xa0a00007000060108400a0a0000700006000900108a000060011100000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x108400a0a00007000060108400c0a00a0a00007000060108400a0a0000700006002900108400a0a00007000060108400a0a00007000060108400a0a00007000060108400c0a00a0a000070000601084,
  0x10ec000ec00690000250124a124280005200006000ec000450144a0005200006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004900108400a0a0000700006,
  0xe6080000600cec008ec00073000070000600cec008ec00890000250124a124280005200006000ec000450144a0005200006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x5200006000cc00100001000000600100000060002500006000cc0088c0006c000060008000140000cc0106c0007500e6a0e60800006008ec000450146a00006008ec018940106c000750146a00e6a,
  0x45000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700144a00052000060006000000014cc000cc000250124a124280005200006000cc000450144a,
  0x600025000060088c000060007100000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc,
  0x290010840144a0000700006010840144a0122a0000700006010840144a0000700006010840144a00c0a0000700006010840144a00a0a0000700006010840144a0000700006000900108a0000600111,
  0x14ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00490010840144a0000700006010840144a00c0a0000700006010840144a00a0a0000700006010840144a0000700006,
  0x800107400075000060000100006008ec0089000000014ec000ec00045000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0069000000014ec000ec00045000ec,
  0x88c0124a12428000060002000c8c0188c0088c0144a00006000400006000000014cc000cc00000014cc000cc00045000cc000600006000060001000010000006001000000600025000060088c00006,
  0x67000000014ac000ac000b40188c008950174a0172a0170a0168a0000700006000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470,
  0x188c008950174a0172a0170a0168a0000700006000ac00000014ac000ac0002500000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a1242800006000400006000000014ac000ac000b4,
  0x2000cac018ac008ac00a5000025008ac0002000cac018ac008ac00850000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000000,
  0x700006010840144a0000700006010840144a00c0a0000700006010840144a00a0a0000700006010840144a0000700006000900108a0000600111000060002500006008ac000060007100025008ac,
  0x490010840144a0122a0000700006010840144a0000700006010840144a00c0a0000700006010840144a00a0a0000700006010840144a000070000600290010840144a0000700006010840144a0122a,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x600006000100001000000600100000060002500006008ac00006000800009400075000060000100006008cc000010000600ccc008cc0002001ccc00ccc008cc0089000000014cc000cc00000014cc,
  0xc8c0188c0088c00a50017040168a00007000060088c0002000c8c0188c0088c0085000006000510000600051000060004000060000000148c0008c000000148c0008c000000148c0008c0004000060,
  0x600000014cc004cc010cc000cc0000600000014cc004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00470000060108400007000060007100006001110005200006002500088c00020,
  0xcc0000600000014cc004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc00e6a0e6080000600001000cc00e6a0e608,
  0xec00000014ec004ec000ec00490010a40000700006010a40000700006010a40000700006010a400c0a00007000060000200006010a4000070000600090010aa000060011100000014cc004cc010cc,
  0x600006000ec0000600000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec00690010740007500006000250000600006000ec0000600000014ec004ec000ec00000014ec004ec,
  0x1000cc00e6a0e60800006001000010000006010740007500006000cc0088c0006c00006000800000100006008ec000800000600cec008ec0002001cec00cec008ec0089001074000750000600025,
  0xcc00000004cc010cc000cc0047000006001110000600111000520000600100001000000600025000060088c0006c000060006000060000600006000000014cc000cc00001000cc00e6a0e60800006,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x14ec004ec000ec004900002500025000250029000025000250002500025000900088c0000600111000060011100000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x600cec008ec000060000100006008ec00006000800000600cec008ec0000600a9000025000ec00000014ec004ec000ec00000014ec004ec000ec0069000025000ec00000014ec004ec000ec00000,
  0x600025000060088c0006c000060010000100000060006000000014cc000cc00025000cc00025000cc00100010740007500006000cc0088c0006c0000600140000cc000750006c000060008000080,
  0x60174a0170a0168a0000700006000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c000400010000100,
  0x111000060025000000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000010000605c2c0172a0170a0168a,
  0x172a0170a0168a000060174a0170a0168a0000700006000ac00025000ac000400002500006000060005200006015040168a001120005200007000060010000100000060002500006000060002500006,
  0x18ac008ac008500008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a1242800006000400006000000014ac000ac000010000605c2c,
  0x148c0008c000400000100006008ac000950174a0172a0170a0168a0000700006008ac00025008ac00001008ac0002000cac018ac008ac00a50017040168a0000700006008ac00001008ac0002000cac,
  0x700006008ac00025008ac0002000cac018ac008ac008500000600111000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067000000,
  0x14ec004ec000ec004900002500025000250029000025000250002500025000900005200006000250005200006002500000600111000060011100025008ac0002000cac018ac008ac00a5001084,
  0x800000600cec008ec00006000e000006008ec00006000800000600cec008ec0000600a9000000014ec000ec00001004ec000ec00000014ec004ec000ec0069000000014ec000ec00001004ec000ec,
  0x8ac0002000cac018ac008ac008500008c000000148c0008c00100001000000600025000060008c0006c000060004000025008ac0010000100000060010000025008ac0008c0006c000060004000080,
  0x600060000000148c0008c000400000100006008ac000950174a0172a0170a0168a0000700006008ac00025008ac00001008ac0002000cac018ac008ac00a50017040168a0000700006008ac00001,
  0xac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0085000111017440170a0168a146490000700006001560144a,
  0x14ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac,
  0x10ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a5000060,
  0x2000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c000250088c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c0085000006001110000600040,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac,
  0x60000600006000040000010000600001000060000100006002500146a00e6a0e60800006000b40088c00075010aa00006000b40088c000750108a000060007100000004ac010ac000ac00000014ac,
  0x88c0002000c8c0188c0088c0085000006001000010000006000740e609000060007500006001000010000006000400002000c8c0188c0088c0006000000014ac000ac00000014ac000ac00025000ac,
  0x10ac000ac00000004ac010ac000ac004700124a1242800006000510088c0002000c8c0188c0088c0002000c8c0188c0088c00a50017040168a00007000060088c0124a12428000060002000c8c0188c,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x750006c0000600040000250005200006000250005200006002500088c000060011100006001110000600111000060011100000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x14ac000ac00100001000000600100000060002500006000ac0088c0006c000060010000100000060002500006000ac0088c0006c000060010000025000ac0088c0006c000060000100006000ac,
  0xac00045000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000006001110144a000060006000000014ac000ac00025000ac,
  0x111000060011100000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac,
  0x10000040000250005200006000250005200006000250005200006002500088c0000601074000750000600040000250005200006000250005200006000250005200006002500088c000060011100006,
  0x520000600250000060088c000060006000000014ac000ac00000014ac000ac00045000ac0010000100000060004000025000520000600025000520000600025000520000600250000060088c00006,
  0x14ac004ac010ac000ac00000004ac010ac000ac004700088c0124a12428000060002000c8c0188c0088c0144a0000600100001000000600100000060004000025000520000600025000520000600025,
  0x14ac004ac010ac000ac0067000000014ac000ac000b40188c008950174a0172a0170a0168a0000700006000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0xb40188c008950174a0172a0170a0168a0000700006000ac00000014ac000ac0002500000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700144a0124a1242800006000400006000000014ac000ac,
  0x2000cac018ac008ac00850000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00000,
  0x52000060029000025000060002500025000250002500045000900000600111000060011100025008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025008ac0002000cac018ac008ac,
  0x4cc000cc00000014cc004cc000cc0069000000014cc000cc00000014cc000cc000250108a004cc000cc000250108a004cc000cc00000014cc004cc000cc00490000250005300053000250004500025,
  0xccc008cc0000600a90010840000700006008cc0000600025008cc000010000600ccc008cc000010000600ccc008cc0089000000014cc000cc00000014cc000cc000250108a004cc000cc000250108a,
  0x2500006008ac000060010000100000060002500006008ac00006000800000100006008cc00006000800000600ccc008cc000060000100006008cc00006000800000600ccc008cc000060008000006,
  0x88c00a500002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a12428000060004000060000000148c0008c000000148c0008c000000148c0008c000400010000100000060010000006,
  0x67000000014ac000ac00000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c,
  0x400002500052000060002500052000060025000006001110000600111000060011100000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x4000040000400006000000014ac000ac00000014ac000ac00000014ac000ac00100001000000600025000060088c0000600100001000000600100000250088c00006
]
private def s1 : State := State.mk 4 9868189305483472629081997680169131193094394 12431197007199931421375953616511041167994629 3286705669623385109491 12635148 44243959222 50312437174 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w1 : List Nat := [
  0x6001310088c0002001c8c0088c0002000c8c0188c0088c00a500168400007000060088c0002000c8c0188c0088c00850001110000600051000060005100e2a0e208000060003100c2a0c20800006,
  0x168a0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0012000120000060000100006008950000600001008950128a,
  0xac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac008950174a0170a,
  0x106c000750108a0088c0002000c8c0188c0088c00a5000001000060088c0002000c8c0188c0088c0085000006000400006000000014ac000ac0000100006000ac008950174a0170a0168a0000700006,
  0x6001110088c0002000c8c0188c0088c00a500002000c8c0188c0088c008500144a0124a000060010000100000060002500006000750006c000060004000025000060088c00001000060088c00025,
  0x2000c8c0188c0088c00a50017040168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c008500011100006000510000600040000400010001074000750000601074000750108a,
  0x14ac004ac010ac000ac00000004ac010ac000ac004700088c000250144a00006000400002500052000060002500052000060025000006000510088c0002001c8c0088c0002000c8c0188c0088c,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac008950174a0170a0168a0000700006000ac0000100006000ac00000004ac010ac000ac,
  0x88c0002000c8c0188c0088c0085000006000400006000000014ac000ac0000100006000ac008950174a0170a0168a0000700006000ac0000100006000ac00000004ac010ac000ac00000014ac004ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a50016840108a00007000060088c0002000c8c0188c,
  0xac0106c000750108a000060007100000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac,
  0xac00025000ac00025000ac0006000060000600010000100000060000100006000ac000750006c00006010840146b0000700006000ac0106c00075010aa000060011100006010840146b0000700006,
  0xc8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a000060010000100000060002500006000750006c0000600040000250088c000250088c0006000000014ac,
  0x10ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00020,
  0x10000100000060107400075000060004000025000520000600025000520000600250000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c0085000111000060005100006000510142a0000600018000400004000040000400006000000014ac000ac00000014ac000ac00000014ac000ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x88c0002000c8c0188c0088c00a500002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470,
  0x6001110088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x6000400002000c8c0188c0088c00100001000000600025000060006c0000600060000600002500e6a0e6080000600001000060088c0000600001000060088c00006000710000600025000060088c,
  0x108a0088c0002001c8c0088c0002001c8c00c8c0188c0088c00a500002000c8c0188c0088c0002001c8c0088c0002001c8c00c8c0188c0088c0085000e6a0e608000060007100006000710000600071,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000006000400002000c8c0188c0088c00001000060088c008940106c00075,
  0x18ac008ac00a500002001cac00cac018ac008ac0014000006008ac0008c0106c00075000060002001cac00cac018ac008ac0085000006001110108a000000048c0108c0008c000000148c0048c0108c,
  0x8ac0008c0006c00006008b40008c000750006c0000601074000750000600111000060011100006008b40008c0106c0007500006000510014000006008ac0008c0106c00075000060002001cac00cac,
  0x60009400075000060008c0006c00006000400002001cac00cac018ac008ac0002001cac008ac00006000740144a1442800006008b40008c0106c000750124a126480000600100000060000100006,
  0x88c0002001c8c0088c0002000c8c0188c0088c00a500002001c8c00c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0085000e6a0e608000060006000060000000148c0008c0010000100,
  0x2001c8c00c8c0188c0088c0002001c8c0088c0002001c8c00c8c0188c0088c0085000e6a0e608000060006000060000400002001c8c00c8c0188c0088c0002001c8c0088c008940106c000750108a,
  0x188c0088c00850000060006c00006000600006000060000400002001c8c00c8c0188c0088c0002001c8c0088c008940106c000750108a0088c0002001c8c0088c0002001c8c00c8c0188c0088c00a50,
  0x6000400002000c8c0188c0088c000250088c00040000250000600025000060002500006002500088c000250088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c,
  0x10cc000cc00000014cc004cc010cc000cc0047000006002500088c0002000c8c0188c0088c00a500002000c8c0188c0088c0124a000060002000c8c0188c0088c008500000600100001000000600100,
  0x14cc004cc010cc000cc0067000000014cc000cc000250124a0005200006000cc010d4000d5000060144a144280005200006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x60108400a0a00007000060108400a0a0000700006000900108a000060011100000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x60108400a0a00007000060108400c0a00a0a00007000060108400a0a000070000600290010840142a00a0a00007000060108400a0a00007000060108400a0a00007000060108400c0a00a0a00007,
  0x10ec000ec00690000250124a0005200006000ec01074000750144a144280005200006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004900108400a0a00007,
  0x600cec008ec00073000070000600cec008ec00890000250124a0005200006000ec01074000750144a144280005200006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x144280005200006000cc0010000100000060010000006010740007500006000cc0088c0006c0000600080008940106c0007500e6a0e60800006008ec0004500006008ec008940106c0007500e6a0e608,
  0x144a14428000060004000100001000000601074000750000601074000750108a00006001110144a1442800052000060006000000014cc000cc000250124a0005200006000cc010d4000d5000060144a,
  0x2000c8c0188c0088c00a50000250088c0002000c8c0188c0088c008500144a0124a1442800006000400002000c8c0188c0088c0124a0000600040000250005200006000250005200006002500088c,
  0xc8c0188c0088c0002000c8c0188c0088c008500000600051000060005100006000400004000100001000000600001000060088c0007500006000010088c000750108a00006001110088c000250088c,
  0xcc0000600000014cc004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00470000060108400007000060007100006001110005200006002500088c0002000c8c0188c0088c00a5000020,
  0x10cc000cc00e6a0e6080000600000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc00e6a0e60800006000d4000cc00e6a0e6080000600000014cc004cc010cc,
  0x10a40142a0000700006010a40000700006010a40000700006010a400c0a00007000060000200006010a4000070000600090010aa000060011100000014cc004cc010cc000cc0000600000014cc004cc,
  0x8ec0012000006008ec000060000100006008ec0108400e6a0e608000070000600cec008ec0002001cec00cec008ec00a900000100006008ec000010000600cec008ec0002001cec00cec008ec00890,
  0x6000000150c0050c0010c00006000000150c0050c0010c0000600690000ec00120000ec0000600000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec00490000010000600cec,
  0x14cc000cc00001000cc00e6a0e60800006000d4000cc00e6a0e60800006001000010000006010740007500006000cc0088c0006c000060008000080001200010c00006000000150c0050c0010c,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000006001110000600111000520000600100001000000600025000060088c0006c0000600060000600006000060,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000,
  0x69000001000ec00000014ec004ec000ec00000014ec004ec000ec004900002500025000250029000025000250002500025000900088c0000600111000060011100000014cc004cc010cc000cc00000,
  0x88c0006c0000600894000750006c00006000800012000006008ec000060000100006008ec00006000800000600cec008ec0000600a9000001000ec00000014ec004ec000ec00000014ec004ec000ec,
  0x25000006001310011100006001310088c0004000100001000000600025000060088c0006c000060010000100000060006000000014cc000cc00025000cc00025000cc00100010740007500006000cc,
  0x2000c8c0188c0088c00120001200000600025000060088c0000600100001000000600001000060006c0000600001000060128a0000600120001200000600040000250005200006000250005200006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00850017240170a0168a12649001320000700006001360124a0000600040,
  0x25000ac00000014ac000ac0002500000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac,
  0xac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c0006000000014ac000ac,
  0x14ac000ac00025000ac00000014ac000ac0002500000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000006001110088c00060,
  0xb40007500006000ac0088c0006c0000600894000750006c00006000250088c00006001110000600111000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x8c00470001110144a1442800006000400002000c8c0188c0088c00100001000000600025000060088c0006c000060006000000014ac000ac00025000ac00000014ac000ac00100001000000600100,
  0x250008ac0002001cac008ac00001008ac0002000cac018ac008ac00a5000001008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c0004000040000250005200006000250005200006000250005200006,
  0x520000600025000520000600025000520000600250008ac0002001cac008ac00001008ac0002000cac018ac008ac00a5000001008ac0002000cac018ac008ac008500008c000000048c0108c0008c,
  0xac00000004ac010ac000ac004700088c000250088c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c008500000600060000000148c0008c000000148c0008c000400004000025,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac,
  0xac00000014ac000ac00025000ac000600006000060001000010000006000b40088c0007500006000b40088c00075010aa000060011100006000b40088c000750108a000060007100000004ac010ac,
  0x88c00a500002000c8c0188c0088c0124a000060002000c8c0188c0088c0002000c8c0188c0088c0085000006001000010000006000740e60900006000750000600040000250088c0006000000014ac,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000006001110124a00006000510088c0002000c8c0188c0088c0002000c8c0188c,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac,
  0x14ac000ac001000010000006010740007500006000ac0088c0006c0000600100010740007500006000ac0088c0006c0000600894000750006c00006000250088c000060011100006001110000600111,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700144a1442800006001000010000006001000000600025000060088c0006c000060006000000014ac000ac00025000ac00000,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac,
  0x60000400000100006000010000600001000060025000e6a0e608000060107400075010aa0000601074000750108a00006000710000600111000060011100000014ac004ac010ac000ac00000004ac,
  0x5200006002500088c0144a14428000060006000000014ac000ac00000014ac000ac00025000ac00100001000000600100000060107400075000060010000100000060107400075000060006000060,
  0x88c00a50000250088c0002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a1442800006000400002000c8c0188c0088c0124a000060004000025000520000600025000520000600025,
  0xac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c000250088c0002000c8c0188c0088c0002000c8c0188c,
  0x600250000060011100000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac,
  0xec00000014ec000ec00001004ec000ec00000014ec004ec000ec004900002500006000250002500290000250000600025000060002500025000250009000052000060002500052000060002500052,
  0x8ec000060000100006008ec000060000100006008ec00006000800000600cec008ec0000600a9000000014ec000ec00000014ec000ec00001004ec000ec00000014ec004ec000ec0069000000014ec,
  0x88c008500144a0124a144280000600040000400006000000014ac000ac00000014ac000ac00000014ac000ac0010000100000060010000006000b40088c00075000060004000080000800000600cec,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c,
  0x4cc010cc00550000060011100000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac,
  0xccc008cc00950010840124a0000700006014cc010cc00000004cc010cc00000004cc010cc00000004cc010cc00750010840124a0000700006014cc010cc00000004cc010cc00000004cc010cc00000,
  0x6008cc00006001400000600ccc008cc00006001400000600ccc008cc0000600b500014000006001400000600140001400014000140001500000600025008cc000010000600ccc008cc0000100006,
  0x4000040000400006000000014ac000ac00000014ac000ac00000014ac000ac001000010000006010740007500006001400000100006008cc0000600001
]
private def s2 : State := State.mk 4 9868191964588501306221152208383824510537978 12431197007199931460071024577144914049806085 3305152413697094661107 12635148 45451918774 50312437174 2363490210343943410019 292733975779082780 5445847098889256656315426201293116443652 83441912337585486388456585334620928 9680454227 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2), (1, 3, 0)]
private def w2 : List Nat := [
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc0085000006001110000600111000060011100111000320000600230,
  0x470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00060,
  0x18cc008cc0002000ccc018cc008cc0085000006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x18cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x1442900007000060015601504010aa0108a144290000700006000750e609000f601504014cb010aa0108a144290000700006000750c609000d60006c00006000400002000ccc018cc008cc0002000ccc,
  0x8ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc0067001504010aa0108a,
  0x700006000cc000400002000cec018ec008f5008ec0002000cec018ec008ec008f4008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008f5,
  0x25008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000d5000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc0047001084,
  0x400002000cec018ec008f5008ec0002000cec018ec008ec008f4008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec,
  0x25008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc,
  0xec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc008500000600111000060006000000014cc000d5000cc000400002000cec018ec008f5008ec0002000cec018ec008ec008f4008ec,
  0xec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec,
  0x2000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec,
  0xccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025,
  0x8ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090c609000750e609000f6015040108a144290000700006001560006c000060004000020,
  0x2001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec,
  0x850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470010840000700006000cc000400002000cec018ec008ec0002000cec018ec008ec,
  0x1cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec,
  0xcec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec00020,
  0x700006001560006c000060006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec00020,
  0x2000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090e609000750c609000d6015040108a14429,
  0xcec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec,
  0xcec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470010840000700006000cc0004000020,
  0x18ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec00020,
  0x25008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec,
  0x8cc0002000ccc018cc008cc008500000600111000060011100006001000006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x18cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x8cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x4cc010cc000cc00000004cc010cc000cc00670000740ec090c609000750e609000f601504010aa0168a144290000700006001560006c00006000400002000ccc018cc008cc0002000ccc018cc,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc,
  0x4cc010cc000cc00000004cc010cc000cc0047001504010ca010aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025,
  0x8ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x25008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec,
  0x400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090e609000750c609000d601504010aa0168a144290000700006001560006c000060006000000014cc000d5000cc,
  0x25008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047001504010ea010aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec,
  0x2000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000,
  0x8ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec,
  0x14cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec,
  0x8ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670015040168a14429000070000600156000060006c00006001000006000000,
  0x8ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec,
  0x18ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047001504010ea010ca0168a0000700006000cc000400002000cec018ec,
  0x18ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec,
  0x18ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec,
  0x18cc008cc008500000600111000060010000100000060006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec,
  0x4ec010ec000ec00470008cc00065008cc00065008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00065008cc00065008cc0002000ccc018cc008cc0002000ccc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00065000ec00065000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x6000250000600025000060002500006002700000600045000060004500006000600002500006000250000600025000060002500006002700000600250008cc0000600111008cc000060011100000,
  0x6000400002000ccc018cc008cc0002000ccc018cc008cc0006000065000ec00065000ec00100000f40007500006000ec008cc0006c00006000f40007500006000ec0006c00006000400006000025,
  0x25008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00850000060006c,
  0x8cc0002000ccc018cc008cc00850000060006c00006001000010000006000400002000ccc018cc008cc0002000ccc018cc008cc00040000250000600025000060002500006000250000600250008cc,
  0x25000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc,
  0x47000006000d1008cc0002000ccc018cc008cc0002000ccc018cc008cc0085000032000060010000100000060010000006000400002000ccc018cc008cc0002000ccc018cc008cc000400002500006,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470000060006000000014ec000ec00025000ec00025000ec00065,
  0x2000ccc018cc008cc00a500002000ccc018cc008cc000c0000c0000c00006000000014ec000ec00025000ec00025000ec0002500000004ec010ec000ec00000004ec010ec000ec0067000000014ec,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006000d1008cc0002000ccc018cc008cc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470000060006000000014ec000ec00025000ec00025000ec0006500000004ec010ec000ec00000004ec010ec000ec,
  0x8cc000c0000c0000c00006000000014ec000ec00025000ec00025000ec0002500000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00065000ec00065000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006001110000600111,
  0x6000400006000025000060002500006000250000600270000060004500006000450000600060000250000600025000060002500006002700000600250008cc0000600111008cc000060011100000,
  0x8cc0006c00006001000004000025000060002500006000250000600025000060025000006008cc0006c000060006000000014ec000ec00065000ec00065000ec00100000f40007500006000ec0006c,
  0x20000400002000ccc018cc008cc0002000ccc018cc008cc0010000100000060004000025000060002500006000250000600025000060025000006
]
private def s3 : State := State.mk 4 9868191964588501306221152208383824510537978 12431197007199931460071024577144914049806085 3305152413765814137843 12635148 45451918774 50312437174 2363490210412662624611 292733975779082780 5445847098889256665760159166894968146948 83441912337585486388456585334620928 9680715859 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2), (1, 6, 0)]
private def w3 : List Nat := [
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc0085000006001110000600111000060011100111000320000600230,
  0x470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00060,
  0x18cc008cc0002000ccc018cc008cc0085000006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x18cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x108a1442900007000060015601504010aa0108a144290000700006000750e609000f601504010aa0108a144290000700006000750c609000d60006c00006000400002000ccc018cc008cc0002000ccc,
  0x8f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc0067001504010aa,
  0x10840000700006000cc000400002000cec018ec008f5008ec0002000cec018ec008ec008f4008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec,
  0x8ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000d5000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc00470,
  0xcc000400002000cec018ec008f5008ec0002000cec018ec008ec008f4008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025,
  0x8ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850,
  0x10ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc008500000600111000060006000000014cc000d5000cc000400002000cec018ec008f5008ec0002000cec018ec008ec008f4,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00670,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000,
  0x2000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec,
  0x18ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090c609000750e609000f6015040108a144290000700006001560006c0000600040,
  0x8ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec,
  0x8ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470010840000700006000cc000400002000cec018ec008ec0002000cec018ec,
  0x2001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec,
  0x2000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec,
  0x144290000700006001560006c000060006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090e609000750c609000d6015040108a,
  0x2000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025,
  0x2000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470010840000700006000cc00040,
  0xcec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec,
  0x8ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc0004000020,
  0x18cc008cc0002000ccc018cc008cc008500000600111000060011100006001000006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x18cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090c609000750e609000f601504010aa0168a144290000700006001560006c00006000400002000ccc018cc008cc0002000ccc,
  0x25008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc,
  0xcc00000004cc010cc000cc00000004cc010cc000cc0047001504010ca010aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec,
  0x18ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc,
  0x8ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec,
  0xcc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670000740ec090e609000750c609000d601504010aa0168a144290000700006001560006c000060006000000014cc000d5,
  0x8ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047001504010ea010aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc,
  0x18ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025,
  0x14cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec,
  0x18ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670015040168a14429000070000600156000060006c000060010000060,
  0x18ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec,
  0xcec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047001504010ea010ca0168a0000700006000cc000400002000cec,
  0xcec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00020,
  0xcec018ec008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec00020,
  0xccc018cc008cc008500000600111000060010000100000060006000000014cc000d5000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec00020,
  0x4ec010ec000ec00470008cc00065008cc00065008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00065008cc00065008cc0002000ccc018cc008cc00020,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00065000ec00065000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x45000060004500006000600002500006000250000600025000060002500006000250000601704010ea010ca010aa0108a00c0a0000700006000700000600250008cc0000600111008cc0000600111,
  0x100000f40007500006000ec008cc0006c00006000f40007500006000ec0006c00006000400006000025000060002500006000250000600025000060002500006000250000600070000060004500006,
  0x18cc008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00850000060006c00006000400002000ccc018cc008cc0002000ccc018cc008cc0006000065000ec00065000ec,
  0x2000ccc018cc008cc000400002500006000250000600025000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc,
  0xccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00850000060006c00006001000010000006000400002000ccc018cc008cc,
  0x6000400002000ccc018cc008cc0002000ccc018cc008cc000400002500006000250000600025000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc008cc00020,
  0x18ec008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000072000320000600100001000000600100,
  0x8ec0002000cec018ec008ec00a500002000cec018ec008ec00025000060172a0170a0168a00072000070000600e0a00072008ec000250172a0170a0168a000070000600c0a00072008ec0002000cec,
  0x600e6a00c6a0e6080c608000720000600070008ec00025000060172a0170a0168a00072000070000600e0a00072008ec000250172a0170a0168a000070000600c0a00072008ec0002000cec018ec,
  0x174a0172a0170a0168a00e6a0e608000720000700006008f40106c000750172a0170a0168a00e0a00c0a000070000600c6a0c6080007200006000010000600e6a00c6a0e6080c608000720000600001,
  0x2000cec018ec008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec00060000010000600e6a00c6a0e6080c6080007200006000c0008ec000d500075,
  0xa500002000cec018ec008ec00001000060508c0174a000060170a0150b0168a0142a000070000600e0a00072008ec000200508c0174a000060170a0150b0168a0142a000070000600c0a00072008ec,
  0x174a000060170a0150b0168a0142a000070000600e0a00072008ec000200508c0174a000060170a0150b0168a0142a000070000600c0a00072008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x150b0168a0142a00e0a00c0a000070000600c6a0c6080007200006000010000600e6a00c6a0e6080c6080007200006000010000600e6a00c6a0e6080c608000720000600070008ec00001000060508c,
  0x320000600060000400002000cec018ec008ec0002000cec018ec008ec00060000010000600e6a00c6a0e6080c6080007200006017440170a0168a00e6a0142a0e608000720000700006000740170a,
  0x1720000600000004ec010ec001720000600570000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec000720007000072,
  0x20000600016000000004ec010ec001720000600000004ec010ec00172000060077000000004ec010ec001720000600000004ec010ec
]
private def s4 : State := State.mk 4 9868191964588501306249491018404112466596090 12431197007199931460061579845868024887881477 3305152416995361108979 12635148 45452209590 50312179126 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w4 : List Nat := [
  0x6000330000601684000320000700006002300003000000014ac000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac006300168a0088c00850000060005100006,
  0x2000c8c0188c0088c00020016840108b000070000600020016840108b00072000320000700006016840007200032000070000600033000060023001684000070000600020016840108b0003200007,
  0x6000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc004700000600111001110000600071016840108a001120000700006001160011100006000710005200006002500088c00a50,
  0xec00000004ec010ec004b000001000060000100006000010000600001000060000100006002b0000010000600001000060000100006000010000600001000060000100006000b0000cc0000100006,
  0x600001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec,
  0xcc00000014cc004cc010cc000cc0067000000014cc000cc000a000001008ec0000100006008ec0002001cec00cec018ec008ec00001008ec008b000000014ec000ec016840148a0108a0015200007,
  0x1000060000100006002b0000010000600001000060000100006000010000600001000060000100006000b0000cc000010000600006000cc0000600000014cc004cc010cc000cc00000004cc010cc,
  0x6b000000014ec000ec016840148a0108a00152000070000600001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec004b0000010000600001000060000100006,
  0x1008ec0000100006008ec0002001cec00cec018ec008ec00001008ec008b000000014ec000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x47000000014cc000cc0000100006000cc00001000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700150a0006c000060006000000014cc000cc000a0,
  0x4ec010ec004b00000100001000010000100001002b0000010000100006000010000100006000010000100001000b0000cc00001000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x70000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0xcec018ec008ec0000600ab000001008ec0000100006008ec0002001cec00cec018ec008ec00001008ec008b000000014ec000ec016840148a0108a00152000070000600001000ec016840108a00112,
  0x6000250088c00006000060011100006001000006000000014cc000cc000a00002000cec018ec000060002000cec018ec008ec000060002001cec008ec000060000100006008ec000060002001cec,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc0000100006000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc004700150a0006c,
  0x14cc004cc010cc000cc00000004cc010cc000cc0047000e6a0e60800006001000010000006001000006000000014cc000cc0000100006000cc0000100006000cc0000600000014cc004cc010cc,
  0x14cc000cc00001000cc0000600001000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc0000600001000cc00006,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060006000000,
  0x14cc004cc010cc000cc0000600000014cc004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00470000600006000000014cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x14cc004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc00e6a0e6080000600001000cc00e6a0e6080000600000,
  0x1000000601074000750150a000060006c000060006000000014cc000cc00001000cc00e6a0e6080000600001000cc00e6a0e60800006016840108a000070000600000014cc004cc010cc000cc00006,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000e6a0e60800006001000010000006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060011100006001110011100111000060007100052000060006000060000600006000000014cc000cc00000014cc,
  0xcc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc,
  0x4cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060006000000014cc000cc00025,
  0xcc00000004cc010cc000cc0047000006000060006000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc,
  0xcc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060000600100000060006000000014cc000cc00025000cc00025000cc00000014cc004cc010cc,
  0x14cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025,
  0x16840108a0142a0000700006016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840080a0000700006000b00000600006001000000600100000060006000000,
  0xcc00000014cc004cc010cc000cc00000004cc010cc004b0016840108a0000700006016840108a0000700006016840108a00c0a0000700006016840080a0000700006002b0016840108a0000700006,
  0x14cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006b000000014cc000cc00025000cc00025000cc00000014cc004cc010cc,
  0x4cc010cc000cc0047000e6a0e60800006001000000600100000060010000006000a001074000750168a008cc0000100006008cc0002000ccc018cc008cc01074000750168a008cc008b000000,
  0x88c000400006000060000600006000000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc004cc010cc000cc,
  0xcc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060011100006001110086a086080000600071000520000600250,
  0x700006010a40108a000070000600090000060011100000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc,
  0x4ec000ec0069000025000ec00025000ec00000014ec004ec000ec00000014ec004ec000ec00490010a40108a0142a0000700006010a40108a0000700006010a40108a0000700006010a40108a00a0a,
  0xcc00025000cc00100010740007500006000cc0088c0006c000060008000025018ec0002000cec018ec0089000025000ec00025000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec,
  0xcc0000600000004cc010cc000cc00470000060011100e6a0e608000060007100006000710000600100001000000600025000060088c0006c000060010000100000060006000000014cc000cc00025,
  0x6010a40108a00c0a0080a0000700006010a40080a0000700006000b0010aa000060011100000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc0000600001,
  0xe0a0080a0000700006010a40108a00c0a0080a0000700006002b0010a40108a0080a0000700006010a40108a0142a0080a0000700006010a40108a0080a0000700006010a40108a00e0a0080a00007,
  0x1000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004b0010a40168a0108a0080a0000700006010a40108a0080a0000700006010a40108a,
  0x18ec008ec008940106c0007500006008b000000014ec000ec00001000ec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec,
  0x100001000000600894000750006c000060006000000014cc000cc00001000cc0000600001000cc00006001000010000006000a0008940106c0007500006008ec0002001cec008ec0002001cec00cec,
  0x111000060011100000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000006,
  0x10ec000ec004b00000100006000010000600001000060000100006002b0000010000600001000060000100006000010000600001000060000100006000b00088c00006001110000600111010aa00006,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec0000100006000ec0000100006000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec,
  0xcc0006c00006000a00000100006008ec000d400075010ea0002001cec00cec018ec008ec010740007500006008b000000014ec000ec0000100006000ec0000100006000ec00000014ec004ec010ec,
  0xcc0047000e6a0e60800006000600006000000014cc000cc0010000100000060000100006000cc0088c0006c00006001000010000006001000000100006000cc0088c0006c00006000d40007500006,
  0xb0010aa0000600111000060011100000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc004cc010cc000cc00000004cc010cc,
  0x10a40108a0080a0000700006010a40108a0142a0080a0000700006010a40108a0080a0000700006010a40108a00e0a0080a0000700006010a40108a00c0a0080a0000700006010a40080a0000700006,
  0x4ec010ec000ec00000004ec010ec000ec004b0010a40168a0108a0080a0000700006010a40108a0080a0000700006010a40108a00e0a0080a0000700006010a40108a00c0a0080a0000700006002b0,
  0xec00001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec00001000ec00001000ec00000014ec004ec010ec000ec00000014ec,
  0x6c000060010000100000060000100006000cc0006c00006000a0008940106c0007500006008ec0002001cec008ec0002000cec018ec008ec008940106c0007500006008b000000014ec000ec00001,
  0x14cc004cc010cc000cc00000004cc010cc000cc0047000006001110108a0000600111000520000600060000600006000060000600006000000014cc000cc00100001000000600100000060089400075,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0xec004b00002500025000250002500025002b000025000250002500025000250002500025000b00088c0000600111000060011100000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x10ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec00025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x8ec000060000100006008ec0000600ab00107400075000060170a008940106c00075010ea008ec010ea000010000600cec008ec008b000000014ec000ec00025000ec00025000ec00000014ec004ec,
  0x25000cc00100010740007500006000cc0088c0006c0000600894000750006c00006000a0000a00000600cec008ec00006000a00000600cec008ec000060000100006008ec00006000a00000600cec,
  0x8c004700124a1242800006000400002000c8c0188c0088c0002000c8c0188c0088c0004000100001000000600025000060088c0006c000060010000100000060006000000014cc000cc00025000cc,
  0x25000520000600250008ac00a500002000cac018ac008ac00025008ac000250168a008ac008500008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000400002000cac018ac008ac0004000025000520000600025000520000600250008ac00025008ac00040000250005200006,
  0x2500025000250002500045002b000025000250002500025000250002500045000b00000600111000060011100006001110000600111000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x14ac004ac010ac000ac00000004ac010ac000ac006b000000014ac000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004b000025,
  0x8ac0170a000010000600cac008ac00025008ac000010000600cac008ac0009400075000060108a008ac0108a008b000000014ac000ac00025000ac00000014ac000ac00000004ac010ac000ac00000,
  0x8c0006c00006000a0000a00000600cac008ac00006000a00000600cac008ac000060000100006008ac00006000a00000600cac008ac000060000100006008ac0000600ab000094000750108a00006,
  0x8ac00025008ac000250168a008ac008500008c000000148c0008c0010000100000060009400075000060008c0006c000060010000100000060010000025000060008c0006c00006000940007500006,
  0x148c0008c000400002000cac018ac008ac0004000025000520000600025000520000600250008ac00025008ac0004000025000520000600025000520000600250008ac00a500002000cac018ac,
  0x6000250000600250008ac00a5000025008ac000250168a008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00470001110144a144280000600060,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000400002000cac018ac008ac0002001cac008ac00025008ac000400002500052000060002500052,
  0x1cac008ac00025008ac00040000250005200006000250005200006000250000600250008ac00a5000025008ac000250168a008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000006001110000600060000000148c0008c000000148c0008c000400002000cac018ac008ac00020,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000450008c000000048c0108c,
  0x25000250000100e6a0e60800006002b0000250002500006000250002500025000250000100e6a0e60800006000b0008ac00a5000025008ac00094000750108a008ac0108a00850000000048c0108c,
  0x14cc004cc010cc000cc00000004cc010cc006b000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc004b0000250002500025,
  0xab000094000750108a008cc0170a0006000ccc008cc0000100006008cc0006000ccc008cc00094000750108a008b000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000,
  0x250108a000520000600025010ea000520000600250008ac0000600111000060011100025008ac000a00006000ccc008cc000060006000ccc008cc0000600060008cc000060006000ccc008cc00006,
  0xcac018ac008ac001000004000074010ea0108a000520000600094000750108a00052000060009400075010ea000520000600250008ac000060009400075000060004000025010ea0108a0005200006,
  0x1000010000006000740e60900006000750000600100001000000600060000000148c0008c000000148c0008c000450008c0004000020
]
private def s5 : State := State.mk 4 9868189306132509736398851133172493282857210 12431197007199931460061579844742124712603397 3286705672921651557363 12635148 44244217270 50312179126 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w5 : List Nat := [
  0xcac018ac008ac000060002000cac018ac008ac000060002001cac008ac000060002000cac018ac008ac0000600a500011100006000510088c0002000c8c0188c0088c0085000006000510142a00006,
  0x124280005200006000cc000250144a144280005200006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060025000020,
  0x5200006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000250124a,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060006000000014cc000cc000250124a124280005200006000cc000250144a14428,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000,
  0x6000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060006000000014cc000cc00025000cc00025000cc,
  0xcc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0002500052,
  0xac00000004ac010ac000ac0086a086080000600000014ac004ac010ac000ac0086a086080000600000014ac004ac010ac000ac000060047000006000400006000000014cc000cc000250005200006,
  0x86080000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac0086a08608000060000100006000ac0086a086080000600000004ac010ac,
  0xb4000ac000750006c0170a0150a0168a0108a0011200052000070000600250000060005100000004ac010ac000ac00000004ac010ac000ac0086a086080000600000014ac004ac010ac000ac0086a,
  0xac0086a08608000060000100006000ac0086a0860800006000250144a1442800006000250124a1242800006000400011300052000060005300006000530000600a500002500006000060005200006,
  0xcac018ac008ac000520000600a50000250005200006000250005200006002500144a0124a1442812428000060010000100001000000600025000060006c000060006000000014ac000ac0000100006,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0047000006002500011100006000510088c0002000c8c0188c0088c00a500002000c8c0188c0088c000400004000025008ac000520000600020,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000250124a124280005200006000cc000250144a1442800006000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x470000060006000000014cc000cc000250124a124280005200006000cc000250144a1442800006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0xcc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x14cc004cc010cc000cc00470000060006000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000250005200006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x14ac004ac010ac000ac000060047000006000400006000000014cc000cc000250005200006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x100006000ac0086a08608000060000100006000ac0086a086080000600000004ac010ac000ac00000004ac010ac000ac0086a086080000600000014ac004ac010ac000ac0086a086080000600000,
  0x10ac000ac00000004ac010ac000ac0086a086080000600000014ac004ac010ac000ac0086a086080000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac0067000000014ac000ac,
  0x400002500006000060144a144280005200006000250000600006000520000600051000060014000006000ac0106c000750170a010ea0168a0108a00112000070000600045000060025000000004ac,
  0x5200006002500144a0124a1442812428000060010000100001000000600025000060006c000060006000000014ac000ac0000100006000ac0086a08608000060000100006000ac0086a0860800006,
  0x600111000060011100006008940106c0007500e6a0e6080000600071000060011100006000710108a000060011100006000710086a0860800006000710088c000400004000025000520000600025,
  0x750006c00006000010088c00075000060011100006001110000600100000400002500006000250000600025000060002500006002500088c0006c0000600894000750006c00006000010088c00075,
  0x10ac000ac00000004ac010ac000ac0047000006008940106c0007500e6a0e6080000600100001000000600100000400002500006000250000600025000060002500006002500088c0006c0000600894,
  0x894000750006c00006000b40088c0007500006001110000600111000060011100000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac,
  0x2500006000250000600250000060088c0006c00006000600006000000014ac000ac001000010000006000b40007500006000ac0088c0006c0000600100000b40007500006000ac0088c0006c00006,
  0x71000060007100006000600006000100001000000600894000750006c00006008940106c000750108a000060011100e6a0e6080000600100001000000600100000060004000025000060002500006,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0000600025000ac0000600000014ac004ac010ac000ac004700000600111000060011100e6a0e60800006,
  0x6000ac0006c0000600040000010144a0124a144281242800006000250144a1442800006000250124a12428000060005100006010740007500006010aa00006000510000600111000060011100000,
  0xac004700000600100001000000600894000750006c000060010000100000060006000000014ac000ac00025000ac0000600025000ac0000600100010740007500006000ac0006c000060107400075,
  0x6001110000600111000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x10a40108a0142a0000700006010a40108a0000700006010a40108a00e0a0000700006010a40108a00c0a0000700006010a40108a0080a0000700006000b000006010aa00006000510088c0000600111,
  0x4cc010cc000cc004b0010a40108a0000700006010a40108a0000700006010a40108a00e0a0000700006010a40108a00c0a0000700006010a40108a0080a0000700006002b0010a40108a0000700006,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006b000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x65000060025000006000a0000b4000750108a008cc0002001ccc00ccc018cc008cc0107400075010ea0002001ccc00ccc018cc008cc000b4000750108a008b000000014cc000cc00025000cc00025,
  0x60002500006000250000600025000060025000006000ac0088c0006c00006010740007500006000ac0006c0000600040000010144a0124a14428124280000600040000010144a144280005200006,
  0x10ac000ac00000014ac004ac010ac000ac0047000e6a0e60800006000600006000000014ac000ac001000010000006000b40007500006000ac0088c0006c00006001000010000006001000004000025,
  0x6010aa0000600051000060011100006001110000600111000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac,
  0x4ec000ec00000014ec004ec000ec00000014ec004ec000ec004b0000010000600001000060000100006000010000600001000060000100006000b00005200006002500000600051000060107400075,
  0x8ec0002000cec018ec008ec00001008b000000014ec000ec000010000100000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b000000014ec000ec000010000100000014ec,
  0xec0000100000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b000001000010000100001002b00000100001000010000100001000b00005200006000a0000010002001cec,
  0x2001cec008ec000060002000cec018ec008ec0000600001008ec0000600ab000000014ec000ec0000100000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b000000014ec,
  0x6010740007500006000ac0006c0000600040000010144a0124a1442812428000060006500006000010144a1442800006000010124a124280000600040000a00002001cec00cec018ec008ec00006,
  0x600006000060000600006000000014ac000ac001000010000006001000000600894000750006c00006001000010000006010740007500006000ac0006c0000600100010740007500006000ac0006c,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac004700168a0088c008500124a12428000060005100006000180005100006000400002000c8c0188c0088c0002000c8c0188c0088c00060,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac,
  0x25000ac00000014ac000ac000400011300052000060005300006000530000600a50016840108b0011200052000070000601074000750005200006002500170a00000014ac004ac010ac000ac00000,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700005200006002500088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00000014cc000cc00000014cc004cc010cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000052000060006000000014cc000cc00025000cc00000014cc000cc00025000060000600000014cc004cc010cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc,
  0x4ac010ac000ac0047000006001110088c0002000c8c0188c0088c000400006000000014cc000cc00025000cc00000014cc000cc016840108a00112000070000600000014cc004cc010cc000cc,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00045000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x6c0000600040000250108a0005200006000250005200006002500088c00006001110000600111000060011100000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x88c0006c000060006000000014ac000ac00045000ac00000014ac000ac0010000100000060002500006000ac0088c0006c00006001000002500006000ac0088c0006c00006000b40007500006000ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac004700168a0088c00850001110144a1442800006000400002000c8c0188c0088c00100001000000600100000060002500006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a500002000c8c0188c0088c0006000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00040000250005200006000250005200006000250000600250000ac00000014ac004ac010ac000ac00000,
  0x14ac000ac00000014ac000ac00040000250005200006000250005200006000250000600250000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00470000060011100006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c00060,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000450008c000000148c0048c,
  0x100e6a0e60800006002b0000250002500006000250002500025000250000100e6a0e60800006000b0008ac00a500002000cac018ac008ac01074000750108a008ac0108a00850000000148c0048c,
  0x10cc000cc00000004cc010cc006b000000014cc000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc004b00002500025000250002500025,
  0x750108a008cc0170a0006000ccc008cc0000100006008cc0006000ccc008cc01074000750108a008b000000014cc000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc,
  0x600025000520000600250008ac000060011100006001110002000cac018ac008ac000a00006000ccc008cc000060006000ccc008cc0000600060008cc000060006000ccc008cc0000600ab001074,
  0xcac018ac008ac001000004001074000750108a000520000601074000750108a000520000600025000520000600250008ac0000600094000750000600040000250108a0005200006000250108a00052,
  0x108a00a0a00007000060107400075010ca0168a0080a00007000060107400075010ca0168a0108a000070000600150000060000600060000000148c0008c000000148c0008c000450008c0004000020,
  0x48c0108c000000048c0108c005500107400075010ca0168a0108a00007000060107400075010ca0168a0108a000070000601074000750168a0108a00c0a00007000060107400075010ca0168a,
  0x168a0088c00950000250108c000000048c0108c000000048c0108c000000048c0108c000000048c0108c000000048c0108c00750000250108c000000048c0108c000000048c0108c000000048c0108c,
  0x108c0008c004700144a0124a144281242800006001000010000006001000000601074000750000600100001000000600140000250088c001400000600c8c0088c001400000600c8c0088c0107400075,
  0x108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c,
  0x250002500045002b00002500025000060002500025000250002500045000b000006001110000600111000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c,
  0x10ac000ac00000004ac010ac000ac006b000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004b0000250002500025,
  0x170a000010000600cac008ac00025008ac000010000600cac008ac00094000750108a008ac0108a008b000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac,
  0x250000600006000a0000a00000600cac008ac00006000a00000600cac008ac000060000100006008ac00006000a00000600cac008ac000060000100006008ac0000600ab000094000750108a008ac,
  0x48c0108c0008c004700144a0124a1442812428000060004000060000000148c0008c000000148c0008c000000148c0008c0010000100000060010000006000940007500006001000010000006,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x750172a0170a010ea010ca010aa0168a0108a0142a001120000700006000250000600025000060002500006000250000600045000060015000006001110000600111000000148c0048c0108c0008c,
  0x10ac00000004ac010ac00000004ac010ac00750017040150b010aa0108a0000700006014ac010ac00000004ac010ac00000004ac010ac00000004ac010ac00000004ac010ac00550000250000601074,
  0x600b500000600025008ac001400000600cac008ac001400000600cac008ac01074000750108a008ac0108a00950017040150b010aa0108a0000700006014ac010ac00000004ac010ac00000004ac,
  0x750000600100001000000600140001400000600cac008ac000060002500006008ac000060000100006008ac00006001400000600cac008ac00006001400000600cac008ac000060000100006008ac,
  0x400004000060000000148c0008c000000148c0008c000000148c0008c00100001000000601074
]
private def s6 : State := State.mk 4 9868189305483472629072550640797432735092986 12431197007199614508725896559160662697225989 3286705669571577066483 12635148 44176813494 50312474038 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w6 : List Nat := [
  0x320000600230000180001800030000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300142a00006000180003100a2a0a20800006000310082a0820800006000310006c,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006000d1008cc0002000ccc018cc008cc0002000ccc018cc008cc00850,
  0x4ec010ec000ec00000004ec010ec000ec00470000060006000000014ec000ec00025000ec00025000ec0006500000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025,
  0x14ec000ec00025000ec00025000ec0002500000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006000d1008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000c0000c0000c000060,
  0x470000060006000000014ec000ec00025000ec00025000ec0006500000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x65000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006001110000600111008cc000c0000c0000c00006000000014ec000ec00025000ec00025000ec00025,
  0x250000601704010ea010ca010aa0108a0000700006000700000600250008cc0000600111008cc000060011100000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00065000ec,
  0x100000f40007500006000ec0006c0000600040000600002500006000250000600025000060002500006000250000600070000060004500006000450000600060000250000600025000060002500006,
  0x250000600025000060025000006008cc0006c00006001000004000025000060002500006000250000600025000060025000006008cc0006c000060006000000014ec000ec00065000ec00065000ec,
  0x14ec000ec0007200000014ec000ec0007200000014ec000ec0007200270000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0010000100000060004000025000060002500006,
  0x10ec001720000600000004ec010ec00172000060077000000004ec010ec001720000600000004ec010ec001720000600000004ec010ec001720000600570000070000600000014ec000ec0007200000,
  0x7000060088c0002000c8c0188c0088c008500000600051000060003100e2a0e208000060003100c2a0c208000060003100a2a0a208000060002000020000200002000020000600016000000004ec,
  0x146a0000600000014ac004ac010ac000ac00470000060011100006000710000600025000060106c000750108a0086a08608000060007100006001110088c0002000c8c0188c0088c00a50017040168a,
  0x7100000004ac010ac000ac0146a0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0000600025000ac0146a0000600000004ac010ac000ac,
  0x250000ac0006c00006010740007500006010ea0000600111000060004000025000060002500006000250000600250000ac0006c0000601074000750000600111010aa0000600051000060011100006,
  0x144a0124a1464812428000060006500006010740007500006010aa0000600051000060011100006001110146a000060010000040000250144a0124a1242800006000400002500052000060002500006,
  0x60000600010000100000060006000000014ac000ac00025000ac0000600025000ac0146a000060006000100010740007500006000ac0006c00006010740007500006000ac0006c000060004000001,
  0x750174a0170a0168a0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c001000002500006000750006c000060006000060,
  0x168a00112000070000600025000060025000000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac015240170a0168a1242900006000ac00895,
  0x111000060011100111000060005100006000400006000000014ac000ac015240170a0168a1242900006000ac00895000750174a0170a0168a0000700006000ac00025000ac00040000250000601504,
  0x10ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac004700168a0088c0085000006,
  0xc8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x600250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a5001704010aa0168a0108a00007000060088c00020,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0004000025000060002500006000250144a,
  0x88c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac0004000025000060002500006000250144a0000600250000ac00000004ac010ac000ac,
  0x148c0008c01504010ea0108a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c000060004000040000530000600025000060005300006000250000600250,
  0x150a010ea0168a0108a001520000700006000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700003200006000330000600033000060003000230,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00470000200006000000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc01704,
  0x10ac000ac00000004ac010ac000ac0047000020000600174a0168a000720003200006000600146a00072000320000600033000060003000000014ac000ac00025000ac00025000ac00000004ac010ac,
  0xac0174a00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac,
  0x2000cac018ac008ac0000600a50000250000600025000060002500006002500168a0088c00850000060011100006001110000600100000200006000000014ac000ac01504010ea0108a0000700006,
  0x4ac010ac000ac004700088c00a5001704010ea010ca010aa0168a00007000060088c0002000c8c0188c0088c0004000001008ac000060002000cac018ac008ac000060002001cac008ac00006,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x88c000250168a0088c008500006c0000600040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac,
  0xac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a50017040150a010ca010aa0168a00007000060088c0002000c8c0188c,
  0x188c0088c0006000000014ac000ac0000100006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x250168a0088c008500006c0000600040000400002500052000060002500006000010124a1242800052000060002500006002500088c0002000c8c0188c0088c0002001c8c008950088c0002000c8c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a50017040150a010ea010aa0168a00007000060088c0002000c8c0188c0088c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000,
  0x2500006000010124a1242800052000060002500006002500088c0002000c8c0188c0088c0002001c8c008950088c0002000c8c0188c0088c0006000000014ac000ac0000100006000ac00025000ac,
  0x250008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700000600111000060011100006001000010000006001000004000040000250005200006,
  0x8ac00001000060008c0106c000750108a008ac0108a00850000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c,
  0x4b0000250002500025000250002500025010ca0146a00006002b000025000250002500025000250002500025010ca0146a00006000b0008ac00a50010a40108a0000700006008ac0002000cac018ac,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc006b000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc,
  0x140000060008c0106c000750108a008cc0170a0000100006008cc0006000ccc008cc0006000ccc008cc0000100006008cc0008c0106c000750108a008b000000014cc000cc00025000cc00025000cc,
  0x60008c0106c00075010aa00006000710086a0860800006000710002000cac018ac008ac000a000060008cc000060006000ccc008cc000060006000ccc008cc000060006000ccc008cc0000600ab0,
  0x1000cc00000014cc004cc010cc000cc00000004cc010cc000cc004f0000010000100001000060000100001002f000001000010000100001000060000100001000f000006000510146a0000600001,
  0x1ccc008cc0002000ccc018cc008cc0002001ccc008cc008f000000014cc000cc00001000cc00001000cc00000014cc004cc010cc000cc00000004cc010cc000cc006f000000014cc000cc00001000cc,
  0x10124a1242800006000e0018b40008c000750006c00006018b40008c000750006c00006018b40008c000750006c00006018b40008c000750006c0000600af0018b40008c0106c000750170a00020,
  0x25008ac0002000cac018ac008ac00060000600006000040000250000600025000060002500006002500008c0006c0000600094000750000600111010aa000060006000060000010144a1464800006,
  0x250008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700006c0000600060000000148c0008c000250008c000450008c00040,
  0x25002500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c,
  0x7000060008c000250008c000400009400075000060002000cac018ac008ac0000100006008ac000750108a0085000025000740174a0170a0150a010ea010aa0168a0108a00112000070000600025,
  0x148c0048c0108c0008c000000048c0108c0008c004700144a0124a12428000060010000100000060002500006000750006c000060010000100000060010000060000000148c0008c010a40108a,
  0x48c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c,
  0x108a00052000060010000025000060000600025000060011100052000060025000006001110002000cac018ac008ac00025008ac00a500002000cac018ac008ac01074000750170a0168a008ac00850,
  0x88c0002000c8c0188c0088c0085000006000510142a0000600040000400004000060000000148c0008c000000148c0008c000000148c0008c000400010000100000060107400075000060004000025,
  0xac0000600000014ac004ac010ac000ac004700000600111000060007100006008940106c000750108a0086a08608000060007100006001110088c0002000c8c0188c0088c00a500002000c8c0188c,
  0x600111000060011100000004ac010ac000ac0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0000600025000ac0000600000004ac010ac,
  0x7500006000ac0006c00006010740007500006000ac0006c0000600040000010144a0124a1442800006000250144a1442800006000250124a000060005100006010740007500006010aa0000600051,
  0x60013100111000060005100006000510088c0010000894000750006c00006000600006000060000600010000100000060006000000014ac000ac00025000ac0000600025000ac000060010001074,
  0x188c0088c00040000250144a14428000060010000100000060000100006000750006c000060002500006001200012000006000010000600895000060004000025000520000600025000520000600250,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac004700168a0088c008500000600111000060011100111000060005100006000400002000c8c,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac,
  0x88c000250168a0088c008500006c00006000400002000c8c0188c0088c000250088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac,
  0xac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a500002000c8c0188c0088c0002000c8c0188c,
  0x2000c8c0188c0088c0006000000014ac000ac010840000700006000ac0000600025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x8ac000060002000cac018ac008ac0000600a50000250000600025000060002500006002500168a0088c0085000006001110000600100000400002000c8c0188c0088c000250088c0002001c8c0088c,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00a500002000c8c0188c0088c0002000c8c0188c0088c000400002000cac018ac008ac0000600001008ac000060002001cac,
  0xac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac,
  0xc8c0188c0088c0002000c8c0188c0088c000250168a0088c008500006c00006000400002000c8c0188c0088c000250088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025,
  0x600100001000000600100000400002000c8c0188c0088c000250088c0002001c8c008950088c0002000c8c0188c0088c000400002500006000250150a000060002500006002500088c00a5000020,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000250008c000250008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000006001110000600111,
  0x8ac00a500002000cac018ac008ac0002000cac018ac008ac001000008c0106c000750108a008ac0108a008500000600111000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c,
  0xec00000004ec010ec000ec004b0000250168a00025000060002500025002b00002500025000250000600025000250000600025000b000052000060025000006000510002000cac018ac008ac00025,
  0x14ec000ec00025000ec0000100006000ec0000600000014ec004ec010ec000ec00000004ec010ec000ec006b000000014ec000ec00025000ec0000100006000ec0000600000014ec004ec010ec,
  0x600cec008ec000060012000006008ec00006000a00000600cec008ec000060000100006008ec0000600ab00007400006008ec0170a000010000600cec008ec010840000700006008ec00006008b0,
  0x8c000250008c000250008c0009400075000060008c0006c00006000400002000cac018ac008ac00025008ac000250144a1442800006000250124a0000600040000250108a0005200006000a0000a0,
  0x670000000148c0008c000250008c000250008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700006c0000600060000000148c,
  0x8c0007500006000250008c0009400075000060008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x48c0108c0008c004700144a0124a144280000600100001000000601504010ea010ca010aa0168a144290000700006000750006c000060010000100000060010000060000000148c0008c0000100006,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x600025000060002500006001500005200006002500002000cac018ac008ac00025008ac00a500002000cac018ac008ac000740172a0170a0168a008ac00850000000048c0108c0008c000000148c,
  0x7500000100006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec005500002500006000740172a0170a010ea010ca010aa0168a0124a0142a0080a0000700006000250000600025,
  0x600cec008ec000060000100006008ec0000600b5000006001400000600cec008ec0000100006008ec00006009500000100006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec,
  0x20000200001800040000400004000060000000148c0008c000000148c0008c000000148c0008c0004000040000250005200006001400000100006008ec00006001400000600cec008ec0000600140,
  0x200002000020
]
private def s7 : State := State.mk 4 9868189305483472629072550640797432735092986 12431204982567430761896105453327854474407685 3309762973763807163379 12635148 48471780790 50312474038 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w7 : List Nat := [
  0x8ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000c2a0c208000060003100a2a0a20800006000310082a082080000600031,
  0x2500e2a0e20800006000310000600111018ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a50017040168a0000700006008ac00025018ac008ac0002000cac018ac,
  0x168a0000700006008ac00025018ac008ac0010000100000060002500006008ac00006001000010000006000400002500006000250000600025000060002500006000250000600250000060011100006,
  0x48c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00040000250150b0000605c2c0172a0170a0168a000060174a0170a,
  0x18ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a50017040168a0000700006008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c,
  0x10aa0168a0000700006008ac0008c000060010000100000060004000025000060002500006000250000600025000060002500006002500000600111000060002500e2a0e20800006000310000600111,
  0x172a0170a0168a000060174a0168a000070000600040001530150b0000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ac00025018ac008ac00100001000000601504010ea010ca,
  0x148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300000005c2c0172a0170a0168a000060174a0168a0000700006001560000600060000000148c0008c000250000605c2c,
  0x600250008ec00850000060005100006000510000600051000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000032000060023000030,
  0x18ec008ec0004000025000520000600025000520000600250008ec00a50016840000700006008ec0004000001000060090c00052000060005300006000530000600a500002500052000060002500052,
  0x600a5000025000520000600025000520000600250008ec008500000600040000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ec0002000cec018ec008ec0002000cec,
  0xcec018ec008ec000520002000cec018ec008ec000520004000025000520000600025000520000600250008ec00a50016840000700006008ec0004000001000060090c0005200006000530000600053,
  0x8ec0005200025008ec00a50016840000700006008ec00025008ec00025008ec008500124a124280000600040000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ec00020,
  0x8ec0124a12428000060002000cec018ec008ec008500000600040001400000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec0002000cec018ec008ec000520000100006,
  0x168a000060174a0170a0168a0000700006008ec0002000cec018ec008ec000060002000cec018ec008ec00025008ec0124a12428000060002000cec018ec008ec00a50016840000700006008ec00025,
  0xcec018ec008ec0005200025008ec0002000cec018ec008ec0005200a50016840000700006008ec00025008ec0002000cec018ec008ec008500124a124280000600040000010000605c2c0172a0170a,
  0x8ec0124a124280000600025008ec0124a12428000060002000cec018ec008ec00850000060004000040000010000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec00020,
  0x6008ec0002000cec018ec008ec000060002000cec018ec008ec00025008ec0124a124280000600025008ec0124a12428000060002000cec018ec008ec00a50017040168a0000700006008ec00025,
  0xa50017040168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec008500124a124280000600040000200408c0150b0000605c2c0172a0170a0168a000060174a0170a0168a00007,
  0x14cc000cc000400004000040000010000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x700006008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec008500000600111000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670,
  0x60004000073000060174a0108a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a50016840108a,
  0x25008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a5001704010aa0168a0000700006008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00850,
  0x70000600100001000000601504010ea010ca0168a0000700006000cc0006c000060004000073000060174a0170a010aa0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec,
  0xcec018ec008ec00850000200408c0150b00006058ec00025058ec000000288c0280c014ab00006058ec000000208c0200c0148b00006058ec002500000605c2c0172a0170a0168a000060174a0168a,
  0x2000ccc018cc008cc00850000320000600060000400002005cec008ec00006000000380c014eb00006008ec00006000000300c014cb0007200006008ec000060002000cec018ec008ec0002005cec,
  0x124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc,
  0xe6a0e60800007000060090c0000600053000060002000d0c0190c0090c0000600053000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a,
  0x124a124280005200006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00040017440170a0168a,
  0x14ec000ec017440168a0000700006000400007300007000060090c0000600053000060002000d0c0190c0090c0000600053000060005300006000530000600a50000250005200006000250000600025,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500000200006008cc0006000000,
  0xec00000004ec010ec000ec0067000000014ec000ec000400002500052000060002500006000250124a124280005200006000250124a124280005200006000250124a12428000520000600250000ec,
  0x14ec000ec017440168a0000700006000400002500052000060002500006000250124a124280005200006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700003200006002300002000040017440168a0000700006008cc0002000ccc018cc008cc0006000000,
  0x16840000700006008ec0004000001000060090c00052000060005300006000530000600a5000025000520000600025000520000600250008ec00850000060005100006000510000600051000cc00000,
  0x40000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec0004000025000520000600025000520000600250008ec00a50,
  0x600025000520000600250008ec00a50016840000700006008ec0004000001000060090c00052000060005300006000530000600a5000025000520000600025000520000600250008ec0085000006,
  0x8ec00025008ec008500124a124280000600040000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec000400002500052,
  0x8ec008500000600040001400000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec0002000cec018ec008ec00025008ec00025008ec00a50016840000700006008ec00025,
  0x8ec0002000cec018ec008ec000060002000cec018ec008ec00025008ec0124a12428000060002000cec018ec008ec00a50016840000700006008ec00025008ec0124a12428000060002000cec018ec,
  0x2000cec018ec008ec00a50016840000700006008ec00025008ec0002000cec018ec008ec008500124a124280000600040000010000605c2c0172a0170a0168a000060174a0170a0168a0000700006,
  0x8ec0124a12428000060002000cec018ec008ec00850000060004000040000010000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec0002000cec018ec008ec00025008ec,
  0x8ec000060002000cec018ec008ec00025008ec0124a124280000600025008ec0124a12428000060002000cec018ec008ec00a50017040168a0000700006008ec00025008ec0124a124280000600025,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec008500124a124280000600040000c00408c0150b0000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ec0002000cec018ec,
  0x40000010000605c2c0172a0170a0168a000060174a0172a0170a0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00a50017040168a0000700006,
  0x25008ec0002000cec018ec008ec0002000cec018ec008ec008500000600111000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc0004000040,
  0x108a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec00a50016840108a0000700006008ec00025008ec,
  0x18ec008ec00a5001704010aa0168a0000700006008ec00025008ec00025008ec0002000cec018ec008ec0002000cec018ec008ec008500000600040000010000605c2c0172a0170a0168a000060174a,
  0x10aa0000605c2c0172a0170a0168a000060174a0170a010aa0168a0000700006008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0002000cec,
  0x200c0148b00006058ec002500000605c2c0172a0170a0168a000060174a0168a000070000600100001000000601504010ea010ca0168a0000700006000cc0006c0000600040000c0000060408c0150b,
  0xc0008ec000060002000cec018ec008ec0002005cec00cec018ec008ec0085000001000060408c0150b00006058ec00025058ec0002500c6b058ec000000288c0280c014ab00006058ec000000208c,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000072000320000600060000400002005cec008ec00006000000380c014eb00006008ec00006,
  0x70000600e0a00072008ec0000005c2c0172a0170a0168a000060174a00072000060170a0150b0168a000070000600c0a00072008ec0002000cec018ec008ec0002000cec018ec008ec00850000cc,
  0x174a00072000060170a0150b0168a000070000600c0a00072008ec0002000cec018ec008ec0002000cec018ec008ec00a50000730000700006008ec000600510c0174a000060170a0150b0168a00072,
  0x40000730000700006008ec0002000cec018ec008ec0002000cec018ec008ec000600510c0174a000060170a0150b0168a00072000070000600e0a00072008ec0000005c2c0172a0170a0168a00006,
  0x200006000060050cc0000600072000070000600000014ec000ec0168a00072000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec000720007000072000320000600060,
  0x250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00850000320000600230,
  0x2000d0c0190c0090c0000600053000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a124280005200006000250124a124280005200006,
  0x124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec0004000160000060548c0170a0168a00e6a0e60800007000060090c000060005300006,
  0x90c0000600053000060002000d0c0190c0090c0000600053000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a12428000520000600025,
  0x4ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500000200006008cc0006000000014ec000ec00160000060548c0168a000070000600040000730000700006,
  0x60002500006000250124a124280005200006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x250124a124280005200006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec000400002500052,
  0x2700007200032000060004000160000060548c0168a0000700006008cc0002000ccc018cc008cc0006000000014ec000ec00160000060548c0168a0000700006000400002500052000060002500006,
  0x108c0008c0047000c2a0c208000060003100a2a0a2080000600020000200002000060000200548c0007200006000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec00072,
  0x600250008ac00a50017040168a0000700006008ac0002000cac018ac008ac000250168a008ac0085000e2a0e20800006000310008c000000048c0108c0008c000000048c0108c0008c000000048c,
  0x10aa0168a000070000600095000060004000025000060002500006000250000600250000060011100006018ac008ac0002000cac018ac008ac000400002500052000060002500006000250124a00052,
  0x8ac0002000cac018ac008ac0085000006000510000600040015240170a0168a0124b00006000950106c000750174a0170a0168a0000700006008ac0002500006018ac008ac0010001504010ea010ca,
  0x1000060174a0170a0168a0086a086080000700006008cc0000600053000060002000ccc018cc008cc00006000530000600a500002500052000060002500006000250124a12428000520000600250,
  0x2000cac018ac008ac0002000cac018ac008ac000400002500052000060002500006000250124a12428000520000600250008ac0002000cac018ac008ac00a50017040168a0000700006008ac00040,
  0x2500006000250124a124280005200006000250124a124280005200006002500168a008ac008500000600040000250150b0000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ac,
  0xcac018ac008ac0124a124280000600040016840148b0108b00a8b00e6a0e6080000700006008cc0000600053000060002000ccc018cc008cc000060005300006000530000600a50000250005200006,
  0x71000520000600051000060005100006000250124a124280005200006000250124a1242800052000060025000151008ac00a50017040168a0000700006008ac00025008ac0124a124280000600020,
  0x4ec010ec000ec00000004ec010ec004b00002500025000250002500025002b000025016840102a00a0a00152000070000600025016840146a00a0a001120000700006000250002500025000b000006,
  0x16840108a0146a00112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec006b000000014ec000ec00001000ec00000014ec004ec010ec000ec00000014ec,
  0x60002000cec018ec008ec0000600ab0000250168a008ec0000100006008ec0002000cec018ec008ec000250168a008ec008b000000014ec000ec016840148a0102a00152000070000600001000ec,
  0x520000600040000250124a124280005200006000250124a1242800052000060006000060000a00002001cec008ec000060002000cec018ec008ec000060002000cec018ec000060000100006008ec,
  0x14ec004ec010ec000ec00000004ec010ec004b000025000010000600006000250002500025002b0000250168400a0a00152000070000600025000010000600006000250002500025000b00000600071,
  0x70000600001000ec00025000060000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec006b000000014ec000ec00001000ec00000014ec004ec010ec000ec00000,
  0x8ec000060000100006008ec000060002000cec018ec008ec0000600ab0000250168a008ec0000100006008ec0002000cec018ec008ec000250168a008ec008b000000014ec000ec016840148a00152,
  0x1400000600001000060006c00e6a0e608000060002500e6a0e608000060002500e6a0e60800006000400006000060000a00002001cec008ec000060002000cec018ec008ec000060002000cec018ec,
  0x60174a0170a0168a0000700006008ac0002000cac018ac008ac000060002000cac018ac008ac00025008ac0124a12428000060002000cac018ac008ac0124a124280000600140000060014000006,
  0x48c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00020000400004000040000250150b0000605c2c0172a0170a0168a,
  0x8ac000400002500052000060002500006000250124a000520000600250008ac00a50017040168a0000700006008ac0002000cac018ac008ac000250168a008ac0085000e2a0e20800006000310008c,
  0x174a0170a0168a0000700006008ac0002500006018ac008ac001000014000006000950008c000060004000025000060002500006000250000600250000060011100006018ac008ac0002000cac018ac,
  0x530000600a500002500052000060002500006000250124a12428000520000600250008ac0002000cac018ac008ac0085000006000510000600040015240170a0168a0124b00006000950106c00075,
  0x600250008ac0002000cac018ac008ac00a50017040168a0000700006008ac0004000001000060174a0170a0168a0086a086080000700006008cc0000600053000060002000ccc018cc008cc00006,
  0x1530150b0000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac000400002500052000060002500006000250124a1242800052,
  0x60002000ccc018cc008cc000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a124280005200006002500168a008ac008500000600040,
  0x151008ac00a50017040168a0000700006008ac00025008ac0124a12428000060002000cac018ac008ac0124a124280000600040016840148b0108b00a8b00e6a0e6080000700006008cc0000600053,
  0x70000600025016840146a00a0a001120000700006000250002500025000b00000600071000520000600051000060005100006000250124a124280005200006000250124a12428000520000600250,
  0xec016840108a0146a00112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec004b00002500025000250002500025002b000025016840102a00a0a00152,
  0x168a008ec008b000000014ec000ec016840148a0102a00152000070000600001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec006b000000014ec000ec00001,
  0x8ec000060002000cec018ec008ec000060002000cec018ec000060000100006008ec000060002000cec018ec008ec0000600ab0000250168a008ec0000100006008ec0002000cec018ec008ec00025,
  0xa0a00152000070000600025000010000600006000250002500025000b00000600071000520000600040000250124a124280005200006000250124a1242800052000060006000060000a00002001cec,
  0x14ec000ec00001000ec00025000060000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec004b000025000010000600006000250002500025002b00002501684,
  0x2000cec018ec008ec000250168a008ec008b000000014ec000ec016840148a00152000070000600001000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec006b0,
  0x60000a00002001cec008ec000060002000cec018ec008ec000060002000cec018ec008ec000060000100006008ec000060002000cec018ec008ec0000600ab0000250168a008ec0000100006008ec,
  0x12428000060002000cac018ac008ac0124a124280000600140000060014000006001400000600001000060008c0006c00e6a0e608000060002500e6a0e608000060002500e6a0e608000060004000060,
  0x70000600020000400004000040001530150b0000605c2c0172a0170a0168a000060174a0170a0168a0000700006008ac0002000cac018ac008ac000060002000cac018ac008ac00025008ac0124a,
  0x200002000060000000148c0008c000250000605c2c0172a0170a0168a000060174a0168a
]
private def s8 : State := State.mk 4 1502686932485123550831012839791312884486394 12431197007199456052400868030485475608276741 3249225587572692956147 12635148 42952076726 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w8 : List Nat := [
  0x20000000146c0006c000180006c00018000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00430000060084c00006
]
private def s9 : State := State.mk 4 5686798915982723620747453649380756802261242 16612587396700205060725965021902151541108485 3249225587572692956147 12635148 42952076726 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w9 : List Nat := [
  0x16000006
]
private def s10 : State := State.mk 4 1415574646553363304184388363828027918930170 12518309293131216299047492506448760573832965 3249225587572156085235 12635148 42952072630 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w10 : List Nat := [
  0x16000006
]
private def s11 : State := State.mk 4 5599686630050963374100829173417471836705018 16699699682631965307372589497865436506664709 3249225587572156085235 12635148 42952072630 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w11 : List Nat := [
  0x16000006
]
set_option maxHeartbeats 0 in
private lemma start0 : ((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).take 4 = [s8, s9, s10, s11] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).take 4) certs = true := by
  have h0 : chkP s0 2907 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 2681 w1 [s0] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_nil _⟩)
  have h2 : chkP s2 2552 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 2582 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 2550 w4 [] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_nil _)
  have h5 : chkP s5 2704 w5 [s4] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_cons.mpr ⟨r4, List.forall_mem_nil _⟩)
  have h6 : chkP s6 2883 w6 [s1, s2, s3, s5] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩⟩⟩⟩)
  have h7 : chkP s7 3215 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 24 w8 [s6, s7] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩⟩)
  have h9 : chkP s9 2 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 2 w10 [] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_nil _)
  have h11 : chkP s11 2 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_cons.mpr ⟨r11, List.forall_mem_nil _⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 :=
  out0
