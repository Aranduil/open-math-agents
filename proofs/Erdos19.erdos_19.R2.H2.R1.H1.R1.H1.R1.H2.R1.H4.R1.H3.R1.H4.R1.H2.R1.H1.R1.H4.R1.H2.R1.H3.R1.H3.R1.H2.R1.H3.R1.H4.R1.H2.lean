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

private def s0 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620766915023114642986675973 3286704543706298397683 12635148 44176850358 50312469942 2363489084444037353763 292733975779082268 5445847098730800331286897526106027494404 83441912337585486388456585334620928 9663677003 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 3, 2)]
private def w0 : List Nat := [
  0x146c0046c0106c0006c
]
private def s1 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620766917328957652200500997 3286704543706298397683 12635148 44176850358 50312469942 2363489084448331272483 292733975779082268 5445847098730800331289203368977802333188 83441912337585486388456585334620928 9663709259 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 5, 2)]
private def w1 : List Nat := [
  0x46c0106c0006c
]
private def s2 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620776359756080382277365509 3286704543706298397683 12635148 44176850358 50312469942 2363489084718914212131 292733975779082268 5445847098730800340731630491707879197700 83441912337585486388456585334620928 9663938635 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 6, 2)]
private def w2 : List Nat := [
  0x46c0106c0006c
]
private def s3 : State := State.mk 4 10020635805864053060715950688665863989973242 12278750506819350989742000609140208546393861 3286705672921919992819 12635148 44244258230 50312175030 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w3 : List Nat := [
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0168400007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0085000e2a0e2080000600031,
  0x33000060003000230008540174a0172a0170a016aa0168a0000700006016840000700006000cc0000600025000cc0172a00000014cc004cc010cc000cc0063000111000ac00025000ac00025000ac,
  0x200085405c2c0174a0172a0170a016aa0168a00172000720003200007000060003300006000330000600030000200085405c2c0174a0172a0170a016aa0168a001720003200007000060003300006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000100001000000600001000060007500006000250000600020008540174a0172a0170a016aa0168a001720000700006,
  0x18cc008cc0000600a5000025000060168400112000070000600025000060002500006002500170a000ac00025000ac00025000ac00140000ac0106c000750170a00000004ac010ac000ac00000004ac,
  0x88c00a500006000040016840108b0000700006008cc000060000100006008d5008550172a008cc00006016840108b0144b0000700006008d5008cc000060002000ccc018cc008cc000060002000ccc,
  0x1110011100006000510000600040000250088c000250088c0010000100000060002500006000750006c00006000250106c000750108a00006001110088c0002000c8c0188c0088c0002000c8c0188c,
  0x10cc000cc00000014cc004cc010cc000cc006700005200006002500000100006008ac00052000060005300006000530000600a500088c0108400007000060088c008500000600051000060005100006,
  0x6000cc0000100006000cc0006c00006000cc00006000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x150a00006000cc00006000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700108400007,
  0x290016840106a0000700006016840106a0122a0000700006016840106a0000700006016840106a00c0a0000700006016840106a00a0a0000700006016840106a000070000600090000cc0089400855,
  0x4ec010ec000ec00000014ec004ec010ec000ec00490010840106a0122a0000700006010840106a0000700006010840106a00c0a0000700006010840106a00a0a0000700006010840106a0000700006,
  0xec0000600025000ec0172a00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec,
  0xcc00000014cc004cc010cc000cc004700005200006000600008000894008550150a00006008ec00025008ec00025008ec0008000001000060090c00001000060090c00a90008ec008900000100006,
  0xa0a0000700006016840108a0122a000070000600090000cc0000100006000cc00006000cc0000600025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x700006016840108a0122a000070000600290016840108a0122a0000700006016840108a0122a0000700006016840108a0122a0000700006016840108a0122a00c0a0000700006016840108a0122a,
  0xec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0122a0000700006016840108a0122a00c0a0000700006016840108a0122a00a0a,
  0xec0000601084001320000700006000ec0000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025,
  0xcc00000014cc004cc010cc000cc006700008001854008550152a00006008ec00025008ec00025008ec0008000001000060090c00001000060090c00001000060090c00a90008ec008900000100006,
  0x700006000900108a000cc0000100006000cc00006000cc0000600025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0xa0a0000700006010840122a000070000600290010840122a0000700006010840122a0000700006010840122a0000700006010840122a00c0a0000700006010840122a00a0a0000700006010840122a,
  0x100006000ec008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490010840122a0000700006010840122a00c0a0000700006010840122a,
  0x6008ec00001008ec00025008ec00025008ec0089000001000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690008940085500006,
  0x2001c8c0088c000250088c00a500124a12428000060004000040000250174a0000600053000060005300006002500088c0002000c8c0188c0088c0002001c8c0088c00a5000040000600008000001,
  0x3200006000330000600030002300000100006008550108a000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac006300088c00001000060088c000250088c00850000250088c,
  0xec00670018540085500006000ec01854008550000600000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470,
  0x1084000070000600025000060005200020010840003200007000060006001854008550000600000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000060088c000250088c008500002000c8c0188c0088c0002001c8c0088c000250088c00a500144a000060004000020,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550108a000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x700006016840108a0144a00a0a0000700006016840108a0144a000070000600090000520000600250000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x108a0144a00a0a0000700006016840108a0144a000070000600290016840108a0144a0000700006016840108a0144a0122a0000700006016840108a0144a00e0a0000700006016840108a0144a00c0a,
  0x14ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0144a0122a0000700006016840108a0144a00c0a000070000601684,
  0x700006008ec00001008ec00025008ec00025008ec0089000000014ec000ec01854008550172a00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000000,
  0x850000250088c0124a12428000060002000c8c0188c0088c0144a000060002001c8c0088c0002000c8c0188c0088c00a50000060004000060000400002500052000060002500052000060008000073,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c00001000060088c0124a12428000060002000c8c0188c0088c,
  0x108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600090000ac000250124a1242800006000ac000250144a00006,
  0x10cc000cc00490016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a000070000601684,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00690000250124a1242800006000cc000250144a00006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x40000250144a00052000060004500006000450000600250008cc00890001530000700006000cc0000601854008550144a00006000cc0172a00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700008000025008cc00025008cc00025008cc,
  0x700006010840122a00007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a000ac000250124a1242800006000ac000250144a00006000ac,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490010840122a00007000060108400007000060108400c0a00007000060108400a0a00007000060108400007000060029001084,
  0xcc00894008550144a00006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006900089400855000060000100006000cc008550172a00000014cc004cc,
  0x855000060088c000250088c0002000c8c0188c0088c008500144a0124a124280000600040000600008000025008cc00025008cc00025008cc00045008cc008900000100006008550124a1242800006,
  0x250088c0002000c8c0188c0088c0002001c8c0088c000250088c0002000c8c0188c0088c00a50000060006c0000600040000400002001c8c0088c000250088c0002000c8c0188c0088c00a5001854,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700088c0168400007000060088c000250088c0002000c8c0188c0088c00850,
  0x2500006000250000600250000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008940085500006000ac00894008550000600025,
  0xe6080000600025000060006c00006000710088c00001000060088c00001000060088c0002000c8c0188c0088c0085000006001000010000006000400006000040000250000600894008550150a00006,
  0x750108a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000e6a,
  0xe6080000600025000060088c0006c00006000710108a0088c00001000060088c0002000c8c0188c0088c00a500006000060000600006000140018950106c000750108a000ac00140000ac018950106c,
  0x12428000060002000c8c0188c0088c0085000006001000010000006001000000600040018540085500e6a0e608000060088c0002000c8c0188c0088c000600006000060018940106c000750146a00e6a,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700124a12428000060005100006000510088c0168400007000060088c0124a1242800006000250088c0144a0124a,
  0x10ac000ac00000014ac004ac010ac000ac004700000100006008550170a000ac00025000ac00000014ac000ac00025008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x168a00007000060000100006000cc008550000600000014cc004cc010cc000cc00630000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac,
  0x6000400011300052000060005300006000530000600a500168400112000520000700006018540000600052000060025000855000320000600033000060003000230008540174a0172a0170a016aa,
  0x1720000700006000200085405c2c0174a0172a0170a016aa0168a00172000720003200007000060003300006000330000600030000200085405c2c0174a0172a0170a016aa0168a001720003200007,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a000060006000020008540174a0172a0170a016aa0168a,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00000014ac000ac00025000ac0107400075008550170a00000014ac004ac,
  0x600033000060003000230008540172a0170a016aa0168a0144a000070000600000014cc000cc00000014cc004cc010cc000cc00630000ac00000014ac000ac00025000ac00000014ac004ac010ac,
  0x50c0110c0010c00690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0049000025000250002500025000250029000032,
  0x800008000080000800000600090001400090c000250090c0002500d0c0090c0002500d0c0090c00890000000150c0010c000010010c008550172a00894008550170a000000150c0050c0110c0010c,
  0x17200032000070000600080001400090c000060008000d0c0090c00006010740007500855000060090c00006000250090c000060008000d0c0090c000060008000d0c0090c0000600a900008000080,
  0x16aa0168a0144a001720000700006000200085405c2c0172a0170a016aa0168a0144a00172000720003200007000060003300006000330000600030000200085405c2c0172a0170a016aa0168a0144a,
  0x520000600113000520000600a50016840144a00112000520000700006018540000600052000060185400006000520000600250008550144a0124a12428000060006000020008540174a0172a0170a,
  0x60108400a0a0000700006010840000700006000900108a00006001110088c000250088c0144a0124a12428000060002000c8c0188c0088c00a5000040000400000100006008ac000520000600113,
  0xac004900108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007000060108400007000060108400c0a00007,
  0x14ac004ac010ac000ac0069000025008550124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x106c000750146a00e6a0e60800006008ac0089000025008550124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x10000006001000000600025000060088c0006c000060008000001000060106c0007500e6a0e60800006008ac000250146a00006008ac018940106c000750146a00e6a0e6080000600cac008ac01894,
  0x52000060025000855000060088c0002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a124280000600040000250088c0124a12428000060002000c8c0188c0088c0144a0000600100,
  0x188c0088c0002000c8c0188c0088c00a50000400000100006008ac000520000600113000520000600113000520000600a50016840144a00112000520000700006018540000600052000060185400006,
  0x1110011100006000510142a000060004000040000400004001084001120000700006008550174a0005200006000530000600001000060088c01075008550170a0005200006002500088c0002000c8c,
  0x1000060088c000060088c0002001c8c0088c00040000250000600053000060005300006008500002500006000530000600025000060005300006002500088c0002000c8c0188c0088c00a5000006,
  0x108a000070000600090000060025000006000510002000c8c0188c0088c000400002500006000530000600025000060005300006002500088c0002000c8c0188c0088c008500002000c8c0188c0088c,
  0x700006016840108a000070000600290016840108a0142a0000700006016840108a0000700006016840108a00e0a0000700006016840108a00c0a0000700006016840108a00a0a000070000601684,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0000700006016840108a00c0a0000700006016840108a00a0a,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00690000250172a0124a0005200006000cc000010144a144280005200006000cc,
  0x4ec010ec000ec0000600000014ec004ec010ec000ec00e6a0e6080000600000014ec004ec010ec000ec00470008cc00890000250172a0124a0005200006000cc000010144a144280005200006000cc,
  0x4ec010ec000ec00e6a0e6080000600000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000045000ec0000100006000ec00e6a0e608000060000100006000ec00e6a0e6080000600000,
  0x670000060008000045008cc00025008cc00065008cc00060000250108a000ec0000100006000ec00e6a0e608000060000100006000ec00e6a0e6080000600000004ec010ec000ec0000600000014ec,
  0xcc00025000cc0000100006000cc00006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0xcc00025000cc0000100006000cc00006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470010840142a0000700006,
  0x106a0142a0000700006016840106a0142a0000700006016840106a0142a0000700006016840106a0142a00c0a0000700006016840106a0142a00a0a0000700006016840106a0142a000070000600090,
  0x10ec000ec00490010840106a0142a0000700006010840106a0142a0000700006010840106a0142a00c0a0000700006010840106a0142a00a0a0000700006010840106a0142a00007000060029001684,
  0x172a00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec,
  0x600008000025008ec00025008ec00025008ec0008000001000060090c00001000060090c00001000060090c00001000060090c00a90008ec00890010840106a0000700006000ec0000600025000ec,
  0xcc000250005200006000cc0000100006000cc00006000cc0000600000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000006,
  0x108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090,
  0x10ec000ec00000014ec004ec010ec000ec00490016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a00007000060029001684,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690000250005200006000ec00025000ec00000004ec010ec000ec00000014ec004ec,
  0x8ec00025008ec0008000001000060090c00001000060090c00001000060090c00001000060090c00a90008ec008900108400152000520000700006000ec00006001330000700006000ec0000600000,
  0x6000cc0000600000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700008000025008ec00025,
  0x10840142a0000700006010840142a0000700006010840142a00c0a0000700006010840142a00a0a0000700006010840142a0000700006000900108a000cc000250005200006000cc0000100006000cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec00490010840142a0000700006010840142a00c0a0000700006010840142a00a0a0000700006010840142a000070000600290010840142a0000700006,
  0xec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006900000100006000ec008550000600894008550000600000004ec010ec000ec00000014ec,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700000600040000600008000025008ec00001008ec00025008ec00025008ec00890000250005200006,
  0x142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000ac000250172a0124a00006000ac01854008550144a1442800006000ac00000014ac004ac010ac,
  0xc0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a,
  0x144a1442800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0142a0000700006016840108a0142a0000700006016840108a0142a,
  0x8550144a1442800006000cc0172a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00690000250172a0124a00006000cc00025,
  0x14ac004ac010ac000ac006700008000025008cc00025008cc00025008cc00040000250144a1442800052000060004500006000450000600250008cc00890010840124a0000700006000cc0000601854,
  0xac000250172a0124a00006000ac01854008550144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x142a000070000600290010840142a0000700006010840142a0000700006010840142a0000700006010840142a00c0a0000700006010840142a00a0a0000700006010840142a0000700006000900108a,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490010840142a0000700006010840142a0000700006010840142a00c0a0000700006010840142a00a0a000070000601084,
  0x100006008550144a1442800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006900000100006000cc008550000600894008550172a00000014cc,
  0x188c0088c00a50000060006c00006000400004001854008550172a0144a0124a1442800006000600008000025008cc00025008cc00025008cc00045008cc0089000894008550172a0124a00006000cc,
  0x10ac000ac00000014ac004ac010ac000ac006700002000c8c0188c0088c000250088c0002000c8c0188c0088c008500002000c8c0188c0088c000250088c0002001c8c0088c000250088c0002000c8c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00470000010085500006000ac0000100006000ac008550000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x2000c8c0188c0088c0085000006001000010000006000400006000040000250000600001008550150a000060002500006000250000600250000ac00025000ac00025000ac00000004ac010ac000ac,
  0x4ac010ac000ac0067000025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000e6a0e6080000600025000060006c00006000710002000c8c0188c0088c00001000060088c,
  0x2000c8c0188c0088c00a500006000060000600006001894008950106c000750108a000ac01894008950106c000750108a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x100000060010000006000400002000c8c0188c0088c00120000060088c000600006000060008940106c0007500e6a0e6080000600025000060088c0006c00006000710108a0088c00001000060088c,
  0xac00000014ac004ac010ac000ac006700172a0124a000060005100006000510002000c8c0188c0088c0124a00006000250088c0144a0124a14428000060002000c8c0188c0088c008500000600100,
  0xac0047000894008550170a000ac00025000ac00000014ac000ac00894008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x8cc00052000060005300006000530000600a50000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x14ec004ec000ec00000014ec004ec000ec006b000025000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b00005200006002500002000ccc018cc,
  0x8ec0168400c8b0142a000070000600cec008ec016840108b0142a000070000600cec008ec008b00000100006000ec008550000600000014ec000ec00894008550000600000014ec004ec000ec00000,
  0x490001110005200006000a000894008550000600894008550000600894008550000600894008550000600ab0000a0000a0000a0000a0000a0000a0000a0000b000006000010000600cec008ec00025,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x8ec000060008000cec008ec0000600a900002500cec008ec00025008ec0002500cec008ec0002500cec008ec0089001854008550000600000014ec000ec016840142a00112000070000600000014ec,
  0x10ac000ac00000014ac004ac010ac000ac006700144a144280000600060000400010000100000060010000006008540150a0000600025000060008000025008ec000060002001cec008ec0000600025,
  0xac0047000001008550170a000ac00000014ac000ac00025000ac0107400075008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x108a0142a000070000600090000060011100111000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x142a000070000600290016840108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a000070000601684,
  0x4cc010cc000cc00000004cc010cc000cc00490016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a,
  0x14cc000cc01854008550172a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc,
  0x4cc010cc0075000025010cc00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc005500000600080000730000700006008cc00025008cc00025008cc00025008cc0089000000,
  0xccc008cc0168400a8b000070000600ccc008cc0168400a8b000070000600ccc008cc0095001854008550172a0000100006008550000600000004cc010cc00000004cc010cc00000004cc010cc00000,
  0x1400000600ccc008cc00006001400000600ccc008cc00006001400000600ccc008cc0000600b500014000140000060014000140001400014000140001500000600025008cc0168400c8b0000700006,
  0x855000060005200006000250005200006002500000600100001000000600001000060085500006001400085400006008cc000060002001ccc008cc008550000600001000060085500006008cc00006,
  0x1074000750085500006000400014000006008cc0005200006008540108a00006008cc00052000060002000ccc018cc008cc000520000600a50010740007500855000060005200006001130000700006,
  0x600113000520000600a50016840142a00112000520000700006018540000600052000060185400006000520000600250008550172a0144a0124a1442800006000600010000100000060010000006,
  0x108400a0a0000700006010840000700006000900108a00006001110088c000250088c0144a0124a14428000060002000c8c0188c0088c00a5000040000400000100006008ac00052000060011300052,
  0x108400007000060108400007000060108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400007000060108400c0a0000700006,
  0xac00690000250124a00006000ac0107400075008550144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00490,
  0xe60800006008ac00890000250124a00006000ac0107400075008550144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x10000006001000000600025000060088c0006c0000600080008940106c0007500e6a0e60800006008ac0002500006008ac008940106c0007500e6a0e6080000600cac008ac008940106c0007500e6a,
  0x6000520000600250008550172a0002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a1442800006000400002000c8c0188c0088c0124a00006000250088c0144a144280000600100,
  0xc8c0188c0088c0002000c8c0188c0088c00a50000400000100006008ac000520000600113000520000600113000520000600a50016840142a001120005200007000060185400006000520000601854,
  0x400004000040000400002500052000060005300006008540172a0170a0005200006002500088c00020
]
private def s4 : State := State.mk 4 10020638464969081737855105216880557307416826 12278750506819351028437071569774081428205317 3305152413697094661107 12635148 45451955638 50312437174 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w4 : List Nat := [
  0xc8c0188c0088c0002000c8c0188c0088c0002001c8c0088c000400006500006000530000600850000650000600053000060006500006002500088c00a5000006001110011100006000510000600051,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000006002500002000c8c0188c0088c00040000650000600053000060006500006002500088c0085000020,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00630000cc000250124a124280005200006000cc000250144a144280005200006000cc00000004cc010cc000cc00000,
  0x108a0142a0122a0000700006016840108a0142a00e0a0000700006016840108a0142a00a0a0000700006016840108a0142a00007000060009000032000060003000230010840142a000070000600000,
  0x12c000000152c0052c0112c0012c00490016840108a0142a0122a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a000070000600290016840108a0142a000070000601684,
  0x152c0052c0112c0012c000000152c0052c0112c0012c0000600690000250124a1242800052000060012c000250144a1442800052000060012c000000052c0112c0012c000000152c0052c0112c,
  0x80000250092c000250092c000250092c000450092c00890010840124a12428001520005200007000060012c0000601854008550144a1442800052000060012c0172a000000152c0052c0112c0012c,
  0xe0a0000700006016840108a0142a0122a00e0a0000700006016840108a0142a00e0a0000700006016840108a0142a00e0a00a0a0000700006016840108a0142a00e0a0000700006000900003200006,
  0x112c0012c000000152c0052c0112c0012c00490016840108a0142a0122a00e0a0000700006016840108a0142a00e0a0000700006016840108a0142a00e0a00a0a000070000600290016840108a0142a,
  0x12c000000152c0052c0112c0012c000000152c0052c0112c0012c0000600690000250124a1242800052000060012c000250144a1442800052000060012c000000052c0112c0012c000000152c0052c,
  0x10840142a00007000060092c00006000250092c000450092c00890010840124a00e0a12428001520005200007000060012c0000601854008550144a1442800052000060012c0172a000000052c0112c,
  0x150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c006700004500045016840108a0142a00007000060027000020010840142a00032000070000600080000250092c,
  0x10cc000cc0067000020010840142a00172000070000600060010840124a12428001520005200007000060010c0000601854008550144a1442800052000060010c0172a000000050c0110c0010c00000,
  0x124280005200006000cc000250144a144280005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x10840142a0000700006010840142a0122a0000700006010840142a00e0a0000700006010840142a0000700006010840142a00a0a0000700006010840142a0000700006000900108a000cc000250124a,
  0x10ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490010840142a0122a0000700006010840142a0000700006010840142a00a0a0000700006010840142a000070000600290,
  0x6000ec00894008550144a144280005200006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000894008550000600894008550172a00000004ec,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000006000600008000025008ec00025008ec00025008ec00045008ec0089000894008550124a1242800052,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470010840142a0000700006000cc00065000cc00065000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x60002500c6a0c60800072000060002500e6a0e6080007200006010840106a0142a000070000600270000700000600111000cc00065000cc00065000cc00000004cc010cc000cc00000014cc004cc,
  0x100e6a00c6a0e6080c608000060000100e6a00c6a0e6080c608000060002500c6a0c608000060002500e6a0e60800006016840106a0142a0000700006000600000100e6a00c6a0e6080c60800072,
  0x16840106a0142a0122a0000700006016840106a0142a0000700006016840106a0142a0000700006016840106a0142a00a0a0000700006016840106a0142a00007000060009000006001110000600060,
  0x106a0142a0122a0000700006010840106a0142a0000700006010840106a0142a0000700006010840106a0142a00a0a0000700006010840106a0142a000070000600290016840106a0142a0000700006,
  0xec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049001084,
  0x600010000894008550150a0000600894008550150a000060008000025008ec00025008ec00025008ec00045008ec00890010840106a0000700006000ec0000600025000ec0172a00000004ec010ec,
  0x630000520000600051000cc000650005200006000cc00065000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000006,
  0x142a0122a00c0a0000700006016840108a0142a0122a00a0a00007000060009000032000060023000030010840142a0122a000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x142a0122a00a0a0000700006016840108a0142a0122a000070000600290016840108a0142a0122a0000700006016840108a0142a0122a0000700006016840108a0142a0122a0000700006016840108a,
  0x10840142a0013200007000060012c00006000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c0000600690016840108a0142a0122a0000700006016840108a,
  0x10840142a0122a00032000070000600080000250092c000250092c000250092c000650092c00a90000250092c000250092c000250092c000650092c00890010840122a0015200007000060012c00006,
  0x108a0142a0122a0000700006016840108a0142a0122a0000700006016840108a0142a0122a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a00007000060009000020,
  0x50c0110c0010c00690016840108a0142a0122a0000700006016840108a0142a0122a00c0a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a00007000060029001684,
  0x890010840122a0015200007000060010c00006010840142a0013200007000060010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c,
  0x700006000900144a14428000520000600020010840142a0122a00172000070000600080000250090c000250090c000250090c000650090c00a90000250090c000250090c000250090c000650090c,
  0x700006016840108a0142a0122a0000700006016840108a0142a0122a00e0a0000700006016840108a0142a0122a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a,
  0x490016840108a0142a0122a00e0a0000700006016840108a0142a0122a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a000070000600290016840108a0142a0122a,
  0x10ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x14cc004cc010cc000cc0067000080010840122a0000700006008ec0000100006008ec00025008ec00045008ec0089000000014ec000ec01854008550000600000004ec010ec000ec00000014ec004ec,
  0x900005200006000510108a000cc000650005200006000cc00065000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x10840142a0122a000070000600290010840142a0122a0000700006010840142a0122a0000700006010840142a0122a0000700006010840142a0122a00a0a0000700006010840142a0122a0000700006,
  0x8ec00065008ec0089000894008550000600894008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00490010840142a0122a0000700006010840142a0122a00a0a0000700006,
  0xc8c0188c0088c0002001c8c0088c00a500000600051000060006c0000600040000400006000894008550144a1442800052000060008000025008ec00025008ec00065008ec00a9000025008ec00025,
  0x144280000601504016aa0168a0000700006008550124a1242800006000400002000cac018ac008ac0005200040000530000600053000060085000854008550150a002500002000c8c0188c0088c00020,
  0x6008ac0000600a50000450000600894008550150a00006000450000600250000060006c00006000710002000c8c0188c0088c00001000060088c008500000600100001000000600854008550144a,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000e6a00c6a0e6080c60800006000400002000cac018ac008ac000060002000cac018ac008ac0000600025008ac0000600001,
  0x1000060088c00a500006000060000600006000001000ac01894008950106c000750108a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025,
  0x100000060010000006000400002000c8c0188c0088c0002000c8c0188c0088c000600006000060008940106c0007500e6a00c6a0e6080c6080000600025000060088c0006c00006000710108a0088c,
  0x6000250088c008550144a0124a1442812428000060002000c8c0188c0088c008500000600040001000010000006000010000600006000060185400111008550144a0124a14428124280000600100,
  0xa500003200006002300003000894008550170a000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006300124a12428000060005100006000510002000c8c0188c0088c0124a12428,
  0x10c008940085500006000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c006700005200006002500002000cec018ec008ec000520000600053000060005300006,
  0x111001110010c000250010c000000150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000250010c000000150c,
  0x142a00a0a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a00a0a0000700006016840108a0142a00c0a00a0a0000700006016840108a0142a00a0a00007000060009000006,
  0x152c0052c0112c0012c000000052c0112c0012c00490016840108a0142a0122a00a0a0000700006016840108a0142a00a0a0000700006016840108a0142a00a0a000070000600290016840108a,
  0x92c0007300007000060092c00890018540085500006000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c,
  0x10c000000150c0050c0110c0010c006700005200006000600010000006001000000600100000060089400855000060010000006001000000600894008550000600080000730092c000250092c00073,
  0x150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000250010c000000150c0010c01684001120000700006000000150c0050c0110c0010c000000050c0110c,
  0x16840106a0142a0000700006016840106a0142a00c0a0000700006016840106a0142a00a0a0000700006000900000600111001110010c000250010c000000150c0010c000000150c0050c0110c0010c,
  0x142a0122a0000700006010840106a0142a0000700006010840106a0142a00a0a0000700006010840106a0142a000070000600290016840106a0142a0000700006016840106a0142a0122a0000700006,
  0x152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c00490010840106a,
  0x49001854008550000600025016840142a0080a001120000700006000250002500025000900000600080000730092c000250092c000730092c000250092c00890018540085500006000000152c0012c,
  0x1120000700006000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c,
  0x250092c00006000730092c0000600a900008000080000800008000006002900002500d2c0092c000250092c000250092c0002500d2c0092c00890018540085500006000000152c0012c016840142a,
  0x16aa0168a00032000070000600040000600010000100000060010000006008540150a000060004500006001000010000006008540150a00006000800008000d2c0092c000060002001d2c0092c00006,
  0x50c0110c0010c000000150c0050c0110c0010c006700005200006002500002000cec018ec008ec00052000060005300006000530000600a5000032000060023000020008540174a0172a0170a,
  0x150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000250010c000000150c0010c008940085500006000000150c0050c0110c0010c,
  0xa0a0000700006016840108a0142a00a0a0000700006016840108a0142a00a0a0000700006016840108a0142a00a0a0000700006000900000600111001110010c000250010c000000150c0010c00000,
  0x490016840108a0142a0122a00a0a0000700006016840108a0142a00a0a0000700006016840108a0142a00c0a00a0a000070000600290016840108a0142a00a0a0000700006016840108a0142a0122a,
  0x152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c,
  0x600010000006001000000600100000060089400855000060010000006001000000600894008550000600080000250092c000250092c000730092c0007300007000060092c00890018540085500006,
  0x150c0050c0110c0010c00470000250010c000000150c0010c01684001120000700006000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c006700005200006,
  0xa0a0000700006016840106a0142a0000700006000900000600111001110010c000250010c000000150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c,
  0x10840106a0142a00c0a0000700006010840106a0142a00a0a000070000600290016840106a0142a0000700006016840106a0142a0122a0000700006016840106a0142a0000700006016840106a0142a,
  0x690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c00490010840106a0142a0122a0000700006010840106a0142a0000700006,
  0x49000025000250002500025002900000600080000250092c000250092c000730092c000250092c00890018540085500006000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c,
  0x1120000700006000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c,
  0x6000730092c0000600a9000080000800008000080000800008000006000900002500d2c0092c000250092c000250092c0002500d2c0092c00890018540085500006000000152c0012c016840142a,
  0x72000320000600040000600010000100000060010000006008540150a000060004500006001000010000006008540150a00006000800008000d2c0092c000060002001d2c0092c00006000250092c,
  0x16aa0168a000720003200007000060006000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470,
  0x8550170a000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006300144a144280000600020008940085505c2c0172a0170a016aa0168a000070000600020008540174a0172a0170a,
  0x4ec010ec000ec0047000000014ec000ec00025000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec006700000600111001110003200006002300003000894,
  0xc0a0000700006016840108a0142a00a0a000070000600090000ec00000014ec000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec,
  0x6016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a,
  0x90c000730090c000450090c00890000000150c0010c01854008550172a000000150c0050c0110c0010c000000050c0110c0010c00690016840108a0142a0122a0000700006016840108a0142a00007,
  0xec00000004ec010ec000ec00000014ec004ec010ec000ec006700000600060000800007300007000060090c000250090c000250090c000730090c000450090c00a900007300007000060090c00025,
  0xec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000000014ec000ec00025000ec00000014ec004ec010ec,
  0x50c0110c000000050c0110c000000050c0110c000000050c0110c0055000025000060089400855000060002500006000250000600025000060002500006001500000600111000ec00000014ec,
  0x600b5000006000250090c000250090c0014000d0c0090c0014000d0c0090c0095001854008550172a008940085500006000000050c0110c000000050c0110c000000050c0110c00750000250110c,
  0x600010000894008550000600140001400000600d0c0090c000060089400855000060089400855000060090c0000600073000060090c00006001400000600d0c0090c00006001400000600d0c0090c,
  0x894008550108a008ec00052000060002000cec018ec008ec000520000600a5000894008550000600052000060006500052000060006500052000060025000006001000010000006008940085500006,
  0x111001110003200006002300002000894008550174a0172a0170a016aa0168a0142a0003200007000060010000100000060010000006008940085500006000400002000cec018ec008ec0005200006,
  0xec00000004ec010ec000ec00000014ec004ec010ec000ec0047000000014ec000ec00025000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000006,
  0x16840108a0142a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000ec00000014ec000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec,
  0x122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a000070000600290016840108a0142a0000700006016840108a0142a0122a0000700006,
  0x90c00a900007300007000060090c000250090c000730090c000450090c00890000000150c0010c01854008550172a000000150c0050c0110c0010c000000050c0110c0010c00690016840108a0142a,
  0xec00025000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec006700000600060000800007300007000060090c000250090c000250090c000730090c00045,
  0x25002900000600111000ec00000014ec000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000000014ec,
  0x50c0110c0010c000000050c0110c0010c00690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0049000025000250002500025,
  0x800008000080000800008000006000900168400a8b000070000600d0c0090c000250090c000250090c0002500d0c0090c00890000000150c0010c01854008550172a00894008550170a000000150c,
  0x855000060006000100008940085500006000800008000d0c0090c000060008000d0c0090c000060002001d0c0090c00006000250090c00006000730090c000060008000d0c0090c0000600a9000080,
  0x520000600894008550108a008ec00052000060002000cec018ec008ec000520000600a500089400855000060005200006000650005200006000650005200006002500000600100001000000600894,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004700007200032000060010000100000060010000006008940085500006000400002000cec018ec008ec,
  0x85505c2c0172a0170a016aa0168a0142a00007000060002000894008550174a0172a0170a016aa0168a0142a000720003200007000060006000000014ec000ec00025000ec00000014ec004ec010ec,
  0x520000600113000520000600113000520000600a50016840142a00112000520000700006018540000600052000060185400006000520000600250008550144a0124a1442812428000060002000894,
  0x10840000700006000900108a000060011100006000510088c000250088c008550144a0124a1442812428000060002000c8c0188c0088c00a500004000040010840142a00a0a001120000700006008ac,
  0x4ac010ac000ac004900108400007000060108400007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400007000060108400a0a0000700006,
  0x14ac004ac010ac000ac00690010840000700006008550124a1242800006000ac000010188c00895008550144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0xc6a0e6080c60800006008ac00890010840000700006008550124a1242800006000ac000010188c00895008550144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x144a0124a14428124280000600100001000000600025000060088c0006c0000600080008940106c0007500e6a00c6a0e6080c60800006008ac0002500e6a0e60800006008ac008940106c0007500e6a,
  0x4000040000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a144280000600040010840142a00112000070000600855
]
private def s5 : State := State.mk 4 10020638464969081737864552255689306348540154 12278750506819351028427629142651351351340805 3305152416978449675251 12635148 45452185014 50312207798 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w5 : List Nat := [
  0x10cc000cc006700000600111001110005200006002500002000cac018ac008ac00052000060005300006000530000600a50016aa0088c0002000c8c0188c0088c008500000600051000060005100006,
  0x6000cc00025000cc000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0xcc00025000cc000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470010840142a00007,
  0x142a0000700006016840106a0142a0122a0000700006016840106a0142a0000700006016840106a0142a00c0a0000700006016840106a0142a00a0a0000700006016840106a0142a000070000600090,
  0x490010840106a0142a0122a0000700006010840106a0142a0000700006010840106a0142a00c0a0000700006010840106a0142a00a0a0000700006010840106a0142a000070000600290016840106a,
  0x10ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0xcc00000014cc004cc010cc000cc0067000006000600008000025008ec00025008ec00025008ec00025008ec00890010840106a001520000700006000ec0000600025000ec0172a00000014ec004ec,
  0x4cc010cc000cc00470016840142a0000700006000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x112000070000600025000250002500025000900000600111000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x25000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490000250002500025000250002500290000250000600025016840142a0080a,
  0x8ec00025008ec008900000100006000ec0000600001000ec0172a016840142a00112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690,
  0x60006c00006000600010000894008550150a00006000800002001cec008ec0000600001008ec000060008000cec008ec0000600025008ec0000600a900000100cec008ec00001008ec0002500cec,
  0x700006016840108a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a0000700006000900000600100001000000600894008550150a,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc004900108400007000060108400007000060108400c0a00007000060108400a0a000070000601084000070000600290016840108a0142a,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0069000025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x107400075008550150a000060006c00006000800000100006008cc0000100006008cc0000100e6a0e60800006008cc0000100e6a0e60800006008cc0089000025000cc00025000cc00000014cc004cc,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000006001110011100052000060010000100000060010000006,
  0x6016840108a0142a0122a0000700006016840108a0142a0122a00c0a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a000070000600090000cc00025000cc00025,
  0x16840108a0142a0122a00c0a0000700006016840108a0142a0122a00a0a0000700006016840108a0142a0122a000070000600290016840108a0142a0122a0000700006016840108a0142a0122a00007,
  0x14ec004ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0142a0122a0000700006,
  0x25008ec00890010840122a001520000700006000ec00006010840142a001320000700006000ec0000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700008000025008ec00025008ec00025008ec,
  0x700006010840142a0122a0000700006010840142a0122a00c0a0000700006010840142a0122a00a0a0000700006010840142a0122a0000700006000900108a000cc00025000cc00025000cc00000,
  0x490010840142a0122a0000700006010840142a0122a00c0a0000700006010840142a0122a00a0a0000700006010840142a0122a000070000600290010840142a0122a0000700006010840142a0122a,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec0069000894008550000600894008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc004700000600006000600008000025008ec00001008ec00025008ec00025008ec0089000025000ec00025000ec00000014ec004ec010ec000ec,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000025000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x40001000000600100000060010000006010740007500006001000000600100000060006000025000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x45000cc00045000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000052000060005300006002500088c00a50,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067001704016aa0168a0108b0142a0000700006000cc,
  0x601084000070000600290010840142a00007000060108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a000060011100000014cc,
  0x88c0006c00006000600108400007000060007300006000730000600073000060007300006000730000600073000700108400007000060108400007000060108400c0a00007000060108400a0a00007,
  0x6000400002000c8c0188c0088c0002000c8c0188c0088c000400006001704016aa0168a0108b0142a0000700006000cc00045000cc00045000cc00100001000000600100000060002500006000cc,
  0x2500052000060005300006002500088c008500002000c8c0188c0088c0002001c8c0088c0004000053000060005300006008500002500052000060005300006002500088c00a50001110124a12428,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c0002000c8c0188c0088c00040,
  0x14ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00025000ac00000014ac000ac,
  0x600025000060007000052000060025000032000060003000230008540172a0170a016aa0168a0142a000070000600000004cc010cc000cc00000014cc004cc010cc000cc00630000ac00025000ac,
  0x600250000320000600030000200085405c2c0172a0170a016aa0168a0142a00172000320000700006000330000600040000250005200006000600185400855000060002500006000250000600025,
  0x6000250000600052000200085405c2c0172a0170a0168a0142a00a0a0017200072000320000700006000330000600040000250005200006000600002500006000250000600025000060027000052,
  0x168a0108a00c0a000070000601704016aa0168a0108a00a0a000070000601704016aa0168a0108a00007000060009000006000400006000020008540174a0172a0170a016aa0168a0142a0017200007,
  0xa0a000070000601704016aa0168a0108a00007000060029001704016aa0168a0108a0142a000070000601704016aa0168a0108a0122a000070000601704016aa0168a0108a000070000601704016aa,
  0x108c0008c000000148c0048c0108c0008c0049001704016aa0168a0108a0122a000070000601704016aa0168a0108a000070000601704016aa0168a0108a00c0a000070000601704016aa0168a0108a,
  0x148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00690000450008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x60006c000060008000001000060088c00001000060088c0000100e6a00a6a0e6080a6080000600c8c0088c00001000060088c00890000450008c000000148c0008c000000048c0108c0008c00000,
  0x88c008500002000c8c0188c0088c0002001c8c0088c0000100006008ac00052000250000600053000060005300006002500088c00a50001110144a1442800006001000010000006001000000600025,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c000400002500052000060005300006000530000600250,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00000014ac000ac00025000ac00000004ac010ac000ac,
  0x16840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a0000700006000900000600111000ac00000014ac000ac00025000ac00000,
  0x142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0122a0000700006,
  0x4cc010cc000cc0069000000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0142a0122a0000700006016840108a,
  0x6002500000600080000730000700006008cc00001008cc00025008cc00025008cc0089000000014cc000cc01854008550172a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0xec00000014ec004ec010ec000ec00000014ec004ec010ec000ec004900002500894008550000600025000250002500290000250000600025008940085500006000250002500025000250009000052,
  0x14ec000ec01854008550172a00894008550000600000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000000014ec000ec00025000ec00000004ec010ec,
  0x250005200006000800008000cec008ec0000600001008ec000060008000cec008ec0000600025008ec0000600a9000073000070000600cec008ec00001008ec0002500cec008ec00025008ec00890,
  0x601704016aa0168a0108a0142a00a0a000070000601704016aa0168a0108a0142a000070000600090000060004000060001000010000006008940085500006000400089400855000060005200006,
  0x142a00007000060029001704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a00c0a00007,
  0x168a0108a0142a000070000601704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a00c0a000070000601704016aa0168a0108a0142a00a0a000070000601704016aa0168a0108a,
  0x148c0048c0108c0008c00690000000148c0008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0049001704016aa,
  0x100e6a00a6a0e6080a6080000600c8c0088c00001000060088c00890000000148c0008c000450008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00000,
  0x10000006001000000600040008940007500855016aa0088c000250088c0085000025000250002500025002500000600006000800108400e6a00a6a0e6080a60800007000060088c00001000060088c,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700124a124280000600051016aa0088c0002000c8c0188c0088c0124a12428000060002000c8c0188c0088c008500000600100,
  0xac00000014ac004ac010ac000ac0047000894008550170a000ac00025000ac00000014ac000ac00894008550170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x6002500002000ccc018cc008cc00052000060005300006000530000600a50000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x700006016840108a0142a00c0a0000700006016840108a0142a00c0a0000700006016840108a0142a00c0a00a0a0000700006016840108a0142a00c0a00007000060009000006001110011100052,
  0x6016840108a0142a00c0a0000700006016840108a0142a00c0a00a0a0000700006016840108a0142a00c0a000070000600290016840108a0142a00c0a0000700006016840108a0142a0122a00c0a,
  0x14ec004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00490016840108a0142a0122a00c0a00007,
  0x100000060089400855000060008000025008ec00001008ec000730000700006008ec00025008ec0089001854008550000600000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x14ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00490001110005200006001000000600100000060010000006010740007500855000060010000006,
  0x25008ec0089001854008550000600000014ec000ec016840142a00112000070000600000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00000,
  0x60010000006008540150a000060002500006000800008000cec008ec000060002001cec008ec0000600025008ec0000600025008ec0000600a900002500cec008ec00025008ec0002500cec008ec,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a144280000600060000400010000100,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00000014ac000ac00025000ac0107400075008550170a,
  0x108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600090000060011100111000ac00000014ac000ac00025000ac00000,
  0x700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0122a000070000601684,
  0x10cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0142a0122a0000700006016840108a0142a,
  0x1110000600080000730000700006008cc00025008cc00025008cc00025008cc0089000000014cc000cc01854008550172a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x8940085500006001000089400855000060004000053000060002001ccc008cc00052000060002000ccc018cc008cc000520000600a5000053000060002500052000060002500052000060025000006,
  0x60107400075008550108a008cc00052000060002000ccc018cc008cc000520000600a500107400075008550000600052000060002500052000060002500052000060025000006001000010000006,
  0xa0a0000700006010840000700006000900108a00006001110088c0002000c8c0188c0088c00a5000060001000010000006001000000601074000750085500006000400002000ccc018cc008cc00052,
  0x7000060108400007000060108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400007000060108400c0a000070000601084,
  0x690000250124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0049001084,
  0x6008ac00890000250124a1242800006000ac000250144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x600080008940106c0007500e6a00a6a0e6080a60800006008ac0002500a6a0a60800006008ac008940106c0007500e6a00a6a0e6080a6080000600cac008ac008940106c00075016aa00e6a0e608,
  0x188c0088c008500144a0124a144281242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a1442800006001000010000006001000000600025000060088c0006c,
  0x8ac000520000600113000520000600113000520000600a50016840142a0011200052000070000601854000060005200006018540000600052000060025000855016aa0088c000250088c0002000c8c,
  0x4000025000520000600001000060088c00075008550170a000520000600001000060088c00075008550170a0005200006002500088c000250088c0002000c8c0188c0088c00a50000400000100006,
  0x4000040
]
private def s6 : State := State.mk 4 10020635806513090168032801835263266644119802 12278750506819351028427629142651351351340805 3286705672904740123635 12635148 44244221366 50312207798 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w6 : List Nat := [
  0x14cc004cc010cc000cc00470000520000600053000060025000053000060005300006008500088c00a50001110124a124280000600051000060005100006000180005100006000510142a00006,
  0x10cc000cc00670008540174a0172a0170a016aa0168a0142a0000700006000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x106a0142a0000700006000cc00025000cc00000014cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x2000c8c0188c0088c00040016a4010ab0168a00a8b000520000700006000530000600250016aa0088c008500002000c8c0188c0088c0002001c8c0088c000400006001704016aa010ab0168a0108b,
  0x25000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c,
  0x600250000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac,
  0xa0a0000700006016840108a0142a00a0a0000700006016840108a0142a00c0a00a0a0000700006016840108a0142a00a0a0000700006016840108a0142a00a0a000070000600090000060011100052,
  0x700006016840108a0142a00a0a0000700006016840108a0142a00c0a00a0a0000700006016840108a0142a00a0a000070000600290016840108a0142a00a0a0000700006016840108a0142a0122a,
  0x10ec000ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490016840108a0142a0122a00a0a,
  0x600100000060089400855000060008000025008ec00001008ec00025008ec000730000700006008ec0089001854008550000600000014ec000ec00000014ec004ec010ec000ec00000014ec004ec,
  0x14ec004ec010ec000ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490000520000600100,
  0xcec008ec0000600a900002500cec008ec00025008ec0002500cec008ec00025008ec0089001854008550000600000014ec000ec016840142a00112000070000600000014ec004ec010ec000ec00000,
  0x601704016aa0168a0108a00a0a000070000601704016aa0168a0108a00007000060009000006000400006000040000800008000cec008ec000060002001cec008ec0000600025008ec0000600080,
  0x16aa0168a0108a00007000060029001704016aa0168a0108a0142a000070000601704016aa0168a0108a0122a000070000601704016aa0168a0108a000070000601704016aa0168a0108a00c0a00007,
  0x48c0108c0008c0049001704016aa0168a0108a0122a000070000601704016aa0168a0108a000070000601704016aa0168a0108a00c0a000070000601704016aa0168a0108a00a0a000070000601704,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c00690000450008c000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c,
  0x1000060088c00001000060088c0000100e6a00a6a0e6080a6080000600c8c0088c00001000060088c00890000450008c000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x4cc010cc000cc0047000006000530000600053000060025000025016aa008ac0005200006008500088c00a50001110144a1442800006001000010000006001000000600025000060006c0000600080,
  0x670008540174a0172a0170a016aa0168a0142a0000700006000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x700006000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x16a4010ab0168a00a8b0142a0005200007000060005300006000530000600250016aa0088c008500002000c8c0188c0088c0002001c8c0088c000400006001704016aa010ab0168a0108b0106a0142a,
  0x14ac000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c00040,
  0x111000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550170a000ac00000,
  0x700006016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a00007000060009000006,
  0x16840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a,
  0x10cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490,
  0x4cc010cc00000004cc010cc00000004cc010cc005500000600080000730000700006008cc00025008cc00025008cc00025008cc0089000000014cc000cc01854008550172a00000014cc004cc,
  0x25008cc01684000070000600ccc008cc0095001854008550172a00894008550000600000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc0075000025010cc00000004cc010cc,
  0xccc008cc00006008940085500006008cc00006001400000600ccc008cc0000600b500014000140000060014000140001400014000140001500000600025008cc0168400c8b000070000600ccc008cc,
  0x16aa0168a0108a0142a00007000060009000006000400006000100001000000600894008550000600140001400000600ccc008cc00006008940085500006008940085500006008cc000060014000006,
  0x601704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a00c0a000070000601704016aa0168a0108a0142a00a0a000070000601704,
  0x70000601704016aa0168a0108a0142a00c0a000070000601704016aa0168a0108a0142a00a0a000070000601704016aa0168a0108a0142a00007000060029001704016aa0168a0108a0142a00007,
  0x148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0049001704016aa0168a0108a0142a000070000601704016aa0168a0108a0142a,
  0x88c00890000000148c0008c000450008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000000148c0008c000450008c,
  0x16aa0088c0085000025000250002500025002500000600006000800108400e6a00a6a0e6080a60800007000060088c00001000060088c0000100e6a00a6a0e6080a6080000600c8c0088c0000100006,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a144281242800006001000010000006001000000600040010740007500855016aa0088c010740007500855,
  0x16aa008ac00025008ac00025008ac00855016aa008500009400075008550170a008ac00025008ac00025008ac00a500008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700004000040016840142a0011200052000070000601854000060005200006018540000600052000060025000855,
  0x4500290000250000600025017440172a0170a010ea010ca016aa010aa0142a0080a0011200007000060002500025000250004500090000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x14ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004900002501504010ea010ca016aa010aa0148b0142a0080a001120000700006000250002500025,
  0x10000600cac008ac008540170a016aa008ac0089000000014ac000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac,
  0x8000094000750085500006000940007500855000060009400075008550000600094000750085500006000940007500855000060009400075008550000600a90000010000600cac008ac00025008ac,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a144281242800006000400006000094008550170a0008c000000148c0008c000000148c0008c,
  0x2000cac018ac008ac00025008ac00855016aa008500009400075008550170a008ac0002000cac018ac008ac00025008ac00a500008c000000148c0008c000000148c0008c000000148c0048c0108c,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c006700004000040016840142a0011200052000070000601854000060005200006018540000600052000060025000855016aa008ac,
  0x250000600025017440172a0170a010ea010ca016aa010aa0142a0080a0011200007000060002500025000250004500090000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004900002501504010ea010ca016aa010aa0148b0142a0080a0011200007000060002500025000250004500290,
  0xcac008ac008540170a016aa008ac0089000000014ac000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000014ac,
  0x750085500006000940007500855000060009400075008550000600094000750085500006000940007500855000060009400075008550000600a90000010000600cac008ac00025008ac0000100006,
  0x12428000060002000c8c0188c0088c0144a0124a1442812428000060002000c8c0188c0088c008500000600040000400006000094008550170a0008c000000148c0008c000000148c0008c0008000094,
  0x4ac010ac000ac00000014ac004ac010ac000ac006700124a12428000060005100006000510000600051016aa0088c0002000c8c0188c0088c0124a1242800006000250088c0144a0124a14428,
  0x4ac010ac000ac0047000894008550170a000ac00025000ac00000014ac000ac00894008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x2000ccc018cc008cc00052000060005300006000530000600a50000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x4ec000ec00000014ec004ec000ec00000014ec004ec000ec0069000025000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec00490000520000600250,
  0x80000800009000006000010000600cec008ec00025008ec016840142a000070000600cec008ec00025008ec008900000100006000ec008550000600000014ec000ec00894008550000600000014ec,
  0x250029000025000250002500025000250009000006001110011100052000060008000894008550000600894008550000600894008550000600894008550000600a900008000080000800008000080,
  0x14ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec0049000025000250002500025,
  0x25000250002500025002b0018540085500006000250002500025000250002500025000b0000060008000001008ec000060008000cec008ec0000600025008ec000060089000000014ec000ec00000,
  0x4ec010ec000ec00000014ec004ec010ec000ec006b000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004b00002500025,
  0xcec000060002500006000a000cec0000600ab00002500cec000250002500cec0002500cec008b001854008550000600000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x4ac010ac000ac00000014ac004ac010ac000ac006700144a144280000600060000400010000100000060010000006008540150a000060002500006001000010000006008540150a00006000a0000a0,
  0x10ac000ac0047000894008550170a000ac00000014ac000ac00025000ac0107400075008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x4cc010cc00000004cc010cc00550000060011100111000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac,
  0x600ccc008cc0095001854008550172a00894008550170a00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc0075000025010cc00000004cc010cc00000004cc010cc00000,
  0x8cc0000600025008cc000060014000ccc008cc0000600b5000140001400014000140001400014000140001500000600025008cc016840108a00c8b000070000600ccc008cc00025008cc0108400007,
  0x18cc008cc000520000600a5000025000520000600025000520000600025000520000600250000060011100006001400014000ccc008cc000060002001ccc008cc0000600025008cc000060014000ccc,
  0x250005200006000250005200006002500000600100001000000600894008550000600100008940085500006000400002000ccc018cc008cc00052000060002001ccc008cc00052000060002000ccc,
  0x144281242800006000600010000100000060010000006010740007500855000060004000053000060107400075008550170a008cc00052000060002000ccc018cc008cc000520000600a500005300006,
  0x8ac000520000600113000520000600113000520000600a5001704010ea016aa0168a0108a0142a00112000520000700006018540000600052000060185400006000520000600250008550144a0124a,
  0x520000600a5001704010ca016aa0168a0108a0142a00112000520000700006018540000600052000060185400006000520000600250008550144a0124a14428124280000600040000400000100006,
  0x88c0144a0124a1442812428000060002000c8c0188c0088c0144a0124a1442812428000060002000c8c0188c0088c00a500004000040000400000100006008ac000520000600113000520000600113,
  0x1242800006000ac000250144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470000060011100006001110088c00025,
  0x600051000060005100000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670000450170a000ac000250124a,
  0x250144a0124a14428124280000600040000250144a0124a144281242800006001000002500006000ac0088c0006c00006010740007500006000ac0006c00006000450088c00006001110000600111,
  0x6001000000600025000060088c0006c0000600100001000000600025000060088c0006c0000600060000450170a000ac000250124a1242800006000ac000250144a1442800006000ac0004000040,
  0x8c000000048c0108c0008c000000048c0108c0008c004700144a0124a144281242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060010000100,
  0xcac018ac008ac008500009400075008550170a008ac00025008ac0002000cac018ac008ac00a500008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x108c0008c00670000400004001704016aa010aa0168a0108a0142a0011200052000070000601854000060005200006018540000600052000060025000855016aa008ac00025008ac00855016aa00020,
  0x2500006000250000600025000060002500006000450000600150000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x168a0000700006014ac010ac00000004ac010ac00000004ac010ac00000004ac010ac00000004ac010ac005500002500006008540172a0170a010ea010ca016aa010aa0108a0142a001120000700006,
  0x170a016aa008ac001400000600cac008ac00950017040150b016aa0168a0000700006014ac010ac00000004ac010ac00000004ac010ac00000004ac010ac00000004ac010ac00750017040150b016aa,
  0x6000940007500855000060000100006008ac00006001400000600cac008ac000060000100006008ac00006001400000600cac008ac0000600b500000600025008ac001400000600cac008ac00854,
  0x4000040000400006000094008550170a0008c000000148c0008c000000148c0008c00140001400000600cac008ac
]
private def s7 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506819034077091943551789830075625221 3286705669606205240307 12635148 44176850358 50312469942 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w7 : List Nat := [
  0x520000700006018540000600052000060025000855000060088c0172a0002000c8c0188c0088c008500144a0124a0000600018000060005100c2a0c208000060003100a2a0a20800006000310006c,
  0x2000c8c0188c0088c00a5000040017040150a010ea010ca010aa0108a0144a00a0a0080a001120000700006008ac000520000600113000520000600a5001704016aa010aa0168a0108a0144a00112,
  0x4000040000400004000040000250142a00006017040150a010ea010ca010aa0108a0011200007000060085512428000060002500e2a0e20800006000310174a00052000060005300006002500088c,
  0x51000060003100e2a0e208000060003100c2a0c208000060002000040000400010000100000060002500006000060185400111008550144a0124a1442812428000060001800006000510142a00006,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470016aa0088c0168400007000060088c0002000c8c0188c0088c008500000600051000060005100006,
  0x172a0170a016aa0168a0000700006016840000700006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0063000111000ac00025000ac00025000ac00000004ac010ac000ac,
  0x168a00a0a00172000720003200007000060003300006000330000600030000200085405c2c0174a0172a0170a016aa0168a00172000320000700006000330000600033000060003000230008540174a,
  0x14ac004ac010ac000ac00670001000010000006001000000600001000060007500006000250000600020008540174a0172a0170a016aa0168a001720000700006000200085405c2c0174a0172a0170a,
  0x2500170a000ac00025000ac00025000ac00140000ac0106c000750170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x88c00a5000060000400000100006008cc000060002000ccc018cc008cc000060000100006008d5008cc000060002000ccc018cc008cc0000600a500002500006016840011200007000060002500006,
  0x700006002900108400007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a00006001110088c0002000c8c0188c,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004900108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084,
  0x25000ac00045000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac00045000ac00000004ac010ac000ac,
  0x6c00006000800000100006008ac018940106c000750146a00a6a0a6080000600cac008ac018940106c000750146a00a6a0a6080000600cac008ac018940106c00075016aa0146a00006008ac00890,
  0xc8c0188c0088c008500144a0124a12428000060004000040000250174a00006000530000600025000060005300006002500088c0002000c8c0188c0088c00100001000000600100000060002500006,
  0x1110124a124280000600051000060005100006000400004000040000250174a0005200006000250170a0005200006002500088c0002000c8c0188c0088c00a500002500855016aa000060088c00020,
  0x14ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c00001000060088c00025016aa0088c00850,
  0x25000520000600250000ac00001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700000100006008550170a000ac00001000ac,
  0x900000600040000250088c0002001c8c0088c000400002500052000060005300006002500088c00a5000060000400000100006008cc00052000060005300006000530000600a50000250005200006,
  0x16aa0168a0108a000070000601704016aa0168a0108a0122a000070000601704016aa0168a0108a00c0a000070000601704016aa0168a0108a00a0a000070000601704016aa0168a0108a0000700006,
  0x108c0008c0049001704016aa0168a0108a0122a000070000601704016aa0168a0108a00c0a000070000601704016aa0168a0108a00a0a000070000601704016aa0168a0108a00007000060029001704,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x88c00025016aa0088c00850001110144a0000600100001000000600025000060006c000060008000001000060088c000010000600c8c0088c00001000060088c00890000250008c000000148c0008c,
  0x47000894008550170a000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa00006,
  0x600a5000025000520000600025000520000600025000520000600250000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a5000060000400002000ccc018cc008cc00052000060002001ccc008cc000520000600001008cc00052,
  0x14ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00000014ac000ac00025000ac00000,
  0x70000601704016aa0168a0108a0144a00a0a000070000601704016aa0168a0108a0144a00007000060009000006000400002000c8c0188c0088c0002001c8c0088c00060000250170a000ac00000,
  0x144a00a0a000070000601704016aa0168a0108a0144a00007000060029001704016aa0168a0108a0144a000070000601704016aa0168a0108a0144a000070000601704016aa0168a0108a0144a00c0a,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0049001704016aa0168a0108a0144a000070000601704016aa0168a0108a0144a00c0a000070000601704016aa0168a0108a,
  0x88c00001000060088c00890000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000000148c0008c000250008c000000148c,
  0xa500002500855016aa000060088c0002000c8c0188c0088c00025016aa0088c008500144a0124a12428000060010000100000060002500006000060008000001000060088c00006000010000600c8c,
  0x60002000c8c0188c0088c008500000600051000060004000040000400004000040000250174a00052000060005300006000250170a0005200006002500088c0002000c8c0188c0088c000250088c,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700000600051016aa0088c00001000060088c0124a12428000060002000c8c0188c0088c0144a0124a12428,
  0x172a0170a016aa0168a00007000060000100006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0063000111000ac000010124a1242800006000ac000250144a00006000ac,
  0x168a00a0a00172000720003200007000060003300006000330000600030000200085405c2c0174a0172a0170a016aa0168a00172000320000700006000330000600033000060003000230008540174a,
  0xac00000014ac004ac010ac000ac0067000100001000000600001000060007500006000250000600020008540174a0172a0170a016aa0168a001720000700006000200085405c2c0174a0172a0170a,
  0x2500006002500170a000ac000010124a1242800006000ac000250144a00006000ac00140000ac0106c000750170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x600060000400011300052000060011300052000060000100006008d5008cc000060002000ccc018cc008cc0000600a500089400075008550144a000520000601704016aa0168a001120000700006,
  0x14ac004ac010ac000ac00000004ac010ac000ac0047000006001110088c0002000c8c0188c0088c0144a0124a12428000060002000c8c0188c0088c00a500004000025008550144a0124a12428,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00670000450170a000ac000010124a1242800006000ac000250144a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x108400007000060108400c0a00007000060108400a0a0000700006000900108a00006000710000600111000060005100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x5300006000cc000010144a00006000cc00000014cc000cc00000014cc000cc004900108400007000060108400c0a00007000060108400a0a000070000601084000070000600290010840000700006,
  0xa6a0a608000060008000025008cc0002000ccc018cc008cc0000100006008cc000ac0106c00075010aa008900005300006000cc000010144a00006000cc00000014cc000cc00000014cc000cc00690,
  0x124a1242800006000ac000250144a00006000ac00040000250144a0124a1242800006001000000100006000ac000750006c000060006000060000650146a000060000100006000ac0106c00075010aa,
  0x144a0124a1242800006000400004000040000250088c0124a12428000060002000c8c0188c0088c0144a00006001000010000006001000000600025000060006c0000600060000450170a000ac00001,
  0x4000040000250174a000520000600053000060005300006002500088c000250088c0002000c8c0188c0088c00a500002500855016aa000060088c00025016aa0088c0002000c8c0188c0088c00850,
  0x124a00006000ac000010144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a50001110142a000060004000040,
  0x170a000ac000010124a00006000ac000010144a1442800006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00001,
  0x6000530000600025000060005300006000530000600250016aa0088c0002000c8c0188c0088c008500002000c8c0188c0088c000250088c0002001c8c0088c0002000c8c0188c0088c0006000025,
  0x25000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c00040016a4010ab0168a00007,
  0x100001000000600025000060000600040000250000600025000060002500006002500000600040000250000600025000060002500006002500000600111000060005100006000510000600051000ac,
  0x4ec010ec000ec00490000250002500025000250029000025000060002500025000250002500006000250009000006002500000600051000060004001854008550172a0144a0124a1442800006,
  0x172a000250170a00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00690000010172a0124a0005200006000ec0000100006000ec00000014ec004ec010ec000ec,
  0x8ec000060008000cec008ec00006016840142a0000700006008ec0000600a900002500cec008ec0002500cec008ec016840142a0000700006008ec008900000100006000ec000060000100006000ec,
  0x4ec010ec000ec004900002500025000250002500290000250000600025016840142a0080a00007000060002500025000250009000006000800008000cec008ec0000600025008ec000060002001cec,
  0x70000600000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00690000010172a0124a0005200006000ec0000100006000ec00000014ec004ec010ec000ec00000,
  0x60002001cec008ec000060008000cec008ec0000600025008ec0000600a900002500cec008ec0002500cec008ec00025008ec008900000100006000ec000060000100006000ec0172a016840142a,
  0x6000900000600250000060005100006000510000600040000400004001854008550172a0144a0124a144280000600040000250144a144280005200006000800008000cec008ec0000600025008ec,
  0x4ec000ec00690000010172a0124a0005200006000ec0000100006000ec00000014ec004ec000ec00000014ec004ec000ec004900002500006000250000600025000060002500006000250000600025,
  0x600a90000060008000cec008ec0008000cec008ec00025008ec008900000100006000ec000060000100006000ec0172a000250170a00000014ec004ec000ec00000014ec004ec000ec00000014ec,
  0x5200006000250144a144280005200006000250172a0124a00052000060005100006000800008000cec008ec0000600025008ec000060002001cec008ec000060008000cec008ec0000600025008ec,
  0x4ac010ac000ac00000014ac004ac010ac000ac00670000400004001854008550172a0144a0124a144280000600040000400004001854008550172a0144a0124a144280000600040000250144a14428,
  0x6000040000250000601704016aa0168a0142a0000700006000250000600025000060002500006002500170a000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x48c0108c0008c000000148c0048c0108c0008c00670000250008c000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006001110000600040,
  0x10aa008ac0170a0002000cac018ac008ac0002000cac018ac008ac001400008c0106c00075010aa008ac010aa0002000cac018ac008ac00850000000048c0108c0008c000000048c0108c0008c00000,
  0x400002500006000250000600025000060002500006000250000600025000060025000006001110002000cac018ac008ac00025008ac0002000cac018ac008ac00a5000140008b50008c0106c00075,
  0x25000060006c000060010001504010ea010ca016aa0108a144290000700006000750006c0000600060000250170a0008c000250008c000250008c000400002000cac018ac008ac00025008ac00100,
  0x20000200002000018001000010000006
]
private def s8 : State := State.mk 4 10020635805864053060706505954574224524005626 12278758482186850330262152445957021852806917 3309762973798435337203 12635148 48471817654 50312469942 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w8 : List Nat := [
  0x170a016aa0168a000060174a016aa0168a00007000060088c000250088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000e2a0e208000060003100c2a0c208000060003100a2a0a20800006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00670017440172a0170a016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00850000250000605c2c0172a,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00470017440172a0170a016aa0168a0000700006000ac017440172a0170a016aa0168a000070000600025000ac00000004ac010ac,
  0x60023000020017440172a0170a016aa0168a0146a0017200032000070000600033000060023000030008540172a0170a016aa0168a0146a000070000600025000cc0170a00630001510000600051,
  0x60000600025000060002500006000200085405c2c0172a0170a016aa0168a0146a00172000070000600020017440172a0170a016aa0168a0146a0017200072000320000700006000330000600033,
  0x170a016aa0168a000060174a016aa0168a000070000600156000060005100006000400006000040017440172a0170a016aa0168a0000700006008550172a0170a0124a0104a00006001400000600025,
  0x60008c000250008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00470008550002500855104290011600151000060005100006000510000005c2c0172a,
  0x60008c0006c000060008c000250008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000250008c000010000600006,
  0x148400007000060088c00001000060088c008500148400007000060088c00120000060088c0002000c8c0188c0088c00001000060088c00a500000600060016840128b0124b00007000060008c00001,
  0x4ac010ac000ac0000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x14ac004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac00470001530000700006000ac014840000700006018540085500e6a0e608000060000100006000ac00e6a0e60800006,
  0xa0a000070000601684000070000600090000ac018540085500e6a0e608000060000100006000ac00e6a0e6080000600000004ac010ac000ac0000600000014ac004ac010ac000ac00e6a0e60800006,
  0x7000060148400007000060148400c0a00007000060148400a0a000070000601484000070000600290016840000700006016840102a00007000060168400007000060168400c0a000070000601684,
  0x60014000006001400000600025000060006c00006000400006000060016840000700006000730000600073000060007300006000730000600073000060007300070014840000700006014840102a,
  0x14ca016aa0168a000060174a016aa0168a00007000060088c012840013200007000060088c008550104a10428000060002000c8c0188c0088c0124a000060002000c8c0188c0088c00a500000600140,
  0x124a0104a10428000060004000894008550172a0124a0000600025008550104a1042800006000510168400007000060088c0002000c8c0188c0088c008500085405c2c0172a0152a0170a0150a014ea,
  0xc8c0188c0088c0124a0000600001000060088c008550124a0104a10428000060002000c8c0188c0088c00a500000600040017240152b0170a016aa012ab0168a0128b1264900132000070000600855,
  0x60002000c8c0188c0088c00850000000240c0200c0000605c2c0172a0170a016aa0168a000060174a016aa0168a00007000060088c012840013200007000060088c008550104a104280000600020,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000006002500168400007000060088c00001000060088c008550124a0104a10428,
  0x4cc010cc000cc004700168400a0a0000700006000cc0168400a0a000070000600120008550104a104280005200006000cc00894008550172a0124a0005200006000cc00000004cc010cc000cc00000,
  0x600051000cc00120008550104a104280005200006000cc00894008550172a0124a0005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x5200006008540172a0124a0104a1042800052000060006000040008540172a0124a0104a10428000520000600894008550172a0124a00052000060000100006008550104a10428000520000600051,
  0x104a10428000060004000040017240152b0170a016aa0168a0128b12649001320000700006008550124a0104a1042800006000400004000025008550104a10428000520000600894008550172a0124a,
  0x7000060088c0002000c8c0188c0088c00a50017440172a0170a016aa0168a0000700006008550172a017440172a0170a016aa0168a0124a00007000060088c0002000c8c0188c0088c008500124a,
  0x60174a016aa0168a00007000060088c0002000c8c0188c0088c00a5000006000510000600051000060005100006000510000600040000400004000040008540174a0172a0170a016aa0168a0124a,
  0x102a001520000700006000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006300005200006000530000600850002500085405c2c0172a0152a0170a0150a014ea014ca016aa0168a,
  0x10000600006000060010c00006000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c006700000600151001510003200006002300003001684,
  0x6000900010c000010000600006000060010c00006000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470,
  0x146a0102a000070000600290016840146a0122a0102a0000700006016840146a0102a0000700006016840146a0102a0000700006016840146a0102a00c0a0000700006016840146a0102a00a0a00007,
  0x60012c00006000000152c0052c0112c0012c000000152c0052c0112c0012c00690014840146a0122a0102a0000700006014840146a0102a0000700006014840146a0102a00a0a000070000601484,
  0x6008b4008550150a000060006c000060006000080000730092c000250092c000730092c000650092c00a90000250092c000730092c000650092c00890000250012c0172a014840146a0011200007,
  0x10c0047001484001720000700006018540085500e6a00c6a0e6080c60800006018540085500c6a0c608000060000100e6a00c6a0e6080c608000060148400007000060027000006001400000600140,
  0xc608000060085400e6a00c6a0e6080c60800006018540085500c6a0c60800006018540085500e6a0e60800006000000150c0050c0110c0010c00e6a00c6a0e6080c60800006000000150c0050c0110c,
  0x110c0010c0067000006001510015100032000060023000020017440172a0170a016aa0168a00032000070000600140000060014000006001400000600060000650010c018540085500e6a00c6a0e608,
  0x150c0050c0110c0010c000000150c0050c0110c0010c00470000010000600006000060010c00006000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c,
  0x6016840146a0102a00a0a0000700006016840146a0102a0000700006000900010c000010000600006000060010c00006000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c,
  0x146a0102a0000700006014840146a0102a00c0a0000700006014840146a0102a00a0a000070000600290016840146a0122a0102a0000700006016840146a0102a0000700006016840146a0102a00007,
  0x92c000650092c00890000250012c0172a014840146a0011200007000060012c00006000000152c0052c0112c0012c000000152c0052c0112c0012c00690014840146a0122a0102a000070000601484,
  0xc60800006016840148a0000700006000700000600140000060014000006008b4008550150a000060006c000060006000080000250092c000250092c000730092c000650092c00a90000250092c00073,
  0x10c004700148400172000070000601684001520000700006018540085500e6a00c6a0e6080c608000060085400e6a00c6a0e6080c60800006018540085500c6a0c608000060000100e6a00c6a0e608,
  0xc608000060085400e6a00c6a0e6080c60800006018540085500c6a0c60800006018540085500e6a0e60800006000000150c0050c0110c0010c00e6a00c6a0e6080c60800006000000150c0050c0110c,
  0x10c000000150c0050c0110c0010c000000150c0050c0110c0010c0047000006001510015100072000320000600140000060014000006001400000600060000650010c018540085500e6a00c6a0e608,
  0x70000600152000720000600140000060014000006008b4008550150a000060006c00006000600000100006000060010c00006000250010c000000150c0050c0110c0010c000000150c0050c0110c,
  0x8ac000520004000020001400000605c8c05c2c0174a0172a016aa0168a000070000600020017440172a0170a016aa0168a000720003200007000060014000006001400000600140000060168400152,
  0x108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700000600151001510104a1042800006000400000200006,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004700148400007000060008c000650008c000000148c0008c000000048c,
  0xa0a0000700006016840146a0000700006000900005200006002500002001cac008ac00025008ac008500002001cac008ac0002000cac018ac008ac00025008ac00a500008c000650008c000000148c,
  0x6014840146a00a0a0000700006014840146a000070000600290016840146a0122a0000700006016840146a0102a0000700006016840146a00e0a0000700006016840146a0000700006016840146a,
  0x172a00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690014840146a0122a0000700006014840146a0102a0000700006014840146a00007,
  0x146a0122a00a0a0000700006016840146a0122a00007000060009000052000060008000045008ec00025008ec00025008ec00065008ec00a9000025008ec00025008ec00065008ec008900185400855,
  0xa0a0000700006014840146a0122a000070000600290016840146a0122a0000700006016840146a0122a0102a0000700006016840146a0122a00e0a0000700006016840146a0122a000070000601684,
  0xec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490014840146a0122a0102a0000700006014840146a0122a00e0a0000700006014840146a0122a0000700006014840146a0122a,
  0x45008ec0089001854008550000600000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00000014ec000ec00000004ec010ec,
  0x6002500002001c8c0088c000250088c008500002001c8c0088c0002000c8c0188c0088c000250088c00a500000600151000060015100006000600004000040000800000100006008ec00025008ec,
  0x148a000070000600090000060014000006001400000600854000060006c00855000060014000006008540006c0085500006008540006c00855000060004000040000530000600894008550000600052,
  0x1744016aa0168a0148a0102a0000700006017440170a016aa0168a0148a0000700006017440170a016aa0168a0148a0000700006017440170a0168a0148a00a0a0000700006017440170a016aa0168a,
  0x48c0108c0008c00490014840000700006014840102a00007000060148400007000060148400007000060148400a0a000070000601484000070000600290017440170a016aa0168a0148a0000700006,
  0x148c0048c0108c0008c000000148c0048c0108c0008c00690000650008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x60008000001000060088c0000100e6a0e608000060088c0000100e6a00c6a0e6080c608000060088c00890000650008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x172a0152a0170a0150a014ea014ca016aa0168a000060174a0172a0170a016aa0168a0000700006008550124a0104a12428104280000600140000060014000006001400000600854000060006c00855,
  0x124a12428000060000005c2c0172a0170a016aa0168a000060174a0172a0170a016aa0168a00007000060088c008550124a0104a1242810428000060002000c8c0188c0088c00a50000060185405c2c,
  0x88c008550124a0104a1242810428000060002000c8c0188c0088c00850000000240c0200c0000605c2c0172a0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c,
  0x6000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006300104a10428000060005100006000510168400007000060088c00053000060174a0172a0170a016aa0168a0000700006,
  0x1520000700006000250010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00670000520000600250000320000600230000300168400007,
  0x900000600151001510010c000250010c000000150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700168400a0a,
  0xa0a000070000600290016840146a0122a00a0a0000700006016840146a0102a00a0a0000700006016840146a00a0a0000700006016840146a00c0a00a0a0000700006016840146a00a0a0000700006,
  0x52c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c00490014840146a0122a00a0a0000700006014840146a0102a00a0a0000700006014840146a00a0a0000700006014840146a,
  0x250092c000730092c0007300007000060092c0089001854008550172a000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c,
  0x152c0052c0012c004b0016840146a0122a0000700006016840146a0102a0000700006016840146a0000700006016840146a00c0a0000700006016840146a0080a0000700006000b00000600080,
  0xa000d2c0092c008b001854008550172a000000152c0012c000000152c0052c0012c000000152c0052c0012c006b0000250012c000000152c0012c000000152c0052c0012c000000152c0052c0012c,
  0x150c0050c0110c0010c00670000520000600060001400000600140000060014000006008940085500006000450000600140000060014000006008940085500006000a0000250092c000250092c,
  0x150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0047001684001520000700006000250010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c,
  0x146a0122a0000700006016840146a0122a00c0a0000700006016840146a0122a00a0a0000700006000900000600151001510010c000250010c000000150c0010c000000150c0050c0110c0010c00000,
  0x102a0000700006014840146a0122a0000700006014840146a0122a00a0a0000700006014840146a0122a000070000600290016840146a0122a0000700006016840146a0122a0102a000070000601684,
  0x152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c00490014840146a0122a,
  0x12c00490016840122a0080a00152000070000601854008550000600025000250002500025000900000600080000250092c000730092c000250092c00890018540085500006000000152c0012c00000,
  0x6000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c,
  0x6000250092c00006000730092c0000600a900008000080000800008000006002900002001d2c0092c000250092c000250092c0002500d2c0092c00890016840122a0015200007000060185400855,
  0x168a0003200007000060004000060001400000600140000060014000006008540152a00006000450000600140000060014000006008540152a00006000800008000d2c0092c000060008000d2c0092c,
  0x6000250010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0067000052000060025000032000060023000020017440172a0170a016aa,
  0x151001510010c000250010c000000150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700168400a0a0015200007,
  0x70000600290016840146a0122a00a0a0000700006016840146a0102a00a0a0000700006016840146a00a0a0000700006016840146a00a0a0000700006016840146a00a0a00007000060009000006,
  0x12c000000152c0052c0112c0012c000000052c0112c0012c00490014840146a0122a00a0a0000700006014840146a0102a00a0a0000700006014840146a00a0a0000700006014840146a00c0a00a0a,
  0x730092c0007300007000060092c0089001854008550172a000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c,
  0x152c0052c0012c004b0016840146a0122a0000700006016840146a0102a0000700006016840146a0000700006016840146a0080a0000700006016840146a0000700006000b00000600080000250092c,
  0xd2c0092c008b001854008550172a000000152c0012c000000152c0052c0012c000000152c0052c0012c006b0000250012c000000152c0012c000000152c0052c0012c000000152c0052c0012c00000,
  0x150c0050c0110c0010c00670000520000600060001400000600140000060014000006008940085500006000450000600140000060014000006008940085500006000a0000250092c000250092c000a0,
  0x50c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0047001684001520000700006000250010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c00000,
  0x146a0122a0000700006016840146a0122a00a0a0000700006016840146a0122a0000700006000900000600151001510010c000250010c000000150c0010c000000150c0050c0110c0010c000000150c,
  0x700006014840146a0122a0000700006014840146a0122a00c0a0000700006014840146a0122a00a0a000070000600290016840146a0122a0000700006016840146a0122a0102a000070000601684,
  0x52c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000052c0112c0012c00490014840146a0122a0102a,
  0x152c0052c0112c0012c000000052c0112c0012c0049000025000250002500025002900000600080000250092c000730092c000250092c00890018540085500006000000152c0012c000000152c,
  0x890016840122a001520000700006018540085500006000000152c0012c000000152c0052c0112c0012c000000052c0112c0012c00690000250012c000000152c0012c000000152c0052c0112c0012c,
  0xd2c0092c000060008000d2c0092c00006000250092c00006000730092c0000600a9000080000800008000080000800008000006000900002001d2c0092c000250092c000250092c0002500d2c0092c,
  0xec00000014ec004ec010ec000ec004700007200032000060004000060001400000600140000060014000006008540152a00006000450000600140000060014000006008540152a000060008000080,
  0x168a000070000600020017440172a0170a016aa0168a000720003200007000060006000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x174a0172a0170a016aa0168a0000700006008550124a0104a1242810428000060004000040016840000700006008550124a0104a12428104280000600020008940085505c2c0174a0172a0170a016aa,
  0x400000005c2c0172a0170a016aa0168a00006
]
private def s9 : State := State.mk 4 10020635805864053060706503648731215310180602 12278753165274867190598660830728763551559429 3291316229724725785587 12635148 44176850358 50312469942 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w9 : List Nat := [
  0x4700088c0002000c8c0188c0088c00a500000005c2c0172a0170a016aa0168a000060174a016aa0168a000070000600156000060003100e2a0e208000060003100c2a0c2080000600018000310006c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000025000ac000010104a1042800006000ac000010124a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x2000c8c0188c0088c00060016a40168a0000700006000ac016a40168a0000700006000010104a1042800006000ac000010124a00006000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x5300006000530000600250016aa0088c0002000c8c0188c0088c00850000250000605c2c0172a0170a016aa0168a000060174a016aa0168a00007000060088c000250088c0002000c8c0188c0088c,
  0x10ac000ac00000014ac004ac010ac000ac00670016aa0088c017440172a0170a016aa0168a00007000060088c0002000c8c0188c0088c00040016a4014ab0168a000070000600053000060005300006,
  0x10ac000ac00470017440172a0170a016aa0168a0000700006000ac017440172a0170a016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x69000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00490000060005100151000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x600025008cc0000600a900002001ccc008cc0002500ccc008cc00025008cc0089001684000070000600894008550172a00001000cc008550170a00000004cc010cc000cc00000004cc010cc000cc,
  0x80a00007000060002500006000250000600025000060002500006000250000600090000060025000006000800002001ccc008cc0000600025008cc000060008000ccc008cc000060008000ccc008cc,
  0x100006004ec000ec00000014ec004ec000ec006900000100006000ec00894008550172a0124a0005200006000ec0000100006004ec000ec00000014ec004ec000ec00490008540172a0170a016aa,
  0x8ec0000600025008ec0000600a90000060002001cec008ec0008000cec008ec00025008ec00890017440172a0170a016aa0168a0080a000070000600894008550172a0000100006000ec008550170a,
  0x8550104a10428000520000600894008550172a0124a0005200006008540172a0124a0104a104280005200006000800002001cec008ec0000600025008ec000060008000cec008ec000060008000cec,
  0x60174a016aa0168a00007000060015600006000400006000140000060014000006000250000600006000250000600025000060004000040008540172a0124a0104a1042800006000400000100006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a50000060005100006000510000005c2c0172a0170a016aa0168a,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac000010124a1242800006000ac00000004ac010ac,
  0x7000060088c0002000c8c0188c0088c00060016840000700006000ac000010000605c2c0172a0170a016aa0168a000060174a016aa0168a0000700006000010124a1242800006000ac00000004ac,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00850000000240c0200c0000605c2c0172a0170a016aa0168a000060174a016aa0168a,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac000010124a1242800006000ac00000004ac010ac000ac00000004ac,
  0x6000510000600051016aa0088c0168400007000060088c00060016840000700006000ac00053000060174a016aa0168a0000700006000010124a1242800006000ac00000004ac010ac000ac00000,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000060015100151000520000600250,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470014840102a001520000700006000cc00894008550000600025000cc,
  0x102a0000700006016840102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006016840102a000070000600090000cc00894008550000600025000cc,
  0x14ec004ec010ec000ec00490014840122a0102a0000700006014840102a0000700006014840102a00c0a0000700006014840102a00a0a0000700006014840102a000070000600290016840122a,
  0x8550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000006000600008000025008ec00025008ec00025008ec0089000894008550172a00894,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470016840102a001520000700006000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x250002500290016840102a0080a0015200007000060002500894008550000600025000250002500025000900000600151000cc00025000cc00025000cc00000014cc004cc010cc000cc00000014cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490000250002500025,
  0x8ec0000600a900002001cec008ec00001008ec0002500cec008ec00025008ec00890016840102a00152000070000600894008550172a00894008550000600000014ec004ec010ec000ec00000014ec,
  0x90000060014000006001400000600894008550150a000060006c0000600060001400000600894008550150a00006000800008000cec008ec0000600001008ec000060008000cec008ec0000600025,
  0xc0a00007000060148400a0a000070000601484000070000600290016840000700006016840102a00007000060168400007000060168400c0a00007000060168400a0a0000700006016840000700006,
  0x25000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0049001484000070000601484000070000601484,
  0x106c0007500e6a0e60800006008cc0089000025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00690,
  0x8550104a1042800006000400014000006001400000600140000060107400075008550150a000060006c00006000800000100006008cc01894008950106c0007500e6a0e60800006008cc0189400895,
  0x88c0168400007000060088c0000100855016aa0088c008500104a10428000060005100006000510000600040008540124a0104a12428104280000600894008550104a1042800006000510000600894,
  0x14cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000052000060005300006002500088c00a500089400855016aa,
  0xcc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670017440172a0170a016aa0168a0000700006000cc00025000cc00000,
  0x8550174a0170a016aa0168a00007000060088c0002000c8c0188c0088c00040000600000200006000cc016a4014aa0168a00152000070000600025000cc00000014cc000cc00000014cc004cc010cc,
  0x104a1242810428000060002000c8c0188c0088c00a500000600040000250a609008550124a0104a124281042800006000250a609008550124a0104a1242810428000060004000001000060188c00895,
  0x172a0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c0124a1242800006000010088c008550124a0104a1242810428000060002000c8c0188c0088c008550124a,
  0x170a016aa0168a00007000060088c000010088c008550124a0104a1242810428000060002000c8c0188c0088c008550124a0104a1242810428000060002000c8c0188c0088c00850000250000605c2c,
  0x5200006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700000600250016aa0088c017440172a,
  0xcc00000014cc004cc010cc000cc00000004cc010cc000cc00470017440172a0170a016aa0168a0080a0000700006000cc017440172a0170a016aa0168a0080a000070000600894008550124a12428,
  0x124a0104a1242810428000520000600894008550104a1042800052000060005100006000510000600051000cc00894008550124a124280005200006000cc00000004cc010cc000cc00000004cc010cc,
  0x400004000894008550124a124280005200006008540124a0104a12428104280005200006008540124a0104a124281042800052000060006000040008540124a0104a1242810428000520000600854,
  0x200004000040000250a609008550124a0104a124281042800006
]
set_option maxHeartbeats 0 in
private lemma start0 : (((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).drop 4).take 5 = [s0, s1, s2, s7, s9] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates ((((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).drop 4).take 5) certs = true := by
  have h0 : chkP s0 5 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 4 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 4 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 4465 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3480 w4 [] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_nil _)
  have h5 : chkP s5 2754 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 2643 w6 [s5] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩)
  have h7 : chkP s7 2183 w7 [s3, s4, s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩⟩⟩)
  have h8 : chkP s8 3112 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 1451 w9 [s8] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_cons.mpr ⟨r8, List.forall_mem_nil _⟩)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 :=
  out0
