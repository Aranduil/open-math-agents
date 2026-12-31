import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkStates
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private subLeaves4 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

private def s0 : State := State.mk 4 2025360648077586516284868699548367523631354 11908523291609369931822442479337376974941957 3249235722922685838323 12635148 43036294582 58902371766 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w0 : List Nat := [
  0x88c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000e2a0e2080000600031000060011100c2a0c208000060003100006,
  0x88c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00850000060007100006000510122a0000600040000250088c000250088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x2000c8c0188c0088c0002001c8c0088c00025000060088c000060088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a5000001000060088c0084c000060088c00025000060088c00006,
  0xe6a0e60800006000250008c0146a00e6a0e60800006000000048c0108c0008c0146a00006000000048c0108c0008c000000148c0048c0108c0008c00470000060004000001000060088c000060088c,
  0x250008c0146a00e6a0e60800006000000048c0108c0008c0146a00006000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c,
  0xc8c0188c0088c00a500002001c8c0088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500146a00e6a0e6080000600060000000148c0008c000250008c00e6a0e60800006,
  0x144a0124a12428000060002000c8c0188c0088c00850000060006000060000400002001c8c0088c0002001c8c00c8c0188c0088c0002001c8c0088c0002001c8c0088c0002000c8c0188c0088c00020,
  0x250088c0124a12428000060002000c8c0188c0088c0144a000060002001c8c0088c000250088c0144a0124a12428000060002000c8c0188c0088c00a50000250088c0124a1242800006000250088c,
  0x8500142a000060004000040000400002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a124280000600040,
  0x10ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x2000c8c0188c0088c00a500002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c,
  0x6700006c00006000400002000c8c0188c0088c000250088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x18ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x8c00470000000148c0008c0108400007000060008c0004000025018ac008ac00025018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025,
  0x2000cac018ac008ac00a5000025018ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c,
  0x18ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c0004000025018ac008ac00025018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac,
  0x25018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5001684000060442c0170a010ea0108a000060150a016ca016aa0168a0108a0000700006,
  0x88c0085000006001110122a000060003100e2a0e208000060010000060000000148c0008c0004001684000060442c0170a010ea0108a000060150a016ca016aa0168a0108a0000700006018ac008ac,
  0x8ac000060002001cac008ac000060002000cac018ac008ac000060002000cac018ac008ac0000600a5000065000060006500006000450000600065000060025000006016ca0088c0002000c8c0188c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c0004000025008ac000060002000cac018ac,
  0x14ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac,
  0x4ac010ac000ac0047000006016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c00060,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000,
  0x188c0088c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c0006000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c,
  0x2001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x250000600025000060002500006000250000600025000060025000006016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c008500006c0000600040000250088c0002000c8c0188c0088c,
  0x188c0088c0004000025008ac000060002000cac018ac008ac000060002001cac008b5008ac000060002000cac018ac008ac000060002000cac018ac008ac000060002000cac018ac008ac0000600a50,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000250088c0002000c8c,
  0x6000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025,
  0x2000c8c0188c0088c0002000c8c0188c0088c008500142a000060010000040000250088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac0015300007,
  0x67000000014ac000b5000ac00025000ac0000100006000b5000ac00006000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000004ac010ac000ac0047000006016ca0088c,
  0x14ac000b5000ac00025000ac0000100006000b5000ac00006000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c00060,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac,
  0x600071000060005100006001110142a0122a00006000400002000c8c0188c0088c000250088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000,
  0x1cac008ac0000600053000060002001cac00cac018ac008ac0000600a500005300006000650000600053000060108400007000060025000006016ca0168a0088c0002001c8c00c8c0188c0088c00850,
  0x4ac010ac000ac00000014ac004ac010ac000ac004700088c0002001c8c00c8c0188c0088c00a500002000c8c0188c0088c00025000060088c000060088c000400005300006000530000600020,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00e6a0e608000060000100006000ac00e6a0e6080000600000004ac010ac000ac00006,
  0x88c0002001c8c0088c0002500006000060088c0006000000014ac000ac0000100006000ac00e6a0e608000060000100006000ac00e6a0e6080000600000004ac010ac000ac0000600000004ac010ac,
  0x6000250008c00e6a0e60800006000000048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c0047000c6a0c60800006000400002000c8c0188c0088c0002000c8c0188c,
  0x250008c00e6a0e60800006000000048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c00e6a0e608,
  0x108c0008c00670000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000e6a0e6080000600060000000148c0008c000250008c00e6a0e60800006,
  0x124a1442812428000060002000c8c0188c0088c0085000006000600006000060000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x2000c8c0188c0088c0144a14428000060002001c8c0088c000250088c0144a0124a1442812428000060002000c8c0188c0088c00a500002000c8c0188c0088c0124a1242800006000250088c0144a,
  0x148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700144a0124a144281242800006000400002000c8c0188c0088c0124a1242800006,
  0x148c0008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00000,
  0x108a0c6090000700006000d600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630000060011100006000400004000060,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc016840108a0164a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc00850016c4010ca016aa0168a,
  0x18cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x18cc008cc00850000060000005c0c0170a016ca010ca016aa0168a0108a00007000060017600032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc00060,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc010c4016aa0168a0108a00c8b00c0a0000700006008cc0002000ccc018cc008cc0002000ccc,
  0x18cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x164a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc00850000320000600230016c4010ca016aa0168a0108a0c6090000700006000d600020000400002000ccc018cc008cc00020,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc016840108a,
  0x4ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec00025000ec,
  0x470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x7200000004cc010cc000cc0164a00072004700007200032000060006000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x142a0000700006000cc0164a00072000a000006000cc0152a012aa0007200006016ca0108a000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a,
  0x4cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc0008000006000cc0548c0508c0152a014ea014aa00072000060150b016ca0108a,
  0x164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a00072004700007200032000060006000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x60150b016ca010ca0108a0142a0000700006000cc0164a00072000a000006000cc0152a010ca012aa0007200006016ca010ca0108a000720000700006000cc0164a0007200000004cc010cc000cc,
  0x8cc008500003200006002300000601084000060170a016ca010ca016aa0168a0108a000070000600176000200006000000014cc000cc0008000006000cc0548c0508c0152a014ca010ca014aa00072,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc010c4016aa0168a0108a00c8b00c0a0000700006008cc0002000ccc018cc008cc0002000ccc018cc,
  0x8cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00670,
  0x18cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0xcc016ca0007200000004cc010cc000cc016ca0007200000004cc010cc000cc016ca0007200000004cc010cc000cc016ca0007200470000720003200006000400002000ccc018cc008cc0002000ccc,
  0x14cc000cc00020000cc0508c0152a014ea014ca014aa00072000060150b016ca0108a0142a0000700006000cc016ca00072000a000006000cc0152a012aa0007200006016ca0108a0000700006,
  0x152a010ca012aa0007200006016ca010ca0108a0000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc000720047000072000320000600060,
  0x6001560006c0000600020000200006000000014cc000cc00020000cc0508c0152a014ea014ca010ca014aa00072000060150b016ca010ca0108a0142a0000700006000cc00072000a000006000cc,
  0x2500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067001504016ca010ca016aa0168a0108a1442900007,
  0x148c0008c0108400007000060008c000400002000cac018ac008ac00025008ac0002500006016ca008ac0002000cac018ac008ac0002000cac018ac008ac00850000250002500025000250002500025,
  0x8ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000000,
  0x18ac008ac00025008ac0002500006016ca008ac0002000cac018ac008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac00025008ac0002500006016ca008ac0002000cac018ac,
  0x600060000000148c0008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac00045008ac0002000cac018ac008ac0002000cac018ac008ac00a500002000cac,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000740ec090e6090000600075016ca0c609000d601504016ca016aa0168a0108a144290000700006001560006c,
  0x8ac00025008ac0002500006016ca008ac0002000cac018ac008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c,
  0x2500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c0108400007000060008c000400002000cac018ac,
  0x18ac008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac00025008ac0002500006016ca008ac0002000cac018ac008ac0002000cac018ac008ac0085000025000250002500025,
  0x2000cac018ac008ac0002001cac008ac00025008ac00025008ac0002000cac018ac008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002500006016ca008ac0002000cac,
  0x200010000060000000148c0008c000400002000cac018ac008ac
]
private def s1 : State := State.mk 4 2025360648075685040384523977527927031025914 11908523291609053019172385421986998504173317 3249235722905505969139 12635148 42969152950 58902404534 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w1 : List Nat := [
  0x8ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000060006c0000600018001110011100a2a0a20800006000310006c,
  0x8ac00045018ac008ac0002001cac008ac00025018ac008ac00045018ac008ac0002000cac018ac008ac00a5000025018ac008ac00025018ac008ac0002500006016ca018ac008ac0002000cac018ac,
  0xcac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c01504010ea010ca016aa0168a00007000060008c0004000025018ac,
  0x25018ac008ac00045018ac008ac0002001cac008ac00025018ac008ac00045018ac008ac0002000cac018ac008ac00a5000025018ac008ac00025018ac008ac0002500006016ca018ac008ac00020,
  0x168a000060442c0170a010ea010ca000060170a0150a016ca010ca016aa0168a0000700006018ac008ac00025018ac008ac0002500006016ca018ac008ac0002000cac018ac008ac008500008c00040,
  0x8ac00025018ac008ac0002001cac008ac00025018ac008ac000400005300006000450150a000060005300006000530000600250018ac008ac0002000cac018ac008ac00a500000005c0c016ca016aa,
  0x7100006001110000600100001000000600060000000148c0008c000400000005c0c016ca016aa0168a000060442c0170a010ea010ca000060170a0150a016ca010ca016aa0168a0000700006018ac,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000450008c000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000060011100006,
  0x25018ac008ac00045018ac008ac00045000060168a018ac008ac010ca0002000cac018ac008ac0002001cac00cac018ac008ac008500108a000000048c0108c0008c000000048c0108c0008c00000,
  0x8ac000060011100045018ac008ac0004000053000060108400007000060005300006000530000601084000070000600250018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00a50,
  0x60000200006000900144a0005200006000250144a0124a0005200006000250144a0124a000520000601084000070000600250000060007100c2a00006000310009400075016ca0c6090c209000d6,
  0xec0000100006000ec00000014ec000ec00000014ec000ec004900108400e0a000920000700006000020000600290010840144a000920000700006010840009200007000060108400e0a0009200007,
  0x6010740007500e2a0e20800006000600006001074000750146a0126a00e6a0e60800006000400008000000014ec000ec0000100006000ec00000014ec000ec00000014ec000ec0069000000014ec,
  0xa0a000070000600290010840142a00a0a00007000060108400a0a00007000060108400e0a00a0a00007000060108400a0a000070000600002000060009000006010840000700006002500142a0122a,
  0x10840000700006000ec006900000100006000ec0000100006000ec0005300006000ec0005300006000ec010840000700006000ec004900108400a0a00007000060108400e0a00a0a000070000601084,
  0x60004500006000800002000cec018ec008ec0107400075010ea00094000750168a008ec0002000cec018ec008ec008900000100006000ec0000100006000ec0005300006000ec0005300006000ec,
  0x7000060108400007000060108400a0a000070000600290010840142a0000700006010840122a00007000060108400e0a00007000060108400007000060108400a0a0000700006000900000600045,
  0x100006000ec00025000ec0005300006000ec0005300006000ec0005300006000ec006900000100006000ec00025000ec0005300006000ec0005300006000ec0005300006000ec004900108400e0a,
  0x124a0005200006010840000700006002500000600071008ac0008c0006c000060002000040000800002000cec018ec008ec0107400075010ea00094000750168a008ec0002000cec018ec008ec00890,
  0x70000600290010840144a000920000700006010840144a000920000700006010840144a000920000700006010840144a00c0a000920000700006000900005200006000450124a000520000600045,
  0x14ec000ec00025000ec00000014ec000ec00000014ec000ec0069000000014ec000ec00025000ec00000014ec000ec00000014ec000ec00490010840144a000920000700006010840144a00c0a00092,
  0x108400a0a0000700006010840000700006002900108400007000060108400007000060108400007000060108400c0a00007000060108400a0a00007000060009000c6a0c60800006000400008000000,
  0x18cc008cc00a9001074000750000601074000750146a0126a00006018cc008cc0002001ccc018cc008cc0002000ccc018cc008cc008900108400007000060108400007000060108400c0a0000700006,
  0xcc00045000cc00490000250126a00e6a0e60800006018cc008cc01074000750146a00e6a0e60800006018cc008cc01074000750146a0126a00006018cc008cc0002001ccc018cc008cc0002000ccc,
  0x6008ac016ca00006018ac008ac0006000060000250146a0126a00e6a0e608000060008000053000cc00025000cc00025000cc0004000053000060005300006010840000700006000530000600250,
  0x4500006016ca0168a0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c0000600060000000148c0008c000450008c000450008c0004000025018ac008ac000c000006,
  0x4ac010ac000ac00000004ac010ac000ac004700088c000450188c0088c000450188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000450188c0088c000450188c0088c,
  0x600071000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac,
  0x10840144a000920000700006010840144a00e0a000920000700006010840144a00c0a000920000700006000900005200006000250124a0005200006000250124a000520000601084000070000600250,
  0xec0069000000014ec000ec00001000ec00000014ec000ec00000014ec000ec00490010840144a00e0a000920000700006010840144a00c0a00092000070000600290010840144a000920000700006,
  0x4000025000060002500006000250000600025000060108400007000060025000e6a0e608000060007100c6a0c60800006000400008000000014ec000ec00001000ec00000014ec000ec00000014ec,
  0x88c00001000060088c016ca000060188c0088c0006000000014ac000ac010840000700006000ac00025000ac000600006001074000750146a0126a00e6a0e6080000600060000250146a0126a00006,
  0xc8c0188c0088c00a500002001c8c0188c0088c0002001c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c008500146a0126a00e6a00c6a0e6080c608000060010000040000450188c,
  0x600111000060011100000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac004700088c0002001c8c0188c0088c0002001c8c0188c0088c00020,
  0x88c0002001c8c0188c0088c0006000000014ac000ac00100010740007500006000ac0006c00006010740007500006000ac0006c0000600040000250000600025000060002500006000250000600250,
  0x8c000450008c000450008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000060006c00006000600006000060000400002001c8c0188c,
  0x18ac008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c,
  0x600071008ac00045018ac008ac00045018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025018ac008ac00045018ac008ac0004500006016ca018ac008ac010ca0002000cac,
  0x60108400007000060108400c0a00007000060108400a0a00007000060009000c2a0000600031010840146b0142b000070000600075016ca0c6090c209000d6000250e6090e209000f60000600071,
  0xccc018cc008cc0002001ccc00ccc018cc008cc008900108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007,
  0x1084000070000600250000cc0049000025018cc008cc00025018cc008cc00025018cc008cc0002000ccc018cc008cc0002001ccc00ccc018cc008cc00a9001074000750000600025018cc008cc00020,
  0x2500122a000060003100e2a000060008000053000cc00025000cc00025000cc0004000053000060005300006010840000700006000530000600250000cc00040000530000600053000060005300006,
  0x7000060108400a0a00007000060009000c6a0c608000060002001074000750142a0122a0000601074000750142a00006000400002500006000250000600025000060002500006010840000700006,
  0x8900108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007000060108400e0a00007000060108400c0a,
  0x18cc008cc0002000ccc018cc008cc00a90010840126a00e6a0e6080000700006018cc008cc0000601074000750146a0126a00006018cc008cc010ea0002001ccc018cc008cc0002000ccc018cc008cc,
  0x700006000530000600250000cc00025000cc00490000250126a00e6a0e60800006018cc008cc01074000750146a00e6a0e60800006018cc008cc000250146a0126a00006018cc008cc0002001ccc,
  0x60025000e6a0e608000060007100c6a0c6080000600071000060006000060000250146a0126a00e6a0e608000060008000053000cc00025000cc00025000cc000400005300006000530000601084,
  0x1074000750146a0126a00e6a00c6a0e6080c608000060006000060000250146a0126a00e6a0e6080000600060000250146a0126a0000600040000250000600025000060002500006000250000600025,
  0x122a00e2a0e20800006001000010000006001000000600100001000000600060000000148c0008c0108400007000060008c000450008c0004000025018ac008ac00025018ac008ac000600006000060,
  0x16a4010ab0168a00a0a0000700006008cc0002000ccc018cc008cc00850000320000600033000060023000030000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300142a,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0002000ccc018cc008cc,
  0x10000006000f40007500006000ec0006c0000600045000060011100006016aa0000600073000060027000000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0x10ec000ec0047000a6a0a60800006000710000600071008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00060000730000600073000060007300006001000010000006,
  0x6010840164a00a0a000070000600090000060011100006001110108a000060011100000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x164a00c0a0000700006010840164a00a0a0000700006010840164a000070000600290010840164a0142a0000700006010840164a0000700006010840164a00e0a0000700006010840164a00c0a00007,
  0x190c0090c0002000d0c0190c0090c0108400007000060090c010ca0002001d0c0090c00890000530010c000250010c000250010c00690010840164a0000700006010840164a00e0a000070000601084,
  0x10740007500006000ec0006c0000600080000530010c000250010c000250010c000250010c00040000530000600053000060005300006010840164a000b20000700006002500010c004900002000d0c,
  0x4ec010ec000ec00470000060006000000014ec000ec00025000ec00025000ec00100001000000600100000060002500006000ec0006c000060010000100000060002500006000ec0006c0000600100,
  0x10ec000ec0047000a6a0a6080000600060000600006001704016ca010ca016aa010aa0168a0164a00112000720000700006000600007300006000730000600670016aa0027000000014ec000ec00000,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00c6a0c6080000600025000ec00c6a0c6080000600000004ec010ec000ec00c6a0c6080000600000004ec010ec000ec0000600000004ec,
  0x601704016ca016aa0108a0164a00e0a000070000601704016ca0108a0164a00a0a000070000600090000060011100c6a0c6080000600071000060027000000004ec010ec000ec00c6a0c60800006,
  0x690000250012c000250012c010840164a00007000060052c0012c010840164a00007000060052c0012c0049001704016ca016aa0108a0164a0142a000070000601704016ca016aa0108a0164a00007,
  0x1000010000006010740007500006000ec0006c0000600080000800000600d2c0092c000800000600d2c0092c0002001d2c0092c00890000250012c000250012c010840164a00007000060052c0012c,
  0x2000ccc018cc008cc0006000060000600006000000014ec000ec00025000ec00c6a0c6080000600025000ec00c6a0c608000060006000073000060007300006000730000600060000600007300006,
  0x8ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000072000320000600033000060023000020000400002000ccc018cc008cc,
  0xc0a000070000600a0a00072008ec0002000cec018ec008ec00a500002000cec018ec008ec0002000cec018ec008ec000730000700006008ec00006000730000700006008ec000060002000cec018ec,
  0x850000cc000400002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec01704016ca016aa0168a00a0a00072000070000600c0a00072008ec01704016ca016aa0168a,
  0x70000600a0a00072008ec0002000cec018ec008ec00a500002000cec018ec008ec0002000cec018ec008ec000730000700006008ec00006000730000700006008ec000060002000cec018ec008ec,
  0xcec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec017040150b016ca016aa0168a0142a00a0a000070000600c0a00072008ec017040150b016ca016aa0168a0142a00c0a,
  0xcc016aa0164a0007200000004cc010cc000cc016aa0164a0007200000004cc010cc000cc016aa0164a0007200000004cc010cc000cc016aa0164a0007200470000720003200006000600004000020,
  0x320000600230000200006000000014cc000cc0000002cac0282c00072000060508c000060150b016ca016aa0142a0000700006000cc016aa0164a000720002500006016ca016aa000720000700006,
  0xec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0002000ccc018cc008cc016a4010ab0168a00a0a0000700006008cc0002000ccc018cc008cc00850,
  0x16aa0000600073000060007000000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x6000000014ec000ec00025000ec00025000ec0006000073000060007300006000730000600073000060010000100000060010000006000f40007500006000ec0006c0000600045000060011100006,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0047000a6a0a60800006000710000600071008cc0002000ccc018cc008cc,
  0x10840164a0142a0000700006010840164a0000700006010840164a00e0a0000700006010840164a00c0a0000700006010840164a00a0a000070000600090000060011100006001110108a0000600111,
  0x890000530010c000250010c000250010c00690010840164a0000700006010840164a00e0a0000700006010840164a00c0a0000700006010840164a00a0a0000700006010840164a000070000600290,
  0x10c00040000530000600053000060005300006010840164a000b20000700006002500010c004900002000d0c0190c0090c0002000d0c0190c0090c0108400007000060090c010ca0002001d0c0090c,
  0x1000000600100000060002500006000ec0006c000060010000100000060002500006000ec0006c0000600100010740007500006000ec0006c0000600080000530010c000250010c000250010c00025,
  0x168a0164a00112000720000700006000600007300006000730000600670016aa0007000000014ec000ec00000004ec010ec000ec00470000060006000000014ec000ec00025000ec00025000ec00100,
  0xec00c6a0c6080000600000004ec010ec000ec00c6a0c6080000600000004ec010ec000ec0000600000004ec010ec000ec0047000a6a0a6080000600060000600006001704016ca010ca016aa010aa,
  0x70000600290000060011100c6a0c6080000600071000060007000000004ec010ec000ec00c6a0c6080000600000004ec010ec000ec0067000000014ec000ec00025000ec00c6a0c6080000600025,
  0x7000060052c0012c0049001704016ca016aa0108a0164a000070000601704016ca016aa0108a0164a00e0a000070000601704016ca0108a0164a00a0a000070000601704016ca016aa0108a0164a,
  0x92c000800000600d2c0092c0002001d2c0092c00890000250012c000250012c010840164a00007000060052c0012c00690000250012c000250012c010840164a00007000060052c0012c010840164a,
  0x600025000ec00c6a0c6080000600060000730000600073000060007300006000730000600060000600007300006001000010000006010740007500006000ec0006c0000600080000800000600d2c,
  0x7200000004cc010cc000cc016aa0164a0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0006000060000600006000000014ec000ec00025000ec00c6a0c608,
  0x150b016ca016aa0142a0000700006000cc016aa0164a0007200025016ca016aa0000700006000cc016aa0164a0007200000004cc010cc000cc016aa0164a0007200000004cc010cc000cc016aa0164a,
  0x200002000020000200006000000014cc000cc000200508c00006
]
private def s2 : State := State.mk 4 2025360648075685040384526283370936244850938 11908531266976869272342594316154190281355013 3309186515245155169267 12635148 48337862070 58902404534 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w2 : List Nat := [
  0x2000c8c0188c0088c0085000e2a0e2080000600031018540152a0150a014ea014ca014aa0000600006016ca016aa0168a000070000600156000060005100c2a0c208000060003100a2a0a20800006,
  0x6002500088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000001000060006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c0002000c8c0188c0088c,
  0x2000c8c0188c0088c00850000060004000001000060088c0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c000250088c000400002500006000250000600025,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c,
  0x6016ca016aa0168a00007000060088c0006000000014ac000ac000e00000600006016ca016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x25000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a5000001000060088c0006c0152a0150a014ea014ca014aa00006,
  0x16aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac,
  0x14ea014ca014aa0000600006016ca016aa0168a00007000060088c00040000250000600025000060002500006002500088c0002000c8c0188c0088c0006000000014ac000ac000e00000600006016ca,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c008500122a000060004000001000060088c0006c0152a0150a,
  0x16ca016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025,
  0xac004700088c0002000c8c0188c0088c00a5000001000060088c0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c0006000000014ac000ac000e00000600006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0xe6080000600025000060088c000060007100006000510088c0006000000014ac000ac000e00000600006016ca016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x4000001000060088c0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a00007000060088c0002000c8c0188c0088c00040000250124a12428000060006000060000600002500e6a,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a0104a00006,
  0x600006001074000750152a0150a014ea014ca014aa00006000060168a00006000710170a016ca016aa0168a0104a0000700006000000148c0008c000000148c0008c000000148c0048c0108c0008c,
  0x4ac010ac000ac00000004ac010ac00000004ac010ac000ac0047000006016ca0088c0002000c8c0188c0088c0085000151000060003100e2a0e20800006000400004000060000000148c0008c00060,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac0000100006000b500006000ac00025000ac00000,
  0x4ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002001c8c0088c0002000c8c0188c0088c0006000000014ac000b5000ac0014000006000b5000ac0006c00006,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac000400002500052000060002500006000250124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000,
  0x14ac000ac00025000ac000400002500052000060002500006000250124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x188c0088c0004500006016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000006000400002001c8c0088c000250088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000,
  0xac0126a00006004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500000005c0c0170a016ca016aa000060242c0168a00006016ca016aa0168a0148a00007000060088c0002000c8c,
  0x67000000014ac000ac0012000006000ac000060000100006000ac0126a0000600000004ac010ac000ac0126a0000600000004ac010ac000ac00000004ac010ac000ac0126a0000600000004ac010ac,
  0x100006000ac0126a0000600000004ac010ac000ac0126a0000600000004ac010ac000ac00000004ac010ac000ac0126a0000600000004ac010ac000ac0126a0000600000014ac004ac010ac000ac,
  0x6016ca016aa0168a0148a00007000060088c000250088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016c4016aa0168a0148a00007000060012000006000ac00006,
  0x6016ca0088c0002000c8c0188c0088c00850001510122a000060014000140000060014000006001400000600025000060006c016ca00006000400000005c0c0170a016ca016aa000060242c0168a,
  0x4ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00470,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c00a500002001c8c0088c0002000c8c0188c0088c0006000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x400002001c8c0088c0002000c8c0188c0088c000400002500006000250000600025000060002500006002500088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006,
  0x170a016ca016aa000060242c0168a00006016ca016aa0168a0148a0000700006000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c,
  0x14ca014aa0000600006016ca016aa0168a00007000060015600006000510122a000060014000140000060014000006001400000600025000060006c016ca0000600060000000148c0008c0000005c0c,
  0x14cb016aa0168a0c6090000700006000d600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630018540152a0150a014ea,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc016840164a0000700006008cc0002000ccc018cc008cc00850016c4,
  0x60001400000600006016ca016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500000100006008cc0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a0000700006008cc,
  0x14ec000ec00025000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc00060016c4014cb016aa0168a000070000600025000ec,
  0x18cc008cc00060001400000600006016ca016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec,
  0x168a00007000060017600032000060003300006000400000100006008cc0006c0152a0150a014ea014ca014aa0000600006016ca016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc016c4014cb016aa0168a00c8b00c0a0000700006008cc0002000ccc018cc008cc0085000151000060000005c0c0174b0170a016ca016aa,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002001ccc008cc0006000000,
  0x250000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec000400002500052000060002500006000250124a124280005200006000250124a1242800052,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc0006000000014ec000ec00025000ec000400002500052000060002500006000250124a124280005200006000250124a124280005200006,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0xe6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc0047000006000400002001ccc008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000000,
  0x730067000000014cc000cc0000100006000cc00e6a00c6a0e6080c6080000600025000cc00e6a00c6a0e6080c6080000600000004cc010cc000cc00c6a0c6080000600000004cc010cc000cc00e6a,
  0x16aa0168a0c6090000700006000d600020001400000600140000060014000006001400000600025000060006c000060006000000014cc000cc014840000700006000730000600073000060007300006,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc016840164a0000700006008cc0002000ccc018cc008cc00850000320000600230016c4,
  0x6016ca016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000,
  0x14ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500000100006008cc0548c0006c0152a0150a014ea014aa0000600006016ca016aa0168a0000700006008cc000600014000006,
  0x25000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x60002500006000250124a124280005200006000250124a12428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc00060016c4016aa0168a000070000600025000ec000400002500052,
  0x60001400000600006016ca016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec,
  0xcc0047000151000720003200006000400000100006008cc0548c0006c0152a0150a014ea014aa0000600006016ca016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc,
  0x168a000070000600e0a00072008ec000730000700006008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x16aa0168a000070000600e0a00072008ec017040150b016ca016aa0168a000070000600072008ec0002000cec018ec008ec00a500002001cec008ec000600510c00072000060170a0150b016ca016aa,
  0xe0a00072008ec000730000700006008ec0002000cec018ec008ec00850000cc000400002001cec008ec0002000cec018ec008ec0002000cec018ec008ec000600510c00072000060170a0150b016ca,
  0xe0a00072008ec00120000060174b0172b0152b0170a016ca016aa0168a000070000600072008ec0002000cec018ec008ec00a500002001cec008ec00160000060152b016ca016aa0168a0000700006,
  0x16aa0168a00007000060007200006016840000700006000720000600060000400002001cec008ec0002000cec018ec008ec0002000cec018ec008ec00160000060152b016ca016aa0168a0000700006,
  0xec0007200070000720003200006001400014000006001400000600140000060168400007000060006c00072000060012000006000750006c0152a0170a0150a00e6a00c6a0e6080000600006016ca,
  0x6000060050cc00006016ca00072000070000600000014ec000ec016ca016aa0168a0164a00072000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec,
  0x2000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700015100072000320000600033000060023000020,
  0xc0a00072008ec0002000cec018ec008ec00a500002001cec008ec000a0000060512c00072000060170a0150b016ca016aa0168a00c0a000070000600e0a00072008ec000730000700006008ec00006,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec000a0000060512c00072000060170a0150b016ca016aa0168a00c0a000070000600e0a00072008ec017040150b016ca016aa0168a0000700006,
  0x18ec008ec00a500002001cec008ec00160000060152b016ca016aa0168a00c0a000070000600e0a00072008ec000730000700006008ec000060002000cec018ec008ec00850000cc000400002001cec,
  0x2000cec018ec008ec00160000060152b016ca016aa0168a00c0a000070000600e0a00072008ec00120000060174b0172b0152b0170a016ca016aa0168a000070000600c0a00072008ec0002000cec,
  0x6c0152a0170a0150a00e6a00c6a0e6080000600006016ca016aa0168a00c0a000070000600072000060168400c0a0000700006000720000600060000400002001cec008ec0002000cec018ec008ec,
  0x14ec000ec0007200000014ec000ec0007200000014ec000ec0007200070000720003200006001400014000006001400000600140000060168400007000060006c016ca0007200006001200000600075,
  0x60170a016ca016aa0168a000070000600176000200006000060050cc00006016ca00072000070000600000014ec000ec016ca016aa0168a0164a00072000070000600000014ec000ec0007200000,
  0xec00000014ec004ec010ec000ec00470008cc016c4014cb016aa0168a00c8b00c0a0000700006008cc0002000ccc018cc008cc008500003200006002300015100006000000248c0208c0240c0200c,
  0x25000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002001ccc008cc0006000000014ec000ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250,
  0xec00000014ec004ec010ec000ec00470008cc0006000000014ec000ec00025000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec,
  0x25000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x14ec000ec0007200000014ec000ec0007200000014ec000ec0007200270000720003200006000400002001ccc008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000000014ec000ec,
  0x25008ec000c0008ec0002000cec018ec008ec00a500002001cec008ec00025008ec0002005cec008ec0002005cec00cec018ec008ec0085000006016ca00c0a000070000600000014ec000ec00072,
  0x14ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec000720027000072000320000600060000400002001cec008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x2000cec018ec008ec00a500002001cec008ec000000050c0110c0010c0380c014eb0007200006008ec000060002005cec008ec0002005cec00cec018ec008ec0085000006016ca000070000600000,
  0x60000400002001cec008ec0002000cec018ec008ec0002000cec018ec008ec000000050c0110c0010c0380c014eb0007200006008ec0000600000034cc0348c0302c0300c014cb00c8b00006008ec,
  0x600000004ac010ac000ac00c6a0c6080000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00e6a00c6a0e6080c6080000600000014ac004ac010ac000ac004700000600020,
  0x4ac010ac000ac00e6a00c6a0e6080c6080000600000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00e6a00c6a0e6080c6080000600025000ac00e6a00c6a0e6080c608,
  0x148400007000060000100006000ac00e6a00c6a0e6080c6080000600025000ac00e6a00c6a0e6080c6080000600000004ac010ac000ac00c6a0c6080000600000004ac010ac000ac00e6a0e60800006,
  0x60088c000250088c0124a0104a1242810428000060002000c8c0188c0088c008500000600020001400000600140000060014000006001400000600025000060006c000060006000000014ac000ac,
  0x60006c0152a0150a014ea014aa0148a0000600006016ca00e6a00c6a0e6080000600001000060088c0006c0152a0150a014ea014ca014aa00006000060168a0000600071016ca016aa0168a00007,
  0x60088c0002000c8c0188c0088c0104a10428000060002000c8c0188c0088c0124a1242800006000250088c0124a0104a1242810428000060002000c8c0188c0088c00a5000060000600006000001,
  0x60006c0152a0150a014ea014aa0148a0000600006016ca00e6a00c6a0e6080000600001000060088c0006c0152a0150a014ea014ca014aa00006000060168a0000600071016ca016aa0168a00007,
  0x148c0008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700124a0104a1242810428000060004000060000600006000001,
  0x170a016ca016aa0168a0000700006000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067000000,
  0x20000400004000060000000148c0008c000600006000060000740170a00e6a00c6a0e6080000601074000750168a0000600071
]
private def s3 : State := State.mk 4 631564073005261817209328221532876473127162 11211625004154772975593108565122753346187013 3249225589806075950067 12635148 42952371638 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w3 : List Nat := [
  0x71000060011100111000060005100c2a0c208000060003100a2a0a20800006000310006c000000046c0106c0006c000000146c0046c0106c0006c004300082a0820800006000310084c0000600171,
  0x60088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000250088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0085000e2a0e208000060003100006,
  0x10ac000ac0146a0000600000014ac004ac010ac000ac0047000006016ea0168a0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500122a0000600040000250088c00001000060088c,
  0x4ac010ac000ac0146a0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000b4000ac0000100006000ac000060000100006000ac0146a0000600000004ac010ac00000004ac,
  0x10ac000ac004700088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000250088c00060000b4000ac0000100006000ac000060000100006000ac0146a0000600000004ac010ac00000,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac0000600001000ac0146a0000600000004ac010ac000ac00000004ac010ac000ac0146a0000600000014ac004ac,
  0x250088c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00001000ac0000600001000ac0146a0000600000004ac010ac000ac00000004ac010ac000ac0146a0000600000014ac,
  0x4ac010ac00000004ac010ac000ac0126a0000600000014ac004ac010ac000ac0047000006016ea0168a0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500142a0000600040,
  0x600000004ac010ac00000004ac010ac000ac0126a0000600000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000b4000ac00001000ac0126a0000600120010ac000b5000ac00006,
  0x14ac004ac010ac000ac004700088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500002000c8c0188c0088c00060000b4000ac00001000ac0126a0000600120010ac000b5000ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac0126a000060000100006000ac0000600000004ac010ac000ac00000004ac010ac000ac0126a00006,
  0x188c0088c0000100006016ea000060088c0002001c8c0088c0006000000014ac000ac00001000ac0126a000060000100006000ac0000600000004ac010ac000ac00000004ac010ac000ac0126a00006,
  0x1c8c0088c0002001c8c0188c0088c0002000c8c0188c0088c00a500002001c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c008500146a0126a00e6a0e60800006000400002000c8c,
  0x88c00a50000250188c0088c000450006c0000600006016ea0188c0088c0002000c8c0188c0088c008500000600111000060006000060000400002001c8c0188c0088c0002001c8c0188c0088c00020,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700188c0088c0002000c8c0188c,
  0x600040000250188c0088c000250188c0088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x148c0048c0108c0008c00670000000148c0008c000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700006c016ea,
  0x10000006001000010000060000000148c0008c0168400007000060008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x6000250008c0146a00e6a0e60800006000000048c0108c0008c0146a0126a00006000000048c0108c0008c0146a0126a00e6a0e60800006000000148c0048c0108c0008c00470000060010000100,
  0x8c0146a0126a00006000000048c0108c0008c0146a0126a00e6a0e60800006000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c0126a00e6a0e608,
  0x6018ac008ac001400008c0106c00075016ea0168a0146a0126a00006018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00850000060011100006000710108a000000048c0108c,
  0xe0a00007000060108400c0a00007000060000200006010840000700006000900000600111000250146a0126a00006018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00a5000001,
  0x4cc010cc000cc00000004cc010cc004900108400007000060108400e0a00007000060108400c0a000070000600002000060108400007000060029001084000070000601084000070000601084,
  0xe6a0e60800006008cc0002001ccc008cc0089000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc0069000025000cc00025000cc00000004cc010cc000cc,
  0x700006008ac0008c010750006c016ea0000600080000010126a00e6a0e60800006008cc018b40008c0106c00075016ea0168a0146a0126a00006008cc018b40008c0106c000750168a0146a0126a,
  0x60006000060000600010000100001000000600140000060146b0142b000060008c010750006c016ea00006000400000100006018ac008ac0012000006018ac008ac0010000100010840146b0142b,
  0xc8c0188c0088c008500144a0124a00006001000010000100000060002500006010750006c016ea0000600060000000148c0008c000250008c0126a00e6a0e60800006000250008c0146a00e6a0e608,
  0x14cc000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700005200006002500088c0002000c8c0188c0088c00a5000020,
  0x1074000750170b016ea016ca016aa0108a000070000600090000060011100000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000,
  0x144a000070000601074000750170b016ea016ca016aa0108a0124a000070000601074000750170b016ea016ca016aa0108a00e0a000070000601074000750170b016ea016ca0108a00a0a0000700006,
  0x14ec004ec000ec010840000700006004ec000ec0069000000014ec000ec00000014ec000ec00000014ec004ec000ec010840000700006004ec000ec00490000740170b016ea016ca016aa0108a,
  0xcc00000014cc000cc00000014cc000cc00100001000010000006010d40088c010750f648000060008000025008ec01074000750000600006016ea008ec0089000000014ec000ec00000014ec000ec,
  0x10ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000006016ca0088c0002000c8c0188c0088c008500011100006000510142a0122a00006000400004000040000400006000000014cc,
  0x4ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c0006000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x48c0108c0008c0047000006000400002000c8c0188c0088c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac,
  0x250008c00e6a00c6a0e6080c60800006000250008c00e6a00c6a0e6080c60800006000000048c0108c0008c00e6a0e60800006000000048c0108c0008c00e6a00c6a0e6080c60800006000000148c,
  0x1110108a000000048c0108c0008c00e6a0e60800006000000048c0108c0008c00e6a00c6a0e6080c60800006000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c,
  0x108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400c0a00007000060108400a0a00007000060108400007000060009000006,
  0x6008ac0089000025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac0069000025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00490010840000700006,
  0x80001400008c0106c000750168a00e6a00c6a0e6080c6080000600cac008ac001400008c0106c00075016ca0168a00e6a0e60800006008ac001400008c0106c000750168a00e6a00c6a0e6080c608,
  0x6c016ea016ca0000600060000000148c0008c000250008c00e6a00c6a0e6080c60800006000250008c00e6a00c6a0e6080c60800006001000010000140000060008c010750006c016ea016ca00006,
  0xa500002000c8c0188c0088c0124a12428000060002500006016ea0088c0144a0124a1442812428000060002000c8c0188c0088c0085000006001000010000100000060168414429000070000601075,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00040000250005200006000250005200006002500088c0144a0124a1442812428000060002000c8c0188c0088c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250124a1242800006000ac000250144a1442800006000ac00000,
  0x7000060108400e0a00a0a00007000060108400c0a00a0a0000700006000020000600090000060108400007000060025000006001110108a000060007100006000510000600111000060011100000,
  0x14ec000ec00000014ec000ec010840000700006000ec004900108400a0a00007000060108400e0a00a0a00007000060108400c0a00a0a000070000600290010840142a00a0a00007000060108400a0a,
  0x168a008ec010ca0002000cec018ec008ec008900000100006000ec0000100006000ec00000014ec000ec00000014ec000ec010840000700006000ec006900000100006000ec0000100006000ec00000,
  0xc6a0e6080c60800006001000010000040000250144a144280005200006000800002000cec018ec008ec0000100006000ac0006c0000600006016ea0168a008ec0000100006000ac0006c0000600006,
  0x1442800006000ac001000010000100000060010000006001000010000100000060014000006000ac010750006c016ea0d6480000600040000250144a0124a14428124280000600060000600006500e6a,
  0x6c0002000020000200004000040000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060006000000014ac000ac000250124a1242800006000ac000250144a,
  0x150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c0002000c8c0188c0088c00850000060005100e2a0e208000060003100c2a0c208000060003100a2a0a2080000600031,
  0x6000400004000001000060088c0006c0152a0150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c000250088c0002000c8c0188c0088c00a5000001000060006c0152a,
  0xac0000100006000b500006000ac00025000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000006016ea0088c0002000c8c0188c0088c0085000006000510102a,
  0x168400e8b00007000060014000006000b5000ac0006c00006000ac00025000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000b4,
  0x14ac004ac010ac000ac004700088c0002000c8c0188c0088c00a5000001000060088c0006c0152a0150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c00060000b4000ac,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x600006016ea016ca016aa0168a00007000060088c000250088c0002000c8c0188c0088c0006000000014ac000ac016e4016ca016aa0168a000070000600025000ac00025000ac00000004ac010ac,
  0x148c0008c000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a0104a10428000060004000001000060088c0006c0152a0150a014ea014ca014aa,
  0x750168a0000600071016ea016ca016aa0168a0000700006000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067000000,
  0x4ac010ac000ac00000014ac004ac010ac000ac0047000006016ca0088c0002000c8c0188c0088c0085000006000510122a0102a00006000400004000060000000148c0008c00060000600006001074,
  0x4ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00000004ac010ac000ac00000004ac010ac00000,
  0x60088c0006c0152a0150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c0006000000014ac000b5000ac0168400c8b000070000600025000ac00000004ac010ac000ac,
  0xac0067000000014ac000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a5000001,
  0x6000000014ac000ac016c4016aa0168a000070000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x188c0088c008500104a1042800006000510000600051000060004000001000060006c0152a0150a014ea014ca014aa0000600006016ea016ca016aa0168a00007000060088c0002000c8c0188c0088c,
  0x188c0088c0002000c8c0188c0088c00a500006000060016c4016aa014aa0168a0148a00e6a00c6a00006008940106c000750168a0000600071016ea016ca016aa0168a00007000060088c0002000c8c,
  0x4700124a0104a124281042800006000400006000060016c4016aa014aa0168a0148a00e6a00c6a00006008940106c000750168a0000600071016ea016ca016aa0168a00007000060088c0002000c8c,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x310084c00006000200002000020000000146c0006c000200004000060000000148c0008c0107400075016ea016ca016aa0168a0000700006000000148c0008c000000048c0108c0008c000000148c,
  0x60013100c2a0c208000060003100006001310013100a2a0a20800006000310006c00018000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300082a0820800006,
  0x67000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850,
  0xc8c0188c0088c00a50000250188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c00020,
  0x600040000250188c0088c0002001c8c0088c000450188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x2000cac018ac008ac000060002000cac018ac008ac0000600a500002500006000250000600025000060002500006002500188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500006c,
  0x2500188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000250188c0088c000400002500006018ac008ac000060002001cac008ac00006000010170a0142a00006018ac008ac00006,
  0x188c0088c0002000c8c0188c0088c0085000e2a0e20800006001200012000040000250188c0088c0002001c8c0088c000250170a0188c0088c000400002500006000250000600025000060002500006,
  0x10ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000004ac010ac000ac0047000006016ca0088c0002000c8c,
  0x88c0002000c8c0188c0088c0006000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x45000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000025000060188c,
  0xac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac,
  0x6016ca0088c0002000c8c0188c0088c0085000006001310142a000060004000025000060188c0088c0002001c8c0088c000250142a000060188c0088c0002000c8c0188c0088c0006000000014ac,
  0x18ac008ac000060002001cac008ac000060002000cac018ac008ac0000600025008ac000060002000cac018ac008ac0000600a500004500006000450000600045000060004500006002500088c00065,
  0x14ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000400002000cac,
  0x60004500006002500088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0xc8c0188c0088c0002000c8c0188c0088c008500006c0000600131000060013100006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000400004500006000450000600045,
  0xac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c000250000600006016ca0088c00020,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac,
  0x16ca00006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0006000000014ac000ac012840126a0000700006000ac0000600025000ac00000004ac010ac000ac,
  0x18ac008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000400002000cac018ac008ac00025008ac016840128a00c8b0000700006008ac0002000cac,
  0x128a00c8b0000700006008ac0002000cac018ac008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c,
  0x128a00c8b0142a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c008500006c016ca0000600060000000148c0008c000250008c000400002000cac018ac008ac00025008ac01684,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c01684,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac,
  0xc8c0188c0088c008500006c016ca0000600120000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0006000000014ac000ac012840000700006000ac0000600025,
  0x60002500006002500088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c016840128a00c8b0142a00007000060088c0002000c8c0188c0088c00020,
  0x88c00850000060006c016ca00006000200012000120000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c00040000250152a000060002500006000250000600025,
  0x142a00006018ac008ac000060002000cac018ac008ac0000600a500004500006000450000600045000060004500006002500188c0088c012c4016aa0168a00007000060188c0088c0002000c8c0188c,
  0xac004700188c0088c0002000c8c0188c0088c00a50000250188c0088c000400002500c2a00006018ac008ac000060002001cac008ac00006000010170a0142a00c2a00006018ac008ac0000600025,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x250170a0188c0088c000400004500006000450000600045000060004500006002500188c0088c0006000000014ac000ac012c4016aa0168a0000700006000ac00025000ac00000004ac010ac000ac,
  0x188c0088c000450188c0088c00025000060006c0000600006016ca0188c0088c0002000c8c0188c0088c008500000600131000060012000120001200000600040000250188c0088c0002001c8c0088c,
  0x10ac000ac00000004ac010ac000ac004700088c000450188c0088c000450188c0088c000400004500006000450000600045000060004500006002500188c0088c0002000c8c0188c0088c00a5000025,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac,
  0x16ca0000600120012840146b0142b0000700006000ac0088c010750006c016ca00006000250e6090e20901075016ca0000600025000ac0088c0006c00006001310088c0000600131000060013100045,
  0x60188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060006c016ca0000600040000250188c0088c0006000000014ac000ac00025000ac001200012000025000ac0088c0006c,
  0x6002500088c000250170a0188c0088c000250188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000250188c0088c000250188c0088c016840128a00c8b00007,
  0x188c0088c00850001310142a00e2a0e208000060012000120001200000600120000060012000120001200000600040000250188c0088c00040000250000600025000060002500006000250000600025,
  0x4ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac0047000006016aa0088c0002000c8c,
  0xc8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac,
  0x1442800006000250144a144280000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a5000020,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0004000025000060002500006000250144a1442800006000250144a,
  0x88c0006000000014ac000ac00025000ac0004000025000060002500006000250144a1442800006000250144a1442800006000250144a144280000600250000ac00000004ac010ac000ac00000004ac,
  0x8c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000060013100006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x48c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000450008c000000048c0108c,
  0xcac018ac008ac00a500002000cac018ac008ac0002000cac018ac008ac0009400075000060008c0006c0000600006016aa012aa008ac012aa0002000cac018ac008ac008500000600131000450008c,
  0x8ac00120001400008c010750006c016ca016aa0000601074016ca016aa0000600025000060008c0006c000060013100006001310002000cac018ac008ac0002000cac018ac008ac00045008ac00020,
  0x168a144290000700006010750006c016ca016aa000060012000120001200000600060000000148c0008c000250008c0012000120001400008c010750006c016ca016aa00006000400002000cac018ac,
  0x30000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300122a00e2a0e2080000600018000310006c000200002000120001200012000006015240170a012ea016ca016aa,
  0x16aa0168a000060174b016ca016aa0168a0164a0000700006008cc0002000ccc018cc008cc016a4014ab0168a00a0a0000700006008cc0002000ccc018cc008cc008500003200006000330000600230,
  0xec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500000005c0c0170a016ca,
  0x2000ccc018cc008cc0002000ccc018cc008cc0006000000014ec000ec016a40168a0164a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec,
  0x2000ccc018cc008cc0085000072000320000600033000060023000020000400000005c0c0170a016ca016aa0168a000060174b016ca016aa0168a0164a0000700006008cc0002000ccc018cc008cc,
  0xccc018cc008cc00a50000730000700006008cc0002000ccc018cc008cc016c4014cb016aa0168a0164a00a0a000720000700006008cc00006016a40168a0164a00c0a000720000700006008cc00006,
  0x72000000050c0110c0010c000720000005cec05cac05c8c05c0c0170a016ca0168a00072000060174b0170a016ca016aa0168a00c0a0000700006000000050c0110c0010c0007200270008cc00020,
  0x5c0c0170a016aa0168a000060174b0170a016ca016aa0168a0146a00a0a000720000700006000000050c0110c0010c0007200070008cc00060000000050c0110c0010c00072000000050c0110c0010c,
  0xccc018cc008cc00060016c4016aa0168a00c0a00a0a000720000700006000000050c0110c0010c00072000000050c0110c0010c00072000000050c0110c0010c000720000005cec050ec05cac05c8c,
  0xec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec000720007000072000320000600040000730000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc00020,
  0x6008ac0002000cac018ac008ac00850000200006000060050cc00006016ca016aa0146a00a0a00072000070000600000014ec000ec016ca016aa0168a0164a00a0a00072000070000600000014ec,
  0x4cc010cc000cc00470008ac0002000cac018ac008ac00a50000250170a016ca016aa0168a00006016ca016aa0168a0164a0000700006008ac0002000cac018ac008ac016a4014ab0168a00a0a00007,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x6008ac0002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac0006000000014cc000cc016a40168a0164a000070000600025000cc00025000cc00000004cc010cc000cc00000,
  0x106c0006c000000146c0046c0106c0006c004300142a0122a00e2a0e2080000600020000000146c0006c00020000200002000040000250170a016ca016aa0168a00006016ca016aa0168a0164a00007,
  0x6000310082a0820800006000310006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300084c0000600020000200002000020000000146c0006c000000046c,
  0x2000cac018ac008ac0000600a50000450000600045000060004500006000450000600250016ca0188c0088c0002000c8c0188c0088c008500000600111000060011100006001110011100a2a0a208,
  0x188c0088c00040000250122a00e2a0e20800006018ac008ac000060000100006008b50142a00e2a0e20800006018ac008ac000060002001cac008ac00006000250142a0122a00006018ac008ac00006,
  0xac00045000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c00a50016840108a00007000060188c0088c00045,
  0x88c000450188c0088c0006000000014ac000ac00045000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x108a00007000060188c0088c000450188c0088c00045016ca0188c0088c0002000c8c0188c0088c008500006c0000600040000450188c0088c0000100006000060088c000060188c0088c0002001c8c,
  0x188c0088c00850000060006c000060010000040000450188c0088c00001000060088c000060188c0088c0002001c8c0088c000450188c0088c000450188c0088c0002000c8c0188c0088c00a5001684,
  0xac004700188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50016840108a00007000060188c0088c000450188c0088c00045016ca0188c0088c0002000c8c0188c0088c0002000c8c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00045000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x88c000060188c0088c0002001c8c0088c000450188c0088c0006000000014ac000ac010840000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x25016ca0188c0088c0002000c8c0188c0088c00850000450004500045000450004500250000060006c00006001000010000006001000000600100001000000600040000450188c0088c0000100006,
  0x4ac010ac000ac00470016aa0088c0002000c8c0188c0088c008500142a0122a00e2a0e20800006001000010000006001000000600040016840108a00007000060188c0088c000250188c0088c,
  0xac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac000b40007500006000ac0006c0000600000004ac010ac000ac00000004ac010ac,
  0x100006000060124a12428000520000600250000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470001110088c0002000c8c,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00040000010000600006000520000600025000060000100006000060124a1242800052000060000100006000060124a124280005200006,
  0x6000060124a1242800052000060000100006000060124a12428000520000600250000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x188c0088c00100001000000600100000060010000025000060006c000060006000000014ac000ac00040000010000600006000520000600025000060000100006000060124a12428000520000600001,
  0x60015600a2a0a20800006000310082a0820800006000310006c0002000020000200002000020000400002000c8c0188c0088c0002000c8c0188c0088c00025000060006c000060088c0002000c8c,
  0xcac018ac008ac008500000600111001110008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700000005c2c016ca016aa0168a000060174a016ca016aa0168a00007,
  0x25018ac008ac00045018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a50016840108a0000700006008ac00025018ac008ac00025016ca018ac008ac0002000cac018ac008ac00020,
  0x6c0200c0152a014ea014ca0108a0126a00e6a0e6080000605c2c016ca016aa0168a000060174a016ca016aa0108a0000700006008ac0000100006008ac00006018ac008ac0002000cac018ac008ac,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c000950008c0010000100000060010000006000450000600006001000010000006001000000600040018b400075,
  0xa50016840108a0000700006008ac00025018ac008ac00025016ca018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500000600111001110008c000000048c0108c0008c000000048c,
  0x60174a016ca016aa0108a0000700006008ac0000100006008ac00006018ac008ac0002000cac018ac008ac00025018ac008ac00045018ac008ac0002000cac018ac008ac0002000cac018ac008ac,
  0x1000000600100000060108400007000060008c0006c00006001000010000006001000000600040018b4000750006c0200c0152a014ea014ca0108a0126a00e6a0e6080000605c2c016ca016aa0168a,
  0xcac018ac008ac008500002500006058ac00045058ac000000300c014cb00006058ac000000200c0148b00006058ac0025005c2c016ca016aa0168a000060174a016ca016aa0168a000070000600100,
  0xc8c0188c0088c008500122a0102a00e2a0e2080000600060000000148c000950008c000400002005cac008ac00006000000380c014eb00006018ac008ac000060002005cac018ac008ac0002005cac,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00470016aa0088c00020,
  0x168a00007000060088c0002000c8c0188c0088c0006000000014ac000ac016a4014ab0168a000070000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000004ac,
  0x124a12428000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a5001744016ca016aa,
  0x4ac010ac000ac0067000000014ac000ac00040000010000600006000520000600025000060000100006000060124a1242800052000060000100006000060124a124280005200006000010000600006,
  0x60124a1242800052000060000100006000060124a12428000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0xc8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a000070000600040000010000600006000520000600025000060000100006000060124a1242800052000060000100006,
  0x20000000146c0006c00020000200002000040000250000605c2c016ca016aa0168a000060174a016ca016aa0168a00007000060088c00020
]
private def s4 : State := State.mk 4 631564073005261817209328221532876473127162 11211625004154772975593108565122753346187013 3249225587607052694515 12635148 42952109494 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w4 : List Nat := [
  0x180084c00006
]
private def s5 : State := State.mk 4 4464505318778969829276523058022388359778554 12256972435335935559105259048238975461404421 3249811055558610858995 12635148 43103104438 58902408630 2363489084444037353763 292733975779082268 5445847098730800331286897526106027494404 83441912337585486388456585334620928 9663677003 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 3, 2)]
private def w5 : List Nat := [
  0x146c0046c0106c0006c
]
private def s6 : State := State.mk 4 4464505318778969829276523058022388359778554 12256972435335935559105259048801925414891269 3249811055558610858995 12635148 43103104438 58902408630 2363489084444103414051 292733975779082268 5445847098730800331286898088918541995012 83441912337585486388456585334620928 9663680587 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 4, 2)]
private def w6 : List Nat := [
  0x46c0106c0006c
]
private def s7 : State := State.mk 4 4464505318778969829276523058022388359778554 12256972435335935559114703781204714752093957 3249811055558610858995 12635148 43103104438 58902408630 2363489084718914212131 292733975779082268 5445847098730800340731630491707879197700 83441912337585486388456585334620928 9663938635 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 6, 2)]
private def w7 : List Nat := [
  0x46c0106c0006c
]
set_option maxHeartbeats 0 in
private lemma start0 : subLeaves4.take 4 = [s4, s5, s6, s7] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (subLeaves4.take 4) certs = true := by
  have h0 : chkP s0 2923 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 2795 w1 [s0] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_nil _⟩)
  have h2 : chkP s2 3061 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 5463 w3 [s1, s2] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_nil _⟩⟩)
  have h4 : chkP s4 3 w4 [s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩)
  have h5 : chkP s5 5 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 4 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 4 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  out0
