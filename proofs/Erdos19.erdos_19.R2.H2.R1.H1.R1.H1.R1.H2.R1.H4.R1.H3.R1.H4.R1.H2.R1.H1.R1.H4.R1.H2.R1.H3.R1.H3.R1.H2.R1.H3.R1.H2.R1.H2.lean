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

private def s0 : State := State.mk 4 4464505318778969829285970097394086817779962 12256972435336410928080344634264541021122309 3249812181475966006259 12635148 43170250166 58902371766 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w0 : List Nat := [
  0x188c0088c0002000c8c0188c0088c00a50000250088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000e2a0e208000060003100006001110011100c2a0c20800006,
  0x250144a0000600060000250146a0000600025000060088c0000600025000060088c00006000710000600025000060088c00006000510088c0002001c8c0088c0002000c8c0188c0088c0002000c8c,
  0x1000060088c0084c000060088c00025000060088c000060088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500000600071000060005100006001110000600040000250088c00040,
  0x188c0088c00850000060004000001000060088c000060088c0002000c8c0188c0088c0002001c8c0088c00025000060088c000060088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50,
  0x14ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700146a000060088c0002001c8c00c8c0188c0088c0002000c8c,
  0x1c8c00c8c0188c0088c0002000c8c0188c0088c00a500002500e6a0e608000060088c0006000000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700146a000060088c00020,
  0x188c0088c008500146a00e6a0e60800006000400002500e6a0e608000060088c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x2001c8c00c8c0188c0088c0002001c8c0088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002001c8c0088c0002001c8c0088c0002000c8c0188c0088c0002000c8c,
  0x144a0124a12428000060002000c8c0188c0088c00a50000250088c0124a1242800006000250088c0144a0124a12428000060002000c8c0188c0088c00850000060006000060000400002001c8c0088c,
  0x88c00a500002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a124280000600040000250088c0124a12428000060002000c8c0188c0088c0144a000060002001c8c0088c000250088c,
  0xac004700088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600111000060004000040000400002001c8c0088c0002000c8c0188c0088c0002000c8c0188c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c00a50000250088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x4ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c,
  0xc8c0188c0088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0xccc018cc008cc008500000600032000060003000230000000148c0008c0108400007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c0000600040000250088c00020,
  0x2001ccc008d5008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00020,
  0x250000600025000060002500006000250000600250008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0085000032000060004000025008cc0002000ccc018cc008cc,
  0x108a0000700006008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec000060002000cec018ec008ec000060002000cec018ec008ec0000600a500002500006,
  0x18cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a500000100006008cc014ea000060084c010ca016aa0168a0108a0000700006008cc00040000e000006008f5008cc010ca016aa0168a,
  0x14ea0000600006010ca016aa0168a0108a0000700006008cc0002000ccc018cc008cc0002001ccc008cc000400002500006000250000600025000060002500006000250000600250008cc0002000ccc,
  0x18cc008cc0002000ccc018cc008cc00a5000025008cc000250000600006008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc008500003200006000400000100006008cc,
  0x18ac008ac0002000cac018ac008ac0002000cac018ac008ac00850000200004000025008cc0002000ccc018cc008cc0002001ccc008cc000250000600006008cc0002000ccc018cc008cc0002000ccc,
  0x2000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025008ac0002000025000720003200006000250007200032000060002500006000320000600030008ac0002000cac,
  0x18ac008ac0002000cac018ac008ac008500004000025008ac0002000cac018ac008ac0002001cac008ac0002000025000720003200006000250007200032000060002500006000320000600030008ac,
  0xcac018ac008ac0002000cac018ac008ac00a5000025008ac000200002500072000320000600025000720003200006000250000600006000320000600030008ac0002000cac018ac008ac0002000cac,
  0x200004000025008ac0002000cac018ac008ac0002001cac008ac000200002500072000320000600025000720003200006000250000600006000320000600030008ac0002000cac018ac008ac00020,
  0xccc018cc008cc0002000ccc018cc008cc008500000600032000060003000230000000148c0008c0108400007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c00006,
  0xcec018ec008ec000060002000cec018ec008ec000060002000cec018ec008ec0000600a500002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc00020,
  0x600250008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000025008cc0004000025008ec000060002000cec018ec008ec000060002001cec008ec0000600020,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc0085000032000060004000025008cc0002000ccc018cc008cc0002001ccc008cc00040000250000600025000060002500006000250000600025,
  0x17040150a010ea016aa0168a0108a0000700006000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x6008cc014ea000060084c016aa0168a0108a0000700006008cc0006000140000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000001,
  0x6000140000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec017040150a010ea016aa0168a0108a0000700006000ec00025000ec,
  0x8cc0002000ccc018cc008cc0002000ccc018cc008cc008500003200006000400000100006008cc014ea0000600006016aa0168a0108a0000700006008cc0002000ccc018cc008cc0002001ccc008cc,
  0x60002000cec018ec008ec000060002000cec018ec008ec000060002000cec018ec008ec0000600a500002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc,
  0x6000250000600250008cc0002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000025008cc0004000025008ec000060002000cec018ec008ec000060002001cec008ec,
  0x2000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00850000200004000025008cc0002000ccc018cc008cc0002001ccc008cc0004000025000060002500006000250000600025,
  0x10cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac,
  0x18ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025008ac0006000000014cc000cc0000100006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x4cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac0002000cac,
  0x8500004000025008ac0002000cac018ac008ac0002001cac008ac0006000000014cc000cc0000100006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x25000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac0002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac,
  0x8ac0006000000014cc000cc0000100006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac0002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025,
  0x14cc000cc0000100006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc00025000cc,
  0x10ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500142a0000600100000200004000025008ac0002000cac018ac008ac0002001cac008ac00060,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x2000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x10ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c,
  0x510088c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x6000400002000c8c0188c0088c0004000040000250144a144280000600060000600002500e6a0e6080000600025000060088c0000600025000060088c00006000710000600025000060088c00006,
  0x18ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000060006c,
  0x8ac00040000250000600025000060002500006000250000600250018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025018ac008ac00025,
  0xcac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c01504010ea010ca016aa0168a00007000060008c0004000025018ac,
  0x6000250000600250018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a5000025018ac008ac00025018ac008ac0002000cac018ac008ac00020,
  0x170a0150a010ca016aa0168a0000700006018ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c0004000025018ac008ac000400002500006000250000600025,
  0x6018ac008ac00025018ac008ac0002001cac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00a500000005c0c0172a016aa0168a000060442c0170a010ea010ca00006,
  0x600111000060007100006001110000600100001000000600060000000148c0008c000400000005c0c0172a016aa0168a000060442c0170a010ea010ca000060170a0150a010ca016aa0168a00007,
  0x188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000250188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00850,
  0x14ac004ac010ac000ac0067000000014ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700108a0088c000450188c0088c0002000c8c,
  0x108400c0a00007000060108400a0a00007000060009000006010740007500e2a0e20800006000310088c000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x18cc008cc008900108400007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007000060108400e0a0000700006,
  0x600250000cc0049000025008cc0002000ccc018cc008cc00065008cc0002000ccc018cc008cc0002000ccc018cc008cc00a9000025008cc0107400075010ea0002000ccc018cc008cc0002000ccc,
  0xe0a00007000060108400c0a00007000060108400a0a0000700006000900142a000060008000053000cc00045000cc00045000cc00065000cc000400005300006000530000600053000060108400007,
  0x2000ccc018cc008cc008900108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290010840142a000070000601084000070000601084,
  0x600250000cc004900002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a900002000ccc018cc008cc0107400075010ea0002000ccc018cc008cc,
  0xa0a000070000600090000060002500e2a0e2080000600031000ac0088c0006c000060008000053000cc00025000cc00025000cc00045000cc000400005300006000530000600053000060108400007,
  0x108400007000060108400007000060108400c0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007000060108400007000060108400c0a000070000601084,
  0x49000025008cc0002000ccc018cc008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a9001074000750000600025008cc0002000ccc018cc008cc0002000ccc018cc008cc00890,
  0x14ac000ac00025000ac00045000ac01074000750142a000060008000053000cc00025000cc00025000cc00045000cc0004000053000060005300006000530000601084000070000600250000cc,
  0x88c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c0000600040000250188c0088c000c000006000060088c000060188c0088c00060,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000250188c,
  0x601084000070000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000,
  0xe6a0e608000060010000040000250188c0088c00001000060088c000060188c0088c0006000000014ac000ac010840000700006000ac00025000ac0004000025000060002500006000250000600025,
  0x1c8c0188c0088c0002001c8c00c8c0188c0088c0002000c8c0188c0088c00a500002001c8c0188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c0002000c8c0188c0088c008500146a,
  0x108a004cc000cc004d00002500025000250002500025000d0000060011100000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac004700088c00020,
  0xccc018cc008cc008d000000014cc000cc00025000cc00025000cc00025010ca004cc000cc000250108a004cc000cc006d000000014cc000cc00025000cc00025000cc00025010ca004cc000cc00025,
  0x60002001ccc018cc008cc000060002000ccc018cc008cc0000600ad0000c0000c0000c0000c0000c000006002d0018940106c000750170a0002001ccc018cc008cc0002001ccc018cc008cc00020,
  0x6000060000400002001c8c0188c0088c0002001c8c0188c0088c0006000000014ac000ac00100010740007500006000ac0006c00006000c00002001ccc018cc008cc000060002001ccc018cc008cc,
  0x2000c8c0188c0088c0002000c8c0188c0088c00a50000250188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060006c0000600060,
  0x14ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000450188c0088c0002000c8c0188c0088c,
  0x250000600025000060002500006000250000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x1000010000006001000000600100001000000600040000250188c0088c000250188c0088c0006000000014ac000ac010840000700006000ac00025000ac000400002500006
]
private def s1 : State := State.mk 4 4464507977883998506425124626734680310501626 12256972435336410966775415594898413902933765 3305152413697094661107 12635148 44378213814 58902371766 2363490210343943147811 292733975779082780 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w1 : List Nat := [
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc008cc0002001ccc00ccc018cc008cc0085000c6a0c6080000600071000060007100006001110011100032000060023000030,
  0x1ccc00ccc018cc008cc00a500002000ccc018cc008cc0006000001000ec0000600001000ec0000600000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec0000600000,
  0xec0000600000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc008cc00020,
  0x14ec004ec010ec000ec00470008cc0002001ccc00ccc018cc008cc0085000e6a0e60800006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000001000ec0000600001,
  0x8cc0006000001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec00000,
  0x14ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc00ccc018cc008cc00a500002000ccc018cc008cc0002001ccc,
  0x400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0002001ccc008cc0006000001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec00670,
  0xc60800006000600006000000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006,
  0x4ec010ec000ec0067000000014ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000006008cc0002001ccc008cc0002000ccc018cc008cc0085000c6a,
  0xec00000004ec010ec000ec00000014ec004ec010ec000ec0047000006008cc0002001ccc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000004ec010ec000ec00000014ec,
  0xe6a0e60800006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000004ec010ec,
  0x6000000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc0085000006001110000600111000060006000060,
  0x14ec004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000,
  0x10ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec,
  0xcc0067001504010aa0168a144290000700006001560006c00006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0x8ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x10cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025,
  0x2001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc,
  0x25008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec,
  0xcc00000014cc004cc010cc000cc0067001504010aa0168a144290000700006001560006c000060006000000014cc000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec,
  0x1cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec00020,
  0x8ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000,
  0x18ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067001504016aa0168a14429000070000600156000060006c00006001000006000000014cc000cc000400002000cec018ec008ec0002000cec,
  0x18ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047001504010ea010ca016aa0168a0000700006000cc000400002000cec018ec008ec0002000cec,
  0x8ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000,
  0x18ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec,
  0xe6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc00470000060010000100000060006000000014cc000cc000400002000cec018ec008ec0002000cec,
  0x10cc000cc0067000000014cc000cc00025000cc00e6a00c6a0e6080c6080000600025000cc00e6a00c6a0e6080c6080000600000004cc010cc000cc00c6a0c6080000600000004cc010cc000cc00e6a,
  0x6008ec0002500e6a0e60800006008ec0002000cec018ec008ec008500108a00000004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc,
  0x730000600073000060007300006010840000700006002700002500c6a0c60800006008ec0002500e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0002500c6a0c608,
  0x164a00a0a000070000600290010840164a0142a0000700006010840164a0000700006010840164a0000700006010840164a00c0a0000700006010840164a00a0a000070000600090000060011100006,
  0x12c000000052c0112c0012c00690000450012c000650012c000000052c0112c0012c000000052c0112c0012c000000052c0112c0012c00490010840164a0000700006010840164a000070000601084,
  0x100000060002500006008ec000cc0006c000060008000073000070000600d2c0092c00073000060092c00073000060092c0007300007000060092c00890000450012c000650012c000000052c0112c,
  0x18cc008cc00850000060006c000060006000025000cc00e6a00c6a0e6080c6080000600025000cc00e6a00c6a0e6080c60800006000400002000cec018ec008ec0002000cec018ec008ec0006000100,
  0x2000ccc018cc008cc0004000025000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc,
  0xec0047000111008cc0002000ccc018cc008cc00850000060000005c0c0174a0172a0170a016aa0168a00007000060017600032000060010000100000060010000006000400002000ccc018cc008cc,
  0x25000060002500006000250144a144280005200006000250144a14428000520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0x400002000d0c0190c0090c00052000060002000d0c0190c0090c000060002001d0c0090c00006000c0000060090c0144a1442800052000060002000d0c0190c0090c0144a14428000520000600a50,
  0xa5000025000060002500006000250144a144280005200006000250144a14428000520000600250000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec,
  0xec000400002000d0c0190c0090c00052000060002000d0c0190c0090c000060002001d0c0090c00006000c0000060090c0144a1442800052000060002000d0c0190c0090c0144a144280005200006,
  0x8cc0002000ccc018cc008cc00a500002000ccc018cc008cc001000000600100000060010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec00025,
  0x60002500006000250144a1442800006000250144a144280000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111,
  0x4000025000060002500006000250144a1442800006000250144a144280000600250000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec0004000025,
  0x14ec004ec010ec000ec004700108a0000600111008cc001000000600100000060010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec00025000ec,
  0xec008d40007500e6a00c6a0e6080c60800006008d40106c0007500e6a00c6a0e6080c6080000600000004ec010ec000ec00e6a0e60800006008d40106c0007500e6a00c6a0e6080c6080000600000,
  0xc6080000601084001120000700006000600007300006000730000600073000060067000e6a0e60800006008d40106c0007500e6a00c6a0e6080c608000060108400007000060027000000014ec000f5,
  0x20000400002000ccc018cc008cc0002000ccc018cc008cc001000010000006000400002500006000250000600025000060025000006008cc0006c0000600060008d40106c0007500e6a00c6a0e608,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc008cc0002001ccc00ccc018cc008cc0085000c6a0c60800006000710000600071000060011100111000320000600230,
  0x2001ccc00ccc018cc008cc00a500002000ccc018cc008cc0006000001000ec0000600001000ec0000600000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec00006,
  0x1000ec0000600000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc008cc,
  0x14ec004ec010ec000ec00470008cc0002001ccc00ccc018cc008cc0085000e6a0e60800006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000001000ec00006,
  0x1ccc008cc0006000001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec,
  0x67000000014ec000ec00001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002001ccc00ccc018cc008cc00a500002000ccc018cc008cc00020,
  0x6000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0002001ccc008cc0006000001000ec0000600001000ec0000600000004ec010ec000ec00000014ec004ec010ec000ec,
  0xc6a0c60800006000600006000000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470,
  0x14ec004ec010ec000ec0067000000014ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000006008cc0002001ccc008cc0002000ccc018cc008cc00850,
  0x10ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000006008cc0002001ccc008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000004ec010ec000ec00000,
  0x47000e6a0e60800006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000004ec,
  0x600006000000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00850000060011100006001110000600060,
  0xec00000014ec004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec,
  0x4ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000,
  0xec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec,
  0x10cc000cc0067001504010aa0168a144290000700006001560006c00006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec,
  0x25008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025008ec,
  0x8ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000,
  0x8ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec,
  0x10cc000cc00000014cc004cc010cc000cc0067001504010aa0168a144290000700006001560006c000060006000000014cc000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec,
  0x2001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec,
  0x18ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc,
  0xcec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc0067001504016aa0168a14429000070000600156000060006c00006001000006000000014cc000cc000400002000cec018ec008ec00020,
  0xcec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc00000004cc010cc,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047001504010ea010ca016aa0168a0000700006000cc000400002000cec018ec008ec00020,
  0x18ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc,
  0xcec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec,
  0xe6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc00470000060010000100000060006000000014cc000cc000400002000cec018ec008ec00020,
  0x4cc010cc000cc0067000000014cc000cc00025000cc00e6a00c6a0e6080c6080000600025000cc00e6a00c6a0e6080c6080000600000004cc010cc000cc00c6a0c6080000600000004cc010cc000cc,
  0xc60800006008ec0002500e6a0e60800006008ec0002000cec018ec008ec008500108a00000004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc,
  0x6000730000600073000060007300006010840000700006000700002500c6a0c60800006008ec0002500e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0002500c6a,
  0xc0a0000700006010840164a00a0a000070000600290010840164a0142a0000700006010840164a0000700006010840164a0000700006010840164a00a0a00007000060009000006001110000600073,
  0x52c0112c0012c00690000450012c000650012c000000052c0112c0012c000000052c0112c0012c000000052c0112c0012c00490010840164a0000700006010840164a0000700006010840164a,
  0x60002500006008ec000cc0006c000060008000073000070000600d2c0092c00073000060092c00073000060092c0007300007000060092c00890000450012c000650012c000000052c0112c0012c,
  0x8cc00850000060006c000060006000025000cc00e6a00c6a0e6080c6080000600025000cc00e6a00c6a0e6080c60800006000400002000cec018ec008ec0002000cec018ec008ec000600010000100,
  0x8cc00040000250000600025000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700007200032000060010000100000060010000006000400002000ccc018cc008cc0002000ccc018cc,
  0x60172a0170a016aa0168a00072000070000600e0a00072008ec000010000600072000060172a0170a016aa0168a000070000600c0a00072008ec0002000cec018ec008ec00850000cc00000004cc,
  0x168a00072000070000600e0a00072008ec000010000600072000060172a0170a016aa0168a000070000600c0a00072008ec0002000cec018ec008ec00a500002000cec018ec008ec000010000600072,
  0x6c00c6a0c608000720000600001000060006c010ea00e6a00c6a0e6080c6080007200006000010000600e6a00c6a0e6080c608000720000600070008ec000010000600072000060172a0170a016aa,
  0x8ec0002000cec018ec008ec0006000001000060006c010ea00e6a00c6a0e6080c6080007200006016840011200072000060172a0170a016aa0168a00e6a0e6080007200007000060000100006008ec,
  0x16aa0168a0142a000070000600e0a00072008ec000200508c00072000060170a0150b016aa0168a0142a000070000600c0a00072008ec0002000cec018ec008ec00850000cc000400002000cec018ec,
  0x72008ec000200508c00072000060170a0150b016aa0168a0142a000070000600c0a00072008ec0002000cec018ec008ec00a500002000cec018ec008ec000a0000060508c00072000060170a0150b,
  0x750150a010ea00e6a00c6a0e6080c6080007200006000010000600e6a00c6a0e6080c608000720000600070008ec000a0000060508c00072000060170a0150b016aa0168a0142a000070000600e0a,
  0x750150a010ea00e6a00c6a0e6080c6080007200006000c000006008ec000750174b0170a016aa0168a00e6a0142a0e6080007200007000060000100006008ec0150a00c6a0c608000720000601074,
  0x14ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec000720007000072000320000600060000400002000cec018ec008ec0002000cec018ec008ec0006001074,
  0x172000060077000060050cc0508c0150b0144b00006010ec00172000720000600000004ec010ec0142a001720000600000004ec010ec0142a001720000600570000070000600000014ec000ec00072,
  0x208c0240c0200c0000605c2c0172a0170a016aa0168a00007000060017600032000060023000020000600016000060050cc0508c0006c0144b0007200006010ec001720000600000004ec010ec0142a,
  0x520000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc0085000006000000448c,
  0x2001d0c0090c00006000c0000060090c0144a1442800052000060002000d0c0190c0090c0144a14428000520000600a5000025000060002500006000250144a144280005200006000250144a14428,
  0x14428000520000600250000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec000400002000d0c0190c0090c00052000060002000d0c0190c0090c00006,
  0x60002001d0c0090c00006000c0000060090c0144a1442800052000060002000d0c0190c0090c0144a14428000520000600a5000025000060002500006000250144a144280005200006000250144a,
  0x100000060010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec00025000ec000400002000d0c0190c0090c00052000060002000d0c0190c0090c,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0010000006,
  0x600250000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec0004000025000060002500006000250144a1442800006000250144a144280000600250,
  0x60010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec00025000ec0004000025000060002500006000250144a1442800006000250144a14428,
  0xc6a0e6080c6080000600000004ec010ec000ec00e6a0e60800006008d40106c0007500e6a00c6a0e6080c6080000600000014ec004ec010ec000ec004700108a0000600111008cc001000000600100,
  0x60067000e6a0e60800006008d40106c0007500e6a00c6a0e6080c608000060108400007000060007000000014ec000f5000ec008d40007500e6a00c6a0e6080c60800006008d40106c0007500e6a,
  0x25000006008cc0006c0000600060008d40106c0007500e6a00c6a0e6080c60800006008d40106c0007500e6a00c6a0e6080c6080000601084001120000700006000600007300006000730000600073,
  0x7200000014ec000ec0007200000014ec000ec0007200270000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc00100001000000600040000250000600025000060002500006,
  0x770000200508c0150b0144b0007200006010ec001720000600000004ec010ec0142a001720000600000004ec010ec0142a001720000600570000070000600000014ec000ec0007200000014ec000ec,
  0x20000200006000160000200508c0006c0144b0007200006010ec001720000600000004ec010ec0142a0017200006
]
private def s2 : State := State.mk 4 4464505319428006975307336939842903068201210 12256975093792402497912097359407689764089605 3249812395863553553395 12635148 43306798518 58900045238 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w2 : List Nat := [
  0x600025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac0047000006016aa0168a0088c0085000006001110000600111001110000600071000060005100006,
  0x100006000ac0000600025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac,
  0x6000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700005200006002500088c00a50000250088c0006000000014ac000ac,
  0x6000010000600006000cc0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0000100006000cc,
  0xcc0067000000014cc000cc0000100006000cc0000600025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060000600052000060006000000014cc000cc0000100006000cc,
  0x88c0002000c8c0188c0088c0002001c8c0088c000400006000000014cc000cc0000100006000cc0000600025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0xa50000250088c000400000100006008ac00052000060005300006000530000600a500005300006000250000600052000060025000006016aa0168a0088c00850000060006c00006001000004000025,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c,
  0x48c0108c0008c000000048c0108c0008c00470000060006c000060010000040000250088c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac0000100006000ac00025000ac00000,
  0x10c4010aa0168a00a0a0000700006000900008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000250008c000000148c,
  0x6010c4010aa0168a00c0a0000700006010c4010aa0168a00a0a000070000600290010c4010aa0168a0000700006010c4010aa0168a00007000060000200006010c4010aa0168a00c0a0000700006,
  0x25000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000025000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00490010c4010aa0168a000070000600002,
  0x7100a6a0a6080000600100001000000600060000000148c0008c00001000060008c000250008c0008000001008ac0002000cac018ac008ac0000100006000750168a008ac010aa0089000025000ac,
  0xcac018ac008ac00052000060000100006008ac00052000060002001cac008ac000520000600a50000250005200006000250005200006000250005200006002500088c0002001c8c0088c0085000006,
  0x14cc000cc00001000cc0000600001000cc0146a0000600000014cc004cc010cc000cc0146a0000600000014cc004cc010cc000cc004700005200006002500088c0002001c8c0088c00a500004000020,
  0x600002000060108400a0a00007000060009000006001110108a000060011100000014cc004cc010cc000cc0146a0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000,
  0x108400e0a00a0a00007000060108400c0a00a0a00007000060108400a0a0000700006002900108400a0a00007000060108400a0a00007000060108400e0a00a0a00007000060108400c0a00a0a00007,
  0x14ec004ec010ec000ec00000004ec010ec000ec0069000001000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900108400a0a0000700006,
  0x6c0000600100001000000601074000750006c0000600080000010000600cec008ec0002001cec00cec008ec0002001cec008ec0089000001000ec00025000ec00000014ec004ec010ec000ec00000,
  0x10cc000cc0146a0000600000014cc004cc010cc000cc0047000052000060006000000014cc000cc00001000cc0000600001000cc0146a0000600100001000000600100000060000100006000cc0088c,
  0x11100000014cc004cc010cc000cc0146a0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc0000600001000cc0146a0000600000014cc004cc,
  0x601084000070000600290010840000700006010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a00007000060108400007000060009000006001110108a00006,
  0xec0069000001000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900108400e0a00007000060108400c0a00007000060108400a0a00007,
  0x601074000750006c0000600080000010000600cec008ec0002001cec00cec008ec0089000001000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x6002500088c0002000c8c0188c0088c000400006000000014cc000cc00001000cc0000600001000cc0146a0000600100001000000600100000060000100006000cc0088c0006c000060010000100,
  0x1c8c0088c0002001c8c00c8c0188c0088c0002001c8c0088c0002001c8c0088c00a500002001c8c0088c0002001c8c0088c008500146a00006000400004000025000520000600025000520000600025,
  0x108c000950170a016aa0168a0000700006008ac00001008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c0047000006000710007100006000710000600060000600004000020,
  0x8c000000148c0048c0108c0008c00670000000148c0008c00040008b40108c000950170a016aa0168a0000700006008ac0002001cac00cac018ac008ac0002001cac008ac00001008ac00a50008b4,
  0x2001cac00cac018ac008ac0002001cac008ac00001008ac00a50008b40108c000950170a016aa0168a0000700006008ac00001008ac008500008c000000048c0108c0008c000000148c0048c0108c,
  0xac00001000ac00000004ac010ac00000014ac004ac010ac000ac0047000006016aa0088c008500146a0000600060000000148c0008c00040008b40108c000950170a016aa0168a0000700006008ac,
  0xcc004700005200006002500088c00a500002001c8c0088c0006000000014ac000ac00001000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x14cc000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000052000060006000000,
  0x48c0108c0008c000000148c0048c0108c0008c004700146a00006000400002001c8c0088c0002000c8c0188c0088c0002001c8c0088c000400006000000014cc000cc00001000cc00000004cc,
  0xa0a000070000601084000070000600090000060011100006001110108a0000600111000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c,
  0x4900108400007000060108400e0a000070000600002000060108400a0a000070000601084000070000600290010840146a00007000060108400007000060108400e0a0000700006000020000601084,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000001000ac00001000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x60008c0006c000060010000001000060008c0006c0000600100000800002001cac008ac0002001cac00cac008ac0002001cac00cac008ac00001008ac010aa0089000001000ac00001000ac00000,
  0x108c0008c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700146a000060006000060000000148c0008c00100001000000600001,
  0x108c0008c004700124a1242800006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x60108400c0a00007000060108400a0a0000700006010840000700006000900108a0000600111000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0xac00490010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290010840000700006010840122a00007000060108400e0a00007,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x6008ac001400008c0106c000750168a0146a00a6a0a6080000600cac008ac001400008c0106c000750168a0146a00a6a0a6080000600cac008ac0000100006008ac0089000025000ac00000014ac,
  0x48c0108c0008c000000148c0048c0108c0008c006300144a0000600060000000148c0008c000250008c000000148c0008c001000010000006001000000600025000060008c0006c000060008000001,
  0x10ec000ec00000014ec004ec010ec000ec00470008cc00a500002000ccc018cc008cc016840000700006008cc00006008500000600032000060003000230000000148c0008c000000148c0008c00000,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec,
  0x50c0110c0049000025001130000700006000250002501704016aa0108b0080a0000700006002900002500025001130000700006000250002500073000060009000000004ec010ec000ec00000014ec,
  0x600890000250010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c00690000000150c0010c000250010c000000050c0110c0010c000000150c0050c0110c0010c00000,
  0x60107400075016aa00072000060107400075016aa00072000060107400075016aa000720000600a9000001000060090c0006000d0c0090c0006000d0c0090c01704016aa010ab0168a0108b00007,
  0x14ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec000800107400075016aa00072000060107400075016aa00072,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000014ec000ec00045000ec00000004ec010ec000ec00000,
  0x8cc0006000045000ec00100001000000600100000060002500006008cc0000600040010740007500a0a0005200006010740007500a0a000520000601074000750005200006002500108a0000600111,
  0x4ec010ec000ec00000014ec004ec010ec000ec00470008cc00a500002000ccc018cc008cc016a4010ab0168a00a8b00a0a0000700006008cc0085000032000060003300006000400002000ccc018cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000,
  0x50c0110c0010c000000150c0050c0110c0010c000000050c0110c004900002500113000070000600025000250002500290000250002500113000070000600025000250007300073000060009000000,
  0xd0c0090c0006000d0c0090c016a4010ab0168a0108b00a0a00007000060090c00890000250010c000000050c0110c0010c000000150c0050c0110c0010c00690000000150c0010c000250010c00000,
  0x14ec004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec000800007300006000730000600073000060007300006000730000600a9000001000060090c00060,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00000014ec000ec00045000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000,
  0x1000000600100000060002500006008cc000060006000073000060007300006000730000600073000060007300006010840164a0000700006000700108a000060011100000004ec010ec000ec00000,
  0x14cc004cc010cc000cc00470008ac00a500002000cac018ac008ac016840164a0000700006008ac000060085000020000400002000ccc018cc008cc0006000000014ec000ec00045000ec00100,
  0xec00000014ec004ec010ec000ec006700000600032000060003000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x600025000250007300006002900002500025001130000700006000250002501704016aa0108b0080a00007000060009000000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x110c0010c000000150c0050c0110c0010c000000050c0110c00690000000150c0010c000250010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c00490000250011300007,
  0x146a14648000720000600074016aa0146a14648000720000600a9000001000060090c0006000d0c0090c0006000d0c0090c01704016aa010ab0168a0108b000070000600890000250010c000000050c,
  0x6000600146a00a0a146480007200032000060006000025000ec0008000074016aa0146a14648000720000600074016aa0146a14648000720000600074016aa0146a14648000720000600074016aa,
  0x45000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470008ac0002000cac018ac008ac00020016a40164a00a0a0007200032,
  0x108a000060011100000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec006700000600032000060003000000014cc000cc00000014cc000cc,
  0x3200006000600146a146480007200032000060006000045000ec00100001000000600100000060002500006008ac0000600040010740007500a0a0005200006010740007500a0a000520000600250,
  0xcc00000014cc004cc010cc000cc00470008ac00a500002000cac018ac008ac016a4010ab0168a00a8b00a0a0000700006008ac00850000400002000cac018ac008ac0002000060016aa0164a00072,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000032000060003000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc,
  0x50c0110c0010c000000050c0110c004900002500113000070000600025000250007300073000060029000025000250011300007000060002500025000250009000000004ec010ec000ec00000014ec,
  0x16a4010ab0168a0108b00a0a00007000060090c00890000250010c000000050c0110c0010c000000150c0050c0110c0010c00690000000150c0010c000250010c000000050c0110c0010c000000150c,
  0x164a00a0a0007200032000060006000000014ec000ec00025000ec000800007300006000730000600073000060007300006000730000600a9000001000060090c0006000d0c0090c0006000d0c0090c,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470008ac0002000cac018ac008ac00020000600146a0164a14648000720003200006016a4,
  0x6002700108a000060011100000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000032000060003000000014cc000cc00000014cc000cc00045000cc00000,
  0x16aa0164a0007200032000060006000000014ec000ec00045000ec00100001000000600100000060002500006008ac00006000600007300006000730000600073000060007300006010840164a00007,
  0x20000400002000cac018ac008ac00020000600146a0164a1464800072000320000600060
]
private def s3 : State := State.mk 4 4464505319428006975288447472785523238326522 12256975093792402497912092747721670799830789 3249812395863553553395 12635148 43306794422 58900045238 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w3 : List Nat := [
  0x16aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c0085000006000510000600051,
  0x25000ac0002500000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00895000750170a,
  0x14cc004cc010cc000cc004700108a000060011100006002500088c0002000c8c0188c0088c00a500006000000014ac000ac0000100006000ac00895000750170a016aa0168a0000700006000ac,
  0xa6a0a6080000600001000cc0146a00a6a0a6080000600000004cc010cc000cc0146a00a6a0a6080000600000004cc010cc000cc0146a00a6a0a6080000600000014cc004cc010cc000cc0146a00006,
  0x600000004cc010cc000cc0146a00a6a0a6080000600000014cc004cc010cc000cc0146a0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00001000cc,
  0x7000060108400e0a00c0a00007000060108400c0a00007000060108400c0a00a0a00007000060108400c0a0000700006000900000600111000060011100000004cc010cc000cc0146a00a6a0a608,
  0xec00000014ec004ec010ec000ec004900108400c0a00007000060108400e0a00c0a00007000060108400c0a00a0a00007000060108400c0a0000700006002900108400c0a00007000060108400c0a,
  0x8ec010aa0089000025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00045000ec00000004ec010ec000ec00000004ec010ec,
  0x60010000025000cc0088c0006c00006000800000100006008ec018940106c000750168a0146a00a6a0a6080000600cec008ec00073000070000600cec008ec018940106c000750168a0146a00006,
  0x14cc004cc010cc000cc00470000060088c0006c000060006000000014cc000cc00001000cc00a6a0a6080000600001000cc0146a00a6a0a608000060010000100000060002500006000cc0088c0006c,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x6000510000600100001000000600100000060006000000014cc000cc0000100006000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x10cc000cc0146a00a6a0a6080000600000014cc004cc010cc000cc0146a00a6a0a6080000600000014cc004cc010cc000cc0146a0000600000014cc004cc010cc000cc004700108a000060011100052,
  0x4cc010cc000cc0146a0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc010740007500a6a0a6080000600001000cc0146a00a6a0a6080000600000004cc,
  0xc0a00007000060108400a0a000070000601084000070000600090000060011100000004cc010cc000cc0146a00a6a0a6080000600000014cc004cc010cc000cc0146a00a6a0a6080000600000014cc,
  0x4ec010ec000ec004900108400e0a00007000060108400c0a00007000060108400a0a000070000601084000070000600290010840000700006010840122a00007000060108400e0a000070000601084,
  0x45000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00045000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec,
  0x1000010000006010740007500006000cc0088c0006c0000600080018940106c000750168a0146a00a6a0a6080000600cec008ec018940106c000750168a0146a00006008ec010aa0089000025000ec,
  0x4cc010cc000cc004700144a0005200006001000010000006001000000600025000060088c0006c000060006000000014cc000cc010740007500a6a0a6080000600001000cc0146a00a6a0a60800006,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc00045000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x600290010840144a0000700006010840122a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a000060011100000004cc010cc000cc00000014cc004cc,
  0xec00000014ec004ec010ec000ec0069000000014ec000ec00045000ec00000004ec010ec000ec00000014ec004ec010ec000ec004900108400c0a00007000060108400a0a00007000060108400007,
  0x6000000014cc000cc00000014cc000cc00045000cc00100001000000600025000060088c00006000800000100006008ec0000100006008ec0089000000014ec000ec00045000ec00000004ec010ec,
  0xac00895000750170a016aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00040,
  0x168a0000700006000ac00025000ac0002500000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a124280000600018000400006000000014ac000ac0000100006000ac00895000750170a016aa,
  0x6000900108a0000600111000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c,
  0x7000060108400c0a00007000060108400a0a000070000601084000070000600290010840144a0000700006010840122a00007000060108400c0a00007000060108400a0a00007000060108400007,
  0x14ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00490010840122a,
  0x600051000060004000060000000148c0008c000000148c0008c000000148c0008c001000010000006000250000600006000800000100006008ac000010000600cac008ac0000100006008ac00890,
  0x2500006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00850,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00895000750170a016aa0168a0000700006000ac,
  0x188c0088c0002000c8c0188c0088c00a500006000000014ac000ac0000100006000ac00895000750170a016aa0168a0000700006000ac0002500006000ac0002500000004ac010ac000ac00000014ac,
  0x25000ac00045000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700000600111000060011100006001110088c0002000c8c,
  0x108a0000600071000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0x700006002900108400e0a00007000060108400e0a00007000060108400e0a00007000060108400e0a00c0a00007000060108400e0a00a0a000070000600090000060108400007000060025000006,
  0x14ec000ec006900000100006000ec0005300006000ec010840000700006000ec00000014ec000ec00000014ec000ec004900108400e0a00007000060108400e0a00c0a00007000060108400e0a00a0a,
  0x600090000060008000025008ec0002000cec018ec008ec0002000cec018ec008ec0107400075010aa008900000100006000ec0005300006000ec010840000700006000ec00000014ec000ec00000,
  0x4900108400e0a00007000060108400c0a00007000060108400a0a000070000600290010840000700006010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a00007,
  0x75010aa008900000100006000ec00025000ec0005300006000ec00000014ec000ec00000014ec000ec006900000100006000ec00025000ec0005300006000ec00000014ec000ec00000014ec000ec,
  0xa0a0000700006010840080a0000700006000d000006010ca0146a00006010740007500006010aa00a6a0a60800006000400008000025008ec0002000cec018ec008ec0002000cec018ec008ec01074,
  0x108400007000060108400e0a00007000060108400a0a0000700006010840080a0000700006002d0010840164a0000700006010840146a00007000060108400007000060108400e0a000070000601084,
  0x10cc000cc00000004cc010cc000cc006d000000014cc000cc00001000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004d0010840164a0000700006,
  0x750170a0002001ccc008cc0002001ccc00ccc018cc008cc0107400075010aa0002000ccc018cc008cc008d000000014cc000cc00001000cc00001000cc00000004cc010cc000cc00000014cc004cc,
  0x4ac010ac000ac004700088c0006c000060006000000014ac000ac00025000ac00045000ac0004000025000060002500006000250000600250000ac0088c0006c00006000600006000060000c001074,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x14ac000ac001530000700006000ac00025000ac0004000025000060002500006000250000600250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac004d0000250002500025000250002500045002d000025000250002500025000250002500045000d0000060088c0006c000060010000060,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006d000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x600ad00000100006008ac000750170a00025008ac000010000600cac008ac000010000600075016aa008ac000010000600cac008ac008d000000014ac000ac00025000ac00025000ac00000004ac,
  0x470000060088c0006c00006001000010000006000c00000100006008ac00006000c00000600cac008ac00006000c00000600cac008ac00006000010146a00006008ac00006000c00000600cac008ac,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x1530000700006000ac00025000ac0004000025000060002500006000250000600250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00100001000000600100000060006000000014ac000ac,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00895000750170a016aa0168a0000700006000ac0002500006000ac00000,
  0x1242800006000400006000000014ac000ac0000100006000ac00895000750170a016aa0168a0000700006000ac0002500006000ac0002500000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c008500144a0124a,
  0x11100000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac,
  0x14ac000ac00100001000000600025000060088c000060010000025000060088c000060010000040000250005200006000250005200006000250005200006002500000600111000060011100006,
  0x148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700124a12428000060005100006000510000600040000400006000000014ac000ac00000014ac000ac,
  0x111000060011100006001110000600111000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c00000,
  0x14ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004d0000250002500025000250002500045002d000025000250002500025000250002500045000d000006,
  0x600cac008ac008d000000014ac000ac00001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac006d000000014ac000ac00001000ac00000,
  0x8ac000060000100006008ac00006000c00000600cac008ac0000600ad000074010aa00006008ac0170a00001008ac000010000600cac008ac001000008c0106c00075016aa010aa008ac010aa00001,
  0x100001000000600025000060008c0006c000060010000025000060008c0006c0000600100000250008c0006c00006000c00014000006008ac00006000c00000600cac008ac00006000c00000600cac,
  0x600032000060003000230000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300144a0000600060000000148c0008c000250008c000000148c0008c,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a50016a40168a0000700006008cc000060002000ccc018cc008cc00850,
  0x10000600001000060000100006000010000600070000060025000000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00000014ec000ec00025,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000025000ec000400002500006000060005200006016a40168a00a0a001120005200007000060006000025016aa00006,
  0x9000006001110000600111000060011100000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00000014ec000ec00045000ec00000014ec004ec,
  0x10c000250010c000000150c0050c0010c000000150c0050c0010c000250108a0050c0010c0049000053000250002500053000060002500a0a000520000600290000250002500025000250004500006,
  0x90c000010000600d0c0090c000010000600d0c0090c0005300007000060090c0000600890000250010c000000150c0050c0010c000000150c0050c0010c000250108a0050c0010c00690000000150c,
  0x600100010740007500006001000008000001000060090c00006000800000600d0c0090c00006000800000600d0c0090c00006000800000600d0c0090c0000600001000060090c0000600a9000025,
  0x8cc00a50016a4010ab0168a00a0a0000700006008cc0002000ccc018cc008cc0085000032000060003300006000400002000ccc018cc008cc0006000045000ec0010000100000060002500006008cc,
  0xec00000004ec010ec000ec0067000000014ec000ec00000014ec000ec00025000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x6000060005200006016a4010aa0168a0164a00112000520000700006000600000100006000010000600001000060002500006016aa00006000010000600070000060025000000014ec004ec010ec,
  0x67000000014ec000ec00000014ec000ec00045000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0006000000014ec000ec00025000ec0004000025,
  0x25000250005300025010aa0005200006002900002500025000250002500025016aa00045000060009000006001110000600111000060011100000014ec004ec010ec000ec00000004ec010ec000ec,
  0x10aa00890000250010c000000150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000250108a0050c0010c0049000053,
  0x1000002500006008cc0000600100000800007300006000730000600073000060007300006000730000600a90000250090c000010000600d0c0090c000010000600d0c0090c0108400007000060090c,
  0xa50016a40168a0164a0000700006008ac000060002000cac018ac008ac0085000020000400002000ccc018cc008cc0006000000014ec000ec00045000ec0010000100000060002500006008cc00006,
  0x6700000600032000060003000000014cc000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac0002000cac018ac008ac,
  0x6010a40168a00a0a001120005200007000060006000025016aa000060000100006000010000600270000060025000000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4cc010cc000cc00000004cc010cc000cc00470008ac00020016a40164a00a0a000720003200006000600146a00a0a146480007200032000060006000025000ec0004000025000060000600052,
  0x11100000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec006700000600032000060003000000014cc000cc00000014cc000cc00045000cc00000014cc004cc010cc000cc,
  0x32000060006000045000ec0010000100000060002500006008ac000060010001074000750000600100000400002500a0a00052000060002500a0a0005200006002500000600111000060011100006,
  0xcac018ac008ac00a50016a4010ab0168a00a0a0000700006008ac0002000cac018ac008ac00850000400002000cac018ac008ac0002000060016aa0164a000720003200006000600146a1464800072,
  0x4ec010ec000ec0067000032000060003000000014cc000cc00000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac00020,
  0xec000400002500006000060005200006016a4010aa0168a0164a0011200052000070000600060000010000600001000060002500006016aa0000600270000060025000000014ec004ec010ec000ec,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008ac00020000600146a0164a14648000720003200006016a40164a00a0a0007200032000060006000000014ec000ec00025,
  0x25000250009000006001110000600111000060011100000014ec004ec010ec000ec00000004ec010ec000ec0067000032000060003000000014cc000cc00000014cc000cc00045000cc00000014cc,
  0x600100000600002500006016aa000520000600045000060004500006000250000600a0a00052000060027000053000250002500053000450000600025010aa000520000600290000250002500025,
  0x8ac00020000600146a0164a1464800072000320000600060016aa0164a0007200032000060006000000014ec000ec00045000ec0010000100000060002500006008ac00006001000002500006008ac,
  0x148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700144a0124a124280000600020000400002000cac018ac,
  0x18ac008ac008500000600111000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00000,
  0x2900002500025000250002500025000450009000006001110002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac01074000750170a016aa008ac0002000cac,
  0x108a004cc000cc0069000000014cc000cc00000014cc000cc000250108a004cc000cc00000014cc004cc000cc000250108a004cc000cc00490000250005300025000530004500025010aa0005200006,
  0x25008cc000010000600ccc008cc000010000600ccc008cc0107400075016aa010aa008cc010aa0089000000014cc000cc00000014cc000cc000250108a004cc000cc00000014cc004cc000cc00025,
  0x10000100000060002500006008ac00006000800000100006008cc00006000800000600ccc008cc00006000800000600ccc008cc00006000800000600ccc008cc000060000100006008cc0000600a90,
  0x40000400004000060000000148c0008c000000148c0008c000000148c0008c001000010000006001000000600025000060000600040
]
private def s4 : State := State.mk 4 4464505318778969867971594019219211195076858 12256972435336410928080346940107550234947333 3249812184757321020403 12635148 43170479542 58902142390 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w4 : List Nat := [
  0x10cc000cc0047000006002500088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c00850000060005100006000510142a0000600018000060003100e2a0e20800006,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x108400c0a00007000060108400c0a00a0a00007000060108400c0a0000700006000900108a000060011100000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0xc0a00007000060108400e0a00c0a00007000060108400c0a00a0a00007000060108400c0a000070000600290010840142a00c0a00007000060108400c0a00007000060108400e0a00c0a0000700006,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0049001084,
  0x80000010000600cec008ec008940106c000750168a00a6a0a6080000600cec008ec00073000070000600cec008ec008940106c00075016aa0168a00006008ec0089000025000ec00025000ec00000,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000060006000000014cc000cc00025000cc00025000cc00100001000000600100000060002500006000cc0006c00006,
  0x108a000060011100000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc,
  0x4900108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400c0a00007000060108400a0a000070000601084000070000600090,
  0x16aa0168a00006008ec0089000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec,
  0x14cc000cc00025000cc00025000cc0010000100000060002500006000cc0006c0000600080000010000600cec008ec008940106c000750168a00a6a0a6080000600cec008ec008940106c00075,
  0x600001000060000600100001000000600025000060006c000060004000025000520000600025000060000600052000060025000006000010000600006001110011100006000510088c0004000060,
  0x148c0048c0108c0008c000000048c0108c0008c004700000600071000060005100006000400002000c8c0188c0088c000250144a1442800006001000010000006001000000600001000060006c,
  0x148c0008c000400002000cac018ac008ac0000100006008ac000250000600006008ac00025008ac00a500002000cac018ac008ac00001008ac008500008c00001000060008c000060008c00006,
  0x18ac008ac00001008ac008500008c00001000060008c000060008c0000600025000060008c0006c00006000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670,
  0xc8c0188c0088c0002001c8c0088c0085000a6a0a6080000600060000000148c0008c000400002000cac018ac008ac0000100006008ac00001000060006c00006008ac00025008ac00a500002000cac,
  0x14ac004ac010ac000ac0067000000014ac000ac00001000ac0000600001000ac0000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac004700088c0002001c8c0088c00a5000020,
  0xe0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a0000600111000060007100000014ac004ac010ac000ac0000600000014ac004ac010ac000ac00000,
  0xcc004900108400a0a0005200007000060108400e0a00007000060108400c0a00007000060108400a0a00052000070000601084000070000600290010840142a000070000601084000070000601084,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000025000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc,
  0x10000006010740007500006000ac0006c0000600080000010000600ccc008cc008940106c000750168a0000600ccc008cc0002001ccc00ccc008cc0002001ccc008cc0089000025000cc00025000cc,
  0x60007100006000400002000c8c0188c0088c00040000250005200006000250005200006002500088c0006000000014ac000ac00001000ac0000600001000ac000060006000060001000010000006,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac00000004ac010ac00000014ac004ac010ac000ac0047000006016aa0088c00850000060007100071,
  0xac0067000000014ac000ac00001000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002000c8c0188c0088c0006000000014ac000ac00001000ac00000004ac010ac,
  0x47000006000400002000c8c0188c0088c0002001c8c0088c0002001c8c0088c0006000000014ac000ac00001000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x1000060000100090000520000600250008ac0002001cac008ac00001008ac00a500002001cac00cac018ac008ac00001008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x10ec000ec00000014ec004ec010ec000ec006900000100000014ec004ec010ec000ec00000004ec010ec000ec0049000001000060000100006000010000100290000010000100006000010000600001,
  0x1000520000600080000010000600001000060000100006000010000600a900002001cec00cec008ec000010000600890000010000100006000010000600000014ec004ec010ec000ec00000004ec,
  0xcac018ac008ac00001008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000400002001cac00cac018ac008ac00040,
  0x16aa00072000300000100006000010000600001000010029000001000010000600001000060000100001000060000100090000520000600250008ac0002001cac008ac00001008ac00a500002001cac,
  0x4700000600060000000148c0008c000400002001cac00cac018ac008ac000400000100052000060002000000014ec000ec00000004ec010ec000ec0063000001000010000600001000060000100006,
  0x6001110108a0000600111000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x60108400c0a00007000060108400a0a000070000601084000070000600290010840142a00007000060108400007000060108400c0a00007000060108400a0a000070000601084000070000600090,
  0x10aa0089000001000ac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000001000ac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac004900108400007,
  0x470000060006000060000000148c0008c00100001000000600001000060008c0006c000060010000001000060008c0006c00006000800002001cac00cac008ac0002001cac00cac008ac00001008ac,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x530000600a5000025000520000600025000520000600250000060172a016aa0088c00850001110124a00006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002000c8c0188c0088c0002000c8c0188c0088c000400002000cac018ac008ac00052000060005300006,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac,
  0x124a00007000060009000006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00000014ac000ac00000004ac010ac000ac00000014ac,
  0x108a0124a000070000601704016aa0168a0108a0124a00e0a000070000601704016aa0168a0108a0124a00c0a000070000601704016aa0168a0108a0124a00a0a000070000601704016aa0168a0108a,
  0x108a0124a00c0a000070000601704016aa0168a0108a0124a00a0a000070000601704016aa0168a0108a0124a00007000060029001704016aa0168a0108a0124a0142a000070000601704016aa0168a,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0049001704016aa0168a0108a0124a000070000601704016aa0168a0108a0124a00e0a000070000601704016aa0168a,
  0x148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00690000250008c000000148c0008c000000048c0108c0008c00000,
  0x10000006001000000600025000060006c0000600080000010000600c8c0088c000010000600c8c0088c00001000060168a00a6a126480a6080000600c8c0088c00001000060088c00890000250008c,
  0x5200006000740170a008ac00052000060002000cac018ac008ac000520000600a500002500052000060002500052000060002500052000060025000006016aa0088c008500144a144280000600100,
  0x14ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002000c8c0188c0088c0004000001008ac,
  0x600025000060025000000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000,
  0x4ac010ac000ac004700088c0002000c8c0188c0088c0006000000014ac000ac00000014ac000ac00025000ac00040000010000600006000060005200006016a4010aa0168a0142a001120005200007,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x142a00c0a0000700006010840142a00a0a0000700006010840142a0000700006000900108a000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0xe0a0000700006010840142a00c0a0000700006010840142a00a0a0000700006010840142a000070000600290010840142a0000700006010840142a0000700006010840142a00e0a000070000601084,
  0x10cc000cc00000004cc010cc000cc0069000000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490010840142a0000700006010840142a,
  0x25000060000600080000010000600ccc008cc000010000600ccc008cc000010000600ccc008cc0000100006008cc0089000000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a144280000600040000250088c0006000000014ac000ac00000014ac000ac00025000ac0010000100000060010000006,
  0x850000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c,
  0x16aa0168a0124a0142a00a0a0080a000070000600025000250000600025000900005200006002500002000cac018ac008ac00025008ac00a500002000cac018ac008ac000740172a0170a016aa008ac,
  0x10ec000ec004900002500006000740172a0170a0150a010ea010ca010aa0168a0124a0142a00a0a0080a000070000600025000250029000025000060002500006000740442c0172a0170a010ea010ca,
  0x100006008ec000060089000000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec000ec0069000000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec,
  0x148c0008c000400004000025000520000600080000800000600cec008ec000060000100006008ec00006000800000600cec008ec000060000100006008ec0000600a90000010000600cec008ec,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060004000060000000148c0008c000000148c0008c,
  0xac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0047000006001110000600051,
  0x600250000060005100006001110000600111000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x108a0142a0000700006010c4016aa010aa0108a0000700006010c4016aa010aa0108a00c0a0000700006010c4016aa010aa0108a00a0a0000700006010c4016aa010aa0108a00007000060009000052,
  0xec0000100006000ec0000600000014ec004ec000ec00000014ec004ec000ec0069000001000ec0000100006000ec0000600000014ec004ec000ec00000014ec004ec000ec00490010c4016aa010aa,
  0x4ec000ec00000014ec004ec000ec00490000250002500025002900002500025000250002500090000520000600080000800000600cec008ec008940106c00075016aa010aa008ec010aa0089000001,
  0x600040000800012000006008ec00006000800000600cec008ec000060000100006008ec0000600a9000001000ec00000014ec004ec000ec00000014ec004ec000ec0069000001000ec00000014ec,
  0x14ac000ac00025000ac00025000ac001000010000006010740007500006000ac0006c00006001000002500006000ac0006c000060002500006000ac0006c00006000250144a1442800006000250124a,
  0x14ac004ac010ac000ac00000004ac010ac000ac004700144a0124a144280000600100001000000600100000060004000025000060002500006000250000600250000060006c000060006000000,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac,
  0x60005100006000510088c000400006000000014ac000ac00000014ac000ac00000014ac000ac00100001000000600025000060000600040000250005200006000250005200006002500000600111,
  0x88c00040000250144a144280000600100001000000600001000060006c0000600025000060012000120000060002500006000060004000025000520000600025000520000600250000060013100111,
  0x5300006000530000600a5000025000520000600025000520000600250000060172a016aa0088c0002000c8c0188c0088c00850001110124a0000600051000060005100006000400002000c8c0188c,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000400002000cac018ac008ac0005200006,
  0xac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac,
  0x8c000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac,
  0x106c000750172a0170a016aa008ac0002000cac018ac008ac00850000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c,
  0x250029000025000060002500025000060002500090000520000600025010aa000520000600250000060011100025008ac0002000cac018ac008ac00a500002000cac018ac008ac00140008b50008c,
  0x100006008ec0000600a9000000014ec000ec00000014ec004ec000ec000250108a004ec000ec0069000000014ec000ec00000014ec004ec000ec000250108a004ec000ec00490000250000600025,
  0x60000000148c0008c000250008c000000148c0008c000400002000cac018ac008ac001000107400075000060008c0006c0000600040000800000100006008ec00006000800000600cec008ec00006,
  0x8ac000520000600a500002500052000060002500052000060002500052000060025000006016aa0088c0002000c8c0188c0088c008500144a144280000600100001000000600025000060006c00006,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500004000001008ac0005200006000740170a008ac00052000060002000cac018ac,
  0x600025000060025000000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000,
  0x4ac010ac000ac00000004ac010ac000ac004700088c0006000000014ac000ac00000014ac000ac00025000ac000400002500006000060005200006016a4010aa0168a0142a001120005200007,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac,
  0x14ec000ec00000014ec004ec000ec000250108a004ec000ec0049000025000250029000025000060002500025000060002500090000520000600025010aa00052000060025000006001110000600111,
  0x10aa000520000600080000800000600cec008ec00006000800000600cec008ec000060000100006008ec0000600a9000000014ec000ec00000014ec004ec000ec000250108a004ec000ec0069000000,
  0x48c0108c0008c004700144a0124a144280000600040000250088c0006000000014ac000ac00000014ac000ac00025000ac001000010000006000250000600006001000107400075000060004000025,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00000,
  0xcac018ac008ac00a500002000cac018ac008ac000740172a0170a016aa008ac0002000cac018ac008ac00850000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00000,
  0x148c0008c000400004000025000520000600100001000000600100000060002500006000060002500006001110005200006000250005200006002500002000cac018ac008ac00025008ac00020,
  0x40000400004000060000000148c0008c000000148c0008c
]
private def s5 : State := State.mk 4 4464507977885899982334909468908941490868474 12256972435336410966765973167775683826069253 3305152416978449675251 12635148 44378443190 58902142390 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w5 : List Nat := [
  0x10aa0168a0108a0a6090000700006000b600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0063000006001110000600111,
  0x2000cec018ec008ec0000600a50000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc016840108a0164a0000700006008cc0002000ccc018cc008cc00850016a4,
  0x2000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec00006,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0xccc018cc008cc0002001ccc008cc00040000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x700006008cc0002000ccc018cc008cc00850000060000005c0c0174a0172a0170a010ca016aa010aa0168a0108a00007000060017600032000060003300006000400002000ccc018cc008cc00020,
  0x600025008ec000060002000cec018ec008ec0000600a5000025000060002500006000250000600025016aa00006000250000600250008cc0002000ccc018cc008cc010a40168a0108a00a8b00a0a,
  0x10ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x8cc0002000ccc018cc008cc0002001ccc008cc0004000025000060002500006000250000600025016aa00006000250000600250008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec,
  0x8cc0002000ccc018cc008cc016840108a0164a0000700006008cc0002000ccc018cc008cc00850000320000600230016a4010aa0168a0108a0a6090000700006000b600020000400002000ccc018cc,
  0x18ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec000060002000cec018ec008ec0000600a500002500006000250000600025000060002500006000250000600250,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec,
  0x2000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0xccc018cc008cc00850000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc000400002500006000250000600025000060002500006000250000600250008cc,
  0x700006000000050c0110c0010c0007200270008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc0002000ccc018cc008cc016840108a0164a000720000700006008cc00020,
  0xccc018cc008cc0002000ccc018cc008cc0002001ccc008cc00025008cc0002000ccc018cc008cc00060000000050c0110c0010c00072000000050c0110c0010c0007201704010ca016aa0168a0108a,
  0x16aa0108a000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a00072004700007200032000060004000020,
  0x600230000200006000000014cc000cc0008000006000cc0548c0508c0152a014ea014ca00072000060150b010ca016aa0108a0142a0000700006000cc0164a0007200120000060007200006010ca,
  0x2000ccc018cc008cc00a500002000ccc018cc008cc00025008cc0002000ccc018cc008cc016840108a0164a000720000700006008cc000060002000ccc018cc008cc0085000072000320000600033,
  0x18cc008cc00060000000050c0110c0010c00072000000050c0110c0010c00072000000050c0110c0010c0007201704010ca016aa0168a0108a0000700006000000050c0110c0010c0007200070008cc,
  0x4cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc00025008cc0002000ccc,
  0x150b010ca016aa010aa0108a0142a0000700006000cc0164a000720000100006010aa0007200006010ca016aa010aa0108a000720000700006000cc0164a0007200000004cc010cc000cc0164a00072,
  0x60023000006010840000605c2c0172a0170a010ca016aa010aa0168a0108a000070000600176000200006000000014cc000cc0008000006000cc0548c0508c0152a014ca014aa010aa0007200006,
  0x600a500002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc0085000032,
  0xa500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec000060002000cec018ec008ec,
  0x10ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc,
  0x8cc000400002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x4cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc,
  0x20000cc0508c0152a014ea014ca014aa00072000060150b010ca016aa0108a0142a0000700006000cc016aa0007200120000060007200006010ca016aa0108a0000700006000cc016aa0007200000,
  0x6010ca016aa010aa0108a0000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc00072004700007200032000060006000000014cc000cc,
  0x6300000600020000200006000000014cc000cc00020000cc0508c0152a014ea014ca014aa010aa00072000060150b010ca016aa010aa0108a0142a0000700006000cc000720000100006010aa00072,
  0xccc018cc008cc00850016a4010aa0168a0108a0a6090000700006000b600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016840108a0164a0000700006008cc00020,
  0x8cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000,
  0x2000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec,
  0xa8b00a0a0000700006008cc0002000ccc018cc008cc00850000060000005c0c0174a0172a0170a016aa010aa0168a0108a00007000060017600032000060003300006000400002000ccc018cc008cc,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc010a40168a0108a,
  0x4ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00670,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec,
  0xb600020000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000,
  0xec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016840108a0164a0000700006008cc0002000ccc018cc008cc00850000320000600230016a4010aa0168a0108a0a6090000700006,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025,
  0x10ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec,
  0x8ec0002000cec018ec008ec008500002500025000250000100006000cc0152a012ca000060172a0168a0108a000070000600a6a000720002500250000cc00000004cc010cc000cc00000004cc010cc,
  0x7200032000060006000025000cc000400002000cec018ec008ec000a00000600072000060172a016aa0168a0108a00072000070000600e0a00072008ec0002000cec018ec008ec000730000700006,
  0x7200001000060007200006016aa0108a000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200470,
  0x10cc000cc00470000720003200006000330000600230000200006000000014cc000cc0008000006000cc0548c0508c0152a014ea014ca00072000060150b016aa0108a0142a0000700006000cc0164a,
  0x8ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072000250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x7200032000060006000025000cc000400002000cec018ec008ec000a00000600072000060172a016aa0168a0108a00a0a000070000600e0a00072008ec0002000cec018ec008ec000730000700006,
  0x6010aa0007200006016aa010aa0108a000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200470,
  0x6000000014cc000cc0008000006000cc0548c0508c0152a014ca014aa010aa00072000060150b016aa010aa0108a0142a0000700006000cc0164a0007200000024ec0200c010ea0108a00e6a0e608,
  0x18cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc0085000032000060023000006010840000605c2c0172a0170a016aa010aa0168a0108a00007000060017600020,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0x8cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0xcc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x142a0000700006000cc016aa0007200001000060007200006016aa0108a0000700006000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc,
  0xcc0007200000004cc010cc000cc0007200000004cc010cc000cc00072004700007200032000060006000000014cc000cc00020000cc0508c0152a014ea014ca014aa00072000060150b016aa0108a,
  0x72000060150b016aa010aa0108a0142a0000700006000cc0007200060024ec0202c010ea0108a00e6a0e60800006010aa0007200006016aa010aa0108a0000700006000cc0007200000004cc010cc,
  0x8c000000148c0048c0108c0008c0067001504016aa010aa0168a0108a144290000700006001560006c0000600020000200006000000014cc000cc00020000cc0508c0152a014ea014ca014aa010aa,
  0x8ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c,
  0x108400007000060008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac,
  0x18ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c,
  0x2000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac,
  0x2000cac018ac008ac00045008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c00040,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c0063000006001110000600060000000148c0008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac,
  0x2000ccc018cc008cc016840108a0164a0000700006008cc0002000ccc018cc008cc00850016a40168a0108a0a6090000700006000b600032000060023000030000000148c0008c000000048c0108c,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x8cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x60017600032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x10ec000ec00470008cc0002000ccc018cc008cc016a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc00850000060000005c0c0174a0172a0170a010ca016aa0168a0108a00007,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec,
  0xec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000,
  0xec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x8cc00850000320000600230016a40168a0108a0a6090000700006000b600020000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016840108a0164a0000700006008cc0002000ccc018cc,
  0xccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x18cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0xa6a000720002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000400002000ccc018cc008cc0002000ccc,
  0x600072000060172a010ca016aa0168a0108a00072000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec0002000cec018ec008ec008500002500025000250002500006,
  0x7200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a00072004700007200032000060006000025000cc000400002000cec018ec008ec000c0,
  0x8000006000cc0548c0508c0152a014ea014ca00072000060150b010ca016aa0108a0142a0000700006000cc0164a0007200001000060007200006010ca016aa0108a000720000700006000cc0164a,
  0x250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc,
  0x172a010ca016aa0168a0108a00a0a000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072,
  0x10cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a00072004700007200032000060006000025000cc000400002000cec018ec008ec000c0000060007200006,
  0x548c0508c0152a014ca014aa00072000060150b010ca016aa0108a0142a0000700006000cc0164a0007200001000060007200006010ca016aa0108a000720000700006000cc0164a0007200000004cc,
  0x700006008cc0002000ccc018cc008cc0085000032000060023000006010840000605c2c0172a0170a010ca016aa0168a0108a000070000600176000200006000000014cc000cc0008000006000cc,
  0xec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a40168a0108a00a8b00a0a,
  0x10ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x25000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec,
  0x400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec,
  0x7200006010ca016aa0108a0000700006000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200470000720003200006,
  0x10cc000cc00072004700007200032000060006000000014cc000cc00020000cc0508c0152a014ea014ca014aa00072000060150b010ca016aa0108a0142a0000700006000cc016aa000720000100006,
  0x150b010ca016aa0108a0142a0000700006000cc0007200001000060007200006010ca016aa0108a0000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc,
  0x14429000070000600156016a4014ab0108a00a8b14429000070000600075016aa0a609000b60006c0000600020000200006000000014cc000cc00020000cc0508c0152a014ea014ca014aa0007200006,
  0x108c000950008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000250000600006000750e609000f601504010ca016aa0168a0108a,
  0xcac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c,
  0x48c0108c0008c000000048c0108c0008c00470000000148c0008c0108400007000060008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008b5008ac00025008ac00020,
  0x18ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c000950008c000000048c0108c0008c,
  0x6016aa008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac,
  0x2000cac018ac008ac0002001cac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac00025,
  0x148c0048c0108c0008c00670000740ea090e6090000600075016aa0a609000b601504016aa0168a0108a144290000700006001560006c0000600060000000148c0008c000400002000cac018ac008ac,
  0x8ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00000,
  0x60008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025,
  0x2500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c0108400007,
  0x18ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac,
  0x18ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000400002000cac,
  0x10000060000000148c0008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac
]
private def s6 : State := State.mk 4 4464505319428006936602821245117389647204602 12256972435336410966765973167775683826069253 3249812184757321020403 12635148 43170479542 58902142390 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w6 : List Nat := [
  0x32000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006300000600111000060011100006000180000600111001110142a00006,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a4010aa0168a0164a0000700006008cc0002000ccc018cc008cc00850016a4010aa0168a0a6090000700006000b6,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025,
  0x4ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x5c0c0174a0172a0170a010ca016aa010aa0168a00007000060017600032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc010a40168a00a0a0000700006008cc0002000ccc018cc008cc008500000600000,
  0xa500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x10ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x8cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0x8cc016a4010aa0168a0164a0000700006008cc0002000ccc018cc008cc00850000320000600230016a4010aa0168a0a6090000700006000b600020000400002000ccc018cc008cc0002000ccc018cc,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025,
  0x720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x250002500025000060172a0170a010ca0168a000070000600a6a000720002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470,
  0x400002000cec018ec008ec00825000060172a0170a010ca016aa0168a00072000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec0002000cec018ec008ec0085000025,
  0x16aa000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a00072004700007200032000060006000025000cc,
  0x4cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc010a400072000060508c000060150b010ca016aa0142a0000700006000cc0164a000720002500006010ca,
  0x6008ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072000250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x72004700007200032000060006000025000cc000400002000cec018ec008ec00825000060172a0170a010ca016aa0168a00a0a000070000600e0a00072008ec0002000cec018ec008ec0007300007,
  0xcc0164a0007200025010aa00006010ca016aa010aa000720000700006000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a0007200000004cc010cc000cc0164a,
  0x448c010ea010ca010aa0000605c2c0172a0170a010ca016aa010aa0168a000070000600176000200006000000014cc000cc00001000060508c010aa000060150b010ca016aa010aa0142a0000700006,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc010a40168a00a0a0000700006008cc0002000ccc018cc008cc008500003200006002300000600020,
  0x18cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00670,
  0x8cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x4cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc,
  0x10cc000cc00072004700007200032000060006000000014cc000cc000200508c000060150b010ca016aa0142a0000700006000cc016aa0007200025010ca016aa0000700006000cc016aa0007200000,
  0x10aa000060150b010ca016aa010aa0142a0000700006000cc0007200025010aa010ca016aa010aa0000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067001504010ca016aa010aa0168a144290000700006001560006c0000600020000200006000000014cc000cc000200508c,
  0x18ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c00000,
  0x148c0008c01504010ca010aa0168a00007000060008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac,
  0x8ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470,
  0x8500008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025,
  0x600053000060005300006000530000600250008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac,
  0x144290000700006001560006c0000600060000000148c0008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00040000530000600025,
  0x2000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067001504016aa010aa0168a,
  0x18ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac,
  0x108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c01504010ea010aa0168a00007000060008c000400002000cac018ac008ac0002000cac,
  0xcac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c,
  0x8ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac00020,
  0x18ac008ac0002001cac008ac00025008ac0002000cac018ac008ac000400005300006000250000600053000060005300006000530000600250008ac0002000cac018ac008ac00a500002000cac018ac,
  0x670000740ea090e6090000600075016aa0a609000b601504010ca016aa0168a14429000070000600156000060006c000060010000060000000148c0008c000400002000cac018ac008ac0002000cac,
  0x8ac0002500006016aa008ac0002000cac018ac008ac008500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0xcac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac,
  0x8500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c0008c01504010ea010ca016aa0168a00007000060008c0004000020,
  0x8ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac,
  0xa500002000cac018ac008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac,
  0x600100001000000600060000000148c0008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac,
  0xe60800006004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000450088c0002000c8c0188c0088c0006500006016aa0088c0002000c8c0188c0088c0085000006001110000600111,
  0x6000ac00e6a0e608000060000100006000ac00e6a0e6080000600000004ac010ac000ac0000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a,
  0x4ac010ac000ac0000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac0067000000014ac000ac00001,
  0x14ac000ac0000100006000ac00e6a0e608000060000100006000ac00e6a0e60800006000400006500006016a4010aa0168a0108a00007000060004500006000450000600065000060025000000,
  0x14ac000ac00025000ac00045000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000450088c0002000c8c0188c0088c00060,
  0xb40007500006016aa010aa0a609000b60088c000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x10ca000060005100e6a00006010740007500006010aa00a6a000060107400075000060108a0000600071000060107400075000060108a00006000510002500006000060007500006010ea0e609000f6,
  0x4d0000450004500045000450004500045002d000045000450004500045000450004500045000d00000600060000600006000040000010144a0124a1442812428000060006500006010740007500006,
  0x10cc000cc00000004cc010cc000cc006d000000014cc000cc000010124a1242800006000cc000250144a1442800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x10aa008cc008940106c000750168a0108a00e6a00a6a0000600ccc008cc008d000000014cc000cc000010124a1242800006000cc000250144a1442800006000cc00000004cc010cc000cc00000004cc,
  0x60107400075000060108a00e6a00006008cc00006000c00000600ccc008cc0000600ad0008940106c000750170a000010000600ccc008cc010740007500006010ea008cc008940106c00075016aa,
  0x60007100006000ac0006c000060004000040000250144a0124a144281242800006000c0000c00000600ccc008cc00006000c00000600ccc008cc000060107400075000060108a00a6a00006008cc,
  0x10840142a0000700006010840142a0000700006010840142a00c0a0000700006010840142a00a0a000070000600090000060002500e6a0e608000060007100006010740007500a6a0a6080000600071,
  0x8cc0107400075010aa00890010840142a0000700006010840142a0000700006010840142a00c0a0000700006010840142a00a0a0000700006010840142a000070000600290010840142a0000700006,
  0x25000cc0000100006000cc0004000001000060000100006010840142a0000700006000010000600250000cc00025000cc004900002001ccc00ccc018cc008cc00001008cc0002001ccc00ccc018cc,
  0x60006000080000530000700006000cc00025000cc0000100006000cc0004000001000060000100006010840142a0000700006000010000600250000cc00025000cc00690000530000700006000cc,
  0xc8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00045000ac0006000060000600002500e6a0e60800006010740007500a6a0a6080000600060000600002500e6a0e608,
  0x48c0108c0008c00670000000148c0008c000450008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700006c000060004000020,
  0x18ac008ac0009400075016aa008ac010aa0002000cac018ac008ac00850000060008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c,
  0x6000250000600025000060002500006000250000600250008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500002000cac018ac008ac00025008ac0002000cac,
  0x88c0002000c8c0188c0088c00850000060006c000060010000060000000148c0008c0108400007000060008c00006000250008c000400002000cac018ac008ac0002000cac018ac008ac0004000025,
  0x4ac010ac000ac004700088c000250088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c0002500006016aa,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x14ac000ac010840000700006000ac0000600025000ac00040000250000600025000060002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x250088c0002000c8c0188c0088c0002500006016aa0088c0002000c8c0188c0088c00850000060006c00006001000010000006000400002000c8c0188c0088c0002000c8c0188c0088c0006000000,
  0x10ac000ac0000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a0e60800006004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c,
  0x4ac010ac000ac00000004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac0067000000014ac000ac00001000ac00e6a0e6080000600001000ac00e6a0e6080000600000004ac,
  0x188c0088c0006000000014ac000ac0000100006000ac00e6a0e6080000600001000ac00e6a0e608000060002500006000ac00000004ac010ac000ac0000600000004ac010ac000ac00e6a0e60800006,
  0x10ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000250088c0002000c8c,
  0x250000600025000060002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x10000100000060010000006000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac01504010ea010ca010aa0168a0000700006000ac0000600025000ac00040
]
private def s7 : State := State.mk 4 4464505318778969829276523058585338313265402 12256972435336410928080344634264541021122309 3249812181458517701619 12635148 43170213302 58902408630 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w7 : List Nat := [
  0x88c0085000006000510000600018000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c0063000006000510142a00006000180003100a2a0a20800006000310082a0820800006,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0047000006001110088c0002000c8c0188c0088c00a500002000c8c0188c0088c0124a12428000060002000c8c0188c,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000450124a1242800006000ac000650144a1442800006000ac,
  0x108a0142a0000700006010a40108a0122a0000700006010a40108a0000700006010a40108a00a0a0000700006010a40108a00007000060009000052000060025000006001110124a124280000600051,
  0x89000025000ec00000014ec000ec00000014ec004ec000ec010840000700006004ec000ec0069000025000ec00000014ec000ec00000014ec004ec000ec010840000700006004ec000ec00490010a4,
  0x6000900005200006010840142a000520000700006002500108a00006000710088c000060011100006001110144a1442800006001000002500006000ac0088c0006c00006000400008000025008ec,
  0xa0a000920000700006010840142a00c0a00a0a00092000070000600290010840142a00a0a000920000700006010840142a00a0a000920000700006010840142a00c0a00a0a00092000070000600002,
  0x14ec000ec00000014ec000ec00000014ec000ec010840142a0000700006000ec0069000000014ec000ec00000014ec000ec00000014ec000ec010840142a0000700006000ec00490010840142a,
  0x142a00c0a00092000070000600290010840142a000920000700006010840142a0122a000920000700006010840142a000920000700006010840142a00c0a00092000070000600090000520000600080,
  0x400008000000014ec000ec00025000ec00000014ec000ec00000014ec000ec0069000000014ec000ec00025000ec00000014ec000ec00000014ec000ec00490010840142a00092000070000601084,
  0x6000ac000650144a1442800006000ac001000004000025000520000600025000520000600025000520000600250000060088c00006001000006000060000600000100e6a00c6a0e6080c60800006,
  0x8c004700144a0124a144281242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060010000100000060006000000014ac000ac000450124a12428,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c,
  0x700006000900108a00006000710000600111000060011100025008ac0002000cac018ac008ac00a5000025008ac0002000cac018ac008ac00850000000048c0108c0008c000000148c0048c0108c,
  0x142a0000700006000530000700006010840142a00052000070000600290010840142a0000700006010840142a0122a0000700006010840142a0000700006010840142a0000700006010840142a00a0a,
  0x8cc00025008cc00025008cc0002000ccc018cc008cc00a900002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc00890010840142a0122a000070000600053000070000601084,
  0xc608000060008000000014cc000cc00000014cc000cc00025000cc00000014cc000cc000400005300006010840142a00052000070000600250000cc004900002000ccc018cc008cc0002000ccc018cc,
  0x400004000060000000148c0008c000000148c0008c000000148c0008c0004000100001000000600100000060010000100000060002500006008ac000060006000060000600000100e6a00c6a0e608,
  0x20000200002000018000180003100c2a0c208000060002000040
]
private def s8 : State := State.mk 4 4464505318778969829285967790988127650468090 12256972435336410928080346940670500188434181 3249812181458517701619 12635148 43170213302 58902408630 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w8 : List Nat := [
  0x14ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0047000006016aa0088c0085000006000510142a00e2a00c2a0e2080c20800006,
  0x700006016a4010ab0168a0000700006016a4010ab0168a0000700006001700170a00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x10cc00000004cc010cc00570016a4010ab0168a00c0a0000700006016a4010ab0168a0000700006016a4010ab0168a000070000600370016a4010ab0168a0142a0000700006016a4010ab0168a00c0a,
  0x14ac000ac00025000ac00025000ac001600014000cd5000ac0106c000750168a00ccc00140000ac0106c000750168a00ccc0097000025010cc00000004cc010cc00000004cc010cc0077000025,
  0x10cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000060025000006000510088c00a500002000c8c0188c0088c0002000c8c0188c0088c00060,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000250124a124280005200006000cc000250144a1442800006000cc00000004cc,
  0x6000cc000a0000a00002500006000250000600025000060002500006000b10144a14428000060002500006000060124a1242800052000060005100000004cc010cc000cc00000014cc004cc010cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000060006000000014cc000cc000250124a124280005200006000cc000250144a14428,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc000a0000a00002500006000250000600025000060002500006000b1000cc00000,
  0x14cc000cc00025000cc000a0000a00002500006000250000600025000060002500006000b1000cc016a4010aa0168a00112000070000600000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0xcc000a0000a0000250000600025000060002500006000b1000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000520000600051000060006000000,
  0x60002500006000b1000cc00025000060000600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025,
  0x10cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700144a1442800052000060006000000014cc000cc00025000cc000a0000a0000250000600025,
  0x10cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc00025000cc00000004cc,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700144a0124a144281242800006000400006000000014cc000cc00000014cc000cc00025000cc00025000060000600000004cc,
  0xac0002500000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac004700000600111000060011100006001110088c0002000c8c0188c0088c000400006000000014ac000ac00000014ac000ac00000014ac,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac,
  0x6004ec000ec00000014ec004ec000ec004d0000250000600025000060002500006000250000600025000060004500006000d000006002500000600051000060011100000004ac010ac000ac00000,
  0x14ec000ec00025000ec00025000ec010c4010aa0168a0108a0000700006004ec000ec00000014ec004ec000ec006d000000014ec000ec00025000ec00025000ec010c4010aa0168a0108a00007,
  0x2500006010aa00a6a0a60800006008ec0000600ad00000600074010aa0108a00006008ec0170a000c00000600cec008ec000c00000600cec008ec0107400075000060168a0108a008ec0108a008d0,
  0x25000250002500045002d0000250002500025000250002500045000d000052000060005100006000c0000c00000600cec008ec00006000c00000600cec008ec00006000c00000600cec008ec00006,
  0xec00025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec006d000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec004d0,
  0x8ec00006000c00000600cec008ec000060000100006010aa00a6a0a60800006008ec0000600ad000074010aa0108a00006008ec0170a0107400075000060168a0108a008ec0108a008d000000014ec,
  0x7100100000ac0106c00075016aa010aa0a609000b6000b400075000060108a1684808609000960000600040000250144a144280005200006000c0000c00000600cec008ec00006000c00000600cec,
  0x60010740007500006010ca00006000250144a1442800006000250124a12428000060006000060010740007500006010ca0000600071000060005100a6a000060107400075000060108a0086a00006,
  0x1000006000000014ac000ac00025000ac00025000ac0004000025000060002500006000250000600025000060025000006000ac0006c0000600040000250144a0124a1442812428000060006000060,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470000060006c00006,
  0x10ea010ca016aa0168a0108a0000700006000ac0000600025000ac000400002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0xac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470000060006c00006001000006000000014ac000ac01504,
  0x6000ac0000600025000ac000400002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x860800006000710124a124280000600051000060005100006000400002000c8c0188c0088c0002000c8c0188c0088c0010000100000060006000000014ac000ac01504010ea010ca010aa0168a00007,
  0x2000c8c0188c0088c000400002000cac018ac008ac00052000060005300006000530000600a500002500052000060002500052000060025000006016aa0088c0002001c8c0088c00850001110086a,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002001c8c0088c00a50,
  0x48c0108c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00001000ac00000014ac000ac00000014ac004ac010ac000ac00000,
  0x170a016aa008ac0002001cac008ac00850000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000000148c0008c000000148c,
  0x2500290000250002500025000060002500090000520000600025010aa000520000600250000060011100025008ac0002001cac008ac00a500002000cac018ac008ac00140008b50008c0106c00075,
  0x600a9000000014ec000ec00000014ec004ec000ec000250108a004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec004ec000ec000250108a004ec000ec004900002500025,
  0x148c0008c000250008c000000148c0008c000400002000cac018ac008ac001000107400075000060008c0006c0000600040000800002000cec018ec000060002000cec018ec0000600025018ec,
  0xac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000004ac010ac00470000060168a0088c008500007100006000710000600100001000000600025000060006c0000600060,
  0x88c00a500002000c8c0188c0088c0006000000014ac000ac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0067000000014ac,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000004ac010ac000ac00470,
  0x108c0008c00670000000148c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00001000ac0000600000014ac000ac0000600000,
  0x1000060000100006000d000006001110005200006000010000600006008cc000520000600a50002500002001cac00cac018ac008ac00001008ac00850000000048c0108c0008c000000148c0048c,
  0xec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004d000001000010000100006000010000100006002d0000010000100001000010000600001,
  0x8ec0000100006008ec00006008d000000014ec000ec00001000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec006d000000014ec000ec00001,
  0x1cec00cec018ec008ec0008c0006c010aa000060000100006008ec0008c0006c010aa000060000100006008ec0008c0006c010aa0000600ad00000100006008ec0170a016aa0002001cec00cec018ec,
  0x8cc000520000600100001000000600001000060008c0006c010aa00006000c00002001cec00cec018ec008ec0008c0006c010aa000060002001cec00cec018ec008ec0008c0006c010aa0000600020,
  0x148c0048c0108c0008c000000048c0108c0008c00470000060006000060000000148c0008c0004000140000060008c0106c000750172a0170a016aa0168a0000700006000400002001ccc00ccc018cc,
  0x710144a1442800006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00000,
  0x520000600001008ac00052000060002001cac008ac000520000600a500002500052000060002500052000060002500052000060025000006016aa0088c0002001c8c0088c008500086a0860800006,
  0x4ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002001c8c0088c00a50000400002000cac018ac008ac,
  0x14ac000ac00025000ac000400000100006000060005200006016a4010aa0168a0142a0011200052000070000600025000060025000000014ac004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0006000000014ac000ac00000,
  0x108a004ec000ec0049000025000250029000025000060002500025000060002500090000520000600025010aa0005200006002500000600111000060011100000014ac004ac010ac000ac00000004ac,
  0x2000cec018ec0000600025018ec0000600a9000000014ec000ec00000014ec004ec000ec000250108a004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec004ec000ec00025,
  0xc8c0188c0088c0006000000014ac000ac00000014ac000ac00025000ac001000010000006000250000600006001000107400075000060004000025010aa0005200006000800002000cec018ec00006,
  0x4ac010ac000ac0067000000014ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac00470000060168a0088c00850000710000600071000060004000020,
  0x600000004ac010ac000ac00000004ac010ac000ac004700088c00a500006000000014ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac00000014ac,
  0x14ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac0000600001000ac,
  0x1110000600111000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000,
  0x4ac010ac000ac00000004ac010ac000ac004d00000100006000010000600001000060000100006002d000001000060000100006000010000600001000060000100006000d0010ca000060011100006,
  0x1008ac0108a008d000000014ac000ac00000014ac000ac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac006d000000014ac000ac00000014ac000ac00001000ac00000014ac,
  0x10000006001000004000001000010085000001000010000600001000010025000006000060000600100000c00000100006008ac0170a0002001cac00cac018ac008ac0002001cac00cac018ac008ac,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c00470000060006000060000000148c0008c00100,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700144a0124a144281242800006000600006000060000600006000060000000148c0008c000000148c0048c,
  0x750170a0168a008ac00850000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c,
  0x400004000025000520000600100001000000600100000060107400075010aa000060002500006001110005200006002500002000cac018ac008ac00025008ac00a500002000cac018ac008ac00094,
  0x40000400004000060000000148c0008c000000148c0008c000000148c0008c
]
private def s9 : State := State.mk 4 4464505319428006936593376511588700403028218 12256972435336410966775417901304373070245637 3249812181458517701619 12635148 43170213302 58902408630 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w9 : List Nat := [
  0x20
]
private def s10 : State := State.mk 4 4464507977234961399108268865636508924662010 12256972435985448074092271354870685113495301 3249812181458517701619 12635148 43170213302 58902408630 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w10 : List Nat := [
  0x20
]
private def s11 : State := State.mk 4 4464505318778969829276523058022388359778554 12256980410703910268600496471081354327535365 3309762973798166901747 12635148 48471813558 58902408630 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w11 : List Nat := [
  0x600151016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0085000e2a0e208000060003100c2a0c208000060003100a2a0a20800006000310082a082080000600031,
  0xc8c0188c0088c0002000c8c0188c0088c00a50001400014000006017440172a0152a0170a0150a014ea014ca016aa0168a000060000005c0c0172a0170a016aa000060242c0168a000060168a0148a,
  0x6017440172a0152a0170a0150a014ea014ca016aa0168a000060000005c0c0172a0170a016aa000060242c0168a000060168a0148a0000600151016aa0168a00007000060088c000250088c00020,
  0x25000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c008500015100006000400014000140,
  0x2001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0xac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a50,
  0x7100006000510088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x12ab0168a0128b00a0a0000700006004d4008950088c04c2c0174b0172a012ea012ca0168a0148b0128a0146a00a0a00132000070000600025000250002500025000b00000600025000060088c00006,
  0x6004ac000ac0000100006004ac000ac00000014ac004ac000ac006b000025000060088c0000600025000ac0000100006004ac000ac0000100006004ac000ac00000014ac004ac000ac004b001724,
  0x2001cac008ac0000100006008ac0002000cac018ac008ac0002000cac018ac008ac008b0017240152b016aa012ab0168a0128b0000700006012840000700006000ac0088c0000600025000ac00001,
  0x8ac0088c00052000060000100006008ac00052000060002000cac018ac008ac0088c00052000060002000cac018ac008ac0088c000520000600ab0000a0000a0000a0000a0000a0000a000006002b0,
  0x2000c8c0188c0088c0002000c8c0188c0088c0085000006000400002001c8c0088c0004000040000250104a104280000600060000600002500e6a0e60800006000a000053000060002000cac018ac,
  0x2000cac018ac008ac000060002000cac018ac008ac000060002000cac018ac008ac0000600a5000025000060002500006000250000600025000060002500006002500088c0002000c8c0188c0088c,
  0x60242c0168a00006016aa0168a0148a00007000060088c0004000001000060242c0168a00006016aa0168a0148a0000700006008ac000060000100006008ac000060002000cac018ac008ac00006,
  0x88c0004000025000060002500006000250000600025000060002500006002500088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500000005c0c0172a0170a016aa,
  0x14000140000060014000006001400000600025000060006c00006000400000005c0c0172a0170a016aa000060242c0168a00006016aa0168a0148a00007000060088c000250088c0002000c8c0188c,
  0x12428000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00850000060005100006,
  0x400168400e6a0e6080000700006008cc0000600053000060002000ccc018cc008cc000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a,
  0x124a12428000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0x6000400168400e6a0e6080000700006008cc0000600053000060002000ccc018cc008cc000060005300006000530000600a500002500052000060002500006000250124a12428000520000600025,
  0x88c0002000c8c0188c0088c00a5000001000060088c0006c0152a0150a014ea014ca014aa0000600006016aa0168a00007000060088c0006000000014ac000ac001400000600006016aa0168a00007,
  0x2500006000250124a124280005200006000250124a12428000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470,
  0x250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00040000250005200006,
  0x88c0002000c8c0188c0088c0006000000014ac000ac001400000600006016aa0168a0000700006000400002500052000060002500006000250124a124280005200006000250124a124280005200006,
  0x168a00007000060088c0002000c8c0188c0088c008500104a1042800006000510000600051000060004000001000060088c0006c0152a0150a014ea014ca014aa0000600006016aa0168a0000700006,
  0x2000c8c0188c0088c00a500006000060008940106c000750170a00e6a00c6a0e6080c6080000600001000060088c0006c0152a0150a014ea014ca014aa00006000060168a00006000710170a016aa,
  0x106c000750170a00e6a00c6a0e6080c6080000600001000060088c0006c0152a0150a014ea014ca014aa00006000060168a00006000710170a016aa0168a00007000060088c0002000c8c0188c0088c,
  0x108c0008c00670000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a0104a12428104280000600040000600006000894,
  0x14ca014aa00006000060168a00006000710172a0170a016aa0168a0000700006000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x3100e2a0e208000060003100c2a0c208000060004000060000000148c0008c000600006001704014ea014ca016aa014aa0168a0148a00e6a00c6a0e6080c6080000600001000060152a0150a014ea,
  0x4ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0047000006016aa0088c00850018540152a0150a014ea014ca014aa0000600006016aa0168a000070000600156000060005100006,
  0x70000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000,
  0x4ac010ac000ac004700088c00a5000001000060088c0006c0152a0150a014ea014ca014aa0000600006016aa0168a00007000060088c0002000c8c0188c0088c0006000000014ac000ac0168400a8b,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x250000600025000060002500006002500088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a000070000600025000ac00025000ac00000004ac010ac000ac,
  0x7000060088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051000060004000001000060006c0152a0150a014ea014ca014aa0000600006016aa0168a00007000060088c00040,
  0x6c0282c05c0c0152a0150a014ea014ca0168a0000602c2c016aa000060088c016aa014aa000060000005c0c0172a0170a016aa000060242c0168a000060168a0148a0000600151016aa0168a,
  0x2500088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000140001400000600140000060014000006017440172a0152a0170a0150a014ea014ca016aa0168a00006,
  0x16aa014aa000060000005c0c0172a0170a016aa000060242c0168a000060168a0148a0000600151016aa0168a00007000060088c00040000250005200006000250104a1042800052000060002500006,
  0x8500124a0104a10428000060004000140001400000600140000060014000006017440172a0152a0170a0150a014ea014ca016aa0168a0000600001000060006c0152a0150a014ea014ca0000600006,
  0x168a0124a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00a5001074000750172a0170a016aa0168a0124a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x8c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700104a104280000600051000060005100006000400004001074000750172a0170a016aa,
  0x16aa0168a0000700006000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00025,
  0x14ea014ca016aa0168a0000600120000060008c0106c00075016aa014aa0000600120000060008c0106c000750168a0148a000060015100a6a00006001200008c0106c000750168a00006000710170a,
  0x16aa0168a1724812649001320000700006001360124a0000600060000000148c0008c0006000060001200008c0106c000750170a000060014000140000060014000006017440172a0152a0170a0150a,
  0x14ca016aa0168a00006000250088c014aa00006008940106c000750168a0148a00006001510172a016aa0168a00007000060088c0002500006016aa0088c0002000c8c0188c0088c00850017240152b,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500014000140000060014000006017440172a0152a0170a0150a014ea,
  0x600000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025,
  0x170a00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700172a016aa0168a00007000060088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007,
  0x14ac000ac01074000750170a00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac0107400075,
  0x172a0152a0170a0150a014ea014ca016aa0168a00152000060004000025000520000600025000520000600025000520000600250014aa00006008940106c000750168a0148a00006001510000600000,
  0x7000060088c0002000c8c0188c0088c00025000060172a016aa0088c0002000c8c0188c0088c008500124a0104a1042800006000400006000000014ac000ac001400014000006001400000601744,
  0x4000040000400004001074000750172a0170a016aa0168a0124a00007000060088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a5001074000750172a0170a016aa0168a0124a,
  0x14ea014ca014aa0148a00006000060170a0150b016aa0168a0000700006001560008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006,
  0x6c0152a0150a014ea014ca014aa0000600071000060170a016aa0168a0000700006008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac00850018540152a,
  0x600025000250002500025000250002500e6a0e60800006000900000600051008ac0002000cac018ac008ac00a50000600006000060008b40106c0007500e6a00a6a0e608000060000100006008ac,
  0x2500006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc0049000025000250000600006000520002500025000250002500e6a0e6080000600290016a40168a0080a00007,
  0x8cc0006000ccc008cc0002500e6a0e6080000600ccc0000100006008cc0006000ccc008cc00a900002500e6a0e60800006008cc0000100006008cc0006000ccc008cc0002500006016aa008cc00890,
  0x2500e6a0e608000060000600000004cc010cc000cc0000600000004cc010cc000cc0000600000004cc010cc0000600000014cc004cc010cc000cc00e6a0e60800006006900002500e6a0e60800006,
  0x700006008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac0004000040000250124a124280000600080016a40168a00007000060000100006000cc00006,
  0x108c0008c00670000000148c0008c00040000600006000060008b40106c0007500e6a00a6a0e608000060000100006008ac0006c0152a0150a014ea014ca014aa0000600071000060170a016aa0168a,
  0x8ac0002500006016aa008ac0002000cac018ac008ac0085000006001110008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x8ac00045008ac0002000cac018ac008ac00a50008b4000750006c0152a0150a014ea014ca014aa00e6a00a6a0e6080000600006016aa0168a0108a0000700006008ac00025008ac0002000cac018ac,
  0x8b4000750006c0152a0150a014ea014ca014aa00e6a00a6a0e6080000600006016aa0168a0108a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac,
  0x8ac0002000cac018ac008ac00a5000065000060170a016aa010aa0168a0000700006008ac00025008ac0002000cac018ac008ac0002500006016aa008ac0002000cac018ac008ac008500000600040,
  0x600025008ac0000600025000060002500006000b1000060000100006000060124a1242800052000060000100006000060124a1242800052000060000100006000060124a12428000520000600250,
  0x4000065000060170a016aa010aa0168a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac000400002500006000060005200006000a000025,
  0x14aa000060000005c0c0172a0170a016aa000060242c0168a000060168a0148a0000600151016aa0168a000070000600100001000000601504010ea010ca016aa0168a00007000060008c0006c00006,
  0xe60800006000000008c0006c0282c05c0c0152a0150a014ea014ca0168a0000602c2c016aa00006016aa00a6a0000600001000060008c0006c0152a0150a014ea014ca00006000060168a0000600071,
  0x172a0152a0170a0150a014ea014ca016aa0168a000060006000060001400014000006017440172a0152a0170a0150a014ea016aa0168a0000600025000060342c0302c00006014ca000060015100e6a,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000060005100e2a00c2a0e2080c208000060002000060000000148c0008c001400014000006001400000601744,
  0x2500052000060002500006000250124a12428000520000600250008ac00a50008b40106c000750170a016aa0168a0000700006008ac0002000cac018ac008ac0002500006016aa008ac008500008c,
  0x148c0048c0108c0008c00670000000148c0008c00040008b40106c000750170a016aa0168a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac00040,
  0x8b40106c000750170a016aa0168a0000700006008ac0002000cac018ac008ac0002500006016aa008ac008500008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x170a016aa0168a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac0002000cac018ac008ac000400002500052000060002500006000250124a12428000520000600250008ac00a50,
  0x14aa000060000005c0c0172a0170a016aa000060242c0168a00006008ac0168a0148a0000600151000060002000cac018ac008ac000a0008ac00850016aa0168a000070000600040008b40106c00075,
  0x6001400014000006017440172a0152a0170a0150a014ea016aa0168a00152000060000100006000060342c0302c00006014ca000060015100006001530000602c2c0174b016aa0000600051008ac,
  0xcac018ac008ac0002000cac018ac008ac000a0008ac00a50001400014000006017440172a0152a0170a0150a014ea014ca016aa0168a001520000601074000750172a0170a0124a0104a1242810428,
  0x15200006000740006c0302c0172a0152a0170a0150a014ea014aa0015200006000d0000060168a0148a000060015100006000510000600153000060168a0086a000060007100006000510000600020,
  0x6002d00015300006000740006c0302c0172a0152a0170a014ea014aa0015200006000740006c0302c0172a0152a0170a0150a014aa0015200006000740006c0302c0172a0152a0170a0150a014ea,
  0x740006c0300c0172a0152a0170a0150a014ea014aa0015200006000740006c0300c0172a0152a0170a0150a014ea014aa0015200006000740006c0300c0172a0152a0170a0150a014ea014aa00152,
  0x8b40008c0106c000750170a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004d00015300006000740006c0300c0172a0152a0150a014ea014aa0015200006,
  0x80008cc0242c0168a00006008d000000014cc000cc008b40008c0106c000750170a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006d000000014cc000cc,
  0x152a0170a0150a014ea014aa0015200006000740006c0172a0152a0170a0150a014ea014aa001520000600ad00007405c0c0172a0170a016aa0168a000060002001ccc00ccc018cc008cc000a0008cc,
  0x60014000006014c4016aa0168a0015200006000c0000740006c0172a0152a0170a0150a014ea014aa0015200006000740006c0172a0152a0170a0150a014ea014aa0015200006000740006c0172a,
  0x6000300023000000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00630000060025000006000510000600060008b40008c0106c000750170a0104a10428000060014000140,
  0x5200006000200000005c0c0172a0170a016aa0168a00006000200003300006000330000600033000060003000020000010000605ccc058cc0172a0170a016aa0168a0003200006000330000600033,
  0x153000060000100006030cc000060000100006030cc000060000100006030cc000060000100006030cc000060000100006030cc00006000d000006000710000600153000060168a0086a0000600071,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004d00015300006000000340c0300c00006000000340c0300c00006000000340c0300c00006000000340c0300c00006002d0,
  0xec00000004ec010ec000ec00000014ec004ec010ec000ec006d000000014ec000ec008b40008c0106c000750172a000ec0172a008b40008c0106c000750170a0150b00006000ec0000600000014ec,
  0x168a000060002000cec018ec008ec00080008ec008d000000014ec000ec008b40008c0106c000750172a000ec0172a008b40008c0106c000750170a0150b00006000ec0000600000014ec004ec010ec,
  0x60006000060000c00002000cec018ec008ec000060002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec0000600080008ec0000600ad00007405c0c0172a0170a016aa,
  0x15300006000000340c0300c00006000000340c0300c00006002d000153000060000100006030cc000060016000006030cc0000600153000060000100006030cc000060000100006030cc00006000d0,
  0xec0172a008b40008c0106c000750170a0150b00006000ec0000600000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004d00015300006000000340c0300c00006,
  0x8b40008c0106c000750170a0150b00006000ec0000600000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec006d000000014ec000ec008b40008c0106c000750172a,
  0xa0008ec0000600080008ec0000600ad00007405c0c0172a0170a016aa0168a000060002001cec00cec018ec008ec00080008ec008d000000014ec000ec008b40008c0106c000750172a000ec0172a,
  0x106c000750168a0086a00006000710170a0104a1042800006000400006000060000c00002001cec00cec018ec008ec000060002001cec00cec018ec008ec000060002001cec00cec018ec008ec00006,
  0x14000006017440172a0152a0170a0150a014ea014ca016aa0168a0015200006008b40008c0106c00075016aa014aa00006008b40008c0106c000750168a0148a000060015100a6a00006008b40008c,
  0x5100006000510000600060000000148c0008c0004001074000750172a0170a0124a0104a124281042800006000600006000060008b40008c0106c000750170a000060014000140000060014000006,
  0x250088c014aa00006008940106c000750168a0148a00006001510170a016aa0168a00007000060088c0002500006016aa0088c0002001c8c0088c008500086a0860800006000710104a1042800006,
  0x14ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002001c8c0088c00a500014000140000060014000006017440172a0152a0170a0150a014ea014ca016aa0168a00006,
  0x14ac000ac016a40168a000070000600001000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac00000,
  0x67000000014ac000ac01074000750172a00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700170a016aa0168a00007000060088c0002000c8c0188c0088c0006000000,
  0x600250014aa00006008940106c000750168a0148a00006001510000601074000750172a00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x85000006000400006000000014ac000ac0014000140000060014000006017440172a0152a0170a0150a014ea014ca016aa0168a0015200006000400002500052000060002500052000060002500052,
  0x88c00a50008940106c000750170a016aa0168a00007000060088c000400000100006008ac00052000060005300006000530000600a5000025000520000600025000520000600250000060168a0088c,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac0000600000014ac000ac0000600000014ac004ac010ac000ac0000600000004ac010ac000ac00000004ac010ac000ac00470,
  0x88c0002000c8c0188c0088c0006000000014ac000ac01684000070000600001000ac0000600000014ac000ac0000600000014ac004ac010ac000ac0000600000004ac010ac000ac00000004ac010ac,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a0104a12428104280000600060000600006000040008940106c000750170a016aa0168a0000700006,
  0x170a016aa0168a0000700006000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c,
  0x200004000060000000148c0008c01074000750172a
]
private def s12 : State := State.mk 4 4464505318778969829276523058022388359778554 12256975093791927128937004855853096026287877 3254422741577038246899 12635148 43103104438 58902408630 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w12 : List Nat := [
  0x180006c
]
private def s13 : State := State.mk 4 4464505318778969829276523058022388359778554 12256972435335935559105259048238975461404421 3249811055558610858995 12635148 43103104438 58902408630 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w13 : List Nat := [
  0x146c0006c
]
private def s14 : State := State.mk 4 4464505318778969829276523058022388359778554 12256972435335935559105259048238975461404421 3249811055558610858995 12635148 43103104438 58902408630 2363489084444036304931 292733975779083036 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w14 : List Nat := [
  0x20
]
private def s15 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766261344255160284223550789824261 3286128082953994974195 12635148 44042632630 50312469942 2363489084444037353763 292733975779082268 5445847098730800331286897526106027494404 83441912337585486388456585334620928 9663677003 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 3, 2)]
private def w15 : List Nat := [
  0x146c0046c0106c0006c
]
private def s16 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766261344255162590066560003649285 3286128082953994974195 12635148 44042632630 50312469942 2363489084448331272483 292733975779082268 5445847098730800331289203368977802333188 83441912337585486388456585334620928 9663709259 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 5, 2)]
private def w16 : List Nat := [
  0x46c0106c0006c
]
private def s17 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766261344264605017189290080513797 3286128082953994974195 12635148 44042632630 50312469942 2363489084718914212131 292733975779082268 5445847098730800340731630491707879197700 83441912337585486388456585334620928 9663938635 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 6, 2)]
private def w17 : List Nat := [
  0x46c0106c0006c
]
set_option maxHeartbeats 0 in
private lemma start0 : (subLeaves4.drop 4).take 10 = [s7, s8, s9, s10, s12, s13, s14, s15, s16, s17] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates ((subLeaves4.drop 4).take 10) certs = true := by
  have h0 : chkP s0 2748 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 3891 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2511 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 3190 w3 [s2] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_cons.mpr ⟨r2, List.forall_mem_nil _⟩)
  have h4 : chkP s4 2922 w4 [s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩)
  have h5 : chkP s5 3893 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 2718 w6 [s5] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩)
  have h7 : chkP s7 587 w7 [s0, s1, s4, s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩⟩⟩⟩)
  have h8 : chkP s8 2189 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 1 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 1 w10 [] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_nil _)
  have h11 : chkP s11 3529 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  have h12 : chkP s12 2 w12 [s11] = true := by decide +kernel
  have r12 : CanRefute s12 := chkP_sound h12 (List.forall_mem_cons.mpr ⟨r11, List.forall_mem_nil _⟩)
  have h13 : chkP s13 3 w13 [] = true := by decide +kernel
  have r13 : CanRefute s13 := chkP_sound h13 (List.forall_mem_nil _)
  have h14 : chkP s14 1 w14 [] = true := by decide +kernel
  have r14 : CanRefute s14 := chkP_sound h14 (List.forall_mem_nil _)
  have h15 : chkP s15 5 w15 [] = true := by decide +kernel
  have r15 : CanRefute s15 := chkP_sound h15 (List.forall_mem_nil _)
  have h16 : chkP s16 4 w16 [] = true := by decide +kernel
  have r16 : CanRefute s16 := chkP_sound h16 (List.forall_mem_nil _)
  have h17 : chkP s17 4 w17 [] = true := by decide +kernel
  have r17 : CanRefute s17 := chkP_sound h17 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r14, List.forall_mem_cons.mpr ⟨r15, List.forall_mem_cons.mpr ⟨r16, List.forall_mem_cons.mpr ⟨r17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  out0
