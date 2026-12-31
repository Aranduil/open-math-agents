import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkOrbits mkBase orbits4Lo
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

private lemma exists_orbits (m : Nat) : ∀ l : List (Nat × Nat), (∀ s ∈ l.map (fun o => mkBase m o.1 o.2), CanRefute s) →
    ∃ certs : List PackedStream, checkOrbits m l certs = true
  | [], _ => ⟨[], rfl⟩
  | o :: l, h => by
    obtain ⟨ps, hp⟩ := exists_stream (h (mkBase m o.1 o.2) (by simp))
    obtain ⟨cs, hc⟩ := exists_orbits m l fun t ht => h t (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ht)
    refine ⟨ps :: cs, ?_⟩
    unfold checkOrbits at hc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hp, hc.1, hc.2]

private def s0 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 12647439 4129776 3510 58902408630 0 0 0 0 0 0 []
private def w0 : List Nat := [
  0x5200012000060000001c4c00c4c0184c0084c0001200006004100182c0082c0000001c2c00c2c0182c0082c002100180c0080c0000001c0c00c0c0180c0080c0001000e0a00c0a00a0a0080a00006,
  0x60186c0086c0002001c6c00c6c0186c0086c000500000600071000060007100006000710000600c2a0c20800006000310000600a2a0a2080000600031000060082a0820800006000310184c0084c,
  0x88c002500004000040001000000600100000060002001cac00cac018ac008ac0088c0084c0082c0080c0000600250000010162a000060188c0088c0002001c8c00c8c0188c0088c00450000010162a,
  0x60166a00e6a0e60800006000400004000040001000000600100000060002001cac00cac018ac008ac0088c0084c0082c0080c0000600450000010162a000060188c0088c0002001c8c00c8c0188c,
  0x200002000020000600006000060000600006000025
]
private def s1 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 12909583 3867632 3510 58902408630 0 0 0 0 0 0 []
private def w1 : List Nat := [
  0x310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006004100182c0082c0000001c2c00c2c0182c0082c002100080c0000000c0c0080c0001000e0a00c0a00a0a0080a00006,
  0x6000400002500025000c00086c000800086c000500000600e2a0e2080000600031000060007100006000710000600c2a0c20800006000310000600a2a0a2080000600031000060082a0820800006,
  0x10088c000520002001c8c00c8c0188c0088c0005200250000010086c000800086c0005000006001000106a000060002500e6a0e608000060007100006000710162a000060010000c0c0104b0102a,
  0x600006000060001000166a0106a00e6a0e6080000600060001000106a000060002500e6a0e60800006000400004000025000010088c0002001c8c00c8c0188c0088c0025000040000250002500052,
  0x6100182c0082c0000001c2c00c2c0182c0082c004100180c0080c0000001c0c00c0c0180c0080c00210000000000000020000200002000020000200010000c0c0104b0162a0102a000060006000060,
  0x71000060007100006000710000600c2a0c20800006000310000600a2a0a2080000600031000060082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006,
  0xcac018ac008ac0088c0084c0082c0080c0000600450000010162a000060188c0088c0002001c8c00c8c0188c0088c00650000010162a000060186c0086c0002001c6c00c6c0186c0086c0025000006,
  0x100000060002001cac00cac018ac008ac0088c0084c0082c0080c0000600650000010162a000060188c0088c0002001c8c00c8c0188c0088c004500004000040001000000600100000060002001cac,
  0x2000020000200006000060000600006000060000250166a00e6a0e608000060004000040000400010000006
]
private def s2 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 4142064 12635151 3510 58902408630 0 0 0 0 0 0 []
private def w2 : List Nat := [
  0x44c0104c0004c00006000000144c0044c0104c0004c00006004300002c000a00002c000200002c002300082a0820800006000310000c000800000c000200000c0003000e0a00c0a00a0a0080a00006,
  0x60086c002650002c000060086c000250162a00e2a00c2a0e2080c208000b20007200032000060186c0086c000060002000c6c0186c0086c0000001c6c00c6c0186c0086c008500004c0000600000,
  0x32000060186c0086c00060000250008c002650000c00006000450104b000a00008c000800008c00270000250008c002650002c00006000450124b000a00008c000800008c000700086c002650000c,
  0x44c0104c0004c00006000000144c0044c0104c0004c00006006300002c000000042c0102c0002c000000142c0042c0102c0002c0043000020000400000100e2a00c2a00a2a0e2080c2080a20800072,
  0x162a000f20007200032000060186c0086c000060002000c6c0186c0086c0000001c6c00c6c0186c0086c0085000131000060005100c2a0c208000060003100a2a0a20800006000310004c0000600000,
  0xe00048c0008c000a00048c0008c000800048c0008c00270000010008c0014500006000e00048c0008c000a00048c0008c000800048c0008c000700086c0002001c6c0086c00145000060086c00025,
  0x2000020000200002000020000200004000040000400012000120001200012000006001450000600145000060004000001000060186c0086c00060000010008c001450000c00006000250104b
]
private def s3 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 2064888 14712327 3510 58902408630 0 0 0 0 0 0 []
private def w3 : List Nat := [
  0x31000060082a0820800006000310002c001000002c000000042c0102c0002c000000142c0042c0102c0002c000300180c0080c0000001c0c00c0c0180c0080c0061000e0a00c0a00a0a0080a00006,
  0xc4c0184c0084c0000001c4c00c4c0184c0084c00850000250084c001200084c0002000c4c0184c0084c006500000600e2a0e20800006000310000600c2a0c20800006000310000600a2a0a20800006,
  0x60000250006c001000010000265000060011100006000600006c000000046c0106c0006c000000146c0046c0106c0006c00270000250006c000600006c000000046c0106c0006c000700000600020,
  0x6c001000006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000700084c0002000c4c0184c0084c0065000006000510142a0000600040000250084c001200084c,
  0x48c0108c000000048c0108c0008c0009000006001000006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00270000010006c00025,
  0x48c0108c0008c000000148c0048c0108c0008c0166a0000600490000250008c000250008c000450008c000000048c0108c000000048c0108c0008c00290000250008c000250008c000450008c00000,
  0x84c00850000250084c0002000c4c0184c0084c001200084c00060000010006c000250006c00080000250008c000250008c00025000060008c0080c010ea000060008c000000048c0108c0008c00000,
  0x106c0006c00270000010006c000250006c001000006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000700084c0002000c4c0184c0084c0000001c4c00c4c0184c,
  0x8c000250008c000450008c000000048c0108c000000048c0108c0008c0009000006001000006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c,
  0x8c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0166a0000600490000250008c000250008c000450008c000000048c0108c000000048c0108c0008c0029000025,
  0x146c0046c0106c0006c000000146c0046c0106c0006c00070000060011100006000510000600060000010006c000250006c00080000250008c000250008c00001000060008c0084c0080c00006,
  0x106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00270000250006c000450006c000600006c000000046c0106c0006c000000046c0106c0006c,
  0x148c0048c0108c0008c00290000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0009000006000600006c000000046c0106c0006c000000046c,
  0x6001000010000100001000000600025000060084c0080c0170a010ea0000600060000250006c000450006c00080000250008c000250008c000000048c0108c0008c000000048c0108c0008c00000,
  0x146c0046c0106c0006c00270000000146c0006c000000146c0006c000600006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00070000060164a0144a14428,
  0x184c0084c001200084c000400004000060000000146c0006c000000146c0006c0002500006000600006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00000,
  0x400004000040001200084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c00850001200084c0002000c4c0184c0084c00650000060164a0144a144280000600040000250084c0002000c4c,
  0x1000006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000700084c0002000c4c0184c0084c0065000006000510162a0142a0000600040,
  0x48c0108c0008c0009000006001000006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00270000250006c,
  0xe6a0e6080000600490000250008c000450008c000000048c0108c0008c000000048c0108c000000048c0108c0008c00290000250008c000450008c000000048c0108c0008c000000048c0108c00000,
  0x84c00060000250006c00080000250008c00025010ea000060008c0080c010ca000060008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000700084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c008500002000c4c0184c0084c00120,
  0x6001000006c000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00270000250006c001000006c000000046c,
  0x250008c000450008c000000048c0108c0008c000000048c0108c000000048c0108c0008c00290000250008c000450008c000000048c0108c0008c000000048c0108c000000048c0108c0008c00090,
  0x6c00080000250008c00001000060008c0084c0080c000060008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00e6a0e6080000600490,
  0x146c0046c0106c0006c00270000450006c000600006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0007000006001110000600051000060006000025,
  0x108c0008c00290000250008c000000048c0108c0008c000000148c0048c0108c0008c0009000006000600006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c,
  0x46c0106c0006c000000146c0046c0106c0006c0007000006001000010000025000060084c0080c010ea010ca0000600060000450006c00080000250008c000000048c0108c0008c000000148c0048c,
  0x46c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0027000025000060164a16428000060006c000600006c000000046c0106c0006c000000146c0046c0106c0006c00000,
  0x48c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0049000006000600006c000000046c0106c0006c000000146c0046c0106c0006c00000,
  0xe6080c6080000600085000060008000071000800000600c8c0088c00133000060088c000450088c000450088c000800000600c8c0088c00a9000025000060164a16428000060008c00113000060008c,
  0x164a0144a1642814428000060002000c4c0184c0084c0065000006000400002000c4c0184c0084c001200084c000400006000025000060164a16428000060006c0006000060000250000600e6a00c6a,
  0x144280000600025000060084c0164a0144a1642814428000060002000c4c0184c0084c0000001c4c00c4c0184c0084c008500002000c4c0184c0084c0164a1642800006001200084c00025000060084c,
  0x46c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00270000000146c0006c000600006c000000146c0046c0106c0006c000000046c0106c0006c00070000060164a0144a16428,
  0x2000020000200004000040000400002000c4c0184c0084c0164a1642800006001200084c00060000000146c0006c0002500006000600006c000000146c
]
private def s4 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 2064889 14712326 3510 58902408630 0 0 0 0 0 0 []
private def w4 : List Nat := [
  0x6000310082a0820800006000310184c0084c00012000060000001c4c00c4c0184c0084c0001200006008100182c0082c0000001c2c00c2c0182c0082c006100001000e0a00c0a00a0a0080a00006,
  0x86c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c006500144a0015100006001310124a001310000600071000060007100c2a0c208000060003100a2a0a208,
  0x8c0162a00006000000048c0108c0008c000000148c0048c0108c0008c00230000010108c0102a0000600140000060148c0108c00120000060148c0108c000e00108c000200148c0108c000300186c,
  0x86c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00850000450186c0086c00020000010008c0102a00006000000148c0008c000000148c0008c0000100006,
  0x8c0162a00006000000048c0108c0008c000000148c0048c0108c0008c00230000010108c0102a0000600140000060148c0108c00120000060148c0108c000e00108c000200148c0108c000300186c,
  0x106c000200146c0106c0003000006000450000600e4a00c4a00a4a000060200c0148a0000600040000450186c0086c00020000010008c0102a00006000000148c0008c000000148c0008c0000100006,
  0x60065000006014aa000060006c000000146c0006c00045000060006c000000046c0106c0006c000000146c0046c0106c0006c00230000450106c00140000060106c00120000060146c0106c000e0,
  0x140c0200c0128a0104a00c4a0084a000060000000c8c0188c0088c0140c0200c0128a0104a00e4a0084a000060002001c8c00c8c0188c0088c0002001c8c00c8c0188c0088c0140c0104a00e4a00c4a,
  0x84a000060002001c8c00c8c0188c0088c0002001c8c00c8c0188c0088c0140c0104a00e4a00c4a0000600850000400088c000400188c0088c0200c0128a00e4a00c4a0084a00006000000188c0088c,
  0x20000450006c00040000400188c0088c0200c0128a00e4a00c4a0084a00006000000188c0088c0140c0200c0128a0104a00c4a0084a000060000000c8c0188c0088c0140c0200c0128a0104a00e4a,
  0x60146c0106c000e00106c012ea000200146c0106c000300082c00006001310000600140001400014000006001400000600025000060540c0174a014ea014ca000060152a000060084c0082c00006,
  0xc8c0188c0088c0002001c8c00c8c0188c0088c00650000060006c000000146c0006c00045000060006c000000046c0106c0006c000000146c0046c0106c0006c00230000450106c001400106c00120,
  0x600020000450006c00040000250188c0088c012e4000060188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00850000400088c000250188c0088c00045012ea0188c0088c00020,
  0x1c6c00c6c0186c0086c00850000400086c000250084c000060186c0086c000250186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c006500144b000060152a0130a000060084c0082c,
  0x84a00006000510000600120001200012000006000450144b000060152a0130a012ea000060084c0082c00006001200012000040001000186c0086c000250186c0086c0002000c6c0186c0086c00020,
  0xc4a0000600045000060186c0086c0140c0144a0104a00c4a000060002000c6c0186c0086c0140c0144a0104a00e4a000060002001c6c00c6c0186c0086c006500000600a4a00006000400200c0128a,
  0x86c0140c0144a0104a00e4a000060002001c6c00c6c0186c0086c0085000001000060086c0084c0152a0150a014ea000060086c0140c0104a00e4a00c4a0000600045000060186c0086c0144a00e4a,
  0x1400108c000200108c000e00108c000200148c0108c00030000060086c00045000060186c0086c0144a00e4a00c4a0000600045000060186c0086c0140c0144a0104a00c4a000060002000c6c0186c,
  0x84c0174a00c0a00007000060140c0104a00e4a00c4a000060008c000200008c00025000060144a00e4a00c4a000060008c000000048c0108c0008c000000148c0048c0108c0008c00230000450108c,
  0x6c000000146c0006c000000146c0006c000000146c0046c0006c000000146c0046c0006c000800046c0006c00290000060140c0144a0104a00e4a00c4a000060004000020000450008c000c00008c,
  0x106c001200106c000e00106c00006000200146c0106c000300166a0106a00e6a0e60800006001200012000120000060012000006000450152a000060084c0082c000060004000040000400008000025,
  0x1c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00650000060006c00025000060006c00006000000046c0106c0006c000000146c0046c0106c0006c00230000250106c00140,
  0x650000060006c00040000400088c0002001c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0085000045000060088c0002001c8c0188c0088c00020,
  0x1c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00850000400088c0002001c8c0188c0088c0002001c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c,
  0x6c00230001400106c001200106c000c00106c000200146c0106c000300162a0102a00006000600006000060000600006000020000250006c0004000045000060088c0002001c8c0188c0088c00020,
  0x188c0088c000450088c0002000c8c0188c0088c00650000400088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00850000060006c000000046c0106c0006c000000146c0046c0106c,
  0x88c000450088c0002000c8c0188c0088c00650000060006c000400012000120001200000600025000060006c0082c04c0c0172a012ea012ca00006000650128a0000600131000060088c0002000c8c,
  0x600025000060006c0084c0540c0174a014ea014ca00006000650148a0000600151000060088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00850000400088c0002000c8c0188c,
  0x84c000120000600a100182c0082c0000001c2c00c2c0182c0082c008100180c0080c0000001c0c00c0c0180c0080c00610000000000000020000200002000020000200002000040001400014000140,
  0x13000060000001c4c00c4c0184c
]
private def s5 : State := State.mk 4 19347538939926218956558586 11157179742330583634649508816482662725234437 8104692387740877 3605298 86289846 58902404534 4503599627371520 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 4)]
private def w5 : List Nat := [
  0x188c00050000060006c000a00006c000800006c002700004c0003200006000200004c00032000060023000030000060005100e2a0e208000060003100c2a0c208000060003100a2a0a20800006,
  0x450124b0006c00040000250088c00165000060088c000250088c000400088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00450000250188c001400188c000400188c000a00188c00006,
  0x60088c0000001c8c00c8c0188c0088c00410000250188c000000188c001000188c0000001c8c0188c00010000060006c000450006c000000046c0106c0006c000000146c0046c0106c0006c00870,
  0x46c0106c0006c000000146c0046c0106c0006c0087000006000510004c0003200006000000144c0044c0104c0004c000320000600a300006000000000250088c000000088c00025000060088c00165,
  0x250088c000000088c00025000060088c00165000060088c0000001c8c00c8c0188c0088c00410000250188c000000188c001000188c0000001c8c0188c00010000060006c000450006c00000,
  0x60088c000000088c0000001c8c00c8c0188c0088c00410000250188c001400188c000000188c0000001c8c0188c00010000060006c000000046c0106c0006c000000146c0046c0106c0006c00a70,
  0x122a000060004000020000200003300006000000144c0044c0104c0004c000320000600a300002c000200002c0023000020000400004000060000450006c00000000250088c00165000060088c00025,
  0x186c0086c0000001c6c00c6c0186c0086c004500004c001400004c000000044c0104c0004c000000144c0044c0104c0004c00a300182c001200182c001000182c0000001c2c0182c000100000600051,
  0x6000500006c0003200006001400006c0003200006000200046c0006c0003200006002300003000040000450086c000450146b000060002000c6c0186c0086c000450086c000250086c0002000c6c,
  0xe6b000060046c0006c0003200006000200046c0006c0003200006002300002000040000450004500045000450004500250001600188c000250006c000060188c000450006c000060188c000a00188c,
  0x82c004100002000020001400006c000320000600040000250088c0004500152000060002000c8c0188c0088c000450088c000450002000c8c0188c0088c0000001c8c00c8c0188c0088c004500182c,
  0x60166a0146a0126a00c6a0000600006010eb00e6b00c0a00a0a00007000060044c0004c000200044c0004c00230010aa0000600111000060108a0000600111000060082c0000001c2c00c2c0182c,
  0x10ca0000600111010aa00006001000010000045000060082c0000c0170a0150a0130a010ea0000600020001650004c000000044c0104c0004c000000144c0044c0104c0004c00a30001650004c00001,
  0x20001650004c000000044c0104c0004c000000144c0044c0104c0004c00a30001650004c00025000060082c0000c0170a0150a0130a00006010eb00e6b000060044c0004c000200044c0004c00230,
  0x200044c0004c002700106a00111000060086a000060007100006000510082c0000000c2c0182c0082c00100001000010000006001000010000045000060082c0000c0170a0150a0130a010ea00006,
  0x1c6c00c6c0186c0086c00650000010086c0002000c6c0186c0086c0002001c6c0086c000250086c0002000c6c0186c0086c004500124b0004c000e00044c0004c000c00044c0004c000a00044c0004c,
  0x104c0004c000000144c0044c0104c0004c00870000450164b0004c001400004c00040000010086c00045000060002000c6c0186c0086c0002001c6c0086c000250086c0002000c6c0186c0086c00000,
  0xc6c0186c0086c0000001c6c00c6c0186c0086c00650000010086c0002000c6c0186c0086c0002001c6c0086c000250086c0002000c6c0186c0086c004500004c000000044c0104c0004c000000044c,
  0x104c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c00a70000450004c001400004c00040000010086c00045000060002000c6c0186c0086c0002001c6c0086c000250086c00020,
  0xc6c0186c0086c0000001c6c00c6c0186c0086c00650000010086c0002000c6c0186c0086c0002001c6c0086c000250086c0002000c6c0186c0086c004500004c000000044c0104c0004c000000044c,
  0x44c0104c0004c000000144c0044c0104c0004c00a30001510000600060000450004c001400004c00040000010086c00045000060002000c6c0186c0086c0002001c6c0086c000250086c00020,
  0x186c0000600050000060004c0002000045000320000600060010aa00eab00a6b00c0a00a0a0003200007000060003000e6b000060044c0004c000200044c0004c00230000450004c000000144c0004c,
  0x450086c0002000c6c0186c0086c00450000a00186c000060186c000320000100006014ab010aa00a6b00c0a00a0a00007000060506c0186c00002000060186c00045000060186c00032000c00506c,
  0x10aa0000600020000450004c00040000250086c0002000c6c0186c0086c00040000250088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c006500086c,
  0x130a010ea00e6b000060044c0004c000200044c0004c00230000060000c000060014000006001400000600140001400000600045014ea000060082c000060006500006010aa00c0a0000700006014aa,
  0x130a00c0a00a0a00007000060150a000060004c000000044c0104c0004c000000144c0044c0104c0004c00a30000010004c000250170a0130a00c0a00a0a00007000060150a000060004c0000100006,
  0x166a0106a00e6a0e60800006000000044c0104c0004c0166a0126a0106a00006000000144c0044c0104c0004c008700000600c6a00006001000010000100001000000600020000010004c000250170a,
  0x60004c0166a0126a00e6a0e60800006000e00044c0004c0166a0126a0106a00006000800004c000200004c0027000001000060004c0126a0106a00e6a0e60800006001400004c00001000060004c,
  0xe6a0e60800006001400004c00001000060004c0166a0106a00e6a0e6080000600020000010006c00025000060006c000e00046c0006c00230000010000601c6c0002500006000010000601c6c00030,
  0x30000060004c0166a0126a00e6a0e60800006000000044c0104c0004c0166a0126a0106a00006000000144c0044c0104c0004c000000144c0044c0104c0004c00a7000001000060004c0126a0106a,
  0x106a00e6a0e60800006001400004c00001000060004c0166a0106a00e6a0e6080000600020000010006c00025000060006c000e00046c0006c00230000010000601c6c0002500006000010000601c6c,
  0x104c0004c000000144c0044c0104c0004c00870001400004c000c00044c0004c000800044c0004c000200044c0004c00270000060166a0126a0106a00e6a0e608000060006000001000060004c0126a,
  0x144c0044c0104c0004c008700000600060000600006000060001400004c000000044c0104c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c00a70001400004c000000044c,
  0x60004c000e00004c000a00004c000800004c000200004c00270000250124a12428000060004c00140000060004c000450164a000060004c000000144c0044c0104c0004c000000044c0104c0004c,
  0x86c0164a00006000400086c0002000c6c0186c0086c00450000250186c0124a1242800006000450164a0124a1242800006000450004c000060186c0164a00006000400186c000a00186c0000600050,
  0x144c0044c0104c0004c000000144c0044c0104c0004c00a70000250124a12428000060164b0004c001400004c000450164a000060124b0004c00040000250086c0124a12428000060002000c6c0186c,
  0x46c0006c00230000250124a12428000060006c000450164a0124a12428000060006c000000146c0046c0106c0006c00a30000060004c000000144c0044c0104c0004c000000044c0104c0004c00000,
  0xa300164a0124a124280000600060000250124a12428000060004c00140000060004c000450164a000060004c00020000450006c000200003300006000330000600030000060006c0004500e6b00006,
  0x6c000a00006c000800006c00270000060004c0002500e6b000060044c0004c000200044c0004c00230000000144c0004c000000144c0004c000000044c0104c0004c000000144c0044c0104c0004c,
  0x30000000146c0006c000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00870001600006c001200006c00045000060006c000e0,
  0x2c000000142c0042c0102c0002c000000142c0042c0102c0002c00a300164a0144a0124a124280000600000000400004000020000250166b000060004c00020000600003200006000600003200006,
  0x1c6c00c6c0186c0086c0045000045000060506c0186c000800506c0186c000060000001c6c0506c0186c000500146b000060004c0003200006000200044c0004c00032000060023000030000000142c,
  0x186c00006001000386c0186c0000003c6c01c6c0386c0186c0001000e6b000060044c0004c0003200006000200044c0004c0003200006002300002000040000450086c0002000c6c0186c0086c00000,
  0x586c0186c000500166b000060004c000320000600000000250086c00025000060086c0000000c6c0186c0086c00045010eb000060086c0000001c6c00c6c0186c0086c00410000250186c001200386c,
  0x142a00006000310122a000060004000040000200002000040000450086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c0045000045000060586c0186c000800586c0186c000060000001c6c,
  0x3200006000200046c0006c00032000060023000030001600004c000000044c0104c0004c000000144c0044c0104c0004c00a300182c001200182c001000182c0000001c2c0182c000100000600051,
  0x88c000450088c0004500025000060088c000060002000c8c0188c0088c0000001c8c00c8c0188c0088c00450001200188c00045000060188c000a00188c00006000500182c00e6b000060046c0006c,
  0x44c0004c002300000600a6a0000600071000060108a0000600111000060082c0000001c2c00c2c0182c0082c004100002000020001600006c0003200006000400004500172000060002000c8c0188c,
  0x166a000060004c0164b00a0a00007000060186c000450186c000a00186c000500004c00001000060082c000150000c0170a0150a0130a010ea00006010cb00c6b00a0a00007000060044c0004c00020,
  0x104c0004c00a300004000160000060170b00a0a00007000060086c0002000c6c0186c0086c000450086c0002001c6c00c6c0186c0086c00450001600186c000140000c0174a0152a0150a010ea010ca,
  0x6c000000146c0046c0106c0006c0087000160000060000c00a0a00007000060006c000250124b0006c000600006c000c00006c000800006c002700004c000000044c0104c0004c000000144c0044c,
  0x2000060000250006c000600006c000000046c0106c0006c000000146c0046c0106c0006c00a7000001000060006c0004c0174a0172a0000600a0a00007000060006c000250006c000000046c0106c,
  0xe6a0e60800006000250124b000060004c0166a0146a00e6a0e60800006000600004c000e00044c0004c0166a0146a0126a00006000a00004c000800004c000200004c002700000600c6a0c60800006,
  0x25000060004c0166a0146a00e6a0e60800006000000044c0104c0004c0166a0146a0126a00006000000044c0104c0004c000000144c0044c0104c0004c00870000250164b000060004c0146a0126a,
  0x4c000000044c0104c0004c0166a0146a0126a00006000000044c0104c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c00a7000025000060004c0146a0126a00e6a0e60800006,
  0x800004c000200004c00270000060082c010ca0000600111010aa0000600060000600006000025000060004c0146a0126a00e6a0e6080000600025000060004c0166a0146a00e6a0e6080000600060,
  0x44c0104c0004c000000044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c00870000450164b0004c001650124b0004c000600004c000e00004c000c00004c000a00004c,
  0x4c001650004c000600004c000000044c0104c0004c000000044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c00a70000450004c001650004c,
  0x4c000000044c0104c0004c000000144c0044c0104c0004c00a300082c0000000c2c0182c0082c001000010000045000060082c0000c0170a0150a0130a010ea010ca0000600100001000006000045,
  0x8c00a70000600008c000450008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c008700003200006000300003300006000200046c0006c00032000060023000006,
  0x450008c0010000100001000000600025000060008c0000c0150a0130a000060006500006000650000600111000060008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x188c0088c0045000045001720188c0017200006001200188c00045000060188c000a00188c000060005000e6b000060046c0006c0003200006000200046c0006c000320000600230000300002000060,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00870000060006c0003200006000400002000c8c0188c0088c000450088c0004500025000060088c000060002000c8c,
  0xa00008c000800008c00270000600008c0004000045000450000600045000450004500045002500002500006018ac0004500006018ac0004500006018ac00025018ac000a0018ac00006000500008c,
  0x86400a0a0080a0000700006008ac000060002000cac018ac008ac00450000450008c00c0a00a0a0080a0000700006018ac00040018ac00045018ac000a0018ac0000600050000060008c000c00008c,
  0x4500045000450004500250000250008c00006018ac00120018ac000450008c00006018ac00025018ac000a0018ac00006000500124b0008c000400002000cac018ac008ac00040008ac00045008ac,
  0x450001200188c0004500a0a0080a00007000060188c000250188c000a00188c000060005000c6b000060046c0006c0003200006000200046c0006c0003200006002300000600020000600004000045,
  0x82c004500124a124280000600051000060005100006000000002000020000400002000c8c0188c0088c00001000060146a0126a00a6a0086a000060088c000250088c000450002000c8c0188c0088c,
  0x1c6c00c6c0186c0086c0005200006006500005300006002500184c000800184c000060000001c4c0184c000500144a1442800006000510082c0002000c2c0182c0082c0000001c2c00c2c0182c,
  0x84c0002000c4c0184c0084c0000001c4c00c4c0184c0084c006500164a0000600040000400005300006002500084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c00650000400005300006,
  0x146c0046c0106c0006c00a30000250584c0166b000060006c000000046c0506c0006c000000046c0506c0006c00230000060184c000800184c000060000001c4c0184c000500002000c4c0184c,
  0x184c000100000000c4c0184c0084c00045000060084c0041000006001710082c0144a14428000060002000c2c0182c0082c0164a000060004000020000000146c0006c000000146c0046c0106c0006c,
  0x184c0084c00045000060084c0000001c4c00c4c0184c0084c0061000020000200006c00001000060046c0006c000200046c0006c002300004500030000060184c001200184c001000184c0000001c4c,
  0x400004000160000060016000045000060082c00006000000004000045000450046c000450046c0025000045000060186c000a00186c000060004005c6c0186c000500168a000060084c0000000c4c,
  0x2c000800002c000200002c00270000000142c0002c000000142c0002c000000042c0102c0002c000000142c0042c0102c0002c000000042c0102c0002c008700164a0144a0124a144281242800006,
  0x4c000000144c0044c0104c0004c000000144c0044c0104c0004c00a30000450166b000060004c0004500e6b000060044c0004c0004500c6b000060044c0004c00230000060002c000e00002c000c0,
  0x60002c000000042c0102c0002c000000142c0042c0102c0002c000000042c0102c0002c000000142c0042c0102c0002c00a70001600002c001200002c00020000000144c0004c000000044c0104c,
  0x142c0002c00020000000144c0004c000000044c0104c0004c000000144c0044c0104c0004c00a30000450166b000060004c0004500e6b000060044c0004c0004500c6b000060044c0004c00230,
  0x40000400004000060000000142c0002c
]
private def s6 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 13171917 3605298 3510 58902408630 0 0 0 0 0 0 []
private def w6 : List Nat := [
  0x1000182c0000001c2c0182c000100162a0142a0122a0000600018000310082a0820800006000310000c000000040c0100c0000c000000140c0040c0100c0000c0083000e0a00c0a00a0a0080a00006,
  0x60046c0006c0003200006000200046c0006c00032000060023000030000000044c0104c0004c000000144c0044c0104c0004c00a30000060082c0000001c2c00c2c0182c0082c00410001200182c,
  0x124b000060008c01c4c0166a0146a00a6a0086a0a60800006000600008c000a0000060008c0166a0146a0126a0086a00006000800008c01c4c0166a0146a0126a00a6a0a6080000600270010cb00c6b,
  0x166a0146a00a6a0086a0a60800006000000048c0108c0008c000000048c0108c0008c0166a0146a0126a0086a00006000000048c0108c0008c01c4c0166a0146a0126a00a6a0a608000060087000025,
  0x2000020000000000000c2c0182c0082c00020000200006000001000060008c01c4c
]
private def s7 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 13171791 3605424 3510 58902408630 0 0 0 0 0 0 []
private def w7 : List Nat := [
  0x184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006004100082c0000000c2c0082c002100082a0820800006000310180c0000001c0c0180c0001000e0a00c0a00a0a0080a00006,
  0x280c0180c00a6b0000600c8c0088c000520008000c8c0088c0005200250000450186c000a00186c00006000800186c00050000060086a000060007100c2a0c208000060003100a2a0a2080000600031,
  0x1c0c0130b0166a0126a0106a00e6a0e60800006000400004000045000250088c000450186c0280c0180c00a6b000060088c000800088c0025000040000450004500052000250088c00052000450186c,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c00830001400486c00045000060486c000300180c0126b0000600c2c0162a0122a00006001000104b0102a0006000060000600012000006,
  0x182c0082c004100000000020000200010000c2c0130b0104b0162a0122a0102a00006000200002000001000060006c0084c0174a014ea014ca014aa0148a000060180c0152b00052000060006c00100,
  0x600071000060086a000060007100c2a0c208000060003100a2a0a20800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006006100182c0082c0000001c2c00c2c,
  0x4000045000450188c0088c00052000250188c0088c000520002000c8c0188c0088c000520002001c8c00c8c0188c0088c0005200450000450186c000c00186c00006000800186c000500000600a6a,
  0x60006000060000600006000060000010000601c0c0166a0106a00e6a0e608000060004000040000450188c0088c000250188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00450,
  0x6006100182c0082c0000001c2c00c2c0182c0082c004100080c0000000c0c0080c0021000020001000104b0162a0142a0122a0102a000060000000000000200002000020001000104b0162a0102a,
  0x4500000600a6a000060007100c2a0c2080000600031000060086a000060007100a2a0a20800006000310082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c00012,
  0x250088c00052000010166a00e6a0e6080000600c6b0000600c8c0088c000520008000c8c0088c00052002500186c0086c000450186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c,
  0x86c004500106b0000600c0c0162a0102a000060006000060001000166a0106a00e6a0e60800006000400004000045000250088c0004500c6b000060088c000800088c0025000040000450004500052,
  0x4000025000250088c000010000600e6a00c6a0e6080c60800006010ab00a6b000060088c000800088c002500002000c6c0186c00001000060086c0002000c6c0186c0086c0002001c6c00c6c0186c,
  0x200002000020000200006000060001000166a0106a00e6a00c6a0e6080c608000060002000040
]
private def s8 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 13434127 3343088 3510 58902408630 0 0 0 0 0 0 []
private def w8 : List Nat := [
  0xa20800006000310082a0820800006000310184c0005200012000060000001c4c0184c0001200006004100082c0000000c2c0082c002100080c0000000c0c0080c0001000e0a00c0a00a0a0080a00006,
  0x8c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c008700186c000a00186c0000600450000060005100a2a,
  0x6000250186c0284c0184c0126b00a6b0000600cac008ac0000600050000450088c000650186c0284c0184c00a6b000060088c0025000060000250008c000450008c00053000060008c0005300006,
  0x600045008ac00006000250186c0284c0184c0106b00a6b0000600cac008ac0000600250000450088c000650186c0284c0184c00a6b000060088c000500004000040001450126b0000600045008ac,
  0xa0a00052002500000600040000a000006018ac00c8c0088c00a0a00052002500126b00006000450086c00006001650204c0184c0086b0000600c6c0086c0005000006000400004000040001450106b,
  0x6001200406c0146b0144b0162a0142a00006000200126b0142b0122b0080a00007000060406c004300184c0000600c0c0106b0102a0004000040000400004000040000a000006018ac00c8c0088c,
  0x162a0122a0000600140000060006c0146b0144b0162a0142a00006000000046c0106c0006c000000146c0046c0106c0006c0083000140000060406c00c2c0152b0130b0146b0126b0144b0142a0122a,
  0x2000020001400000600c2c0152b0146b0126b0144b0162a0142a0122a000060002000140000060006c00c2c0152b0130b0146b0126b0144b0142a0122a0000600140000060006c00c2c0130b0126b,
  0x184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000200002000020001400000600c2c00c0c0152b0150b0130b0146b0126b0106b0144b0162a0142a0122a0102a00006,
  0x166a00e6a00c6a00a6a0e6080c608000060126b0086b0000600c8c0088c00052000500186c0086c001650186c0086c0002000c6c0186c0086c0065000a2a0a20800006000310082a082080000600031,
  0x70000600c2c00c0c0130b0126b0106b0162a0122a0102a00006000400004000065000450088c000450086b000060088c000500186c0086c000400006500052001650126b000450088c0005200025,
  0x20001400006c000000046c0106c0006c000000146c0046c0106c0006c00830000200406c008350082c008150080c0005200006000a0000060486c0406c00006004300162a00e0a00c0a00a0a0080a,
  0xa2a0a20800006000310082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006006100182c0000001c2c0182c00410000000002000020000200002000020,
  0x14500052000250188c00052000a00188c00052000060008001c8c0188c0005200450000450086c001650282c0182c00a6b000060086c000800086c000500086a000060007100c2a0c2080000600031,
  0x126a0106a00e6a0e608000060004000040000450188c0088c000450188c0088c00052000250188c0088c000520002000c8c0188c0088c000520002001c8c00c8c0188c0088c00052006500004000045,
  0x120000060406c0126b0124b0122a00006001400406c000250162a000060122b00a0a0080a00007000060406c004300182c0000600c0c0106b0102a000600006000060000250102b0000601c2c0166a,
  0x84c008150174a014ea014ca014aa0148a0162a000060182c0150b0122b00a0a0080a0005200007000060006c001200006c0162a00006000000046c0106c0006c000000146c0046c0106c0006c00830,
  0x2000020000200002000020001200000600c0c0130b0126b0106b0124b0162a0122a0102a0000600020001200126b0124b0162a0122a0000600020001200006c0126b0124b0122a0000600854,
  0x0
]
private def s9 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 2068986 14708229 3510 58902408630 0 0 0 0 0 0 []
private def w9 : List Nat := [
  0x310082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006008100182c0082c0000001c2c00c2c0182c0082c006100021000e0a00c0a00a0a0080a00006,
  0x162a00006000e00008c000200008c000300186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c008500124a001310000600071000060007100c2a0c208000060003100a2a0a20800006,
  0x430000010108c0102a00006001400108c00120000060148c0108c000e00108c000200148c0108c00230000010008c0102a0000600040008ac000520144b000060008c001200008c00001000060008c,
  0x162a00006000200008c000300186c0086c00020000010008c0102a0000600045000060008c000000148c0008c00001000060008c0162a00006000000048c0108c0008c000000148c0048c0108c0008c,
  0x108c00120000060148c0108c000e00108c0162a00006000200148c0108c00230000010008c00e2a0e2080000600040008ac000520144b000060008c001200008c001000008c00001000060048c0008c,
  0x10008c00e2a0e2080000600045000060008c000000148c0008c00045000060008c000000048c0108c0008c0162a00006000000148c0048c0108c0008c00430000010108c00e2a0e2080000600140,
  0xe4b000060008c000200008c00030000060086c000450186c0086c000450186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00650000060004000020,
  0x450108c000200108c00120000060108c000e00108c000200148c0108c00230000450008c000200008c00120008ac0008c000520084400c0a00a0a0005200007000060104b000060008c000400380c,
  0x4000020000450008c000200008c00a440000600c0a00a0a00007000060128a000060008c0084400c0a00a0a0005200007000060008c000000048c0108c0008c000000148c0048c0108c0008c00430,
  0x86c0002001c6c0186c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c006500166a0106a00e6a0e60800006001200012000120000060012000006000450152a000060084c0082c00006,
  0x250008c000200008c00040008ac000520124b000060008c0002001cac008ac000520104b000060008c0000600001000060380c00e4b000060008c000200008c00030000060086c0002001c6c0186c,
  0x60008c0002001cac008ac00052000060008c00006000000048c0108c0008c000000148c0048c0108c0008c00430000250108c000200108c001200108c000e00108c00006000200148c0108c00230,
  0x400088c000520124b000060006c00025000060300c00c4b000060046c0006c000200046c0006c000300162a0102a0000600060000600006000060000600004000020000250008c000200008c00025,
  0x188c0088c0005200850000060006c000000046c0106c0006c000000146c0046c0106c0006c00430001400106c001200106c000c00106c000200146c0106c00230000400088c000520144b000060006c,
  0x40000400088c0002000c8c0188c0088c00052000450088c000520002000c8c0188c0088c0005200650000060006c00040000400088c0002000c8c0188c0088c00052000450088c000520002000c8c,
  0x1c4c00c4c0184c0084c000120000600a100182c0082c0000001c2c00c2c0182c0082c008100180c0080c0000001c0c00c0c0180c0080c006100000000000000200002000020000200002000020,
  0x1300006
]
private def s10 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 3630067 13147148 3510 58902408630 0 0 0 0 0 0 []
private def w10 : List Nat := [
  0xa2a0a20800006000310082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006008100182c0000001c2c0182c002100001000e0a00c0a00a0a0080a00006,
  0x188c0088c0002000c8c0188c0088c008500186c0004000045000060188c0088c000450188c0088c000450188c0088c0002000c8c0188c0088c0085000c2b0186c000a00186c002500084a0000600051,
  0x8c000200008c00430000450108c000200108c001200108c000450186c0182c0126b00c6b0122b0080a00007000060108c000200148c0108c00030000060186c0004000045000060188c0088c00045,
  0x6000450122b00e2b0186c0140c0144a0124a0104a00006000800186c0025000c4a000060004000020000450008c000200008c00040008ac000520124b0080a00007000060008c000450008c00145,
  0x182c000060148c0108c001200148c0108c00001000060166a00e6a00a6a0086a0e608000060306c0186c0302c0182c00c6b000060148c0108c000200148c0108c000300122b0186c0144a0124a00e4a,
  0x506c0186c0182c000060008c001200008c001000008c00001000060166a00e6a00a6a0086a0e608000060306c0186c0302c0182c00c6b000060008c000200008c00430000250108c000450506c0186c,
  0x186c008550084c0150a014ea000060186c0182c0152b0126b00c6b0124a00a0a0080a00007000060108c000200108c000300122b000060186c0140c0124a0104a00e4a0000600020000250008c00045,
  0x60008c000e0000060186c008550084c0150a014ea000060186c0182c0152b0126b00c6b0124a00a0a0080a00007000060008c000200008c00430000450108c000200108c001200108c000e000006,
  0x162a0122a0102a000060004000040000400004000020000450008c000200008c001200008c00100000060186c008550084c014ea014ca000060186c0182c0152b0126b0106b0124a00a0a0080a00007,
  0x106c0006c000000146c0046c0106c0006c006300002000cac018ac008ac000520005200007000060486c0106c000450282c00a6b00007000060486c0106c000200146c0486c0106c00030000060124b,
  0xc4c0184c0084c000120000600a100182c0082c0000001c2c00c2c0182c0082c008100000000020000200002000020000200002000020000450048c0008c000200048c0008c004300006c000000046c,
  0x2000c6c0186c0086c0002001c6c00c6c0186c0086c008500086a000060007100c2a0c208000060003100a2a0a20800006000310082a0820800006000310184c0084c0005200012000060000001c4c,
  0x450186c0086c000200004500045000450162a00006000450084c0000600230000250108c0102a0000600045000060108c00045000060108c00045000060108c000200148c0108c000300186c0086c,
  0x162a0102a000060006000060000600004000040000650152b0080a00007000060088c000450188c0088c000450188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a50000060086c,
  0x45000450084c000060023000045000060108c00045000060108c000010106a00a6a0086a0000600e6b000060108c00045000060108c000200148c0108c000300086c0002000c6c0186c0086c00850,
  0x20000200002000020000200004000040000650152b00007000060088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00a50000060086c0002000c6c0186c0086c000200004500045,
  0x13000060000001c4c00c4c0184c0084c000120000600a100182c0082c0000001c2c00c2c0182c0082c008100180c0000001c0c0180c002100000000000
]
private def s11 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 4142076 12635139 3510 58902408630 0 0 0 0 0 0 []
private def w11 : List Nat := [
  0x8500084a000060005100a2a0a20800006000310082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600810006100041000e0a00c0a00a0a0080a00006,
  0x630000450108c000200108c014cb00006000000148c0142c00052000060108c000e00108c000200108c000200148c0108c00430000060144b0080a00007000060186c0086c0002000c6c0186c0086c,
  0x200008c0003000a4a000060005100c2a0c20800006000310186c0086c00020000450108c000200108c014cb00006000000148c0140c00052000060108c000e00108c000200108c000200148c0108c,
  0x520000600e4b000cc00020000cc00230000520144b0008c001450008c000c0000060008c0084c0170a0130a014ea014ca000060144b00a0a0080a00007000060008c000e0004ac0005200e4b0008c,
  0x10cc000400382c014eb00e4b00a0a0080a0000700006010cc00020014cc010cc0043000045000cc00045000cc00100000060008c00a0a0080a0000700006000cc000e000006004ec0142c0124a00c4a,
  0x8c000200008c0186c008750150b00006000e00008c000200008c00030000060124a00e0a00c0a00a0a0080a00007000060142c0144a0124a00e4a0000600020000450008c0002000045010cc00145,
  0x60086c0000600825014ea014ca00e6a00c6a000060084c014ea014ca000060144b00a0a00007000060011100a4a00006000510162a0122a00006000400004000020000250008c000200008c00120,
  0x12428000060144b00c0a0080a00007000060008c000e0004ac0142c0144a0124a12428000520000600e4b0048c0008c000c00048c0008c000200048c0008c0003000c4a0000600100001000010000045,
  0x3000a4a000060005100c2a0c20800006000310186c0086c000200004000040000200002500006004cc00052000060142c0124a00e4a1242800052000060144b0008c00025000060142c0124a00e4a,
  0xe4b000cc00020000cc00230000520144b0008c000c0000060008c0084c0172a0130a014ea014ca000060144b00a0a0080a00007000060008c001450008c000e0004ac0005200e4b0008c000200008c,
  0x380c014eb00e4b00a0a0080a0000700006010cc00020014cc010cc0063000045000cc00120000060008c00a0a0080a0000700006000cc00045000cc000e000006004ec0140c0104a00c4a0005200006,
  0x8750152b00006001000008c000e00008c000200008c00030000060104a00e0a00c0a00a0a0080a00007000060140c0144a0104a00e4a0000600020000450008c0002000045010cc00145010cc00040,
  0x600825014ea014ca00e6a00c6a000060084c014ea014ca000060144b00a0a00007000060013100a4a00006000510162a0102a00006000400004000020000250008c000200008c000200008c0186c,
  0xc0a0080a00007000060008c000e0004ac0140c0144a0104a10428000520000600e4b0048c0008c000c00048c0008c000200048c0008c0003000c4a000060012000120001200000600045000060086c,
  0xc6c0186c0086c0085000c4a0000600040000200004000040000200002500006004cc00052000060140c0104a00e4a1042800052000060144b0008c00025000060140c0104a00e4a10428000060144b,
  0x150b00006000c00008c000200008c000300124a00e0a00c0a00a0a0080a00007000060186c0086c0142c0144a0124a00e4a0000600002000060186c0086c0142c0140c0144a0124a0104a0000600020,
  0x1000008c000c00008c000200008c000300104a00e0a00c0a00a0a0080a00007000060186c0086c0140c0144a0104a00e4a0000600020000250008c000200008c001200008c000200008c0186c00875,
  0x200148c0108c004300144b00007000060086c0002000c6c0186c0086c008500162a0122a0102a000060004000040000400004000020000250008c000200008c000200008c0186c008750152b00006,
  0x2000020000400002000c6c0186c0086c0002000c6c0186c0086c00020000200108c014ab00006000c00108c000200108c000200148c0108c00630000200108c014ab00006000c00108c000200108c,
  0x13000060000001c4c00c4c0184c0084c000120000600a100182c0082c0000001c2c00c2c0182c0082c0081000000000200002000020
]
private def s12 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 7824371 8952844 3510 58902408630 0 0 0 0 0 0 []
private def w12 : List Nat := [
  0x84a000060005100a2a0a20800006000310082a0820800006000310084c0005200012000060000000c4c0084c0001200006008100182c0000001c2c0182c002100001000e0a00c0a00a0a0080a00006,
  0x60108c0146b001200108c008640124a000060186c0382c0182c012cb0146b00e6b00c6b0122b00c0a0080a00007000060108c000c00108c000200148c0108c0003000c2b0186c000a00186c00250,
  0x84c00052000060146b00c6b0124b00c0a0080a00007000060008c000250008c000450008c000c00008c000200008c00430000450108c00045000060186c0182c012cb00c6b0122b00c0a0080a00007,
  0x122b0102b0080a00007000060108c000200148c0108c000300186c00020000450008c00045000060186c0182c012cb00c6b0122b00c0a0080a00007000060008c0146b0144a0005200040008ac0304c,
  0x102b0080a00007000060008c001000008c000450008c000200008c00430000250108c000450186c0182c0122b0102b0080a00007000060108c0146b001200108c000450186c0302c0182c0146b00c6b,
  0x200148c0108c000300146b0142b0122b0080a00007000060186c00020000250008c000450506c0186c0182c0122b0102b0080a00007000060008c0146b0144a0005200040008ac000520146b0124b,
  0x60008c00040008ac0152b0124a00e4a00a4a00052000060186c0302c0182c0300c00c6b00c4b000060008c000200008c00430000450108c000200108c000200108c0152b0126b00006000c00108c,
  0x146b0144a0124a0104a00006000800186c0025000c4a000060004000020000450008c000200008c001200008c00040008ac0008c0170a010ea010ca010aa0108a00052000060186c0182c0106b0104b,
  0x182c0152b0130b014cb0126b00c6b0144a0124a0142b0102b00a0a0080a00007000060148c0108c000200148c0108c000300122b0186c0146b0144a0124a00e4a00006001450122b00e2b0186c0140c,
  0x8c00430000250108c001200000601095018750186c010ea010ca000060506c0186c0182c0130b0126b0124a0102b00a0a0080a00007000060148c0108c001200148c0108c00001000060306c0186c,
  0x506c0186c0182c0130b0126b0124a0102b00007000060008c001200008c001000008c00001000060306c0186c0182c0152b0130b014cb0126b00c6b0144a0124a0142b0102b00007000060008c00020,
  0x4000040000400004000065000060152b0146b0126b0124a0142b0122b00a0a0080a00007000060186c0140c0124a0104a00e4a0000600020000250008c0000100006018750186c010ea010ca00006,
  0x162a0142a0000600045000060124a00052000520506c0182c000520000600c4c014ab0144b0162a0142a000060282c0182c0146b00a6b0122b00007000060106c000200146c0106c000300102a00006,
  0x6c0063000040008ac000520106c00052000060106c0152b0146b0144b0142a00007000060106c00c4c0124b0142a0122a0000600002000060106c0146b0124b0162a0122a00006001200106c00c4c,
  0x146b00007000060006c0124b0162a0122a0000600040008ac0005200052000060152b0146b0144b0142a00007000060006c00c4c0162a0142a00006000000046c0106c0006c000000146c0046c0106c,
  0x600c4c0124b0162a0142a0122a000060002000040008ac0005200052000060174b0152b0146b0144b0142a00007000060006c00c4c0124b0142a0122a0000600040008ac0005200052000060152b,
  0x2000020000400088c0005200052000060152b0146b0144b0142a000070000600c4c0124b0162a0142a0122a0102a000060002000020000400088c0005200052000060152b0146b0144b0142a00007,
  0x7000060108c000200148c0108c000300186c0086c0002000c6c0186c0086c00a500082a0820800006000310184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600a1000020,
  0xa0a00007000060108c001200108c00001000060182c0166a0106a00e6a0086a0162a0102a00e2a0e208000060302c0182c014ab00cab00c6b0122b00a0a00007000060108c000650282c0182c0122b,
  0x20000450008c001650008c001200008c0124a00052000450008c000450008c000650282c0182c0122b00007000060008c000200008c00430000450108c000650282c0182c000060182c014ab0122b,
  0x104400052000060008c00a4400052000060008c000200008c00430000450108c000200108c0152b00006000200108c000a00108c000200148c0108c0003000007000060186c0086c001650186c0086c,
  0x184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600a100082c0000000c2c0082c00810000000002000020000200004000020000450008c0144400052000060008c000200008c,
  0xe6a0086a0e60800006014ab00cab0126b00c6b00a0a00007000060108c000650126b00007000060108c000200148c0108c000300186c0086c0002000c6c0186c0086c00a500082a082080000600031,
  0x60008c000200008c00430000450108c000650282c0082c00006014ab0126b00a0a00007000060108c0006500006014ab012ab00a0a00007000060108c0126b00001000060282c0082c0166a0106a,
  0x88c0085000007000060186c0086c001650186c0086c00020000450008c001650008c0006500006014ab012ab00a0a00007000060008c0126b0124a00052000450008c000450008c000650126b00007,
  0x82c0000000c2c0082c008100180c0000001c0c0180c0021000000000000002000020000200004000040000400088c0152b00006000450106b0088c000450084c012ab00a6b00a2b000060088c00080,
  0x13000060000001c4c00c4c0184c0084c000120000600a10
]
private def s13 : State := State.mk 4 2658455991589188738706133214015475962 11168068781317556153400287356823319554338565 17091938970289634383 3867568 1831452086 58902109622 72620543991349254 0 324597781820940991120749564527360 0 150994946 0 [(0, 8, 1), (0, 9, 2)]
private def w13 : List Nat := [
  0x250001200006000100084c0002000c4c0184c0084c0002001c4c0084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c0045000e6a0e60800006000710000600111001110000600071,
  0x5200012000060000001c4c00c4c0184c0084c000120000600610000000002500052000120000600013000060000001c6c00c6c0186c0086c000120000600610000250005200012000060001300006,
  0x1c8c00c8c0188c0088c00006006500002001c6c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250000120000600010000400084c0005200012000060000000c4c0184c0084c,
  0x13100006001110000600000000400005200012000060004000052000120000600040000250086c0002000c6c0186c0086c000400002001c8c0088c000060002001c8c00c8c0188c0088c0000600020,
  0x206c000120000600010000060204c000200204c00030000250004c000000144c0004c000000144c0004c000000044c0104c0004c000000144c0044c0104c0004c008300128a0108a0000600131,
  0x10086c0005200012000060000001c6c00c6c0186c0086c0005200012000060000001c6c00c6c0186c0086c000120000600610000010206c00052000120000600001000060206c000520001200006,
  0x186c0086c00450012ea0084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c002500082c00006001310000600020000250204c00120000060244c0204c00100000060244c0204c00000,
  0x1c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0000001c6c00c6c0186c0086c000120000600650000010086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c,
  0x1c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250084c0002001c4c00c4c0184c0084c00040000010086c0002001c6c00c6c0186c0086c00020,
  0x1c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00450000120000600010000400084c000520001200006,
  0xc4c0184c0084c0002001c4c00c4c0184c0084c002500130a0082c0080c0000600000000400005200012000060004000052000120000600040000250086c0002001c6c00c6c0186c0086c0004000020,
  0x40000250084c0002001c4c00c4c0184c0084c000250084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c00450000010084c0002001c4c00c4c0184c0084c000250084c0002001c4c,
  0x184c0084c000120000600650000010084c0002001c4c00c4c0184c0084c000250084c012ea0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c002500130a0082c0080c000060012000120,
  0x120001200004000001000060084c0002001c4c00c4c0184c0084c00001000060172a0152a0130a012ea000060084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c0000001c4c00c4c,
  0x6000000206c000120000600010000060204c000200204c00030000250004c001200004c000000144c0004c000000044c0104c0004c000000144c0044c0104c0004c008300128a0108a0000600120,
  0x10086c0005200012000060000001c6c00c6c0186c0086c0005200012000060000001c6c00c6c0186c0086c000120000600610000010206c00052000120000600001000060206c0005200012,
  0x12ea0084c000250084c012ea0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c002500130a000060082c0080c0000600020000250204c00120000060244c0204c00100000060244c0204c,
  0x120001200000600040000010084c0002001c4c00c4c0184c0084c000250084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c00450000010084c0002001c4c00c4c0184c0084c00025,
  0x60130a010ea0108a000060084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c0000001c4c00c4c0184c0084c0001200006006500130a0082c0080c001110080c000060012000120,
  0x86c0002001c6c00c6c0186c0086c002500084c010ea0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c00450000250084c0002001c4c00c4c0184c0084c001000084c0130a0000600002,
  0x248c0208c0108a0000600051000120000600010000400088c0164a0005200012000060000001c8c00c8c0188c0088c0086c0182c008350144a14428000520001200006006100002001c6c00c6c0186c,
  0x184c0084c00040000010086c0002001c6c00c6c0186c0086c0000000025000060164a00052000120000600001000060086c0182c008350144a144280005200012000060004000040000650000600000,
  0x1c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250010ea0084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c00450001310080c0000600040000250084c0002001c4c00c4c,
  0x86c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0000001c6c00c6c0186c0086c000120000600650000010086c0002001c6c00c6c0186c0086c00020,
  0x400084c0005200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250170a0084c0002001c4c00c4c0184c0084c000400000100006,
  0xc6c0186c0086c000400002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250000120000600010,
  0x204c00052000120000600025000060204c000520001200006000000204c0001200006000100128a0108a0000600000000400005200012000060004000052000120000600040000250086c0002001c6c,
  0x12000120001200000600025000060082c000060000000001000060084c0005200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c00012000060061000001,
  0x186c0086c0002001c6c00c6c0186c0086c0000001c6c00c6c0186c0086c0001200006006500084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c004500130a0082c0080c0000600100,
  0x1200006000250001200006000100002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0025000001000060086c0002001c6c00c6c0186c0086c001000086c0130a000060002001c6c00c6c,
  0xc6c0186c0086c00000000400088c0164a0005200012000060000001c8c00c8c0188c0088c0144a144280005200012000060061000001000060164a00052000120000600001000060144a1442800052,
  0x5200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250170a0084c0002001c4c00c4c0184c0084c00040000010086c0002001c6c,
  0x25000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006002500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00650000120000600010000400084c,
  0x84c0001200006006100166a00006001000010000000000400005200012000060004000052000120000600040001000086c0130a0000600040000010088c000060002001c8c00c8c0188c0088c00006,
  0x2001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250001310001200006000100000001c4c0084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c,
  0x88c000060002001c8c00c8c0188c0088c00006006500002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006004500086c,
  0x60002001c8c00c8c0188c0088c00006006500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500002001c6c0086c0002000c6c0186c0086c000400002001c8c00c8c0188c,
  0x60000002c4c0284c012aa00006000000244c0204c0108a000060005100006000000204c0128a0108a00006000400002001c6c0086c0002000c6c0186c0086c000400002001c8c00c8c0188c0088c,
  0x186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500164a0144a166481442800006001200012000120000450130a0082c0080c00006000000344c0304c012ca0000600131,
  0xc8c0188c0088c00052000060002001c8c00c8c0188c0088c0005200006006500002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c002500002001c6c00c6c,
  0x2001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500005200012000060012000120001200012000006000400004000040000400002001c8c00c8c0188c0088c00052000060002001c8c,
  0x2000c6c0186c0086c000400002000c8c0188c0088c00025000060144a14428000520002001c8c00c8c0188c0088c0144a14428000520002001c8c00c8c0188c0088c0144a1442800052002500086c,
  0x1c8c00c8c0188c0088c0164a16648000520002001c8c00c8c0188c0088c0164a1664800052002500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0045000052000120000600040,
  0x2001c4c00c4c0184c0084c0000001c4c00c4c0184c0084c0001200006006500130a0082c0080c0000600000000400002001c6c0086c000400002001c8c0088c00025000060164a166480005200020,
  0x84c010ea0002001c4c00c4c0184c0084c0045000001000060170a0150a0130a010ea000060084c0002000c4c0184c0084c001000084c0130a0000600001000060170a0150a0130a010ea000060084c,
  0x8350144a144280005200012000060061000025000060164a00052000120000600001000060182c008350144a14428000520001200006000250001200006000100002001c6c00c6c0186c0086c00250,
  0x600100001000010000040000250170a0084c0002000c4c0184c0084c0004000001000060086c0002000c6c0186c0086c00000000400088c0164a0005200012000060000000c8c0188c0088c0182c,
  0x120000600010000250084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610012aa0000600131001310108a00006000510000600111,
  0x1000060206c0002002c6c0246c0286c0206c000300204c0005200012000060004002c6c0206c00052000060130b0108a0124a00c0a00007000060204c000520001200006000000244c0284c0204c,
  0x13100006000000002000160000060006c000000146c0006c001000006c000000046c0106c0006c000000146c0046c0106c0006c008300002002c6c0206c0002002c6c0246c0286c0206c0108a00052,
  0x204c000520001200006000000244c0204c000120000600010000010084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006006100082c00006,
  0x146c0006c001000006c000000046c0106c0006c000000146c0046c0106c0006c00830000010206c00120000060206c00100000060246c0206c0108a0005200001000060206c000200206c0003000006,
  0xc0a00a0a00007000060130a000060082c0080c000060012000120012c400cab00c0a00a0a00007000060130a000060082c0080c0000600000000250204c00052000120000600020000010006c00000,
  0x600120000060130b012aa0108a00c0a00007000060204c000520001200006000000244c0284c0204c000120000600010012aa0000600120001200012000001000060180c008150172a0152a012ea,
  0x130a000060082c0080c000060000000001000060084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c00012000060061000025000060204c0005200012,
  0x1c6c00c6c0186c0086c0144a0001200006006100164a0144a14428000060002001c4c00c4c0184c0084c002500000600051000060012000120001200012000006012c400cab00c0a00a0a0000700006,
  0x600000000130000600013000060012000120001200012000006000000346c0306c0084c0082c012ca00006000000206c0128a0108a00006001310001200006000100001300006000130000600000,
  0x600010000400084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250084c0144a14428000060002000c4c0184c0084c0164a,
  0x920000600001000060080c00092000060002500092000060000100006000900164a0144a1442800052000060002001c8c00c8c0188c0088c00006006500002001c6c00c6c0186c0086c0045000012,
  0x186c0086c0164a00006000400008000001008ac0002001cac00cac018ac008ac0069000001008ac0002000cac018ac008ac00001008ac0002001cac00cac018ac008ac0049000025000920000600025,
  0x13000060000001c4c00c4c0184c0084c0144a0001200006006100164a0144a144280000600000000400005200012000060004000052000120000600040000010086c0144a14428000060002000c6c,
  0x144280000600040000400000000013000060001300006001200012000120000010082c0080c00006000000344c0304c012ca00006000000204c0128a0108a00006001310001200006000100001300006,
  0x186c0086c004500002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250000120000600010000130000600013000060000001c4c00c4c0184c0084c0144a0001200006006100164a0144a,
  0x4000040000000001300006000130000600040000400002001c8c00c8c0188c0088c00052000060002001c8c00c8c0188c0088c0005200006006500002001c6c00c6c0186c0086c0002001c6c00c6c,
  0x1000060170a0150a0130a010ea0108a000060084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c0000001c4c00c4c0184c0084c0001200006006500130a0082c0080c0000600040,
  0x10ea0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c0045000001000060084c0002000c4c0184c0084c001000084c0130a0000600120000060084c0170a0150a0130a010ea0108a00006,
  0x1200006000010000600835008150144a1442800052000120000600025000120000600010000250086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250010ea0084c000250084c,
  0x184c0084c00040000010086c0002000c6c0186c0086c0000000834008150164a0005200012000060000000c8c0188c0088c00835008150144a144280005200012000060061000834008150164a00052,
  0x1c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c0045000111000060007100e6a0e60800006001000010000100001000000600100001000010000040000250170a0084c0002000c4c,
  0xc6c0186c0086c0001200006006500002001c6c00c6c0186c0086c000250002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c002500084c0002001c4c00c4c0184c0084c00020,
  0x5200012000060000001c4c00c4c0184c0084c000120000600610000400002001c6c00c6c0186c0086c000250002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0000001c6c,
  0x1c8c00c8c0188c0088c00006002500002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00650000120000600010000400084c0005200012000060000001c4c00c4c0184c0084c,
  0x250000060000000040000520001200006000400005200012000060004000040000250088c000060002001c8c00c8c0188c0088c000060002001c8c0088c000060002000c8c0188c0088c0000600020,
  0x2000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c,
  0x1c8c00c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00290000060006500e0a00c0a00a0a00007000060130b0128a0108a00006001310002001c6c0086c,
  0x800008000080000800008000080000800000600090000250088c0002001c8c00c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00490000250088c00020,
  0x600080000250088c0002001c8c00c8c0188c0088c000800088c012aa000060002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0002001c8c00c8c0188c0088c0000600690,
  0x186c0086c0144a144280005200012000060000001c6c00c6c0186c0086c000120000600610000250086c0002001c6c00c6c0186c0086c001200012000120001200000600025000060084c0082c0130a,
  0x88c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c0000600650000120000600010000400086c0164a0005200012000060000001c6c00c6c,
  0x8ac0002000cac018ac008ac0002001cac00cac018ac008ac002900006500006000650000600001000060084c0082c000060088c0000600065000060006500006000650000600090000060002001c8c,
  0x18ac008ac0069000025008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac0049000025008ac0002001cac00cac018ac008ac0002001cac,
  0x2001c4c00c4c0184c0084c00000000400164a000520001200006000400144a14428000520001200006000400008000080008ac000060002001cac008ac0002000cac018ac008ac0002001cac00cac,
  0x2001c6c00c6c0186c0086c00450000120000600010000400084c0005200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250084c,
  0x88c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c,
  0x8ac0002000cac018ac008ac0002001cac00cac018ac008ac002900006500006000650000600001000060082c0172a000060080c0000600065000060006500006000650000600090000060002001c8c,
  0x8ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac0049000025008ac0002001cac00cac018ac008ac0006500006008ac000060002001cac,
  0x400005200012000060004000052000120000600040000250086c0002001c6c00c6c0186c0086c00040000800002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac0069000025,
  0x170a0150a0130a010ea010ca000060002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c0000001c4c00c4c0184c0084c0001200006006500130a000060082c0080c0000600000,
  0x6000250001200006000100002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c0025000001000060084c0002001c4c00c4c0184c0084c001000084c0130a00006001200084c,
  0x40000010084c0002001c4c00c4c0184c0084c00000000400088c0086c000520001200006000000088c01c6c00c6c0186c0086c0005200012000060061000025000520001200006000250005200012,
  0x1c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0045000006001310002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c002500166a000060010000100001000010000006,
  0xc8c0188c0088c0002001c8c00c8c0188c0088c002900002500006000250000600025000060002500006000250000600025000060004500006000900002001c6c0086c0002000c6c0186c0086c00020,
  0x6900002001c8c0088c0002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c004900002001c8c0088c0002000c8c0188c0088c0002001c8c0088c00020,
  0xc6c0186c0086c000800002001c8c0088c0002000c8c0188c0088c000800088c000060002001c8c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0002001c8c00c8c0188c0088c00006,
  0x1200006000100000001c6c0086c0164a166480005200012000060000000c6c0186c0086c0144a144280005200012000060000001c6c00c6c0186c0086c0001200006006100002001c6c0086c00020,
  0x82c0000600025000060002500006000250000600090000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c0000600650,
  0x1cac00cac018ac008ac004900002001cac008ac0002000cac018ac008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac0029000025000060002500006000010000600006,
  0x800002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac006900002001cac008ac0002000cac018ac008ac00080008ac000060002001cac008ac0002000cac018ac008ac00020,
  0x6100002001c4c0084c0002000c4c0184c0084c0012000120001200012000006000250130a000060082c0000600000000400164a16648000520001200006000400144a1442800052000120000600040,
  0xc6c0186c0086c0002001c6c00c6c0186c0086c004500001200006000100000001c4c0084c0005200012000060000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006,
  0x60009000006000000244c0204c0108a00006001110000600051000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c6c0086c00020,
  0x1cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac002900002500006000250000600001000060080c0000600001000060088c000060002500006000250000600001000060088c0080c,
  0x2001cac008ac0002000cac018ac008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac004900002001cac008ac0002000cac018ac008ac0002500006008ac0000600020,
  0x16648144280005200006001000010000100001000000600001000060088c0080c000060008000080008ac010aa000060002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00690,
  0xc4c0184c0084c0001200006006100166a00006000000004000052000120000600040000520001200006000400002001c6c0086c0002000c6c0186c0086c00040000400004000040000010164a0144a,
  0x2500086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00450001110001200006000100000001c4c0084c0005200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c,
  0x14428000520000600065000060000002c4c0284c012aa000060005100006000000244c0204c0128a00006001310000600051000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006,
  0x2001c8c0088c000060002001c8c00c8c0188c0088c000060004000040000010164a0144a1664814428000520000600120001200012000120000010088c0082c0000600040000010164a0144a16648,
  0x520000600065000060000002c4c0284c012aa000060005100006000000244c0204c0128a00006001310000600051000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c0000600650,
  0x86c0002001c6c00c6c0186c0086c000400004000040000010164a0144a166481442800052000060012000120001200012000001000060088c0082c0080c0000600040000010164a0144a1664814428,
  0x204c0128a00006001310000600051000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c002500002001c6c,
  0x8ac0002001cac00cac018ac008ac0002000cac018ac008ac0002001cac00cac018ac008ac002b0000250000600025000060002500006000250000600025000060002500006000b000006000000244c,
  0x12000001000060088c0082c0080c00006000a000001000ac00001000ac00000014ac000ac00000000ac0284c012aa00006004ac0000100006004ac000ac00000014ac004ac000ac008b00002001cac,
  0x128a000060013100006000510088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c0000600650000400004000040000010164a0144a16648144280005200006001200012000120,
  0x52000060012000120001200012000001000060088c0086c0082c0000600040000010164a0144a1664814428000520000600065000060000002c4c0284c012aa000060005100006000000244c0204c,
  0x186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c002500013100006000400002001c6c0086c0002001c6c00c6c0186c0086c000400004000040000010164a0144a1664814428,
  0x8c000000008c0204c0108a000060048c00001000060048c0008c00001000060048c0008c00890000450000600045000060004500006000450000600045000060004500006000900086c0002000c6c,
  0x1c8c00c8c0188c0088c0004000040000010164a0144a166481442800006000650000600080000510002000c8c0188c0088c0002001c8c00c8c0188c0088c00290000250008c000250008c000000148c,
  0x4500006000900086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500002001c6c0086c0002001c6c00c6c0186c0086c000800002001c8c0088c00020,
  0x60048c0008c008900002001c8c0088c0002001c8c00c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c0049000045000060004500006000450000600045000060004500006,
  0x2001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c000060065000080000250008c000250008c000000148c0008c000000008c0204c0108a000060048c00001000060048c0008c00001,
  0x1c6c0086c0002001c6c00c6c0186c0086c000400004000040000010164a0144a166481442800052000060006500006000000244c0204c0108a00006000510088c000060002000c8c0188c0088c00006,
  0x25000006000000284c012aa010aa00006001110164a0144a1664814428000060000002c4c0284c012aa00006000000244c0204c0108a000060005100006000000204c0128a0108a000060004000020,
  0x400004000040001000010000100000010000600040000010002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00450000010002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c,
  0x10ea010ca0000600001000060086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c006500130a000060082c0080c000060012000120001200012000006000250130a000060082c0080c00006,
  0x188c0088c000060002001c8c00c8c0188c0088c0000600450000250086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00250001000086c0130a0000600120000060086c0170a0150a0130a,
  0x10000006000400002001c6c0086c0002001c6c00c6c0186c0086c000400002001c8c0088c000060002001c8c00c8c0188c0088c0000600025010ea0088c00006000250088c010ea000060002000c8c,
  0xc8c0188c0088c0144a14428000520002001c8c00c8c0188c0088c0144a1442800052004500086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00250000520001200006001000010000100,
  0x88c0144a14428000520002000c8c0188c0088c0144a14428000520002001c8c00c8c0188c0088c0144a144280005200450000400002001c8c00c8c0188c0088c00025000060144a144280005200020,
  0x60002500006000520000600001000060009000006008140172a012ea012ca012aa000060130b00c0a00a0a00007000060204c0108a00006001110000600051000060144a14428000520002500006,
  0x18ac008ac004900002001cac008ac0002001cac00cac018ac008ac00001008ac0002000cac018ac008ac0002001cac00cac018ac008ac00290000250000600025000060002500006000250000600052,
  0x8ac010aa0000600001008ac0002000cac018ac008ac0002001cac00cac018ac008ac006900002001cac008ac0002001cac00cac018ac008ac00001008ac0002000cac018ac008ac0002001cac00cac,
  0xc6c0186c0086c000400002001c8c00c8c0188c0088c0004000040001000010000100001000000600001000060088c0080c0130a00006000800002001cac00cac018ac008ac00080008ac0000600080,
  0xc8c0188c0088c0164a16648000520002001c8c00c8c0188c0088c0164a1664800052004500086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c00250000520001200006000400002001c6c,
  0x25000060088c0164a16648000520002000c8c0188c0088c0164a16648000520002001c8c00c8c0188c0088c0164a166480005200450000400002001c8c0088c00025000060164a166480005200020,
  0x6000250000600025000060005200006000250000600052000060000100006000900000600001000060130b00c0a00a0a00007000060204c0108a00006001110000600051000060164a1664800052,
  0xcac018ac008ac0002001cac00cac018ac008ac004900002001cac008ac0002001cac00cac018ac008ac00001008ac0002000cac018ac008ac0002001cac00cac018ac008ac00290000250000600025,
  0x1cac008ac00080008ac0000600080008ac010aa0000600001008ac0002000cac018ac008ac0002001cac00cac018ac008ac006900002001cac008ac0002001cac00cac018ac008ac00001008ac00020,
  0x6000000000400002001c6c0086c000400002001c8c0088c0004000040001000010000100001000000600001000060088c0080c0130a000060008000020
]
private def s14 : State := State.mk 4 10891694197461620010121960605291315941626 16735088304144109415670540667372786776059653 1050109606135951850575 3867568 10421091766 58902371766 72620543991353351 599519182395560427576 324597781820940991120749581304580 5577908558568023293091636565021544522186752 150995011 0 [(0, 8, 1), (0, 9, 2), (0, 2, 0)]
private def w14 : List Nat := [
  0x1c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c000060045000006001310002001c6c0086c0002001c6c00c6c0186c0086c0025000e6a0e608000060007100c6a0c608000060007100006,
  0xcac018ac008ac004900002000cac018ac008ac0002001cac008ac0002001cac00cac018ac008ac00290000250000600025000060002500006000250000600090000060002001c8c0088c0000600020,
  0xc8c0188c0088c00006006500002000c8c0188c0088c000060008000080008ac000060002001cac008ac0002001cac00cac018ac008ac006900002000cac018ac008ac0002001cac008ac0002001cac,
  0x8ac0002001cac00cac018ac008ac0029000025000060000100006000060082c000060002500006000250000600090000060002001c8c0088c000060002001c8c00c8c0188c0088c000060002001c8c,
  0x800002001cac008ac0002001cac00cac018ac008ac006900002000cac018ac008ac00080008ac000060002001cac008ac0002001cac00cac018ac008ac004900002000cac018ac008ac0002001cac,
  0x2001c8c0088c000060002001c8c00c8c0188c0088c00006006500002001c6c0086c0002001c6c00c6c0186c0086c004500002000c6c0186c0086c0012000120000250130a000060082c0000600040,
  0xcac018ac008ac00290000250000600001000060080c0000600001000060088c00006000250000600001000060088c0080c000060009000006000000244c0204c0108a0000600111000060005100006,
  0x2001cac00cac018ac008ac006900002000cac018ac008ac0002001cac008ac0002001cac00cac018ac008ac004900002000cac018ac008ac0002500006008ac000060002001cac008ac0002001cac,
  0x4500011100006000400002000c6c0186c0086c0004000040000010164a0144a16428144280005200006001000010000001000060088c0080c000060008000080008ac010aa000060002001cac008ac,
  0x60005100006000000244c0204c0128a00006001310000600051000060002001c8c0088c000060002001c8c00c8c0188c0088c00006002500086c0002001c6c0086c0002001c6c00c6c0186c0086c,
  0x60004000040000010164a0144a1642814428000520000600120001200012000120000010088c0082c0000600040000010164a0144a1642814428000520000600065000060000002c4c0284c012aa,
  0x5100006000000244c0204c0128a00006001310000600051000060002001c8c0088c000060002001c8c00c8c0188c0088c00006006500002000c8c0188c0088c000060002001c8c00c8c0188c0088c,
  0x10164a0144a164281442800052000060012000120001200012000001000060088c0082c0080c0000600040000010164a0144a1642814428000520000600065000060000002c4c0284c012aa00006,
  0x1c8c0088c000060002001c8c00c8c0188c0088c00006006500086c0002001c6c0086c0002001c6c00c6c0186c0086c002500002000c6c0186c0086c0002001c6c00c6c0186c0086c000400004000040,
  0x1cac008ac0002001cac00cac018ac008ac002b0000250000600025000060002500006000250000600025000060002500006000b000006000000244c0204c0128a000060013100006000510000600020,
  0x1000ac00001000ac00000014ac000ac00000000ac0284c012aa00006004ac0000100006004ac000ac00000014ac004ac000ac008b00002000cac018ac008ac0002001cac00cac018ac008ac00020,
  0x2001c8c0088c000060002001c8c00c8c0188c0088c0000600650000400004000040000010164a0144a164281442800052000060012000120001200012000001000060088c0082c0080c00006000a0,
  0x60088c0086c0082c0000600040000010164a0144a1642814428000520000600065000060000002c4c0284c012aa000060005100006000000244c0204c0128a000060013100006000510088c00006,
  0x1c6c00c6c0186c0086c002500013100006000400002000c6c0186c0086c0002001c6c00c6c0186c0086c000400004000040000010164a0144a164281442800052000060012000120001200012000001,
  0x1000060048c0008c00001000060048c0008c00890000450000600045000060004500006000450000600045000060004500006000900086c0002001c6c0086c0002001c6c00c6c0186c0086c00020,
  0x10164a0144a164281442800006000650000600080000510002001c8c0088c0002001c8c00c8c0188c0088c00290000250008c000250008c000000148c0008c000000008c0204c0108a000060048c,
  0x2001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500002000c6c0186c0086c0002001c6c00c6c0186c0086c000800002000c8c0188c0088c0002001c8c00c8c0188c0088c0004000040,
  0x88c0002001c8c00c8c0188c0088c0002001c8c0088c0002001c8c00c8c0188c0088c00490000450000600045000060004500006000450000600045000060004500006000900086c0002001c6c0086c,
  0x1c8c00c8c0188c0088c000060065000080000250008c000250008c000000148c0008c000000008c0204c0108a000060048c00001000060048c0008c00001000060048c0008c008900002000c8c0188c,
  0x86c000400004000040000010164a0144a164281442800052000060006500006000000244c0204c0108a00006000510088c000060002001c8c0088c000060002001c8c00c8c0188c0088c0000600020,
  0x1110164a0144a1642814428000060000002c4c0284c012aa00006000000244c0204c0108a000060005100006000000204c0128a0108a00006000400002000c6c0186c0086c0002001c6c00c6c0186c,
  0x600040000010002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00450000010002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0025000006000000284c012aa010aa00006,
  0x2001c6c0086c0002001c6c00c6c0186c0086c006500130a000060082c0080c000060012000120001200012000006000250130a000060082c0080c0000600040000400004000100001000010000001,
  0xc8c0188c0088c0000600450000250086c0002001c6c0086c0002001c6c00c6c0186c0086c00250001000086c0130a0000600120000060086c0170a0150a0130a010ea010ca0000600001000060086c,
  0x86c0002001c6c00c6c0186c0086c000400002000c8c0188c0088c000060002001c8c00c8c0188c0088c0000600025010ea0088c00006000250088c010ea000060002001c8c0088c000060002001c8c,
  0x10aa00006000000244c0204c0128a0000600131001310080c000060011100006000000244c0204c0108a0000600111001110000600051000060010000100001000010000006000400002000c6c0186c,
  0x86c0002001c6c00c6c0186c0086c0025000001000060086c00001000060086c0002001c6c00c6c0186c0086c006500130a010ca0082c0080c001310082c00006001310082c00006000000284c012aa,
  0x1c6c00c6c0186c0086c0065000006000400002001c6c00c6c0186c0086c000250086c012ea000400002001c8c00c8c0188c0088c00006000010088c000060002001c8c00c8c0188c0088c0000600450,
  0x400002001c8c00c8c0188c0088c00006000010088c000060002001c8c00c8c0188c0088c0000600450012ca0086c0002001c6c00c6c0186c0086c00250000010086c00001000060086c0000600020,
  0x4500086c0002001c6c00c6c0186c0086c00250000010086c00001000060086c0002001c6c00c6c0186c0086c006500130a010ca0082c0080c00006000400002001c6c00c6c0186c0086c000010086c,
  0x186c0086c006500130a0082c0080c0000600120000400002001c6c00c6c0186c0086c000010086c000400002001c8c00c8c0188c0088c00006000010088c000060002001c8c00c8c0188c0088c00006,
  0x2001c8c00c8c0188c0088c00006000010088c000060002001c8c00c8c0188c0088c00006004500086c0002001c6c00c6c0186c0086c0025000001000060086c00001000060086c0002001c6c00c6c,
  0xc6c0186c0086c002500130a010ca000060082c0080c00006000000284c012aa010aa00006000000244c0204c0128a000060012000120000400002001c6c00c6c0186c0086c000250086c012ea00040,
  0x6000400002001c6c00c6c0186c0086c000010086c000250086c0002001c6c00c6c0186c0086c004500002001c6c00c6c0186c0086c00025012ea0086c000010086c012ea000250086c0002001c6c,
  0x186c0086c000c0000c0000010086c00006000000284c010aa00caa00006000000244c0204c00c8a00006000d10086c0002001c6c00c6c0186c0086c004500130a0082c0080c00006001200012000120,
  0x1000086c0130a00006000c0000c000001000060086c0082c00006000000284c010aa00caa00006000000244c0204c00c8a00006000d10086c0002001c6c00c6c0186c0086c006500002001c6c00c6c,
  0xc6c0186c0086c00450001000086c0130a00006000000444c0130a010ea010ca000060086c0002001c6c00c6c0186c0086c006500130a0082c0080c001110080c00006001110080c000060010000040,
  0x6500006000c000025000060002500eca0086c00006000000244c0204c00c8a00006000d1000060005100006000250088c000060002001c8c00c8c0188c0088c00006002500086c010ca0002001c6c,
  0x4500086c0002001c6c00c6c0186c0086c002500013100006000400002001c6c00c6c0186c0086c000400002001c8c00c8c0188c0088c00006000e00182c008350164a0144a16428144280005200006,
  0x4500002001c6c00c6c0186c0086c00040000010088c000060002001c8c00c8c0188c0088c00006006500002001c8c00c8c0188c0088c00006000010088c000060002001c8c00c8c0188c0088c00006,
  0x82c00006000000244c0204c0128a00006000400002001c6c00c6c0186c0086c0004000001000060088c000060002001c8c00c8c0188c0088c0000600650010ca0086c0002001c6c00c6c0186c0086c,
  0x65000030000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00830001310130a0082c0080c000060012000120000060002500006,
  0x6004500002001cac00cac018ac008ac0000600001008ac000060002001cac00cac018ac008ac00006002500088c000000444c0170a0150a0130a010ca000060088c0002001c8c00c8c0188c0088c,
  0x8ac000060002001cac00cac018ac008ac00006004500088c0002001c8c00c8c0188c0088c00250000400002001cac00cac018ac008ac0000600001008ac010ca000060002001cac00cac018ac008ac,
  0x2001c8c00c8c0188c0088c000400002001cac00cac018ac008ac0000600001008ac010ca000060002001cac00cac018ac008ac00006004500088c000400002001cac00cac018ac008ac0000600001,
  0x170a0150a0130a0011200006010ca00006008ac000060002001cac00cac018ac008ac0045000070000000148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c0087000040,
  0x10ca000060004000025008ac000000446c0444c0082c0170a0150a0130a0011200006008ac000060002001cac00cac018ac008ac006500002001cac00cac018ac008ac00025008ac000000446c0444c,
  0x148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c0087000060000000448c0446c0444c0170a0150a00112000060130a000060000004c8c04c4c00132000060130a,
  0x2001cac00cac018ac008ac006500002001cac00cac018ac008ac00025008ac000000448c0444c0170a0150a0130a0011200006010ca00006008ac000060002001cac00cac018ac008ac0045000070,
  0x448c0444c0170a0150a010ca00112000060130a000060000004c8c04c4c00132000060130a010ca000060004000025008ac000000448c0444c0082c0170a0150a0130a0011200006008ac00006,
  0x60086c0002001c6c00c6c0186c0086c0065000006000000244c0204c0128a0000600020000000446c0444c0170a0150a010ca000060130a000060000004c6c04c4c000060130a010ca0000600060,
  0x600025000060000100006010ca000060002500006000b00086c010ca0002001c6c00c6c0186c0086c0045000100000060086c0130a012aa00006000250086c000000444c0170a0150a0130a010ca,
  0x148c0048c0008c008b0000000088c0444c0170a0150a0130a010ca00006000010088c000000088c0304c010ca000060002001c8c00c8c0188c0088c006b0000250000600001000060130a010ca,
  0x120001200000600025010ca000060082c00006000400002001c6c00c6c0186c0086c000250086c000a0000010008c000000148c0008c00001000060048c0008c000000008c0284c012aa000060048c,
  0x82c0080c001110082c00006000000284c012aa010aa00006000000244c0204c0128a00006001310080c0000600111001310080c000060011100006000000244c0204c0108a00006001000010000100,
  0x88c00006004500086c0002001c6c00c6c0186c0086c0025000120000060086c0130a010ea010ca010aa0000600001000060086c00001000060086c0002001c6c00c6c0186c0086c006500130a010ca,
  0x12000025000060082c00006000400002001c6c00c6c0186c0086c000250086c000400002001c8c00c8c0188c0088c0000600025010ea0088c00006000010088c010ea000060002001c8c00c8c0188c,
  0x120000060086c0170a0150a0130a010ca010aa00006000250086c00001000060170a0150a0130a010ca010aa000060086c0002001c6c00c6c0186c0086c006500130a0082c0080c000060012000006,
  0x1c8c00c8c0188c0088c006900002500006010a400a0a00007000060130a0000600001000060130a010ca00006000250000600025000060002500006000900086c0002001c6c00c6c0186c0086c00250,
  0x108c000000048c0108c0008c00890000000088c04c4c0130a0000600120000060088c0170a0150a0130a010ca010aa00006000010088c00001000060170a0150a0130a010ca010aa000060088c00020,
  0x284c012aa010aa00006000000244c0204c0128a0000600100000400002001c6c00c6c0186c0086c000250086c00080000250008c000000148c0008c000250008c000000048c0108c0008c000000048c,
  0x150a0130a010ea010ca000060086c0002001c6c00c6c0186c0086c006500130a000060082c0080c0000600100001000012000006001200012000006000250130a010ca000060082c0080c0000600000,
  0x188c0088c0000600250010ea010ca0086c000250086c010ca0002001c6c00c6c0186c0086c00450001000086c0130a0000600120000060086c0170a0150a0130a010ea010ca0000600001000060170a,
  0x8ac002900002500006008140170a0150a010ea010ca00a0a00007000060130a0000600001000060130a010ea010ca00006000250000600025000060009000006000250088c000060002001c8c00c8c,
  0x6008ac0002001cac00cac018ac008ac006900002001cac00cac018ac008ac00025008ac0002001cac00cac018ac008ac004900002001cac00cac018ac008ac00025008ac0002001cac00cac018ac,
  0x600051000060010000100000400002001c6c00c6c0186c0086c000400002001c8c00c8c0188c0088c000060008000080008ac0130a0000600080008ac0170a0150a0130a010ea010ca0000600001,
  0x18ac008ac00001008ac002900164a0144a164281442800052000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c000060045000006001310002001c6c00c6c0186c0086c00250,
  0x2001c8c00c8c0188c0088c00006006500002001c8c00c8c0188c0088c0164a164280005200006000800002001cac00cac018ac008ac00001008ac00490000800008000080000900002001cac00cac,
  0x86c0082c00006000400008000001008ac00690000800008000080000900002001cac00cac018ac008ac00001008ac002900164a0144a164281442800052000060002001c8c00c8c0188c0088c00006,
  0x1110164a0144a164281442800052000060002001c8c00c8c0188c0088c00006006500002001c6c00c6c0186c0086c004500002001c6c00c6c0186c0086c0012000120000650130a012ea012ca00006,
  0x400002001c6c00c6c0186c0086c00040001000010000001000060088c0086c0080c000060008000001008ac00690000800008000080000900002001cac00cac018ac008ac00001008ac0049000006,
  0x188c0088c0005200006006500002001c8c00c8c0188c0088c00052000060002001c8c00c8c0188c0088c0005200006004500086c0002001c6c00c6c0186c0086c002500144a14428000060005100051,
  0x6000400002001c6c00c6c0186c0086c000400002001c8c00c8c0188c0088c0005200006006500086c0002001c6c00c6c0186c0086c004500002001c6c00c6c0186c0086c000400002001c8c00c8c,
  0x10086c0002001c6c00c6c0186c0086c00250000010086c0002001c6c00c6c0186c0086c004500080c00006000000204c0128a0108a0000600111000060013100006001310164a0144a1642814428,
  0x1c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500082c000060010000100000010082c0080c000060004000040000010088c00052000060002001c8c00c8c0188c0088c000520000600650,
  0x1c8c00c8c0188c0088c00052000060002001c8c00c8c0188c0088c000520000600650012ca0086c000010086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00250000010086c00020,
  0x11100006001110164a0144a1642814428000060012000120001200000600001000060082c0080c00006001200012000001008350130a0082c0080c000060004000040000010088c000520000600020,
  0x1c8c00c8c0188c0088c000520000600650000010086c0002001c6c00c6c0186c0086c00450000010086c0002001c6c00c6c0186c0086c002500082c00006000000204c0128a0108a000060013100006,
  0xc6c0186c0086c00450000010086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c002500080c000060012000120000010082c0080c000060004000040000010088c000520000600020,
  0x4000040000010088c00052000060002001c8c00c8c0188c0088c00052000060002001c8c00c8c0188c0088c000520000600650010ca0086c000010086c0002001c6c00c6c0186c0086c0002001c6c,
  0x6004500086c0002001c6c00c6c0186c0086c002500164a0144a164281442800006000400010000100001000000600001000060082c0080c00006001000010000001008150130a0082c0080c00006,
  0x6006500086c0002001c6c00c6c0186c0086c0045000040000010088c00052000060002001c8c00c8c0188c0088c000520000600650000010088c00052000060002001c8c00c8c0188c0088c00052,
  0x40000400004000040000010088c00052000060002001c8c00c8c0188c0088c00052
]
private def s15 : State := State.mk 4 2658455991589179284747540339521442042 11157179745576086122578904102351242253872901 951036943721102415 3867568 757411254 58902371766 72620543991349254 0 324597781820940991120749564527360 0 150994946 0 [(0, 8, 1), (0, 9, 2)]
private def w15 : List Nat := [
  0xe6a0e608000060007100c6a0c60800006000180007100006000710001200006000100000000c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c0001200006006100162a0142a00006,
  0x60002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006004500002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c002500000600071,
  0x18ac008ac0002001cac008ac0002000cac018ac008ac002900002500006000250000600025000060002500006000250000600025000060009000006000000244c0204c0108a00006001110000600051,
  0x2001cac008ac0002000cac018ac008ac006900002000cac018ac008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac004900002000cac018ac008ac0002001cac00cac,
  0x1642814428000520000600100001000010000025000060130a0000600065000060006500006001110000600100001000010000025000060130a000060008000080008ac0000600080008ac010aa00006,
  0x2001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060004000040000010164a0144a,
  0x2000cac018ac008ac002900002500006000250000600001000060088c0000600001000060082c00006000250000600025000060009000006000000244c0204c0108a0000600111000060005100006,
  0xcac018ac008ac0002001cac00cac018ac008ac00080008ac010aa000060002001cac008ac0002000cac018ac008ac004900002000cac018ac008ac0002001cac00cac018ac008ac0002001cac008ac,
  0x1000060088c0082c0000600065000060006500006001110000600100001000010000001000060088c0082c000060008000080008ac000060002001cac008ac0002000cac018ac008ac0069000020,
  0x2000c6c0186c0086c0002001c6c00c6c0186c0086c004500002000c6c0186c0086c0002001c6c00c6c0186c0086c000400004000040000010164a0144a16428144280005200006001000010000100,
  0x25000060009000006000000244c0204c0108a00006001110000600051000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c6c0086c,
  0x8ac0002001cac00cac018ac008ac0002500006008ac000060002001cac008ac0002000cac018ac008ac002900002500006000250000600001000060080c0000600001000060088c000060002500006,
  0x80008ac010aa000060002001cac008ac0002000cac018ac008ac006900002000cac018ac008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac004900002000cac018ac,
  0x4000040000010164a0144a1642814428000520000600100001000010000001000060088c0080c0000600065000060006500006001110000600100001000010000001000060088c0080c0000600080,
  0x1c8c00c8c0188c0088c00006004500086c0002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0025000006000400002000c6c0186c0086c0002001c6c00c6c0186c0086c00040,
  0xeaa00006000000204c00e8a00006000f10000600051000060005100006000000244c0204c0108a0000600111000060005100131000060002001c8c0088c000060002000c8c0188c0088c0000600020,
  0x4900002001cac00cac018ac008ac000010002001cac008ac0002000cac018ac008ac002900000100006000010000600001000060000100006000010000600001000060009000006000000284c010aa,
  0x5200006000e0000e0000010000600080000010000100006000010002001cac008ac0002000cac018ac008ac006900002001cac00cac018ac008ac000010002001cac008ac0002000cac018ac008ac,
  0x12ea010ea0086c0082c00006000650000600065000060006500006000f100006001000010000100000010088c0080c00006000010164a0144a164281442800052000060006500006000010144a14428,
  0x6006500002001c8c00c8c0188c0088c00006001200012000120000250130a012ea0082c0080c000060004500006000450000600040000010164a0144a16428144280005200006000e0000e000025,
  0x6000f1000520000600051000060005100006000000244c0204c0108a0000600111000060005100131000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c,
  0x8ac000010002001cac008ac0002000cac018ac008ac002900000100006000010000600001000060000100006000010000600001000060009000006000000284c010aa00eaa00006000000204c00e8a,
  0x5200006000e0000e000001000060008000001000010002001cac008ac0002000cac018ac008ac006900000100006000010002001cac008ac0002000cac018ac008ac004900002001cac00cac018ac,
  0x86c0082c00006000650000600065000060006500006000f10000600100001000010000001000060088c0082c0080c00006000010164a0144a164281442800052000060006500006000010144a14428,
  0x6001310000600051001110000600120001200012000001000060088c0082c0080c000060004500006000450000600040000010164a0144a16428144280005200006000e0000e000001000060088c,
  0x6008ac012aa000060002001cac008ac0002000cac018ac008ac002900002500006001200086c0080c0000600025000060002500006000250000600025000060009000006000000244c0204c0128a,
  0x8b00002001ccc00ccc008cc0002001ccc008cc002b0000060005100000014ac000ac00000004ac010ac00000004ac010ac000ac00000004ac010ac000ac008900002001cac00cac018ac008ac00025,
  0x4cc010cc000cc00000014cc004cc010cc000cc00ab0000a0000a0000a0000a0000a0000b000001000cc00000014cc000cc00000004cc010cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x60088c0082c0080c000060008000001000ac000010164a0144a164281442800052000060006500006000a000001000cc00000014cc000cc00000004cc010cc00000004cc010cc000cc00000014cc,
  0x4500006000450000600040000010164a0144a16428144280005200006000e0000e000001000060088c0086c0082c00006000650000600065000060006500006000f10000600120001200012000001,
  0x510088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006004500011100006001310004000100001000010000001000060088c0082c0080c00006,
  0xc8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c8c00c8c0188c0088c0000600040000010164a0144a164281442800052000060006500006000000244c0204c0128a00006,
  0x60011100006000000204c0128a0108a000060004000040000010164a0144a164281442800052000060006500006000000244c0204c0128a00006000510088c000060002001c8c0088c0000600020,
  0x1c8c00c8c0088c000250088c0002001c8c0088c0002001c8c00c8c0088c0002001c8c00c8c0088c00006004b00002001c8c00c8c0088c000250088c0002001c8c0088c0002001c8c00c8c0088c002b0,
  0x128a0000600051000a0000a0000a0000a0000a000006000a0000b000045000060088c0128a00006000250088c0002001c8c0088c0002001c8c00c8c0088c0002001c8c00c8c0088c00006006b000020,
  0x6001310000600100001000010000006000250130a000060082c0080c000060010000100000250130a0082c0080c000060004000040000010164a0144a164281442800006000a0000000244c0204c,
  0x600025000060002500006001110000600025012ea0088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c0000600450012ea0086c0082c0000600131,
  0x60088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c8c00c8c0188c0088c000060010000100001000000600025000060130a,
  0x188c0088c000060002001c8c00c8c0188c0088c00006006500130a0082c00006000400010000100001000000600001000060088c0082c00006000250000600025000060011100006012e4012ca012aa,
  0x250088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c0000600450001200088c0130a00006000250088c000060002001c8c0088c000060002000c8c,
  0x2000cac018ac008ac0029000025000060002500c0a00a0a00007044ac000060130a000060000104cac0172a0152a012ca012aa000060130a000060002500006000250000600025000060009000006,
  0x1cac008ac0002000cac018ac008ac006900002001cac00cac018ac008ac00025008ac0002001cac008ac0002000cac018ac008ac004900002001cac00cac018ac008ac00025008ac0002001cac008ac,
  0x88c000060004000040008340180c008150164a0144a164281442800052000060006500006000800005100080008ac0172a0152a0130a012ca012aa0000600080008ac0130a0000600025008ac00020,
  0x2500006000250088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006004500130a012ea0086c0082c0000600120000400002001c8c00c8c0188c,
  0x12000040001200088c0130a0000600001000060088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c8c00c8c0188c0088c00006,
  0xc8c0188c0088c000060002500006000250088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006004500130a012ea000060086c0082c0000600120,
  0x86c0012000120001200000600040001200088c0130a0000600001000060088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c8c,
  0x88c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500086c0002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c004500002001c6c00c6c0186c,
  0xcac018ac008ac0049000025000060002500006001000086c0082c000060002500006000250000600025000060009000006000000244c0204c0108a0000600111000060005100131000060002001c8c,
  0x2001ccc008cc004b0000060005100000004ac010ac00000004ac010ac000ac00000004ac010ac000ac008900002001cac00cac018ac008ac0002500006008ac010aa000060002001cac008ac00020,
  0x4cc010cc000cc00ab0000a0000a0000a0000a0000a0000b000001000cc00000014cc000cc00000004cc010cc00000004cc010cc000cc00000014cc004cc010cc000cc008b00002001ccc00ccc008cc,
  0x14ac000ac000010164a0144a164281442800052000060006500006000a000001000cc00000014cc000cc00000004cc010cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x16428144280005200006000e0000e000001000060088c0086c0080c00006000650000600065000060006500006000f10000600100001000010000001000060088c0082c0080c000060008000001000ac,
  0x600051000060005100006000000244c0204c0128a00006001310000600051001110000600120001200012000001000060088c0082c0080c000060004500006000450000600040000010164a0144a,
  0x1cac008ac0002000cac018ac008ac002900000100006000010000600001000060000100006000010000600001000060009000006000000284c012aa00eaa00006000000204c00e8a00006000f100052,
  0xe000001000060008000001000010002001cac008ac0002000cac018ac008ac006900002001cac00cac018ac008ac000010002001cac008ac0002000cac018ac008ac0049000001000060000100020,
  0x650000600065000060006500006000f10000600120001200012000001000060088c0082c0080c00006000010164a0144a164281442800052000060006500006000010144a144280005200006000e0,
  0x6006500004000100001000010000001000060088c0082c0080c000060004500006000450000600040000010164a0144a16428144280005200006000e0000e000001000060088c0086c0080c00006,
  0xf1000520000600051000060005100006000000244c0204c0108a00006001110000600051001310088c000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c,
  0x10002001cac008ac0002000cac018ac008ac002900000100006000010000600001000060000100006000010000600001000060009000006000000284c010aa00eaa00006000000204c00e8a00006,
  0x6000e0000e00000100006000800000100001000060002001cac008ac0002000cac018ac008ac006900002001cac00cac018ac008ac000010002001cac008ac0002000cac018ac008ac0049000001,
  0x80c00006000650000600065000060006500006000f10000600100001000010000001000060088c0086c0080c00006000010164a0144a164281442800052000060006500006000010144a1442800052,
  0x60013100006001110000600120001200012000001000060088c0082c0080c000060004500006000450000600040000010164a0144a16428144280005200006000e0000e000001000060088c0082c,
  0x25008ac0002001cac008ac0002000cac018ac008ac00290000650000600001000060088c0082c012ea000060080c000060006500006000650000600065000060009000006000000204c0128a0108a,
  0x1cac008ac0002000cac018ac008ac006900002001cac00cac018ac008ac00025008ac0002001cac008ac0002000cac018ac008ac004900002001cac00cac018ac008ac0004500006008ac012aa00006,
  0x10ea010ca010aa000060088c0080c00111010ea0086c0080c00006001110000600111000060012000120001200000601304012ea012ca0108a000060088c0082c0080c000060008000025008ac00020,
  0x100001000000601304010ea010ca000060088c0086c0080c00006001000010001304010ea010aa000060088c0086c0080c000060010001304010ca010aa000060088c0080c00006000250000601304,
  0x88c000060002000c8c0188c0088c000060045000006001310002001c6c0086c0002000c6c0186c0086c0025000e6a00c6a0e6080c6080000600060000400002001c6c00c6c0186c0086c0004000100,
  0x204c0128a0000600cac008ac004900002001cac00cac008ac0002001cac008ac000000244c0284c0204c0128a0000600cac008ac002900000600051000060002001c8c0088c000060002000c8c0188c,
  0x14428000520000600065000060008000080008ac000060002001cac008ac0008000cac008ac006900008000080000800008000080000900002001cac00cac008ac0002001cac008ac000000244c0284c,
  0xcac008ac002900000600051000060002001c8c0088c000060002000c8c0188c0088c000060002000c8c0188c0088c00006006500002001c8c00c8c0188c0088c0000600040000010164a0144a16428,
  0x1cac00cac008ac0002500006008ac000060002001cac008ac000000244c0284c0204c0128a0000600cac008ac004900002001cac00cac008ac0002001cac008ac000000244c0284c0204c0128a00006,
  0x120000250130a000060082c000060004000040000010164a0144a164281442800052000060006500006000800002001cac008ac0008000cac008ac0069000080000800008000080000800009000020,
  0x111000060005100006000510000600051000060002001c8c0088c000060002000c8c0188c0088c00006006500002001c6c0086c0002000c6c0186c0086c004500002001c6c00c6c0186c0086c00120,
  0x8ac0002001cac008ac0002001cac008ac000010000600cac008ac004900002001cac00cac008ac0002500006008ac000060002001cac008ac0002001cac008ac000010000600cac008ac0029000006,
  0x52000060010000100001000000600001000060088c0080c00006000800002001cac008ac0002001cac008ac0008000cac008ac00690000800008000080000800008000080000900002001cac00cac,
  0x186c0086c0004000040000010164a0144a16428144280005200006000400010000100001000000600001000060088c0080c00006000650000600065000060011100006000010164a0144a1642814428,
  0x60144a144280005200025000060088c0144a14428000520002000c8c0188c0088c0144a1442800052004500086c0002000c6c0186c0086c0025000052000120000600060000400002001c6c00c6c,
  0x6000250086c000060005300006000010204c00c8a00006000d1000060002500a0a00007000060204c0108a0000600111000060002500e6a0e6080000600071000060007100006000710000600051,
  0x400006000060000600002500e6a0e6080000600060000600002500e6a0e6080000600060001000010000100001000000600001000060088c0080c00006000c0000c0000c000001000060086c0082c,
  0x111000060002500e6a0e6080000600071000060007100006000710000600051000060088c0144a14428000520002000c8c0188c0088c0144a144280005200450000400002000c8c0188c0088c00040,
  0x1000060086c0082c00006000c0000c0000c000001000060088c0080c00006000250088c000060005300006000010204c00c8a00006000d1000060002500a0a00007000060204c0128a0000600131,
  0x2500e6a0e608000060006000100000060010000006001000000600100000060000100006000010000602cac0284c00052000060000100006024ac0204c00052000060012000120001200012000006,
  0x128a0000600131000060000200006020ac0204c0108a0000600111000060007100006000500000600051000060144a144280005200040000400006000060000600002500e6a0e608000060006000060,
  0x7100c6a0c60800006000710000600100001000010000001000060088c0080c0130a00006001200000600120000060012000001000060086c0082c0130a0000600085000060000200006020ac0204c,
  0x1ccc008cc0002000ccc018cc008cc004b00002001ccc00ccc018cc008cc0002001ccc00ccc018cc008cc00001008cc0002001ccc008cc0002000ccc018cc008cc002b0000060000100e6a0e60800006,
  0x8cc000010002001ccc008cc00290000010000600001000060000100006000010000600001000060009000006001110002001ccc00ccc018cc008cc0002001ccc00ccc018cc008cc00001008cc00020,
  0x8cc0000100006000010002001ccc008cc0002001ccc00ccc008cc006900002001ccc00ccc008cc0002001ccc00ccc008cc000010002001ccc008cc004900002001ccc00ccc008cc0002001ccc00ccc,
  0x6020ac0204c0108a000060011100006000710000600060000600000100e6a00c6a0e6080c6080000600060000600006000100001000010000100000060000100006000a0000800002001ccc00ccc,
  0x8cc00025008cc00025008cc0002001ccc00ccc008cc002b000065000060006500006000650000600001000060086c0082c0130a000060008500006000b00000600001000060130b00c6b00a0a00007,
  0x8cc00025008cc0002001ccc00ccc008cc006b0000010000600ccc008cc001400000600ccc008cc00025008cc00025008cc0002001ccc00ccc008cc004b0000010000600ccc008cc001400000600ccc,
  0x4000040000600006000060000010000600e6a00c6a0e6080c60800006001000010000100001000000600001000060088c0080c0130a00006000a0000a00000600ccc008cc000a0008cc0000600025,
  0x400002000c6c0186c0086c000400002000c8c0188c0088c
]
private def s16 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 12909647 3867568 3510 58902408630 0 0 0 0 0 0 []
private def w16 : List Nat := [
  0xc208000060003100a2a0a20800006000310082a0820800006000310182c0082c0000001c2c00c2c0182c0082c004100180c0080c0000001c0c00c0c0180c0080c0021000e0a00c0a00a0a0080a00006,
  0x1c6c00c6c0186c0086c002500084c0005200012000060000001c4c00c4c0184c0084c000120000600610000060005100006000710000600071000060007100e2a0e2080000600031000060007100c2a,
  0x60002001cac00cac018ac008ac00006006500002001c8c00c8c0188c0088c00450000400004000001000060002001cac00cac018ac008ac00006004500002001c8c00c8c0188c0088c0065000020,
  0xc8c0188c0088c00006002500086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c0045000006000000244c0204c0108a00006001110011100012000060001000040000400004000001,
  0x186c0086c006500004000025000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c0000600650000010088c0000600025000060002001c8c00c8c0188c0088c000060002001c8c,
  0x244c0204c0108a0000600100001000004000040000250088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006002500002001c6c00c6c0186c0086c0002001c6c00c6c,
  0x88c00006006500002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c00450000250086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c002500013100006001110000600000,
  0x10000100001000012000006001200012000006000000284c012aa010aa00006000000244c0204c0128a0000600040000250086c000400002001c8c00c8c0188c0088c000060002001c8c00c8c0188c,
  0x148c0048c0108c0008c00830000010208c000200248c0208c001000208c000200208c00030000060204c0128a000060013100006000510002001c6c00c6c0186c0086c0025000052000120000600100,
  0x100006000500002001c8c00c8c0188c0088c004500086c0004000040001200012000120000250130a000060086c0082c0000600020000010008c001400008c000200008c00001000060008c00000,
  0x184c0084c004500000600111001110146a000060004000040000400002001c4c00c4c0184c0084c004500002001c4c00c4c0184c0084c002500164a0144a00006000000004000040000400000100006,
  0xc6c0186c0086c000120000600610000250005200012000060001300006000250001200006000100084c0002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c0002001c4c00c4c,
  0x250000120000600010000400084c0005200012000060000001c4c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000000002500052000120000600013000060000001c6c,
  0x2000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002000c6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c,
  0x1c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c004500130a0082c0080c0000600000000400005200012000060004000052000120000600040000250086c0002001c6c0086c00040,
  0x1000004000001000060084c0002001c4c0084c001000084c0130a000060002000c4c0184c0084c0002001c4c00c4c0184c0084c0000001c4c00c4c0184c0084c000120000600650000010084c00020,
  0xc6c0186c0086c0002001c6c00c6c0186c0086c0002001c6c00c6c0186c0086c004500002000c4c0184c0084c0002001c4c00c4c0184c0084c0002001c4c00c4c0184c0084c00250000060010000100,
  0x130a00006001200012000120001200000600025000060084c0082c0130a00006000c0000060084c0082c0172a0000600e0a00c0a00a0a00007000060130b0128a0108a0000600131000060011100020,
  0x86c0164a0005200012000060000001c6c0086c0144a146480005200012000060000001c6c00c6c0186c0086c000120000600610000250086c0002001c6c0086c001000010000100000250086c0080c,
  0x82c000060088c000060006500006000650000600090000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c000060065000012000060001000040,
  0x2000cac018ac008ac0002001cac00cac018ac008ac0049000025008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac002900006500006000650000600001000060084c,
  0x400164a000520001200006000400144a14648000520001200006000400008000080008ac000060002000cac018ac008ac0002001cac00cac018ac008ac0069000025008ac0002001cac008ac,
  0x1c6c00c6c0186c0086c00450000120000600010000400084c0005200012000060000001c4c0084c0005200012000060000001c4c00c4c0184c0084c000120000600610000250084c0002001c4c0084c,
  0x650000600090000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002000c6c0186c0086c0002001c6c00c6c0186c0086c00020,
  0x25008ac0002001cac008ac0006500006008ac000060002000cac018ac008ac0002001cac00cac018ac008ac002900006500006000650000600001000060082c0172a000060080c000060006500006,
  0x250086c0002001c6c0086c00040000800002000cac018ac008ac0002001cac00cac018ac008ac0069000025008ac0002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac00490,
  0x1c4c0084c0005200012000060000001c4c00c4c0184c0084c0001200006006100166a0146a00006001000010000100001000000600000000400005200012000060004000052000120000600040,
  0xc8c0188c0088c000060002001c8c00c8c0188c0088c000060002001c8c00c8c0188c0088c000060045000006001310002000c6c0186c0086c0002001c6c00c6c0186c0086c00250000120000600010,
  0x18ac008ac0002001cac00cac018ac008ac004900002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac002900002500006000250000600025000060002500006000900000600020,
  0x88c000060002001c8c00c8c0188c0088c00006006500002001c8c0088c000060008000080008ac000060002000cac018ac008ac0002001cac00cac018ac008ac006900002001cac008ac0002000cac,
  0x2000cac018ac008ac0002001cac00cac018ac008ac0029000025000060000100006000060082c000060002500006000250000600090000060002000c8c0188c0088c000060002001c8c00c8c0188c,
  0x600040000800002000cac018ac008ac0002001cac00cac018ac008ac006900002001cac008ac00080008ac000060002000cac018ac008ac0002001cac00cac018ac008ac004900002001cac008ac,
  0x60002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002000c6c0186c0086c0002001c6c00c6c0186c0086c004500002001c6c0086c0012000120000250130a000060082c,
  0x1cac00cac018ac008ac00290000250000600001000060080c0000600001000060088c00006000250000600001000060088c0080c000060009000006000000244c0204c0108a00006001110000600051,
  0x8ac0002001cac00cac018ac008ac006900002001cac008ac0002000cac018ac008ac0002001cac00cac018ac008ac004900002001cac008ac0002500006008ac000060002000cac018ac008ac00020,
  0x250000520001200006000400002001c6c0086c0004000040000010164a0144a16648146480005200006001000010000001000060088c0080c000060008000080008ac010aa000060002000cac018ac,
  0x1c8c0088c00025000060144a14648000520002000c8c0188c0088c0144a14648000520002001c8c00c8c0188c0088c0144a1464800052004500002000c6c0186c0086c0002001c6c00c6c0186c0086c,
  0x86c004500002001c4c0084c0002000c4c0184c0084c0002001c4c00c4c0184c0084c002500166a00e6a0e608000060001800006000710142a000060006000000000400002001c6c0086c0004000020,
  0x5200012000060000001c8c00c8c0188c0088c0144a144280005200012000060000001c8c00c8c0188c0088c0001200006006100002001c6c0086c0002000c6c0186c0086c0002001c6c00c6c0186c,
  0x2500006000250000600025000060002500006000250000600001000060009000006000000248c0208c0108a0000600111000060005100006000510001200006000100000001c8c0088c0164a16648,
  0x8ac0002000cac018ac008ac0002000cac018ac008ac004900002001cac008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac0002000cac018ac008ac002900002500006,
  0x130a000060008000080008ac0000600080008ac010aa000060002001cac008ac0002000cac018ac008ac0002000cac018ac008ac006900002001cac008ac0002001cac00cac018ac008ac0002001cac,
  0x40001000010000100001000000600025000060130a000060006500006000650000600111000060004000040000010164a0144a1664814428000520000600100001000010000100000060002500006,
  0x1c6c00c6c0186c0086c0001200006006100002001c6c0086c0002001c6c00c6c0186c0086c0000000025000060164a1664800052000120000600025000060144a144280005200012000060004000040,
  0x188c0088c000060002001c8c00c8c0188c0088c00006006500001200006000100000001c6c0086c0164a166480005200012000060000001c6c00c6c0186c0086c0144a1442800052000120000600000,
  0x60088c0000600001000060082c000060002500006000250000600001000060009000006000000246c0206c0108a000060011100006000510000600051000060002001c8c0088c000060002000c8c,
  0x18ac008ac0002000cac018ac008ac004900002001cac008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac0002000cac018ac008ac002900002500006000250000600001,
  0x80008ac000060002001cac008ac0002000cac018ac008ac0002000cac018ac008ac006900002001cac008ac0002001cac00cac018ac008ac00080008ac010aa000060002001cac008ac0002000cac,
  0x600001000060088c0082c000060006500006000650000600111000060004000040000010164a0144a16648144280005200006001000010000100001000000600001000060088c0082c0000600080,
  0x1200006006100002001c4c0084c0002001c4c00c4c0184c0084c00000000400164a16648000520001200006000400144a144280005200012000060004000040000400004000100001000010000100,
  0x2000c6c0186c0086c0002001c6c00c6c0186c0086c004500001200006000100000001c4c0084c0005200012000060000001c4c00c4c0184c0084c0005200012000060000001c4c00c4c0184c0084c,
  0x9000006000000244c0204c0108a000060011100006000510000600051000060002001c8c0088c000060002000c8c0188c0088c000060002001c8c00c8c0188c0088c00006006500002001c6c0086c,
  0x8ac000060002001cac008ac0002000cac018ac008ac0002000cac018ac008ac002900002500006000250000600001000060080c0000600001000060088c00006000250000600025000060000100006,
  0x8ac006900002001cac008ac0002001cac00cac018ac008ac0002001cac008ac0002000cac018ac008ac0002000cac018ac008ac004900002001cac008ac0002001cac00cac018ac008ac0002500006,
  0x10164a0144a16648144280005200006001000010000100001000000600001000060088c0080c000060008000080008ac010aa000060002001cac008ac0002000cac018ac008ac0002000cac018ac,
  0x6000400002001c6c0086c0002001c6c00c6c0186c0086c00040000400004000040001000010000100001000000600001000060088c0080c000060006500006000650000600111000060004000040,
  0x200002000018000600006000060000600000000040000520001200006000400005200012
]
set_option maxHeartbeats 0 in
private lemma start0 : (orbits4Lo.take 13).map (fun o => mkBase 4 o.1 o.2) = [s0, s1, s2, s3, s4, s6, s7, s8, s9, s10, s11, s12, s16] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkOrbits 4 (orbits4Lo.take 13) certs = true := by
  have h0 : chkP s0 140 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 277 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 223 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 1114 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 937 w4 [] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_nil _)
  have h5 : chkP s5 2503 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 142 w6 [s5] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩)
  have h7 : chkP s7 435 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 578 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 517 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 540 w10 [] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_nil _)
  have h11 : chkP s11 633 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  have h12 : chkP s12 845 w12 [] = true := by decide +kernel
  have r12 : CanRefute s12 := chkP_sound h12 (List.forall_mem_nil _)
  have h13 : chkP s13 4441 w13 [] = true := by decide +kernel
  have r13 : CanRefute s13 := chkP_sound h13 (List.forall_mem_nil _)
  have h14 : chkP s14 2798 w14 [] = true := by decide +kernel
  have r14 : CanRefute s14 := chkP_sound h14 (List.forall_mem_nil _)
  have h15 : chkP s15 2955 w15 [s14] = true := by decide +kernel
  have r15 : CanRefute s15 := chkP_sound h15 (List.forall_mem_cons.mpr ⟨r14, List.forall_mem_nil _⟩)
  have h16 : chkP s16 1809 w16 [s13, s15] = true := by decide +kernel
  have r16 : CanRefute s16 := chkP_sound h16 (List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r15, List.forall_mem_nil _⟩⟩)
  apply exists_orbits 4
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_cons.mpr ⟨r11, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_cons.mpr ⟨r16, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 :=
  out0
