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

private def s0 : State := State.mk 4 649037126673841739270189430034682 11168076753440028413661200454430991773642501 65442997986102555633 12635150 5589515702 58902109622 9224497936761619200 0 2658456150026156774336289307653832704 0 1090519056 0 [(1, 8, 2), (1, 10, 3)]
private def w0 : List Nat := [
  0x250164a000060006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c006700084c0000001c4c00c4c0184c0084c00850000060011100111000060005100006,
  0x60008c00270000320000600030000600006c000f2000720003200006000000048c0108c0046c0006c000720003200006000000148c0008c0046c0006c000f200032000060023000001000060006c,
  0x164a00006000ac0000600000004ac010ac000ac0000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac0000600470000250008c000200286c000060048c0008c000200206c0108a,
  0x60148a0108a00006001510084c0002000c4c0184c0084c0002001c4c0084c0002000060000720003200006000000048c0108c0008c00072000320000600060000600000100006000ac0000600001,
  0x60086c0000000c6c0186c0086c0000001c6c0086c00810000250166b000060206c000000246c0206c001200206c000000246c0206c000000246c0206c00010000060150b0106a00c0a00a0a00007,
  0x3200006002700000600151000060000000160000060084c0002c0152a000060084c000060086c000000086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c00a1000025,
  0x14aa00006002650006c00145000060046c0006c0108400c8b00a8b0106a00c0a0080a00007000060046c0006c014a400cab00c8b00a8b00c0a00a0a00007000060108a000060006c000200046c0006c,
  0x140000250150a000060084c0002c0000600060000250006c002650006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c00670000250006c0000200006014ca,
  0x72000320000600001000060046c0006c000720003200006000200046c0006c00032000060023000006000250168a0108a00006001710084c001400014000006001400014000006001400014000006,
  0xa5000025000250000600025002500007200032000060002500072000320000600025000060000600032000060003000001000060108a000060108a00e0a00c0a0080a0000700006016aa000060006c,
  0x2c0000c00006000400016000160000060016000160000060002000040000250088c0002000c8c0188c0088c000060002001c8c0088c000010088c0124a12428000060000001c8c00c8c0188c0088c,
  0x1000060170a0150a0130a010ea000060004c010e400c0a00a0a0080a00007000060004c015040130a010ea0148b00c0a00a0a00007000060044c0004c000200044c0004c0003200006002700150a,
  0x2300002500072000320000600025000720003200006000250003200006000300004c0130a000000044c0104c0004c000000144c0044c0104c0004c0067000001000060004c001000004c0150a00006,
  0x6c004700084c0000001c4c00c4c0184c0084c008500015100006001110000600100001000010000060000250170a0004c00020000600006c000720003200006000600046c0006c000720003200006,
  0x720003200006000000148c0008c0046c0006c000f200032000060023000001000060006c000010164a000060006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c,
  0xac010aa00c0a00a0a000f200007000060004500006000c000006014ea010ea00eca00c0a000070000600090000320000600030000600006c000f2000720003200006000000048c0108c0046c0006c,
  0x8c000010164a000060008c000000048c0108c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0069000045000060004500006000450000600000014ac,
  0x250088c0002001c8c0088c000010000600c8c0088c000020000600c8c0088c000200088c0206c00ecb00eab00cab0108a00e8b00c8b0166a00e0a00c0a000070000600c8c0088c008900000100006,
  0x48c0108c0008c00072000320000600080000250088c0002001c8c0088c000800000600c8c0088c00000014ac000ac0088c000f200006000800000600c8c0088c000800000600c8c0088c00a90,
  0x60108a00006000710006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004700000200006010aa0108a00006001160084c0002000060000720003200006,
  0x30000600006c000720003200006000600046c0006c000720003200006000200046c0006c000320000600230000250006c0006000060000010166a00e6a0e60800006000650000600c0a00a0a00007,
  0xe6a0e60800006000200246c0206c0108a00006000710008c0000200006010aa0108a00006000200306c000060048c0008c0108400a8b0146a00c0a00a0a00007000060048c0008c002700003200006,
  0x320000600025000720003200006000250003200006000300084c0002001c4c0084c0002000c4c0184c0084c000200006000072000320000600060000720003200006000600006000060000010166a,
  0x244c0204c000000244c0204c000100148a0108a00006000400002000025000060006c00072000320000600001000060046c0006c000720003200006000200046c0006c0003200006002300002500072,
  0xc4c0184c0084c001000084c0000001c4c00c4c0184c0084c00810000250204c00140000060244c0204c000c0000060002c0174a000060150b0148a0108a00c0a00a0a00007000060204c0010000006,
  0x44c0004c0108400c0a00a0a00007000060044c002900150a0002c0000c00006001400014000006001400014000006000250150a000060002c0000c000060000000001000060084c001400084c00000,
  0x60170a0150a0130a010ea0108a000060004c00100000060004c0150a0000600001000060170a0150a0130a010ea0108a000060004c0108400e6b00c0a00a0a00007000060044c0004c0000200006,
  0x8000c4c0084c0089000080000800008000080000800008000090000250004c000250004c0130a000000044c0104c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c0069000001,
  0x60006c000800006c0170a0150a0130a010ea0108a000060108400e8b00c0a00a0a0080a00007000060006c00025000060006c000200006c0003200006002700084c0008000c4c0084c000250084c,
  0x10006c000250006c0130a000250130a0006c000000046c0106c0006c000000146c0046c0106c0006c0067000001000060006c000800006c0084c0150a00006000800170a0150a0130a010ea0108a,
  0x6c0047000006001110084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c008500124a12428000060005100006001000010000100001000000600100001000010000080000250084c00060,
  0x108a00006000710000600002000060150b0148a0108a0000600151000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c,
  0x140001400000600140001400000600025000060006c0002c0150a00006000600006000060000010166a00e6a0e608000060108400c0a0080a0000700006014aa00006014a400c0a00a0a0000700006,
  0x148c0048c0108c0008c000000148c0048c0108c0008c00670000320000600030000600006c000720003200006000600046c0006c000720003200006000200046c0006c000320000600230000250006c,
  0x486c00006000ac00006000200306c00006000ac00006000200286c00006000ac000060108400c0a00a0a0000700006000ac0000600270000000148c0048c0108c0008c000000048c0108c0008c00000,
  0x4cc000cc0000200006004cc000cc002900006500006000a0040cc000ac0002c0174a000060000c0108a00c0a00a0a00007000060006500006000650000600065000060006500006000900000600020,
  0xcc0069000025000cc00080000cc0000600000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0049000020000cc0486c00006000cc0000200006,
  0x32000060006000072000320000600060000250008c000000148c0008c000600008000025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x46c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0047000006001510084c0010000100001000010000006000250150a000060084c0000c00006000200006000072,
  0x8c00265000060048c0008c014840108b00a8b0106a00c0a00a0a00007000060048c0008c000200048c0008c000320000600270001110000600151000000146c0006c000000146c0046c0106c0006c,
  0x148a0108a0000600060000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000250008c00265000060008c00025000060048c,
  0x6001510150a0002c001510084c0000600151000060010000100001000010000006000250150a000060002c0000c0000600140000060000c0170a0130a000060150b0108a00c0a00a0a0000700006,
  0x140000250150a000060006c0084c0002c0000600140001400000600001000350150a000060006c0084c0002c0000600140000250006c0084c0002c00006000250006c0084c0002c000060103400035,
  0x148c0048c0108c0008c00670000320000600030000600006c0148a000720003200006000600046c0006c0148a000720003200006000200046c0006c000320000600230000250006c001400014000006,
  0x6000ac00006000200286c00006000ac00006014840108b00c0a00a0a0000700006000ac0000600270000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x250008c000000148c0008c00060000a00084c0102c00035000150000c0170a0130a010ea010ca010aa000060150b00c0a00a0a00007000060148a00006000200486c00006000ac00006000200306c,
  0x6c00025000060006c000200006c0003200006002700084c001400014000006001400014000006000250150a000060084c0002c0000600020000600007200032000060006000072000320000600060,
  0x25000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000025000060006c0002500001000060006c0002500001000060006c0002500006,
  0x84c008500164a000060004000060000200006000072000320000600033000060023000025000720003200006000330000600001000060006c0174a001720017200006001720003200006000300006c,
  0x60046c0006c0108400a8b0146a00c0a00a0a00007000060046c0006c000200046c0006c00032000060027000151000060011100006001110084c0002000c4c0184c0084c0000001c4c00c4c0184c,
  0x1000060008c00072000320000600001000060008c0007200032000060023000033000060003300006000250003200006000300006c0000200006010aa0108a0000600025000060046c0006c00265,
  0x2500072000320000600025000720003200006000250003200006000300006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000025000060006c00020,
  0x1000060002c0174a0152a000060150b0148a00c0a00a0a00007000060148a0108a0000600060000000146c0006c00020000600008c000720003200006000600048c0008c00072000320000600230,
  0x6c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004700084c000060011100006001400014000006001400014000006000250150a000060002c0000c00006,
  0x48c00290000250000600140000060150b010ea010ca0108a00e0a00c0a00a0a00007000060002500006000250000600025000060002500006000450000600090000250006c000000146c0046c0106c,
  0xe0a00c0a00a0a00007000060008c00006000250008c0108400e6b00e0a00c0a00a0a00007000060048c0008c00002000060048c0008c00002000060048c0008c0108400e0a00c0a00a0a0000700006,
  0x48c0108c0008c00690000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00490000250008c00140000060150b010ea010ca0108a,
  0x200046c0006c00e4a000320000600230000000146c0006c00080000000148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c,
  0xa0a0080a00007000060008c000200286c000060008c0108400e0a00c0a00a0a00007000060008c00270000320000600030000600006c00e4a000720003200006000600046c0006c000720003200006,
  0x10ca0108a00e0a00c0a00a0a0000700006000250000600025000060002500006000250000600090000250008c000250000600e0a00c0a00a0a0000700006010ea010ca0108a000060108400c8b00e0a,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0049000001000ac0000200006004ac000ac0000200006004ac000ac00290000250000600140000060000c010ea,
  0xac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac000060069000000014ac000ac00080000ac0000600001000ac,
  0x3200006002300002500072000320000600025000720003200006000250003200006000300150a0084c0000c00006000200006000072000320000600060000720003200006000600008000000014ac,
  0x150a000060084c0000c00006001000010000100000250150a0084c0000c0000600100001000002000001000060006c00072000320000600001000060046c0006c000720003200006000200046c0006c,
  0x14840108b00a8b0106a00c0a00a0a00007000060046c0006c000200046c0006c00032000060027000111000060015100006001510084c0002000c4c0184c0084c001000010000100001000000600025,
  0x60002000001000060008c00072000320000600001000060008c0007200032000060023000033000060003300006000250003200006000300006c00025000060046c0006c00265000060046c0006c,
  0x600025000720003200006000250003200006000300006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0067000025000060006c0000200006014aa0148a,
  0x170a0130a000060150b0108a00c0a00a0a00007000060148a0108a0000600060000000146c0006c00020000600008c000720003200006000600048c0008c00072000320000600230000250007200032,
  0x106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c006700084c000060015100111000060010000100001000010000006000250150a000060002c0000c0000600001000060000c,
  0x30000600006c00e4a000720003200006000600046c0006c000720003200006000200046c0006c00e4a000320000600230000000146c0006c000250006c000000146c0046c0106c0006c000000046c,
  0x6000250008c014840108b00c8b0106a00e0a00a0a0080a00007000060048c0008c000200286c000060048c0008c014840108b0106a00e0a00c0a00a0a00007000060048c0008c002700003200006,
  0x720003200006000250003200006000300150a000060084c0002c0000600020000600007200032000060006000072000320000600060000250000600e0a00c0a00a0a0000700006014ea014ca0148a,
  0x60148a0108a000060014000140000060002000001000060006c00072000320000600001000060046c0006c000720003200006000200046c0006c0003200006002300002500072000320000600025,
  0x6c00002000060046c0006c00002000060046c0006c0148400a8b00c0a0080a0000700006010aa000060046c002b00000600001000060084c0002c0174a0152a000060150b0108a00c0a00a0a00007,
  0x146c0046c0106c0006c000000146c0046c0106c0006c006b0000250006c00002000060006c014ca0148a00006000250006c0148400a8b00e6b00e0a00c0a0080a00007000060006c010aa000060046c,
  0x600c6c0086c000a00000600c6c0086c008b0000a0000a0000a0000a0000a0000a000006000a0000b0000000146c0006c000250006c000000146c0046c0106c0006c000000046c0106c0006c00000,
  0x600140001400000600140000250150a000060084c0002c000060010000100001000010000006000250150a000060002c0000c00006000a0000250086c000a00000600c6c0086c000250086c000a0,
  0x144c0004c000000044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c004700164a0124a124280000600040001400014000006001400014000006000250150a000060084c0002c,
  0xf20003200006002300002500072000320000600000004ac010ac000ac000720003200006000250003200006000300086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500011100000,
  0x148c0048c0108c0008c0049000006001510002001c6c0086c0002000001000060008c000f200072000320000600000004ac010ac0048c0008c00072000320000600000014ac000ac0048c0008c,
  0x2001c8c0088c000250088c0148400a0a000070000600c8c0088c0148400c0a000070000600c8c0088c00890000000148c0008c000000148c0008c000000048c0108c0008c000000048c0108c0008c,
  0x8000c8c0088c0002001c8c0088c000250088c0008000c8c0088c0008000c8c0088c00a900008000080000800008000080000800008000090000250088c00002000060088c0148a0000600c8c0088c,
  0x152a014ea014ca014aa000060002c0148b00c0a00a0a00007000060108a000060046c002900000600040001400014000006001400014000006000250150a000060086c0002c0000600080000250088c,
  0x6001400152b0150b00c0a00a0a00007000060006c000060006c00001000060006c0108a000060046c0006c0108400a0a00007000060046c0006c0108400c0a00007000060046c0006c000140174a,
  0x80000800008000090000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00490000250006c0006500c0a00a0a00007000060006c,
  0x2c0000600080000000146c0006c000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c0069000080000800008000080,
  0x670000320000600030000600004c000720003200006000600044c0004c000720003200006000200044c0004c000320000600230000000144c0004c0010000100001000010000006000250150a00006,
  0x60007100006000200484c000060008c00006000200304c000060008c00006000200204c000060008c0000600270000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c,
  0xa0a0000700006000250000600140000060008c014ab00c0a00a0a00007000060002500006000250000601504014ea014ca010aa00c0a00007000060009000006000200244c0204c0108a0000600111,
  0x14ac004ac010ac000ac00490000200484c00006000ac0000200006000ac010aa00006010a400cab0148b00a8b00a0a0000700006004ac000ac0000200006004ac000ac002900002500006010a400c0a,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0069000000014ac000ac00080000ac0000600000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x6c000000146c0006c00060000600006000060000010166a00e6a166480e6080007200006001000010000100001000000600001000060008c0000c000060008000000014ac000ac00000014ac000ac,
  0x4000020000600007200032000060006000072000320000600060000000146c
]
private def s1 : State := State.mk 4 649037126673837127584170465775866 11168071436528045273997708839202733472395013 3185236737332818929 12635150 220806582 58902109622 2306968909120536960 512 2658456150026156774336289307653832704 0 1090519056 0 [(1, 8, 2), (1, 10, 1)]
private def w1 : List Nat := [
  0x200284c000060048c0008c000200204c00e8a000060048c0008c0027000006000f10086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500011100006000510003200006000300002c,
  0x8c000250008c0002001cac000950444c0000c0170a0130a010ca010aa000f2000060150b010eb0106a0144b00c0a00a0a000070000600e8a000f2000060048c0008c000200304c000060048c0008c,
  0xac0000600000014ac004ac010ac000ac00006006700008c000250008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000025,
  0x8c000200304c00eca000060048c0008c000200204c000060048c0008c002700000600060000250008c00060000010164a00006000ac0000600000004ac010ac000ac0000600000014ac004ac010ac,
  0x204c000060048c0008c002f000000014ac004ac000ac000f200006000f0000010008c000250008c000940150b014ea0144b0122a00c0a00a0a0080a0000700006014ea012ea010ea00eca000f200006,
  0x27000c0a00a0a00007000060148a0000600151000060086c0002000c6c0186c0086c0002001c6c0086c000e0000e0000e0000e0000000148c0048c0008c000000148c0048c0008c004f0000200008c,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0047000160000950000c0174b0164b000060008c000450124b0008c000e00048c0008c000c00048c0008c000a00048c0008c000800048c0008c,
  0xac0000600000004ac010ac000ac0000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac0000600670000450130b0008c000000048c0108c0008c000000048c0108c0008c00000,
  0x8c000200204c000060048c0008c002700086c00140001400000600140001400000600001000060086c0002c0174a0152a0150a014ea014ca000060006001704016ca016aa000060008c0006000045,
  0x108c0008c000000148c0048c0108c0008c00670000250144b00c0a00a0a0080a00007000060008c0170a0017200172000060008c000250008c00025000f2000060048c0008c000200304c000060048c,
  0x124a124280000600250000ac000060000100006000ac0000600000004ac010ac000ac0000600000004ac010ac000ac0000600000014ac004ac010ac000ac00006004700008c000250008c000000048c,
  0x60002001ccc008cc00001008cc0124a12428000060002000ccc018cc008cc0124a12428000060000001ccc00ccc018cc008cc00a5000025000060002500025004cc0124a124280000600025004cc,
  0x8500000c00006001110000600111000060002002c4c0284c010aa000060011100006000200244c0204c0108a000060007100006000400006000060000400002500006008cc0002000ccc018cc008cc,
  0x108400c8b00a8b0144b00e0a00a0a0080a00007000060008c0108400a8b0144b00e0a00c0a00a0a00007000060008c002700086c000450086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c,
  0x130a010ea010ca0108a000060008c00001000060144b0122a00e0a00c0a00a0a00007000060008c0130a010ea010ca0108a000060108400e8b00a8b0144b00c0a00a0a0080a000f200007000060008c,
  0x250000060086c0002000c6c0186c0086c00060000010008c000450008c000250008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000010008c0000100006,
  0x600040000250086c0004000001000060088c0002000c8c0188c0088c000250088c00001000060088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a500004500045000450004500045,
  0x150a000060086c0002000c6c0186c0086c0000100006000150170a0150a010ea010ca0108a000060086c000250086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500150a0002c0000c,
  0x1c6c00c6c0186c0086c008500150a0002c0000c000060010000040000250086c000200086c02c4c0204c0002c000150174a0152a014ea014ca00006014ab0148b00a8b00c0a00a0a0080a0000700006,
  0x130a014ab0148b00a8b00c0a00a0a0080a00007000060150a000060086c0002000c6c0186c0086c00001000060170a0150a0130a010ca0108a000060086c000250086c0002000c6c0186c0086c00000,
  0x60170a0150a0130a010ea0108a000060086c000250086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500150a0002c0000c00006001000010000040000250086c000010000600015,
  0x10000040000250086c000200086c02c4c0204c0002c000150174a0152a014ea014ca000060130a014ab0148b00a8b00c0a00a0a0080a00007000060150a000060086c0002000c6c0186c0086c00001,
  0x88c0002001c8c00c8c0188c0088c0000001c8c00c8c0188c0088c0085000025000f2000060046c0006c0166a00006000200284c000060006c000200204c0108a000060006c00270000060010000100,
  0x4ac010ac000ac0166a00092000720000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac00006004700144b00c0a00a0a00007000060108a000060088c000450166a00006,
  0x6006700000100006000ac00e6a0e608000920007200006000140174a0152a014ea014ca014aa000060150b0166a00e6a0e60800092000720000600001000ac0166a00e6a0e608000920007200006,
  0x174a0152a014ea014ca014aa000060150b0166a00e6a0e60800092000720000600001000ac0166a00e6a0e60800092000720000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac,
  0x6008ac0002001cac008ac0002001cac00cac018ac008ac0000001cac00cac018ac008ac00a5000025000250004500045002500166a00e6a0e608000060088c0002000c8c0188c0088c0006000014,
  0x250006c00e6a0e60800006000250006c0166a00e6a0e60800006000400002500e6a0e608000060088c000400002001cac008ac0002001cac00cac018ac008ac0108400e0a00c0a00a0a0080a00007,
  0x8c0007200006006700006c0166a00e6a0e60800006000250006c0166a00e6a0e60800006000000046c0106c0006c0166a00006000000146c0046c0106c0006c000000146c0046c0106c0006c00470,
  0xa0040ac0006c0002c0152a000060008c0108a00e0a00c0a00a0a0009200007000060002500092000060002500092000060002500092000060009000072000060007300006000000148c0048c0108c,
  0x6c00e6a0e60800006000600008000080000ac0000600001000ac00000004ac010ac000ac0069000001000ac00001000ac00000004ac010ac000ac00000004ac010ac000ac00490000250009200006,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c004700086c0002001c6c0086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500166a00e6a0e608000060006000025,
  0x144b00e0a00c0a00a0a00007000060108a00006000200304c000060048c0008c000200284c000060048c0008c010840166a0144b00e0a00c0a00a0a00007000060048c0008c00270000000048c0108c,
  0x1c6c0086c0002001c6c00c6c0186c0086c000600006000000004ac010ac000ac00092000720000600000014ac004ac010ac000ac00092000720000600000014ac004ac010ac000ac000720000600670,
  0x170a0150a0130a010ea010ca000060086c000250086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500150a000060002c0000c00006000600006000060000400002001c6c0086c00020,
  0x144a00006000510124a12428000060005100006001000010000100001000000600040000250086c000250130a00c0a00a0a0080a00007000060150a000060086c0002000c6c0186c0086c0000100006,
  0x106c0006c000000146c0046c0106c0006c00670000250006c000000146c0006c000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000006,
  0xa0a0080a000f200007000060008c00006000200284c0150b014ab010ab00c0a0080a00007000060008c00006000200204c0150b0148b0108b00c0a00a0a00007000060008c0000600270000000046c,
  0x146c0006c00060000250008c00006000200484c0152b0150b0130b00c0a00a0a0080a00007000060008c0000600080000150000c0170a0130a010ca010aa0108a000060150b014eb010eb00c0a,
  0xc8c0188c0088c0085000006001510000600151000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004700164a0000600060000000146c0006c,
  0x6008ac0002000cac018ac008ac0002000cac018ac008ac0000001cac00cac018ac008ac00a5000025004ac00025004ac002500088c0002000c8c0188c0088c0002000c8c0188c0088c0000001c8c,
  0x1510000600140001400000600140000250150a000060002c0000600040000450000600c0a00a0a0000700006014aa0148a000060088c0004000100000060150b00c0a00a0a0000700006014aa0148a,
  0x14ea014ca014aa00006008ac0002000cac018ac008ac0000001cac00cac018ac008ac00a5000025004ac002500088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00850000060015100006,
  0x1400000600140001400000600140001400000600140000250150a000060002c0000600140001400000601074000350150a000060002c000060004000025014ea014ca014aa000060088c0004000001,
  0x3cac038ac00010000f2000060008c00006000200284c000060008c00006000200204c000060008c0000600270000000046c0106c0006c000000146c0046c0106c0006c00670000000146c0006c00140,
  0x2500006000f2010eb00c0a00a0a0080a0000700006008ac0000001cac00cac018ac008ac0081000001038ac00140038ac0000100006038ac01074000750002c00c0a00a0a0080a000070000600000,
  0x6c000600002500172000060008c00006000200484c000060008c000060000000001008ac0000100006008ac000350150b014eb010eb00c0a00a0a0080a0000700006008ac0000000cac018ac008ac,
  0xc00c0a00a0a0080a00007000060000100006038ac00100038ac0000003cac038ac00010000f2000060008c00006000200284c000060008c00006000200204c000060008c0000600270000000146c,
  0x14eb00c0a00a0a0080a0000700006008ac0000000cac018ac008ac01014000150150b014eb010eb00c0a00a0a0080a0000700006008ac0000001cac00cac018ac008ac0081000001038ac0107400035,
  0x6c0002c0000c000060002002c4c0284c014aa010aa00006000200244c0204c0148a000060015100006000200244c0204c0108a000060011100006000710000600071000060000000001008ac00025,
  0x600071000060006000060000010166a00e6a166480e6080007200006001000010000100001000000600001000060008c0006c0000c00006001400000600140000060014000140000060000100006,
  0xa0a0080a0000700006008cc0002001ccc00ccc018cc008cc0000001ccc00ccc018cc008cc00a5000006008ac0002001cac00cac018ac008ac0000001cac00cac018ac008ac0085000065004ac00250,
  0xe6a166480e60800072000060004000040000650150b00c0a00a0a0080a0000700006008cc0002001ccc00ccc018cc008cc0000001ccc00ccc018cc008cc00a5000006008ac00040000650150b00c0a,
  0xc6c0186c0086c0000001c6c00c6c0186c0086c00850000060164a0144a0000600060000600002500172000060008c00006000200484c000060008c000060006000060000600006000060000010166a,
  0x130a010ea010ca0108a000060508c000060150b00c0a0080a000070508c00006000000508c000500002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a500086c00020,
  0x46c0106c0006c000000146c0046c0106c0006c00470000060164a0144a0124a124280000600040000400002000c6c0186c0086c0004000040000530000600250000060508c000140000c0170a,
  0x60006c000200284c014ab00c0a0080a00007000060006c000200204c0148b00c0a00a0a00007000060006c00270000000146c0006c000000146c0006c000000146c0006c000000046c0106c0006c,
  0x60006c00060000000148c0008c00006000000148c0008c00006000000048c0108c0008c00006000000148c0048c0108c0008c0000600670010e40000600075014eb00c0a00a0a0080a000f200007,
  0x46c0106c0006c000000146c0046c0106c0006c00470000720003200006000400004000060000250174b00c0a00a0a0080a0017200007000060006c000200484c0152b00c0a00a0a0080a00007,
  0xc0a00a0a0000700006000ac00e6a0e6080007200006002700088c00060000ac00072000060088c000060002000c8c0188c0088c0000001c8c00c8c0188c0088c008500006c000000046c0106c0006c,
  0x73000060088c0002000c8c0188c0088c00060000250000600e6a0e6080007200006000e000006000ac00072000060000100006000ac00e6a0e6080007200006000e0000ac0204c0002c0144b00e0a,
  0x60008c00e6a0e60800072000200006c0544c0204c000350002c0174a0152a014ca014aa000060150b0148b00c0a00a0a000070204c000060008c00e6a0e60800072002700006c00040000250088c,
  0xcac018ac008ac0000001cac00cac018ac008ac008500000600e6a0e60800072000e00008c000200006c0544c0284c000350002c0174a0152a014ca0148a000060150b014ab00c0a0080a000070284c,
  0x60000100006008ac0008c0444c0000c0170a0150a0130a010ca0000600140000060150b00e0a00c0a00a0a0007200007000060108a0000600111000060005100006008ac0002001cac008ac00020,
  0x600100000060150b00e0a00c0a00a0a0007200007000060148a0000600151000060005100006008ac0002000cac018ac008ac0004000040000250164a0124a124280000600100001000010000100,
  0x850000060008c00e6a0e608000720004000025008ac0004000040000250164a0124a12428000060014000140000060014000140000060000100006008ac0006c0544c0002c0174a0152a0150a014ca,
  0x4000001008ac0002500006008ac0002000cac018ac008ac0000100006018ac008b50008c0002c000060007200006008ac0002001cac008ac0002000cac018ac008ac0000001cac00cac018ac008ac,
  0x72000250284c000060048c0008c0166a00072000250204c000060048c0008c0166a00072002700006c000000046c0106c0006c000000146c0046c0106c0006c004700007200032000060006000060,
  0x7300006008ac0002000cac018ac008ac00060000250144b00006000250000600025000060007000006008ac00025008ac0002000cac018ac008ac0000001cac00cac018ac008ac00850000060166a,
  0x48c0008c0166a00072000250166a0164b00c0a00a0a00007000060204c0148a000060048c0008c0166a0007200270000060015100006000510006c00060000250164b0008c000400002001cac008ac,
  0xc0a00a0a00007000060007000006008ac00025008ac0002000cac018ac008ac0000001cac00cac018ac008ac00850000060166a00072000250304c000060048c0008c0166a00072000250284c00006,
  0x7200007000060148a00006008ac0002000cac018ac008ac000600148400c0a00a0a00007000060148400c0a00a0a00007000060148400c0a00a0a000070000600100000060150b014ab010ab0148a,
  0x1000060204c0148a0007200006008ac00001008ac0002000cac018ac008ac0000001cac00cac018ac008ac00850000060008c0166a00072000400002001cac008ac00100000060150b00c0a00a0a,
  0x152a0150a000060006c0002c0000600060000250164b0008c000400002001cac008ac00060054cc028cc0284c000060124b00c0a00a0a0007200007000060148a00006008ac0002000cac018ac008ac,
  0x60166a1664800072000010284c000060048c0008c0166a1664800072000010204c000060048c0008c0166a1664800072002700164a0124a124280000600140001400000600140001400000600025,
  0x4000060001600008c000010484c000060008c0166a1664800072000400002500006008ac0002500006008ac0002000cac018ac008ac0000001cac00cac018ac008ac008500002500006004ac00250,
  0x48c0008c0002c000060170b0168a0144b00c0a0007200007000060284c000060008c000010000600072000060244c0144b00c0a00a0a00007000060008c00270000060017100006000510006c00040,
  0x1600000600160001600000600001000060174a0172a0170a000060006c0002c0000600060000250008c0002500001000060170b0168a0144b00a0a0007200007000060304c000060008c0016000006,
  0x200006000040000400002500072000060144a0124a124280000600160
]
private def s2 : State := State.mk 4 19356983672891958247248122 11157179742330583634649508816482662725234437 14702599663989745 12635150 86584758 58902109622 1125899906842880 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 2)]
private def w2 : List Nat := [
  0x106c0006c000000146c0046c0106c0006c004700004c000720003200006000000144c0044c0104c0004c00032000060063000006000510002c000200002c00230000060005100e2a0e2080000600031,
  0x5100032000060003000060000600002500025000060008c00025000060008c002700006000025000250007200025000060048c0008c0007200025000060048c0008c00072002700006c000000046c,
  0x8c000200204c0130b0128b0108b0106a00e0a00c0a00a0a00007000060048c0008c00270000060086c0002001c6c0086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500011100006,
  0x600000014ac004ac010ac000ac0000600670000000048c0108c0008c000000148c0048c0108c0008c00470000250008c000200384c0130b012eb010eb0106a00c0a00a0a0080a00007000060048c,
  0xe0a00c0a00a0a0080a00007000060008c0150a0015200152000060008c000200384c000060048c0008c000200204c000060048c0008c002700086c00060000250008c0006000000004ac010ac000ac,
  0x1cac00cac018ac008ac00a5000025000060002500025004ac0164a00006002500008c000000048c0108c0008c000000148c0048c0108c0008c00670000010008c015240130b00006008750124b,
  0x384c000060006c000200284c000060006c000200204c0108a000060006c002700000600040000600004000001008ac000060002500006008ac0002001cac008ac0002000cac018ac008ac0164a00006,
  0x6010a40108a00e0a00c0a00a0a0000700006000020000600090000060088c0000200006010aa0108a000060088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00850000060011100020,
  0x10ac000ac000060049000025000ac0000200006004ac000ac0000200006004ac000ac0000200006004ac000ac00290010a40108a00e0a00c0a00a0a0000700006010a40108a00e0a00c0a00a0a00007,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac000060069000025000ac00080000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x6c000000146c0046c0106c0006c00470000250006c0010000100000250130a0006c0000c0000600040000250088c0008000080000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x6004ac000ac0029000006000000048c0108c0008c00006000000148c0048c0108c0008c00006000000148c0048c0108c0008c00006006700006c000000046c0106c0006c000000146c0046c0106c,
  0x10ac000ac00000014ac004ac010ac000ac00690000800008000080000800009000025000ac00000004ac010ac000ac00000014ac004ac010ac000ac0049000025000ac0000200006004ac000ac00002,
  0x164a000060006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c00470000060124a0010000100001000000600060000250006c000600008000080000ac0000600000004ac,
  0x10cb00e0a00a0a0080a00007000060008c00006000200204c0130b0128b0108b00e0a00c0a00a0a00007000060008c0000600270000000046c0106c0006c000000146c0046c0106c0006c0067000025,
  0x1c8c00c8c0188c0088c00a500086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00850001310164a0144a0000600060000000146c0006c00060000250008c00006000200304c0130b012cb,
  0x200204c00006000ac0027000000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700048c002500002001c8c0088c0002000c8c0188c0088c00000,
  0x2001c6c0086c0004000060000250015200006000ac0006000000004cc010cc000cc0000600000004cc010cc000cc0000600000014cc004cc010cc000cc000060067000006000200384c00006000ac,
  0x48c0008c0029000065000060006500e0a00c0a00a0a00007000060006500006000650000600090000200304c000060006c000200284c000060006c000200204c0128a000060006c002700000600040,
  0x108c0008c0000600490000250008c000200008c0304c0204c0130b010cb0128a0108b00e0a00a0a00007000060048c0008c000200008c0284c0204c0130b010ab0128a0108b00e0a00c0a0000700006,
  0x6000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0000600690000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c,
  0x108c0008c00006000000148c0048c0108c0008c0000600670000000046c0106c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c004700002500152000060006c00080000800008c,
  0x6004ac000ac002900004500006000a0048ac0170a0150a000060002c0128a00e0a00c0a00a0a0000700006000450000600045000060009000006000000048c0108c0008c00006000000148c0048c,
  0x25000ac000a0000ac0170a0150a010ea010ca010aa000060130b0128a00e0a00c0a00a0a0000700006000ac00006012840108b00e0a00a0a0000700006004ac000ac012840108b00e0a00c0a00007,
  0x2c0000c0000600060000000146c0006c000600008000000004ac010ac000ac00000014ac004ac010ac000ac0069000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00490,
  0x60048c0008c0146a00072000250204c000060048c0008c0146a00072002700006c000000046c0106c0006c000000146c0046c0106c0006c004700007200032000060012000120000250130a00006,
  0x13100006000200006c04c4c0204c0002c0100c000150172a0152a012ea012ca012aa000060130b00e0a00c0a00a0a00007000060204c0108a00006001110000600071000060146a00072000250304c,
  0x6000100001000010000001000060008c0000c0130a00006001200000600120000060012000001000060006c0002c0130a000060007300006010a400e0a00c0a00a0a00007000060204c0128a00006,
  0x84c0002000c4c0184c0084c0000001c4c00c4c0184c0084c00850000060164a0144a0124a000060002000060000600002500025000060008c00025000060008c002700006c00060000250144b0008c,
  0x4000040000400002000c6c0186c0086c0000001c6c00c6c0186c0086c00a50000140170a0150a010ea010ca0108a000060486c000060130b00e0a00c0a0080a000070486c00006000000486c00050,
  0x1c6c00c6c0186c0086c008500013100006000200244c0204c0108a00006001110011100006000710000600051000060005100032000060003000006000510002c000000142c0042c0102c0002c00630,
  0x200244c0204c0128a000060004000040000010088c0002001c8c0088c0002001c8c0088c0000001c8c00c8c0188c0088c00a500002500025002500086c0002001c6c0086c0002001c6c0086c00000,
  0x10aa00006000200244c0204c0128a000060013100131000060011100006000200244c0204c0108a0000600100001000012000120000250130a000060002c0000c00006000200284c012aa010aa00006,
  0x146a00006001000010000100001000012000006001200012000006000200284c012aa010aa00006000200244c0204c0128a00006001200000600120000250130a0002c0000c00006000200284c012aa,
  0x86c0002000c6c0186c0086c0000001c6c00c6c0186c0086c008500144a000060006000060000400002001c6c0086c0002001c6c0086c0002001c6c0086c0000001c6c00c6c0186c0086c008500166a,
  0x10aa0108a0000600001000060048c0008c0166a0146a14648000060108400c8b00a8b00e0a00c0a00a0a00007000060008c0027000006000200244c0204c0108a000060007100006001110000600111,
  0x6000000148c0008c0166a00006000010166a0146a1464800006000000048c0108c0008c0166a0146a1464800006000000148c0048c0108c0008c00470000010166a0146a14648000060000200006,
  0x71000060013100006001310086c0010000100001000010000006001000010000100000250130a0086c0000c00006000600006000060000010166a0146a146480000600060000010008c0146a14648,
  0x12aa0128a00006000010166a0146a146480000600001000060048c0008c0166a0146a14648000060128400c8b00a8b00e0a00c0a00a0a00007000060008c0027000006000200244c0204c0128a00006,
  0x60000010008c0146a1464800006000000148c0008c0166a00006000010166a0146a1464800006000000048c0108c0008c0166a0146a1464800006000000148c0048c0108c0008c006700000200006,
  0x1c6c00c6c0186c0086c008500164a0144a0000600040000250086c0012000120001200012000006001200012000120000250130a0086c0002c00006000600006000060000010166a0146a1464800006,
  0xc0a00a0a00007000060002500006000250000600090000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000006001110086c0002000c6c0186c0086c00000,
  0xe0a00c0a00a0a0000700006000ac000060000100006004ac000ac0000200006004ac000ac0108400e0a00c0a00a0a0000700006004ac00006002900002500006000a0040ac000060130b0108a00e0a,
  0x4ac010ac000ac00000014ac004ac010ac000ac000060069000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00490000140172a0152a012ea012ca012aa000060130b0108a,
  0x6000ac0000600270000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c0008000000014ac000ac00000004ac010ac000ac00000014ac,
  0x6000a0040cc000060000c0108a00e0a00c0a00a0a0000700006000250000600025000060009000006000200304c00006000ac00006000200284c00006000ac000060108400e0a00c0a00a0a00007,
  0x14cc004cc010cc000cc0069000000014cc000cc00080000cc0000600000004cc010cc000cc00000014cc004cc010cc000cc004900000100006004cc000cc0000200006004cc000cc0029000025,
  0x48c0108c0008c000000148c0048c0108c0008c0047000006001310086c001000010000001000060086c0000c0000600060000000148c0008c000600008000000014cc000cc00000004cc010cc000cc,
  0x6000250000600025000060009000006000200304c00006000ac00006000200284c00006000ac000060128400e0a00c0a00a0a0000700006000ac0000600270000000048c0108c0008c000000148c,
  0x14cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004900000100006004cc000cc0000200006004cc000cc002900002500006000a0048cc000060002c0128a00e0a00c0a00a0a00007,
  0x600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac00006006700008000000014cc000cc00080000cc0000600000004cc010cc000cc00000014cc004cc010cc000cc0069000000,
  0x60000100006004cc000cc0000200006004cc000cc002900002500006000a0048cc000060130b0128a00e0a00c0a00a0a000070000600025000060002500006000900000600000004ac010ac000ac,
  0x4cc010cc000cc0069000000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490000140170a0150a010ea010ca010aa000060130b0128a00e0a00c0a00a0a0000700006000cc,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c0006000000014ac000ac000060008000000014cc000cc00000004cc010cc000cc00000014cc,
  0x10ca010aa000060130b00e0a00c0a00a0a00007000060128a00006000200304c00006000ac00006000200284c00006000ac00006012840108b00e0a00c0a00a0a0000700006000ac000060027000000,
  0x7200670000000046c0106c0006c000000146c0046c0106c0006c0047000072000320000600040001200012000001000060086c0002c0000600060000000148c0008c00060000140170a0150a010ea,
  0x130b012ab00e0a00c0a00a0a00007000060204c0108a0000600111000060007100006000710000600051000060146a00072000000048c0108c0008c0146a00072000000148c0048c0108c0008c0146a,
  0x8c000000148c0048c0108c0008c006700006c00060000250008c00040000250164a0144a14648000060006000060001000010000100001000000600001000060008c0000c0130a000060012000006,
  0x8500164a0124a124280000600018000510002c000000042c0102c0002c000000142c0042c0102c0002c0063000006000510122a0000600040000200004000020000600006000025000000048c0108c,
  0x8c000320000600270000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004700084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c,
  0x60108a00006001110003200006000300000100006000ac0007200032000060000100006004ac000ac000720003200006002300000600025000060008c00045000060008c00065000060008c00020,
  0x8c0067000025000060008c00025000060008c0002000033000060003300006001000010000100001000000600025010aa00006000140174a0152a014ea014ca014aa000060150b00c0a00a0a00007,
  0x32000060003000060000ac0166a1664800072000320000600060004ac000ac00e6a0e60800072000320000600230000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x152a0170a0130a010ea010ca010aa00112000060150b00c0a00a0a0000700006000cc0000600020024ac028ac020ac0150b014ab010ab0148b0108b00c0a0000700006004cc000cc002900000600071,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490000140170a0130a010ea010ca010aa000060150b00c0a00a0a0000700006000cc0000600020048ac00006000cc00014,
  0x6000650000600111000060008000000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006900008000080000800008000080000800009000000014cc000cc,
  0x100006000010000600070000060166a16648000720003200006000250000600e6a0e608000720003200006000600006000060001000010000100001000000600001000060084c0150a0000600065,
  0x30000600006c000720003200006000600046c0006c000720003200006000200046c0006c000320000600230000000146c0006c00060000000148c0008c000000148c0008c00020000600000100006,
  0x486c00006000ac00006000200286c00006000ac00006000200206c00006000ac0000600270000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006700003200006,
  0x700006004ec000ec0029000025000060000100006000060000c00006000250000600001000060084c0011200006000ac0000600025000060002500006000250000600090004cc002500000600020,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0049000020000ec0486c00006000ec0002500006000ec0000600020000ec0306c0206c0150b014cb010cb0148b0108b0122a00a0a,
  0x14ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0069000000014ec000ec0002500006000ec0000600000014ec000ec00000014ec,
  0xa0a00007000060148a000060015100006008cc0002000ccc018cc008cc0000001ccc00ccc018cc008cc00a50000600006000060000010166a00e6a166480e608000720000600065000060008000071,
  0x60006000072000320000600060000000148c0008c000000148c0008c000600004000140001400000600140001400000600025014aa00006000140170a0130a010ea010ca010aa000060150b00c0a,
  0x8c0003200006002700011100006001510000600151000000146c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004700084c00020000600007200032,
  0x25000060008c00025000060048c0008c00025000060048c0008c014840108b00a8b0106a00c0a0080a00007000060048c0008c014840108b0106a00c0a00a0a00007000060048c0008c000200048c,
  0x148a0108a0000600060000000148c0008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067000001000060008c,
  0x250008c002b0000250000600025000060002500006000250000600001000060150b0148a00c0a000070000600045000060004500006000b00000600025000060150b0108a00c0a00a0a0000700006,
  0x8c004b0000250008c014840128b00c0a0080a00007000060008c000060008c00001000060048c0008c00001000060048c0008c00002000060048c0008c0148400a8b00c0a0080a00007000060048c,
  0x48c0008c000000148c0048c0008c000000148c0048c0008c006b0000000148c0008c000000148c0008c000000148c0048c0008c0148400c8b00a8b0080a00007000060048c0008c000000148c0048c,
  0x140001400000600140000250150a000060084c0002c000060010000100001000010000006000250150a000060002c00006000a0000000148c0008c000000148c0008c000000148c0048c0008c000a0,
  0x25014e4014ca014aa00c0a00a0a0080a00007000060008c014a400e0a00c0a0080a00007000060008c00025000060008c000200008c00e4a0003200006002700084c0000600151000060015100006,
  0x84c0002c0000600060000000148c0008c000000148c0008c00025000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0067000001000060008c00025000060008c,
  0x200046c0006c000320000600230000000146c0006c00140001400000600140001400000600140001400000600140000250150a000060084c0002c0000600140001400000601034000350150a00006,
  0xac0000600270000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000320000600030000600006c000720003200006000600046c0006c000720003200006,
  0x25014aa00006000140170a0130a010ea010ca010aa000060150b00c0a00a0a00007000060148a000060015100006000200486c00006000ac00006000200286c00006000ac00006000200206c00006,
  0x42c0002c000200042c0002c0023000040000400004000020000600007200032000060006000072000320000600060000000148c0008c000000148c0008c00060001400014000006001400014000006,
  0x108c0008c000000148c0048c0108c0008c0047000c0a00a0a000070000600e8a00006000f100006000510086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c0085000032000060003000006,
  0x148c0048c0108c0008c000000148c0048c0108c0008c00670014e4014ca014aa000060008c000200484c0130b012eb000060008c00006000000048c0108c000000048c0108c0008c000000148c0048c,
  0x148c0008c004f000eca0000600060000200484c0000c012eb000060008c00006000a00008c0000c0170a0150a0130a010ca010aa00006010eb00006000000048c0108c000000048c0108c0008c00000,
  0x14ea012ea00006000000148c0008c000000148c0008c006f000001000060008c0086c0002c016ea012ea010ea0000600001000060008c0086c0002c016ea014ea010ea00006000000148c0008c00000,
  0x60086c0002c016ea014ea012ea010ea00006000e000001000060008c0086c0002c016ea014ea010ea000060003400015016ea014ea0122a00c0a00a0a0080a00007000060008c0086c0002c016ea,
  0x148c0008c000000048c0108c000000048c0108c0008c000000148c0048c0108c0008c004700164a0144a0124a1242800006000e0000e00003400015016ea014ea0122a00c0a00a0a0080a00007,
  0x10ac000ac0000600000014ac004ac010ac000ac0000600670000200284c00eab0122a00c0a0080a00007000060008c000200204c00e8b0122a00c0a00a0a00007000060008c00270000000148c0008c,
  0x400006000025014eb0122a00c0a00a0a0080a0015200007000060008c000200484c012eb00c0a00a0a0080a00007000060008c0006000000014ac000ac0000600000004ac010ac0000600000004ac,
  0x8c000200008c0086c0244c0204c0000c0170a0150a0000600e8b00c0a00a0a0080a00007000060008c000a00048c0008c000000148c0048c0008c000000148c0048c0008c006f000006000710086c,
  0x10eb0108b00e8b00c0a00a0a0080a00007000060008c000a00048c0008c000000148c0048c0008c000000148c0048c0008c004f000100000060000c010eb0108b00e8b00c0a00a0a0080a0000700006,
  0x108b00e8b0146b00c0a00a0a0080a0000700006038ac00000038ac0002c00e8b0146b00c0a00a0a0080a000070000600000038ac000100008c000200086c0204c0000c0170a0150a010ca010aa00006,
  0x60004cc008b50008c0150a010eb0108b00e8b00c0a00a0a0080a001520000700006008ac0000000cac018ac008ac0081000001038ac00080038ac0008c0086c000060146b038ac0014000006010eb,
  0xe8b00c0a00a0a0080a001520000700006008ac0000000cac018ac008ac0014000006010eb0108b00e8b0146b00c0a00a0a0080a0000700006008ac0000001cac00cac018ac008ac00a1000001008ac,
  0x150a0130a010ca010aa00006010eb00c0a00a0a000070000600e8a000060002003c4c000f1000f1000060007100006000e00000000001008ac00020004cc008b50008c0546c0086c0150a010eb0108b,
  0x2003c4c000e0000450002c016ea014ea012ea00006001000002c010ea000800086c0000c0170a0150a0130a010ca0108a00006010eb00c0a0080a000070000600eaa00006000a00086c0000c0170a,
  0x800086c0000c0170a0150a0130a010ca0108a00006010eb00c0a0080a000070000600eaa00006000a00086c0000c0170a0150a0130a010ca010aa00006010eb00c0a00a0a000070000600e8a00006,
  0x10eb00c0a00a0a0080a00007000060388c000000388c0002c00c0a00a0a0080a0000700006000000388c000100166a0146a000060002003c4c000e0000e0001000002c016ea014ea012ea010ea00006,
  0x88c0000001c8c00c8c0188c0088c00a100000001c8c0088c0000001c8c00c8c0188c0088c0081000001000060388c00006010eb00c0a00a0a0080a0015200007000060388c00001000060388c00006,
  0xac00490000140000c0170a0130a010ca010aa00006000140000c0170a0150a010ca010aa00006000140000c0170a0150a0130a010aa00006001000000600090010eb00c0a00a0a0080a0000700006,
  0x690000200544c0150b014eb00006000ac000060002004c4c0484c0130b012eb00006000ac0000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x2001cac00cac008ac008900002004c4c0484c0130b012eb00006000ac00006001130000600000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x188c0088c000800002001cac008ac0002001cac00cac008ac00080008ac0008000cac008ac0002001cac00cac008ac00a900002001cac008ac0002001cac00cac008ac00080008ac0008000cac008ac,
  0x60048c0008c000000148c0048c0008c000000148c0048c0008c004f00086c0002000c6c0186c0086c00060000600002003c4c0166a0146a0000600060000000000001c8c0088c0000001c8c00c8c,
  0xa0a0080a00007000060008c000a0000060048c0008c000000148c0048c0008c000000148c0048c0008c006f0000250008c00025000060008c000060002500c0a00a0a0080a00007000060008c000a0,
  0xcac018ac008ac00a100000100006008ac0000000cac018ac008ac00000008ac008100000100006038ac00000038ac008750002c0150b0000600120038ac0000600000038ac00000038ac0001000c0a,
  0x47000072000320000600040000e0000250000c00c0a00a0a0080a00007000060008c000000000100006008ac008b4008ac008750150b014eb000060000000cac018ac008ac00000008ac0000001cac,
  0x10eb0122a00c0a00a0a0080a0007200007000060088c0000001c8c00c8c0188c0088c008100006c00072000000046c0106c0006c000000046c0106c0006c00072000000146c0046c0106c0006c00072,
  0x60000ac0130b012eb0122a00c0a00a0a0080a0007200007000060088c0000000c8c0188c0088c00020000ac008950088c0444c0484c0000c0170a010ca010aa0108a0146a00072000060130b012eb,
  0x8ac0002000cac018ac008ac00850000250000600c0a00a0a0080a0000700006000250002500006000500388c000000388c00c0a00a0a0080a0000700006001000388c000000388c00010000250088c,
  0x388c000100006c00072000000004000001000060388c0484c000060130b012eb0122a00c0a00a0a0080a001720000700006008ac0000600001008ac0002000cac018ac008ac00025008ac0002001cac,
  0x10eb00c0a00a0a0080a0007200007000060088c0000001c8c00c8c0188c0088c00810000250388c00001000060106c000750002c000060150b00c0a00a0a0080a00007000060388c001000388c00000,
  0x144a0124a12428000060002000018000200006000000000010088c001400088c0000000c8c0188c0088c000800088c000150000c0174a0152a0170a0130a010ca010aa0108a00006000ac0002c00006,
  0x60008c000200008c002300005200006000500044c002500002000c4c0184c0084c0000001c4c00c4c0184c0084c00a500082c0002000c2c0182c0082c0000001c2c00c2c0182c0082c008500164a,
  0x4000040000400004000040000530000600020000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00630000000506c000060008c0000003c6c0386c
]
private def s3 : State := State.mk 4 2659105028696515032279850050358825210 11189846849554993765837063739430019723472645 4188290295161652458481 12635150 44243991990 58902371766 590296936258612495104 0 10889035741628487155856516113003680104448 0 8606711824 0 [(1, 8, 2), (1, 11, 3)]
private def w3 : List Nat := [
  0xa0a0080a000720000700006000000308c00010000060046c0006c000720003200006000200046c0006c00032000060023000006000710084c0000001c4c00c4c0184c0084c00850000060005100006,
  0x188c0088c00a1000100000060170b016cb010cb0168b0108b00c8b00e0a00a0a0080a00007000060088c0000000c8c0188c0088c00810001600308c00001000060308c000000308c0006c00c8b00e0a,
  0x168b0108b00c8b00e0a00a0a0080a00007000060088c0000000c8c0188c0088c000140000c0170a0150a0130a010aa00006010cb0108b00c8b00e0a00a0a0080a00007000060088c0000001c8c00c8c,
  0x1c8c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a50001710084c000060011100006000200246c0206c0108a00006001110003200006000300000000100000060170b016cb010cb,
  0xc6b00c0a0080a0000700006010ca010aa00006010a400a8b0166a00c0a0080a0000700006004ac000ac0027000006000200286c016aa010aa00006000200246c0206c0168a00006001710025000020,
  0x170a000060002c0000c000060006000025000ac00025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000025000ac000200246c0206c00006,
  0x170b0168b0166a00e0a00c0a0080a0000700006010ea010ca010aa00006010a40168b00a8b0166a00e0a00c0a0080a0000700006000ac002700084c0000600111001600000600160000060016000025,
  0x6000200246c0206c0168a0000600040001000002005c6c0170a000060000c000060006000025000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0047000025000ac0000100006,
  0xe0a00c0a00a0a0080a00007000060170a0000600025002500170a000060084c0000c0000600100001000016000006001600016000006000250170a000060002c0000c00006000200286c016aa010aa,
  0x8c00470001710000600002000060206c0108a0000600111000720003200006001000010000040000250088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a50000140150a0130a0168b,
  0x286c00c0a0080a000070000600000014cc004cc010cc000cc00c6a0c608000060067000006000010000600c6a0c6080007200006000700008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x7000060206c0168a0000600060000600000100006028ac0286c010aa00c6a0c60800072000060006000080000cc02cac0286c00c6a0080a0c608000070000600000014cc004cc010cc000cc02cac,
  0x60002000100001000010000006000250170a000060084c0000c000060016000006001600016000006000250170a000060002c0000c0000600002000060286c016aa010aa00006010a40168a00a0a,
  0x32000060023000e6a0e60800006000010006c00e6a0e60800006000000146c0046c0106c0006c00006000000146c0046c0106c0006c000000146c0046c0106c0006c00470000060011100c6a0c608,
  0x16ea016ca016aa000060170b00e0a00c0a00a0a0009200007000060108a000720000600073000060000100006004ac000ac0007200006002700003200006000300003300006000200008c00e4a00c4a,
  0x10cc000cc006900008000080000800009000001000cc00000014cc004cc010cc000cc004900007200006000730000600000014ac004ac010ac000ac0108a00112000720000600670000140174a0172a,
  0x48c0108c0008c006700003200006000300003300006000600046c0006c000720003200006000200046c0006c00c4a000320000600230000200003300006000600008000001000cc00000014cc004cc,
  0x1000ac00e6a0e6080007200006000200286c00006000ac000060108400c0a00a0a0000700006000ac0000600270000000148c0048c0108c0008c00006000000148c0048c0108c0008c000000148c,
  0x60006000072000320000600060000010008c00e6a0e60800006000600008000001000cc00000014cc004cc010cc000cc006900008000080000800009000001000cc0029000e6a0e6080007200006,
  0x46c0006c000720003200006000200046c0006c00032000060023000006000710084c0002000c4c0184c0084c000600006000100001000010000006000250170a000060084c0000c000060002000033,
  0x170b016cb010cb0168b0108b00c8b00e0a00a0a0080a00007000060088c00810000000308c0006c00c8b00e0a00a0a0080a00072000070000600001000060308c001000308c000000308c0001000006,
  0x60088c0000000c8c0188c0088c00100000060170b016cb010cb0168b0108b00c8b00e0a00a0a0080a00007000060088c0000001c8c00c8c0188c0088c00a100000000c8c0188c0088c0010000006,
  0x88c00a50001110084c000060017100006000200246c0206c0168a000060017100032000060003000000000340002c000150174a0172a0170a016aa00006016cb0168b00c8b00e0a00a0a0080a00007,
  0xa8b0106a00c0a0080a0000700006000ac0027000006000200286c016aa010aa00006000200246c0206c0108a0000600111002500002000c8c0188c0088c0002001c8c0088c0000001c8c00c8c0188c,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000340000c0150a0130a010ea000060170b0106a00c6b00c0a0080a0000700006016ca016aa0000600025000ac016a4,
  0xac0027000006000200286c016aa010aa00006000200246c0206c0108a00006001110010000100000200446c0170a0150a0130a010ea000060002c0000c000060006000025000ac00000014ac004ac,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00670000200246c0206c0000600c6b00c0a0080a0000700006016ca016aa0000600025000ac016a400a8b0106a00c0a0080a0000700006004ac,
  0xc00006000200286c016aa010aa00006000200246c0206c0108a0000600040001000010000100000250170a0002c0000c000060006000025000ac00025000ac00000014ac004ac010ac000ac00000,
  0xa500002500034000150174a0172a0108b00e0a00c0a00a0a0080a00007000060170a00006002500170a000060084c0002c0000600160000060016000100001000010000006000250170a000060002c,
  0x148c0048c0108c0008c00670001110000600002000060206c0168a0000600171000720003200006001600000600160000400002000c8c0188c0088c000250088c0000001c8c00c8c0188c0088c,
  0x14cc004cc010cc000cc00c6a0c6080000600470000060000100006028ac0286c016aa00c6a0c6080007200006000010000600c6a0c6080007200006000700008c000000148c0048c0108c0008c,
  0x6016a40108a00a0a00007000060206c0108a0000600060000600006000080000cc02cac0286c00c6a0080a0c608000070000600000014cc004cc010cc000cc02cac0286c00c0a0080a0000700006,
  0x60017100c6a0c60800006000200016000006001600016000006000250170a000060084c0002c0000600100001000010000006000250170a000060002c0000c0000600002000060286c016aa010aa,
  0x8c00e4a00c4a00032000060023000e6a0e6080000600071000010006c00e6a0e60800006000000146c0046c0106c0006c00006000000146c0046c0106c0006c000000146c0046c0106c0006c00470,
  0xcc004900008000080000800009000001000cc002900007200006000200288c00006000ac000060168400e0a00c0a00a0a0000700006000ac00006002700003200006000300003300006000200048c,
  0x14cc004cc010cc000cc00490000720000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac000060067000001000ac00072000060008000001000cc00000014cc004cc010cc,
  0x108c0008c000000148c0048c0108c0008c00670000060002000033000060006000001000ac00072000060008000001000cc00000014cc004cc010cc000cc006900008000080000800009000001000cc,
  0x4ac000ac000720000600270000320000600030000330000600060004ac000ac0048c0008c000720003200006000200008c00c4a000320000600230000000148c0048c0108c0008c000000148c0048c,
  0x6000200046c0006c00c4a00032000060023000060000200003300006000600082a00072000320000600060000200288c00006004ac000ac0007200006016840108b0106a00c0a00a0a0000700006,
  0x27000e6a0e60800006000000148c0048c0108c0008c00006000000148c0048c0108c0008c000000148c0048c0108c0008c006700003200006000300003300006000600046c0006c0168a0007200032,
  0x60006000072000320000600060000010008c00e6a0e608000060006000001000060170b00e0a00c0a00a0a0009200007000060168a000720000600073000060000100006004ac000ac0007200006,
  0x146c0046c0106c0006c004700084c0000001c4c00c4c0184c0084c008500124a12428000060004000060000600016000006001600016000006000250170a000060084c0002c000060002000033,
  0x148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700000600171000250006c000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c,
  0xac0000600270000320000600030000730003200006000600048c0008c00c6a0c608000f2000720003200006000f3000320000600230000010008c000000148c0008c00025000000048c0108c0008c,
  0x200007300032000060006000c6a0c6080007200032000060006000001000ac00006000200488c00006000ac000060002500006000200288c00006000ac000060168400e8b00e0a00a0a0000700006,
  0x46c0006c000720003200006000600046c0006c000f2000720003200006000000148c0008c0046c0006c000f200032000060023000160000060016000006001600016000001000060006c0002c00006,
  0x200486c00006000ac00006000200206c00006000ac0000600270000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000320000600030000000048c0108c,
  0x6f0000f30000700006000cc0000600001000cc00000014cc000cc00000014cc000cc004f0000f30000700006000f300006000f300006000f30000700006000f300006000f00000600025000ac00006,
  0x84c00020000000048c0108c0008c0007200032000060006000072000320000600060000250008c000000148c0008c00060000e000001000cc0000600000014cc000cc0000600000014cc000cc00006,
  0x600025000060046c0006c000720003200006000200046c0006c000320000600230000a00084c0000c0150a0130a010ea010ca010aa000060170b00a0a00007000060108a00006001160000600111,
  0x2500052000060002500052000060025000053000060005300006000250005200006000500088c0000001c8c00c8c0188c0088c00a500017100032000060003000025000060046c0006c0007200032,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000520000600250000500002001c8c0088c0002000c8c0188c0088c00040,
  0x4ec010ec000ec000060067000e0a00a0a00007000060108a000060000002c8c0288c0286c00006004cc000cc010840166a00e0a00a0a0000700006004cc000cc0027000025000cc00000014cc000cc,
  0x60000200506c0174b0150b00006000ec0000600000014ec000ec0000600000004ec010ec000f5000ec0000600000014ec004ec010ec000ec0000600000014ec004ec010ec000ec0000600000014ec,
  0x5c6c000060170b0166a00e0a00a0a00007000060108a000060000002c8c0288c0286c00006000cc010840166a00e0a00a0a0000700006000cc00270000520000600060000000488c0486c00006000cc,
  0xcc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0047000025000cc000000488c0486c00006000cc00020,
  0x27000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000520000600250000400006000025,
  0x14ec004ec010ec000ec0000600000014ec004ec010ec000ec000060067000e0a00a0a00007000060108a00006000200288c0286c00006004cc000cc010840166a00e0a00a0a0000700006004cc000cc,
  0x520000600060000200488c0486c00006000cc00060000200506c0174b0150b00006000ec0000600000014ec000ec0000600000004ec010ec000ec0000600000014ec004ec010ec000ec0000600000,
  0x47000025000cc000200488c0486c00006000cc0002005c6c000060170b0166a00e0a00a0a00007000060108a00006000200288c0286c00006000cc010840166a00e0a00a0a0000700006000cc00270,
  0x168a0108a00006000400005300053000400006000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x88c0002001c8c0088c0000001c8c00c8c0188c0088c00a5000001000010025000e6a00c6a0e6080c608000060002002c6c0286c016aa00006000200246c0206c0108a000060007100006000200206c,
  0x148c0048c0108c0008c00072006700007200032000060016000006001600000600160001600000600025000060002c0000c0000600060000600006000040000010088c0002001c8c00c8c0188c,
  0x4ac010ac000ac00000014ac004ac010ac000ac00c6a0c6080007200000014ac004ac010ac000ac00c6a0c6080007200470000000148c0048c0108c0008c00072000000148c0048c0108c0008c00072,
  0x4900000100006000010000100080004ec000ec00080004ec000ec0029000006000700000600c6a0c608000720002500006000ac00c6a0c6080007200000014ac000ac00c6a0c6080007200000014ac,
  0x60000100006020cc0206c0108a000060000100006020cc0206c0108a00006000800000100000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec,
  0x148c0048c0108c0008c00072000000148c0048c0108c0008c00072006700007200032000060006000025000060008c00072000000148c0008c0007200060000600000100006020cc0206c0108a,
  0x14ac000ac00e6a0e6080007200000004ac010ac000ac00000014ac004ac010ac000ac00e6a0e6080007200000014ac004ac010ac000ac00e6a0e6080007200470000000048c0108c0008c00072,
  0x4ec010ec000ec00000014ec004ec010ec000ec004900000100006000010000100080004ec000ec00080004ec000ec0029000006000700000600e6a0e608000720002500006000ac00e6a0e60800072,
  0x7200060000600000100006020cc0206c0108a000060000100006020cc0206c0108a000060000100006020cc0206c0108a00006000800000100000014ec000ec00000004ec010ec000ec00000014ec,
  0x7000060168a000060017600006001710084c0002000c4c0184c0084c0010000100001000010000006000250170a000060084c0000c00006000200006000025000060008c00072000000148c0008c,
  0x3000025000060046c0006c00072000320000600025000060046c0006c000720003200006000200046c0006c000320000600230000a00084c0002c0174a0172a016ea016ca016aa000060170b00a0a,
  0xc8c0188c0088c0002001c8c0088c000400002500052000060002500052000060025000053000060005300006000250005200006000500088c0000001c8c00c8c0188c0088c00a50001110003200006,
  0xa0a00007000060168a0000600025000cc000000488c0486c00006000cc0000002c8c0288c0286c00006000cc016840108b0106a00e0a00a0a0000700006000cc002700005200006002500005000020,
  0x6000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000200446c000060170b0106a00e0a,
  0x700006004cc000cc0027000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700005200006,
  0xec0000600000014ec004ec010ec000ec000060047000e0a00a0a00007000060168a00006000000488c0486c00006000cc0000002c8c0288c0286c00006004cc000cc016840108b0106a00e0a00a0a,
  0x600250000400006000060000200506c0174b0150b00006000ec0000600000014ec000ec0000600000004ec010ec000f5000ec0000600000014ec004ec010ec000ec0000600000014ec004ec010ec,
  0x446c000060170b0106a00e0a00a0a00007000060168a0000600025000cc000200488c0486c00006000cc000200288c0286c00006000cc016840108b0106a00e0a00a0a0000700006000cc0027000052,
  0x10cc000cc0067000052000060006000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000020,
  0x16840108b0106a00e0a00a0a0000700006004cc000cc0027000025000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0xec0000600000014ec004ec010ec000ec0000600000014ec004ec010ec000ec000060047000e0a00a0a00007000060168a00006000200488c0486c00006000cc000200288c0286c00006004cc000cc,
  0x6000200206c0168a0108a00006000400005300053000400006000060000200506c0174b0150b00006000ec0000600000014ec000ec0000600000004ec010ec000ec0000600000014ec004ec010ec,
  0x188c0088c000010088c0002001c8c0088c0000001c8c00c8c0188c0088c00a5000001000010025000e6a00c6a0e6080c608000060002002c6c0286c010aa00006000200246c0206c0168a0000600071,
  0x148c0048c0108c0008c00072000000148c0048c0108c0008c0007200470000720003200006001000010000100001000000600025000060002c0000c00006000600006000060000400002001c8c00c8c,
  0x14ac004ac010ac000ac00c6a0c6080007200000014ac004ac010ac000ac00c6a0c608000720067000025000060008c00072000000148c0008c00072000000148c0048c0108c0008c0007200000,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec004900000100001000010000600080004ec000ec00080004ec000ec0029000006000700000600c6a0c6080007200000014ac004ac010ac000ac,
  0xc6a0c60800072000600000100006020cc0206c0168a000060000100006020cc0206c0168a000060000100006020cc0206c0168a00006000800000100000014ec000ec00000004ec010ec000ec00000,
  0x48c0108c0008c00072000000148c0048c0108c0008c00072000000148c0048c0108c0008c000720047000072000320000600060000600002500006000ac00c6a0c6080007200000014ac000ac,
  0xe6a0e6080007200000004ac010ac000ac00000014ac004ac010ac000ac00e6a0e6080007200000014ac004ac010ac000ac00e6a0e608000720067000025000060008c00072000000148c0008c00072,
  0x14ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec004900000100001000010000600080004ec000ec00080004ec000ec00290000060007000006,
  0x6000ac00e6a0e6080007200000014ac000ac00e6a0e60800072000600000100006020cc0206c0168a000060000100006020cc0206c0168a000060000100006020cc0206c0168a000060008000001,
  0x4000160000060016000006001600016000006000250170a000060084c0002c0000600020000600006000025
]
private def s4 : State := State.mk 4 2659105028696515027668164031394566394 11189846849554993765837068351116038687731461 4188290295161652458481 12635150 44243959222 58902371766 590296936258612495104 0 10889035741628487155856516113003680104448 0 8606711824 0 [(1, 8, 2), (1, 11, 3)]
private def w4 : List Nat := [
  0x60046c0006c000720003200006000200046c0006c00032000060023000006001110084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c008500124a124280000600051000060005100006,
  0x700006000ac0000600270000650008c000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000006000200246c0206c0108a000060007100032000060003000025,
  0x4cc000cc0029000006000730000600000014ac004ac010ac000ac000060067000073000060007300006000140174a0172a016ea016ca016aa000060170b00a0a00007000060108a000060108400a0a,
  0xcc00000004cc010cc000cc00490008540002c0100c000150174a0172a016ea016ca016aa000060170b0108a00a0a0000700006000cc0000600045000cc00020000cc0486c00006000cc0000200006,
  0x60008000045000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000080000800008000080000800009000045000cc00000014cc000cc00000014cc004cc010cc,
  0x2900000600065000ac00006000200486c00006000ac000060108400a0a0000700006000ac0000600270000000148c0048c0108c0008c000000148c0048c0108c0008c0067000060000730000600073,
  0x108a00a0a0000700006000cc0000600045000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0049000045000cc00020000cc0486c00006000cc0000200006004cc000cc,
  0x45000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00690000800008000080000800008000090008540002c0100c000150174a0172a016ea016ca016aa000060170b,
  0x148c0008c00e6a0e60800006000000148c0048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c0047000c6a0c6080000600060000650008c000000148c0008c0006000080,
  0x10000100006004ac000ac0000100006004ac000ac000720000600290000010000600001000060000100006000010000600001000060009000e6a0e60800006000010008c00e6a0e6080000600000,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0108a001120007200006006900000100000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00490000010000600001,
  0xc0a00a0a0000700006000ac0000600270000000148c0048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c00670000800000100000014ac000ac00000014ac004ac010ac,
  0x1ccc00ccc018cc008cc00a500000100001004cc0025000e6a0e608000720000600001000ac00e6a0e60800072000060000100006000ac00e6a0e6080007200006000200286c00006000ac0000601084,
  0x320000600060000600006000060000010008c00e6a0e60800006000000148c0008c00e6a0e6080000600060000400000100006008cc0002001ccc00ccc018cc008cc0002000ccc018cc008cc00000,
  0xac00c6a0c6080007200000014ac004ac010ac000ac00c6a0c6080007200470000000148c0048c0108c0008c00072000000048c0108c0008c00072000000148c0048c0108c0008c000720067000072,
  0x4ec000ec00080004ec000ec0029000006000700000600c6a0c608000720002500006000ac00c6a0c6080007200000014ac000ac00c6a0c6080007200000014ac004ac010ac000ac00000004ac010ac,
  0x60000100006020cc0206c0108a00006000800000100000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900000100006000010000100080,
  0x146c0046c0106c0006c004700084c000060011100006000200006000025000060008c00072000000148c0008c0007200060000600000100006020cc0206c0108a000060000100006020cc0206c0108a,
  0x7000060008c00045000060008c000200008c00c4a000320000600270000250006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c00000,
  0x48c0108c0008c000000148c0048c0108c0008c00670000250008c00025000060008c00025010ca010aa0000600025000060008c010c4010aa00a0a0080a00007000060008c010a400c0a0080a,
  0x1000010001014000150150a0008c0000c0170a0000600100000250150a0008c0000c0170a000060002500006001110084c0000600111000000148c0048c0108c0008c000000148c0048c0108c0008c,
  0x108c0008c00670000320000600030000600046c0006c00c4a000720003200006000600046c0006c000720003200006000200046c0006c00c4a00032000060023000060000250008c000000148c0008c,
  0xac00006010a400c0a0080a0000700006000ac00006000200206c00006000ac0000600270000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x400002500006008cc0002000ccc018cc008cc0002000ccc018cc008cc0000001ccc00ccc018cc008cc00a500002500025004cc002500084c00006001110000600025000ac00006000200486c00006,
  0x600007200032000060006000072000320000600060000250008c000000148c0008c000600010000100017040150a0130a010ca010aa0142a00c0a00a0a0080a0000700006000ac0008c0000c00006,
  0x60046c0006c000720003200006000200046c0006c00032000060023000006001710084c0002000c4c0184c0084c001000010000100000250170a000060084c0000c0000600100001000010000020,
  0x700006000ac0000600270000650008c000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000006000200246c0206c0168a000060007100032000060003000025,
  0x800009000045000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0049000045000cc00020000cc0486c00006000cc0000200006004cc000cc00290000060168400a0a,
  0x67000065000ac00006000200486c00006000ac000060008000045000cc00000014cc000cc00080000cc0000600000014cc004cc010cc000cc00000004cc010cc000cc0069000080000800008000080,
  0xc0150a0130a010ea010ca010aa000060170b0168a00a0a0000700006000cc000060000200006004cc000cc002900000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac00006,
  0x80000800008000080000800009000045000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0049000045000cc00020000cc0486c00006000cc008540102c0003500015,
  0x108c0008c000000148c0048c0108c0008c006700006000065000ac0000600000014ac000ac000060008000045000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00690,
  0x148c0008c00060000140000c0150a0130a010ea010ca010aa000060170b00a0a00007000060168a0000600073000060007300006016840108b00a0a0000700006000ac0000600270000000148c0048c,
  0xe6a0e60800006000000148c0008c00e6a0e60800006000000148c0048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c0047000c6a0c6080000600060000650008c00000,
  0xccc018cc008cc0000001ccc00ccc018cc008cc00a500000100001004cc0025000e6a0e6080007200006000200286c00006000ac000060168400c0a00a0a0000700006000ac0000600270000010008c,
  0xac0000600000014ac004ac010ac000ac000060067000001000ac00e6a0e60800072000060000100006000ac00e6a0e6080007200006000400002001ccc00ccc018cc008cc0000100006008cc00020,
  0x14cc000cc00000014cc004cc010cc000cc0049000001000060000100006000010000600001000060009000e6a0e608000720000600000014ac004ac010ac000ac000720000600000004ac010ac,
  0x148c0048c0108c0008c006700006000001000ac00e6a0e608000720000600000014ac000ac00e6a0e6080007200006000800000100000014cc000cc00000014cc004cc010cc000cc0069000001,
  0x6000000148c0008c00e6a0e6080000600060000010000600073000060000100006004ac000ac00072000060027000e6a0e60800006000000148c0048c0108c0008c00006000000048c0108c0008c,
  0x148c0008c00072000000148c0048c0108c0008c00072000000048c0108c0008c00072000000148c0048c0108c0008c000720047000072000320000600060000600006000060000010008c00e6a0e608,
  0x6000700000600c6a0c6080007200000014ac004ac010ac000ac00000004ac010ac000ac00c6a0c6080007200000014ac004ac010ac000ac00c6a0c608000720067000025000060008c0007200000,
  0x6000800000100000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900000100001000010000600080004ec000ec00080004ec000ec00290,
  0x60000600002500006000ac00c6a0c6080007200000014ac000ac00c6a0c60800072000600000100006020cc0206c0168a000060000100006020cc0206c0168a000060000100006020cc0206c0168a,
  0x600171000250006c000000146c0006c000000146c0046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004700084c00006001710000600020,
  0x16c4010cb016aa00e0a00a0a0080a00007000060008c016a4010ab00e0a00c0a0080a00007000060008c00025000060008c008540102c0003500e4a00c4a0003200006002700170a0002c001710084c,
  0x8c0000c000060002500006000250000600111000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000010008c00025000060008c001600008c0170a00006,
  0x6002300016000006001600000601034000350174a0170a000060006c0002c000060016000006000250174a000060006c0002c0000600060000010008c000000148c0008c00100001000000100006,
  0x108c0008c000000148c0048c0108c0008c00670000320000600030000600046c0006c016aa00c4a000720003200006000600046c0006c016ca016aa000720003200006000200046c0006c00c4a00032,
  0x6000200486c00006000ac00006016a4010ab00c0a0080a0000700006000ac00006000200206c00006000ac0000600270000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c,
  0x170a000060084c0002c00006001600000600160000060016000020000600007200032000060006000072000320000600060000250008c000000148c0008c0006000025016ca016aa0000600025000ac,
  0x4c000000044c0104c0004c000000144c0044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c004700144a0124a14428124280000600040001600000600160000060016000025,
  0x6000200206c000060008c000060027000032000060003000001000060046c0006c00072000320000600025000060046c0006c000720003200006000200046c0006c000320000600230000000144c,
  0x172a016ea016ca016aa000060002c00a0a000070000600025000060002500006000250000600090000060011100006000200246c0206c0108a0000600111000060007100006000200286c000060008c,
  0x34000150170b010ca010aa00a0a0000700006000ac00006000200486c00006000ac010a40168b0000700006004ac000ac002900003400015010ca010aa00a0a00007000060002500006000140174a,
  0x600000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00490,
  0x65000060006500006000650000600090000060010000100001000000600001000060008c0002c00006001000010000001000060008c0002c000060008000000014ac000ac00080000ac010ca010aa,
  0xac0486c00006000ac0002002c6c0206c0170b016ab010ab0168b0108b0000700006004ac000ac0029000001000060174a0172a000060008c00006000650000600001000060008c000060002c00006,
  0x14ac004ac010ac000ac00000004ac010ac000ac0069000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004900006500006000ac0000600020,
  0x150a0130a010ea010ca000060008c010aa0080a00007000060004500006000450000600045000060006500006000b000006000800011100000014ac000ac00080000ac0000600000004ac010ac000ac,
  0x6004ac000ac00000014ac004ac000ac004b0000140150a0130a010ea010ca0168a000060170b010aa0080a0000700006000ac00006000200486c00006000ac00045000ac002b0000140174a0172a,
  0xc60800072000060010000100001000000600001000060008c0002c00006000a000000014ac000ac000a0004ac000ac00000014ac004ac000ac006b000000014ac000ac00020000ac02c6c0286c010aa,
  0x108c0008c00006000000148c0048c0108c0008c00006000000048c0108c0008c00006000000148c0048c0108c0008c0000600670000200486c000060008c0000600060000600000100e6a00c6a0e608,
  0x6000200246c0286c0206c0170b016ab010ab0168b0108b0000700006004cc000cc00290000060007100025008ac0002000cac018ac008ac0000001cac00cac018ac008ac0085000006000000048c,
  0x140150a0130a010ea010ca010aa000060170b00a0a0000700006000cc00006000200486c00006000cc000140174a0172a0150a0130a010ea010ca010aa00112000060170b00a0a0000700006000cc,
  0x4cc010cc000cc00000004cc010cc000cc006900008000080000800008000080000800009000000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490,
  0x10ab0168b0108b0000700006004cc000cc0029000065000060006500006000650000600065000060006500006000650000600090000060008000000014cc000cc00000004cc010cc000cc00000014cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004900006500006000cc0000600020000cc0486c00006000cc0006500006000cc000060002002c6c0206c0170b016ab,
  0x8cc000060000100006008cc000060002001ccc00ccc008cc000060089000000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc,
  0x5300006000b0000060000100006008ec0002001cec00cec018ec008ec0000001cec00cec018ec008ec00a5000080008cc0000600065004ec0025000006000800000600ccc008cc000060000100006,
  0x10c00160000060010c008ec008cc0174a0172a0170a000060010c00a0a0000700006002b000065000060000100006008ec008cc0174a0172a0170a0000600a0a000070000600053000060006500006,
  0x10c000000150c0050c0010c006b0000000150c0010c000200010c02c6c0286c0170b010ab00e6b00007000060050c0010c000000150c0050c0010c004b0000200486c0170b0130b00a0a0000700006,
  0x7100060000600000100e6a00c6a0e6080c60800072000060008000040000a00002000d0c0190c0090c0000600001000060090c0000600001000060090c00006008b0000000150c0010c000a00050c,
  0x6000cc000140174a0172a0150a0130a010ea010ca010aa000060170b00a0a0000700006000cc00006000200246c0286c0206c0170b016ab010ab0168b0108b0000700006004cc000cc0029000006,
  0x14cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490000140150a0130a010ea010ca010aa00172000060170b00a0a0000700006000cc00006000200486c,
  0x6500006000650000600090000060008000000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006900008000080000800008000080000800009000000,
  0xcc0000600020000cc0486c00006000cc0006500006000cc000060002002c6c0206c0170b016ab010ab0168b0108b0000700006004cc000cc002900006500006000650000600065000060006500006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004900006500006,
  0x8ec0000001cec00cec018ec008ec00a5000080008cc0000600065004ec00250000060000100006008cc000060000100006008cc000060002001ccc00ccc008cc000060089000000014cc000cc00000,
  0x7000060010c002b00000100006008ec008cc0170a0150a0130a0000600a0a00007000060006500006000530000600065000060005300006000b0000060000100006008ec0002001cec00cec018ec,
  0x2c6c0286c0170b016ab00e6b00007000060050c0010c000000150c0050c0010c004b000100000060010c008ec008cc0170a0150a0130a000060010c00a0a0000700006000200486c0172b0170b00a0a,
  0x40000a00002000d0c0190c0090c0000600001000060090c0000600001000060090c00006008b0000000150c0010c000a00050c0010c000000150c0050c0010c006b0000000150c0010c000200010c,
  0x148c0048c0108c0008c00c6a0c608000720067000072000320000600060000000148c0008c000060004000060000600000100e6a00c6a0e6080c608000720000600080000800000600ccc008cc00006,
  0x60000000148c0008c00c6a0c6080007200060000010000600001000060000100006000700000600c6a0c60800072000000148c0048c0108c0008c000000048c0108c0008c00c6a0c6080007200000,
  0x1000060000100006000700000600e6a0e60800072000000048c0108c0008c000000048c0108c0008c00e6a0e60800072000000148c0048c0108c0008c00e6a0e6080007200670000720003200006,
  0x320000600030000600044c0004c000720003200006000600044c0004c000720003200006000200044c0004c0003200006002300002000060000000148c0008c00e6a0e60800072000600000100006,
  0x8c00006000200284c000060008c00006000200204c000060008c0000600270000000046c0106c0006c000000146c0046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c00670,
  0x150a0130a016ea016ca016aa000060008c00a0a000070000600025000060002500006000250000600090000060011100006000200244c0204c0108a0000600111000060007100006000200484c00006,
  0x484c00006000ac00074000150170b00c0a00a0a0000700006000ac010ca010aa000060000200006004ac000ac0029000034000150000c010ca010aa00a0a00007000060002500006000140174a0172a,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac0069000080000ac0000600000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0049000020,
  0x10ea010ca0168b00a0a0080a00007000060008c0000c000060010000100017040150a0130a010ea010aa0168b00a0a0080a00007000060008c0000c000060008000000014ac000ac00000004ac010ac,
  0xac0029000001000060008c000060000c00006000650000600001000060150a0130a000060008c00006000650000600065000060006500006000900000600100001000010000006017040150a0130a,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac0049000020000ac0484c00006000ac0006500006000ac000060002002c4c0204c0170b016ab010ab0168b0108b0000700006004ac,
  0x6500006000b000006000800011100000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac006900006500006000ac0000600000014ac000ac00000004ac,
  0x6004ac000ac00000014ac004ac000ac004b0000200484c00006000ac00045000ac002b0000140150a0130a010ea010ca000060000c010aa0080a0000700006000450000600045000060004500006,
  0x10ea010ca00a0a0080a00007000060008c0000c00006000a000000014ac000ac000a0004ac000ac00000014ac004ac000ac006b0000a0000ac0000600000014ac000ac00020000ac02c4c0284c010aa,
  0x20000600007200032000060006000072000320000600060000000146c0006c0006000060000600000100e6a00c6a0e6080c608000720000600100001000010000006017040150a0130a
]
private def s5 : State := State.mk 4 2659105028696496138202232551739969786 11168068778072053704175407764554352198201093 56219622650712896497 12635150 1294286262 58902371766 1125899906842880 512 158456325028528675187088949248 0 16777224 0 [(1, 8, 2)]
private def w5 : List Nat := [
  0x8c000000148c0048c0108c0008c004700086c0000000c6c0186c0086c0000001c6c0086c0000001c6c00c6c0186c0086c0081000111000320000600030000060042c0002c000200042c0002c00230,
  0x48c0108c0008c00670008740174a0172a0170a016aa0168a0017200006016cb00a0a0080a0017200007000060008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c,
  0x48c0108c0008c000000148c0048c0108c0008c0047000a0a0080a00007000060306c001000306c000000306c0001000060000250008c000000048c0108c0008c000000048c0108c0008c000000148c,
  0x148c0048c0108c0008c00670001400108c000950306c0170b016cb000060008c000200306c0504c0150b014cb000060008c00006001200008c000000048c0108c0008c000000048c0108c0008c00000,
  0x10cb0108b00c8b0166b0106a00a0a00007000060048c0008c002700306c00060000200306c0504c0000c014cb000060008c00006001200008c000000048c0108c0008c000000048c0108c0008c00000,
  0x60386c010eb010cb00ecb0166b0106a00a0a0080a000f200007000060048c0008c000200306c0286c0284c010cb010ab00cab0166b0106a0080a00007000060048c0008c000200306c0206c0204c,
  0x124b00a0a0080a001720000700006008ac000060002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00001008ac00025008ac0002000cac018ac008ac008500008c000200306c0444c,
  0x80a000070000600025000250002500006000500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470001600008c0004000060004cc,
  0x8c00040001730000700006008ac000060002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00001008ac00025008ac0002000cac018ac008ac008500002500025000060166b00a0a,
  0x48c0108c0008c000000148c0048c0108c0008c004900306c000200206c0204c0108a000060108a00c8b00a0a0080a00007000060306c00100000060306c000000306c0001000006000000006000160,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0069000001000060008c0346c0306c000060166b0008c000250008c000000048c0108c0008c000000048c0108c0008c00000,
  0x200206c0204c0108a000060108a00c8b00a0a0080a0017200007000060088c000060008000c8c0088c000250088c000800088c0008000c8c0088c0089000080000800008000090000250008c00000,
  0x60000100006000150174a0172a0170a00006016cb00a0a0000700006000900086c0000000c6c0186c0086c0108400c8b00a0a0080a00007000060086c0000001c6c00c6c0186c0086c0081000080,
  0x108c0008c000000148c0048c0108c0008c0049000002000060000100006000150174a0170a016aa00006016cb0122a00a0a0000700006000140174a0172a0170a016aa00006016cb00e0a00a0a00007,
  0x148c0048c0108c0008c0069000874000150108a00c8b0142a0122a00a0a0080a0017200007000060008c016ca000060008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c,
  0x7000060002c010ca00111000060000000080000800000600c8c0088c000250088c000800088c000800000600c8c0088c00890000250008c000000048c0108c0008c000000048c0108c0008c00000,
  0x168a00006016cb000060006c000200484c0130b012cb000060006c00006000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000a0a0080a,
  0x600060000200484c0000c0150a012cb000060006c00006000000446c0046c0106c0006c000000446c0046c0106c0006c000000146c0046c0106c0006c00670000740006c000150174a0172a016aa,
  0xa0a0080a00007000060086c0000001c6c00c6c0186c0086c00810000250306c000250170a0150a000060150a0142a00a0a0080a00007000060306c0000600100000060306c000000306c000100000c,
  0x6000250150a0130a0142a0122a00a0a0080a00007000060002c0000c010ca00006001000010000000000250086c0000000c6c0186c0086c000140170a0150a0130a010ea010aa0142a0122a00e0a,
  0x308c000100006c00072000000046c0106c0006c00072000000046c0106c0006c000000046c0106c0006c00072000000146c0046c0106c0006c0007200470000720003200006001000010000100,
  0x60088c0000001c8c00c8c0188c0088c00810000250308c000e00308c0484c000060130b012cb0122a00e0a00a0a0080a00007000060308c000000308c00e0a00a0a0080a0000700006001000308c,
  0xc8c0188c0088c0000000c8c0188c0088c00020000ac0088c000750444c0484c000150000c0170a0150a010aa0108a00e6a00072000060130b012cb010cb0122a00e0a00a0a0080a0007200007,
  0x700006001000308c000000308c000100006c00072000000046c0106c0006c000000046c0106c0006c00072000000146c0046c0106c0006c00072004700007200032000060006000000000250088c,
  0x12cb010cb0122a00a0a0080a0007200007000060088c0000001c8c00c8c0188c0088c0081000001000060308c0484c000060130b012cb0122a00a0a0080a00007000060308c000000308c00a0a0080a,
  0x130b012cb0122a00a0a0080a0007200007000060088c0000000c8c0188c0088c0000000c8c0188c0088c008940088c000750444c0484c000150000c0150a010ea010aa0108a0166a00072000060130b,
  0x60088c0000001c8c00c8c0188c0088c008100000100006000750006c0174a000060002c000060170b00a0a0080a00007000060308c001000308c000000308c000100006c000720000000060000ac,
  0x8500003200006000300002c000200006000000001600088c0000000c8c0188c0088c000140000c0174a0172a0150a0130a010ea010aa0108a00006000ac0002c00006010cb00a0a0080a0007200007,
  0x284c000060048c0008c000200204c00c8a000060048c0008c002700011100006000d10124a124280000600051000060005100006000510086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c,
  0x8c000200484c000060008c00001000060048c0008c0002001cac000950444c0000c0150a0130a010ea010aa000d2000060170b010cb0106a00a0a000070000600c8a000d2000060048c0008c00020,
  0x14ac004ac010ac000ac0000600670000250008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000025,
  0x2c4c0284c010aa00006000200244c0204c00c8a000060007100006000200204c0108a00c8a00006000600006000001000ac0000600000014ac000ac0000600000014ac004ac010ac000ac0000600000,
  0x48c0008c0000100006016ca014ca012ca010ca000d2000060048c0008c002d000006001000010000100001000000600001000060002c0000c000060006000060000600000100e6a0e6080000600020,
  0xa0a00007000060168a000060002005c4c00171000060164a000c0000c0000c0000c0000000148c0048c0008c000000148c0048c0008c004d000000014ac004ac000ac000d200006000d00000100006,
  0x100000060002c0174a0170a016ea000060002c000060588c000400588c0002c000d200006000000588c0005000a0a0080a000d20000700006016ca000a0014ca012ca010ca00caa00006016cb00c0a,
  0x144a1442800006000510124a124280000600160000060016000001000060002c0174a0172a0170a016ea00006000400002000c8c0188c0088c000d3000060088c0000001c8c00c8c0188c0088c00a50,
  0x148c0048c0108c0008c0047000001000060008c0002500001000060008c0002500a0a000070000600c8a000d2000060008c000200284c000060008c000200204c00c8a000060008c0027000006000d1,
  0x10088c0000001c8c00c8c0188c0088c00a5000025000250048c00250000060006000025000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00000,
  0x588c000060002c016cb00c0a00a0a0080a00007000060588c000250588c000000588c00050000060164a000c0000c00004000001000060088c0000100006016ca014ca012ca010ca000d2000060088c,
  0x40000400002000c8c0188c0088c00040000530000600025004ac0005200006002500088c000250088c0000001c8c00c8c0188c0088c00a5000001000060588c00080014ca012ca00caa00c8a00006,
  0x25000c00188c008950002c000060005300006000100088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a50000250e609000f60144a1442800006000510124a12428000060005100006,
  0xac000200204c00006000ac002700048c0025000025000060088c000000005300006008ac0000000cac018ac008ac00a100005300006008ac0000000cac018ac008ac0002500006008ac0081000053,
  0x14ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700000100006000ac000250000100006000ac00025000d200006,
  0xac00000014ac004ac010ac000ac006700002500000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700006000025,
  0x60588c00080014ca012ca010ca00c8a000060588c00006016cb00c0a0080a000070588c00006000000588c00050000060164a00040000600002500000014ac000ac000250000600000004ac010ac,
  0x4ac0005200006002500088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a5000001000060588c00080014ca012ca00caa00c8a000060588c000060002c016cb00c0a00a0a0080a00007,
  0x10588c00001000060588c00006016cb00c0a0080a000070588c00006000000588c00050000060164a0144a0124a14428124280000600040000400002000c8c0188c0088c00040000530000600025,
  0x7100006001110086c0004000040000250088c000010088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a5000001000060588c000060002c016cb00c0a00a0a0080a00007000060588c,
  0x4700164b00e0a00c0a00a0a00007000060108a00006010840164b00e0a00c0a00a0a00007000060008c0027000e6a0e608000060007100c6a0c608000060007100006000200244c0204c0108a00006,
  0x16aa000060170b0000600025000ac0000600000014ac004ac010ac000ac0000600670000140174a0172a016ea016ca016aa000060170b0000600025000ac0000600000014ac004ac010ac000ac00006,
  0x4cc000cc0000200006004cc000cc002900000600000014ac004ac010ac000ac00006006700008c000250008c000000148c0048c0108c0008c00470000250008c00060000140174a0172a016ea016ca,
  0x60008000080000cc0000600025000cc00000004cc010cc000cc00690000800008000080000800009000025000cc00000004cc010cc000cc00000004cc010cc000cc0049000025000cc0000200006,
  0xac0170b0007200006004700164b00c0a00a0a00007000060108a0000600025000f2000060048c0008c010840164b00c0a00a0a00007000060048c0008c00270000060007100006000600006000073,
  0x14ac004ac010ac000ac0170b000720000600670000140174a0172a016ea016ca016aa000060170b00092000720000600000004ac010ac000ac0170b00092000720000600000014ac004ac010ac,
  0x14ac004ac010ac000ac0108a001120007200006006700008c000000048c0108c0008c000000148c0048c0108c0008c0047000060000140174a0172a016ea016ca016aa000060170b000920007200006,
  0x4cc010cc000cc00690000800008000080000800009000025000cc00000004cc010cc000cc00000004cc010cc000cc0049000006000200204c0168a0108a000920000600171000720000600000,
  0x204c0168a0108a000060002005c4c000060164a16648001710000600111000600006000160000060016000160000060000100006000ac0008c0002c000060008000080000cc016aa0000600025000cc,
  0x108c0008c00470000250008c0000200006010aa0108a0000600025000f2000060048c0008c0108400a8b00c0a00a0a00007000060048c0008c00270000060002002c4c0284c016aa010aa0000600020,
  0x60048c0008c002700086c000060011100006001600000600160000060016000001000060170a010aa0108a000060002c0000c0000600060000250008c000000048c0108c0008c000000148c0048c,
  0x470000250008c00025000060164b00e0a00c0a00a0a0000700006010ea010ca0108a000060108400e8b0164b00c0a00a0a0080a000f200007000060048c0008c010840164b00e0a00c0a00a0a00007,
  0x10ea0108a000060086c0002c0000c00006001000010000001000060170a0150a0130a010ca0108a000060002c0000c0000600060000250008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x60048c0008c010840164b00a0a00007000060048c0008c0007200270000000048c0108c0008c000000148c0048c0108c0008c00470000060006000100001000010000001000060170a0150a0130a,
  0x8ac000d200a100000001cac008ac0000001cac00cac018ac008ac0081000160030ac0164b0000100006030ac00000030ac0008c0002c00c8b0164b00a0a0080a000070000600000030ac00010000d2,
  0x8c0027000c6a0c60800006000600006000000014ac004ac010ac000ac0108a0007200006000000000001cac008ac0000001cac00cac018ac008ac001000008c010ca000d20000001cac00cac018ac,
  0xac0000600000014ac004ac010ac000ac00006004700164b00c0a00a0a00007000060108a0000600025000f2000060048c0008c00006000200284c000060008c010840164b00c0a00a0a0000700006,
  0x600670000140174a0172a016ea016ca016aa000060170b00e6a0e60800092000720000600025000ac00e6a0e60800092000720000600000004ac010ac000ac00092000720000600000004ac010ac,
  0x600060000140174a0172a016ea016ca016aa000060170b00e6a0e60800092000720000600025000ac00e6a0e60800092000720000600000004ac010ac000ac0000600000014ac004ac010ac000ac,
  0x1120007200006006700008c00e6a0e60800006000250008c00e6a0e60800006000000048c0108c0008c00006000000048c0108c0008c000000148c0048c0108c0008c00470000250008c00e6a0e608,
  0x600006000060000600008000080000cc0000600025000cc006900008000080000800009000025000cc00000004cc010cc000cc004900007200006000730000600000014ac004ac010ac000ac0108a,
  0x10aa0164b00e0a00a0a0080a000d200007000060008c010a40164b00e0a00c0a0080a00007000060008c000200204c000060008c002700000c00006001110086c00006001110086c000060011100006,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000250008c00001000060130a010ea010ca010aa000060008c00025000060008c0130a010ea010ca010aa00006010c4,
  0xcac018ac008ac0002000cac018ac008ac000d300006008ac000060002000cac018ac008ac0000001cac00cac018ac008ac00a5000025000250004500045002500008c000250008c000250008c00000,
  0x86c0002c0000c00006001000010000100000140164b0142a0122a00c0a00a0a0080a00007000060170a0150a0130a010ca010aa000060002c0000c000060010000060000400002500006008ac00020,
  0xa0a00007000060168a00006001710000600051000060086c0002000c6c0186c0086c0010000100000140164b0142a0122a00e0a00c0a00a0a0080a00007000060170a0150a0130a010ea010ca00006,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c00470000650124b0008c000140000c0150a0130a010ea010ca010aa000060170b00006000c00008c000a00008c000800008c00270,
  0x65000ac00006000140000c0150a0130a010ea010ca010aa000060170b0000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac0000600670000650130b0008c000000048c0108c,
  0x8c000800008c0027000a0a00007000060168a00006001710124a12428000060005100006000510000600160000060016000001000060086c0002c0174a0172a0170a016ea016ca000060006000060,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000250008c001200008c00006000140000c0150a0130a010ea010ca010aa000060170b00006000c00008c000a0,
  0x14ac000ac00006000140000c0150a0130a010ea010ca010aa000060170b0000600000004ac010ac000ac0000600000014ac004ac010ac000ac0000600670000250150b0008c000000148c0008c00000,
  0x6001600016000006001600000600001000060002c0174a0172a0170a0000600025000060086c016ea0000600171000060086c016ca0000600171016aa00006000600006000025000ac0000600000,
  0x8c000200204c0168b00a0a00007000060008c002700144a0124a144281242800006001600000600160000060016000001000060086c0002c0174a0172a0170a016ea016ca00006001600000600160,
  0x170b00a0a00007000060168a0000600171010e4000f20000600095016eb00a0a0080a000f200007000060008c00025016cb00a0a0080a000d200007000060008c000200284c016ab0080a0000700006,
  0x170b00a0a0080a0000700006008ac00001008ac0002000cac018ac008ac0000001cac00cac018ac008ac00a5000025004ac00025004ac00250016aa00006000140150a0130a010ea010ca010aa00006,
  0x470000200484c0172b00a0a0080a00007000060008c001600000600160001600000600001000060086c0002c0174a0172a0170a016ea016ca0000600040000140150a0130a010ea010ca0108a00006,
  0x4ac010ac000ac0000600000014ac004ac010ac000ac0000600670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x150a0130a010ea010ca000060170b00a0a00007058cc000060002500006058cc000b0016aa00006000140150a0130a010ea010ca010aa000060170b00a0a00007000060168a00006001710000600000,
  0x4cc000cc000a0004cc000cc000a000006004cc000cc00025000cc002b000025058cc000140174a0172a0150a0130a016ea016ca000060002c00a0a0080a000070000600025058cc00025058cc00014,
  0x14cc004cc000cc00000014cc004cc000cc004b0000200484c0172b0170b0130b00a0a0080a0000700006000cc000140150a0130a010ea010ca0108a000060170b00a0a0080a0000700006000a0,
  0x32000060004000040000600006000000014ac000ac00006001600000600160001600000600100000060086c0002c0174a0172a0170a016ea016ca00006000a000000014cc000cc000a0004cc000cc,
  0x60000ac00072000060088c000060002000c8c0188c0088c0000001c8c00c8c0188c0088c008500006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000072,
  0x1cac00cac018ac008ac00a500002500072000060164a0000600025000250000100006004ac00c6a0164a0144a144280c60800072000060000100006004ac0164a0144a1442800006002500088c,
  0x6008ac0144a14428000060002000cac018ac008ac0164a000060002000cac018ac008ac00025008ac0000100006008ac0164a0144a14428000060002000cac018ac008ac0164a0144a1442800006,
  0x4cc000cc00c6a0c608000060000100006004cc000cc00c6a0c60800006002700002c0007200006000250000600c6a0c6080007200006000250000600c6a0c6080007200006000700088c0004000001,
  0x88c0002000c8c0188c0088c00060000250000600c6a0164b0c6080007200006000250000600c6a0c6080007200006000600000100006000cc00c6a0c60800006000c0004cc000cc000060000100006,
  0x284c000060008c00c6a0c60800072000340002c0174a0172a016ea016aa000060170b0168b00a0a000070204c000060008c00c6a0c60800072002700006c0004000073000060088c0002000c8c0188c,
  0x25008ac0002001cac008ac0002000cac018ac008ac0000001cac00cac018ac008ac008500000600c6a0c60800072000c00008c000340002c0174a0172a016ea0168a000060170b016ab0080a00007,
  0xa0a0000700006044cc0000600160000060170b00c0a0080a000070000600070010aa00006000140174a0172a016ea016aa000060170b00c0a00a0a0007200007000060108a000060011100006008ac,
  0x2000cac018ac008ac001000010000100000060000100006008ac0008c0444c0000c0170a0150a0130a010ea000060006000160000060170b0168b00c0a0080a000070000600160000060170b00c0a,
  0x70000605ccc0000600100000060170b00c0a0080a000070000600070016aa00006000140000c0150a0130a010ea010aa000060170b00c0a00a0a0007200007000060168a000060017100006008ac,
  0x720004000160000060016000160000060000100006008ac0006c05c4c0002c0174a0172a0170a016ea000060006000100000060170b0108b00c0a0080a000070000600100000060170b00c0a00a0a,
  0x8ac0000100006008ac0000c0150a000060008c0002c000060007200006008ac00025008ac0002001cac008ac0002000cac018ac008ac0000001cac00cac018ac008ac00850000060008c00c6a0c608,
  0x20000200006000060000400006000025000060002500006000250000600025000060007000006008ac0002000cac018ac008ac0002000cac018ac
]
private def s6 : State := State.mk 4 2660403102988519987029507033220206842 11168068778072053704175412377366271337737989 56219622650712896497 12635150 1296641462 58902371766 1125899906842880 0 158456325028528675187088949248 0 16777224 0 [(1, 8, 2)]
private def w6 : List Nat := [
  0x4c000000144c0044c0104c0004c000000144c0044c0104c0004c0063000006000710144a1442800006000510082c0002000c2c0182c0082c0000001c2c00c2c0182c0082c008500124a1242800006,
  0xac0000600270000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000032000060003000001000060046c0006c000720003200006000200046c0006c000320000600230,
  0x25040cc00001000060170b00a0a00007040cc0000600001040cc000b0010aa00006000140174a0172a016ea016ca016aa000060170b00a0a00007000060108a000060011100006000200286c00006,
  0x168a000060170b00a0a0080a00007000060000100006000cc000a000006004cc000cc00025000cc002b0000140174a0172a0150a0130a010ea010ca00006000ac00a0a0080a000070000600025040cc,
  0xac0000600100001000016000006000ac0082c0170a0150a0130a010ea010ca00006000a000000014cc000cc00000014cc004cc000cc000a000006004cc000cc004b0000140150a0130a010ea010ca,
  0x25000cc002b000006000200246c0206c0170b0168a0108a0000600171000060011100006000710000600000014ac004ac010ac000ac0000600000004ac010ac000ac0000600670000200486c00006,
  0xa0000a0000a0000a000006000a0000b000000014cc000cc00000014cc004cc000cc010840000700006004cc000cc004b00000100006000cc0000200006000cc0108a000060000100006004cc000cc,
  0x6000d000c6a0c60800006001000010000001000060082c0170a0000600160000060016000025000060170a00006000a000000014cc000cc00000014cc004cc000cc000a000006004cc000cc006b0,
  0x14cc000cc00000004cc010cc000cc00000004cc010cc000cc006d000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc004d0000250000600025000060002500006000250000600025,
  0xcec018ec008ec0000001cec00cec018ec008ec00a50000c0018cc0000600025004ec00025004ec00250000060002000ccc018cc000060002000ccc018cc000060002000ccc018cc00006008d000000,
  0x1500a0a0080a000070000600001000060050c0010c002900002500006010140001500a0a0080a000070000600025000060005300006000530000600090000060002000cec018ec008ec0002001cec,
  0xd0c0190c0090c0000600890000000150c0010c000000150c0050c0010c000800050c0010c00690000000150c0010c000000150c0050c0010c00001000060050c0010c0049000001000060010c01014,
  0xac0000600270000000148c0048c0108c0008c000000048c0108c0008c006700006000000014ac000ac0000600060000c000040000800002000d0c0190c0090c0000600001000060090c0000600020,
  0x1ccc00ccc018cc008cc00a5000025004cc00025004cc0025000006000200246c0206c0168a0108a00006001710000600111000060007100006000200486c00006000ac00006000200286c00006,
  0x100006000ac0082c0000c000060016000006001600000100006000ac0000c0000600040010840080a0000700006016aa00006008cc0002001ccc00ccc018cc008cc0002001ccc00ccc018cc008cc,
  0x530000600053000060009000006008cc0002000ccc018cc008cc0002001ccc00ccc018cc008cc0000001ccc00ccc018cc008cc00a5000025004cc00025004cc0025000c6a0c608000060010000100,
  0x4ec000ec004900000100006000ec01014000150170b00c0a00a0a0080a00007000060000100006004ec000ec002900002500006010140001500c0a00a0a0080a000070000600025000060002500006,
  0x14ec000ec00000014ec004ec000ec00000014ec004ec000ec00080004ec000ec006900002500006000ec0000600000014ec000ec00000014ec004ec000ec00000014ec004ec000ec0000100006,
  0x320000600060000000148c0008c0006000060000400008000080008ec000060002000cec018ec008ec000060000100006008ec000060002001cec008ec000060002000cec018ec008ec0000600890,
  0xcc0000600000004cc010cc000cc00c6a0c608000060067000006000010000600c6a0c608000720000600070000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000072,
  0x6000000346c0306c00050000060044c0004c000200044c0004c00230000200006000060000010000600c6a0c60800072000060006000000014cc000cc00c6a0c6080000600000014cc004cc010cc,
  0x130a010ea0108a000060306c00006010cb0142a0122a0080a000070306c0000600160000060082c000150000c0170a0150a0130a010ea010aa000060306c00006010cb0142a0122a00a0a000070306c,
  0x6001110003200006000300004c00040000250086c0002000c6c0186c0086c0002001c6c00c6c0186c0086c0000001c6c00c6c0186c0086c00a50000250306c000800082c000150000c0170a0150a,
  0x170b0000600000014ac000ac0000600000014ac004ac010ac000ac0000600000004ac010ac000ac000060047000a0a00007000060108a0000600025000d2000060008c000200286c000060008c00270,
  0x470000200486c000060008c00060000140174a0172a016ea016ca016aa000060170b0000600000014ac000ac0000600000004ac010ac000ac0000600670000140174a0172a016ea016ca016aa00006,
  0x25004cc00025004cc0025000006000200246c0206c0168a0108a00006001710000600000004ac010ac000ac0000600670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x14ac000ac000060016000006001600000100006000ac0004c000060004000025016aa00006008cc0002000ccc018cc008cc0002001ccc00ccc018cc008cc0000001ccc00ccc018cc008cc00a50,
  0x200486c000060008c00025010ca010aa0000600001000060008c010c4010aa00a0a0080a000d200007000060008c010a400c0a0080a00007000060008c002700082c0000600111000060006000060,
  0xcac018ac008ac0000001cac00cac018ac008ac00a5000025004ac00025004ac00250000000148c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00470,
  0x4c00c0a0080a00007000060008c0007200270000720003200006001000010000001000060004c0082c0000c00006001000010000060000400002500006008ac0002000cac018ac008ac0002001cac,
  0x60000250000600c6a0c6080007200000014ac000ac00c6a0c6080007200000014ac004ac010ac000ac00000004ac010ac000ac00c6a0c608000720047000006000c00008c00072000c00008c0286c,
  0x104c0004c000000044c0104c0004c004700000600111000060007100e6a0e608000060007100c6a0c60800006000200002000060000c00008c0486c0004c00c0a00a0a0080a00007000060008c00072,
  0xa0a00007000060046c0006c000200006c00270000000044c0104c0004c000000044c0104c0004c000000144c0044c0104c0004c00670000010004c00006000000144c0004c0166a00006000000044c,
  0x15010ab0108a00e0a00c0a0080a000070288c00006000000288c0006c0004c0082c0100c000150122a00e0a00c0a0080a0000700006000000288c00010000060046c0006c010840122a00e0a00c0a,
  0xc8c0188c0088c0000001c8c00c8c0188c0088c00810000010288c00001000060004c0082c0100c00015010ab0108a0122a00e0a00c0a0080a00007000060288c00001000060004c0082c0100c,
  0x88c0000000c8c0188c0088c0000001c8c00c8c0188c0088c00160000060088c0004c0082c0100c000150122a00e0a00c0a0080a00007000060000001c8c00c8c0188c0088c00a1000001000060088c,
  0x4c0166a0000600060000010006c0000600020000010008c00001000060048c0008c00230000010508c000010508c00006000200508c000720000600030000060006c0166a00006000000000100006,
  0x44c0104c0004c00670000000144c0044c0104c0004c000000044c0104c0004c004700166a000060006000100001000010000001000060082c000150000c0000600060000010004c00006000000144c,
  0x288c00010000060046c0006c010840142a0122a00c0a00a0a00007000060046c0006c000200046c0006c002700000600111000000144c0044c0104c0004c000000044c0104c0004c000000144c,
  0x7000060000001c8c00c8c0188c0088c00a100000001c8c0088c0000001c8c00c8c0188c0088c0081000001000060288c000010288c00006000000288c0006c0142a0122a00c0a0080a0000700006,
  0x1014000150170a000060004c0082c0000c000060006000001000060046c0006c000000000001c8c0088c0000001c8c00c8c0188c0088c0000100006010ab0108a000060088c0142a0122a00c0a0080a,
  0x50000060044c0004c000200044c0004c00230000000144c0004c000000144c0044c0104c0004c000000144c0044c0104c0004c006300164a000060006000060000600006000100001000010000006,
  0x10ea010aa0108a000060306c00006010cb0122a00a0a0080a00007000060306c000140000c0170a0150a0130a010ea010aa000060306c00006010cb0122a00a0a000070306c00006000000346c0306c,
  0x186c0086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00a50000060004c000400002000c6c0186c0086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00a50000140170a0130a,
  0x182c0082c0164a00006000200004000040000530000600250000060586c000140000c0150a0130a010ea010ca010aa000060586c000060170b00a0a000070586c00006000000586c000500002000c6c,
  0x60046c0006c000720003200006000200046c0006c0003200006002300004c000000144c0044c0104c0004c000000144c0044c0104c0004c0063000006000710082c0144a14428000060002000c2c,
  0x6004cc000cc004900000600111000060007100006000200286c00006000ac0000600270000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000032000060003000001,
  0x1ccc00ccc018cc008cc0089000080000800008000080000800009000000014cc000cc00000014cc004cc000cc0000200006004cc000cc0069000000014cc000cc00000014cc004cc000cc0108400007,
  0xccc018cc008cc0000001ccc00ccc018cc008cc00a5000025004cc00025004cc0025000c6a0c6080000600100001000000100006000ac0004c00006000800002000ccc018cc008cc00025008cc00020,
  0xec0000100006004ec000ec00290010140001500c0a00a0a0080a0000700006000250000600025000060002500006000530000600053000060009000006008cc0002000ccc018cc008cc0002001ccc,
  0x4ec000ec00080004ec000ec0069000000014ec000ec00000014ec004ec000ec00000014ec004ec000ec0000100006004ec000ec0049001014000150170b00c0a00a0a0080a00007000060000100006,
  0x18ec008ec0000600080008ec000060000100006008ec000060002001cec008ec000060002000cec018ec008ec000060089000000014ec000ec00080000ec0000600000014ec004ec000ec00000014ec,
  0x700006004cc000cc00490000060011100006000710000600000014ac004ac010ac000ac0000600000004ac010ac000ac0000600670000200486c00006000ac000060006000040000800002000cec,
  0x1ccc00ccc018cc008cc0089000080000800008000080000800009000000014cc000cc00000014cc004cc000cc010840000700006004cc000cc0069000000014cc000cc00000014cc004cc000cc01084,
  0x4cc010cc000cc004d000025000060002500006000250000600025000060002500006000d000c6a0c60800006001000010000025000060170a00006000800002000ccc018cc008cc00025008cc00020,
  0x4ec00250000060002000ccc018cc000060002000ccc018cc00006008d000000014cc000cc00000004cc010cc000cc00000004cc010cc000cc006d000000014cc000cc00000004cc010cc000cc00000,
  0x6000250000600025000060005300006000530000600090000060002000cec018ec008ec0002001cec00cec018ec008ec0000001cec00cec018ec008ec00a50000c0018cc0000600025004ec00025,
  0x690000000150c0010c000000150c0050c0010c00001000060050c0010c00490010140001500a0a0080a000070000600001000060010c00001000060050c0010c00290010140001500a0a0080a00007,
  0xc00002000ccc018cc0000600040000800002000d0c0190c0090c0000600001000060090c000060002000d0c0190c0090c0000600890000000150c0010c000000150c0050c0010c000800050c0010c,
  0x60168a000060017100006000200486c00006000ac00006000200286c00006000ac0000600270000000148c0048c0108c0008c000000048c0108c0008c006700006000000014ac000ac0000600060,
  0x16ea016ca00006000ac00a0a0080a000070000600025058cc00001000060170b00a0a00007058cc0000600001058cc000b0016aa00006000140150a0130a010ea010ca010aa000060170b00a0a00007,
  0x4cc000cc004b00000100006000cc000140150a0130a010ea010ca0108a000060170b00a0a0080a0000700006000a000006004cc000cc00025000cc002b000025058cc000140174a0172a0150a0130a,
  0x47000072000320000600060000000148c0008c000600016000006001600010000006000ac0082c0174a0172a0170a016ea016ca00006000a000000014cc000cc00000014cc004cc000cc000a000006,
  0x600c6a0c6080007200000014ac004ac010ac000ac00000004ac010ac000ac00c6a0c6080007200670000000148c0008c00072000000148c0048c0108c0008c00072000000048c0108c0008c00072,
  0x306c000010306c00006001000306c000000346c0306c00010000060044c0004c000200044c0004c0023000020000600006000000014ac000ac00c6a0c60800072000600000100006000010000600070,
  0x320000600030000060004c0000000001000060086c0000000c6c0186c0086c00001000060086c0000001c6c00c6c0186c0086c00a100000000c6c0186c0086c00001000060086c008100000100006,
  0x16aa00006000140150a0130a010ea010ca010aa000060170b00a0a00007000060168a000060017100025016cb00a0a0080a000d200007000060008c000200286c016ab0080a00007000060008c00270,
  0x150a0130a010ea010ca0108a000060170b00a0a0080a0000700006008ac0002000cac018ac008ac0002001cac00cac018ac008ac0000001cac00cac018ac008ac00a5000025004ac00025004ac00250,
  0x148c0048c0108c0008c000000048c0108c0008c00470000200486c0172b00a0a0080a00007000060008c00160000060016000001000060004c0082c0174a0172a0170a016ea016ca000060004000014,
  0x58cc0000600001058cc000b0016aa00006000140150a0130a010ea010ca010aa000060170b00a0a00007000060168a00006001710000600000004ac010ac000ac0000600670000000148c0008c00000,
  0xa0004cc000cc000a000006004cc000cc00025000cc002b000025058cc000140174a0172a0150a0130a016ea016ca000060004c00a0a0080a000070000600025058cc00001000060170b00a0a00007,
  0x170a016ea016ca00006000a000000014cc000cc00000014cc004cc000cc000a000006004cc000cc004b00000100006000cc000140150a0130a010ea010ca0108a000060170b00a0a0080a0000700006,
  0x250000600c6a0c60800072000c0000ac0000100006000ac00c6a0c6080007200270000720003200006000600006000000014ac000ac0000600160000060016000100000060004c0082c0174a0172a,
  0x46c002500168a000060004c00001000060044c0004c00025000060044c0004c000200044c0004c0023000111000060017100c6a0c608000060002000020000600000100006000ac00c6a0c60800072,
  0x144c0044c0104c0004c000000144c0044c0104c0004c00630000400002001c6c0086c0002000c6c0186c0086c0002000c6c0186c0086c0000001c6c00c6c0186c0086c00a5000025000250046c00025,
  0x270000320000600030000000146c0006c00e6a0e60800006000000146c0046c0106c0006c00006000000046c0106c0006c000000046c0106c0006c006700004c000000144c0044c0104c0004c00000,
  0xcac018ac008ac00a500002500025004ac00025004ac002500168a0000600001000060008c00e6a0e60800006000200286c000060048c0008c016840108b0106a00c0a00a0a00007000060048c0008c,
  0x60000100e6a0e608000060000100e6a0e60800006000200002000033000060006000072000320000600060000400002001cac008ac0002000cac018ac008ac0002000cac018ac008ac0000001cac,
  0x400006000060001600000600160001600000600025000060082c0000600100000060010000006001000000600001
]
private def s7 : State := State.mk 4 19347536633520259789246714 11151733894906779683522195341810379029258245 4142065 12635150 3510 58902408630 0 0 0 0 0 0 []
private def w7 : List Nat := [
  0x310122a000060001800c2a0c208000060003100a2a0a20800006000310082a0820800006000310000c000000040c0100c0000c000000140c0040c0100c0000c0043000e0a00c0a00a0a0080a00006,
  0x3200006000200044c0004c0003200006002300144a0124a144281242800006000180005100006000510002c000000042c0102c0002c000000142c0042c0102c0002c0063000006000510142a00006,
  0x600111000060007100006000200204c000060008c0000600270000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c0047000032000060003000025000060044c0004c00072,
  0x6000ac010a40168b0000700006004ac000ac002b000160000060008c010aa0080a00007000060004500006000450000601704016ea016ca010aa0000700006000b000006000200244c0204c0108a,
  0x14ac004ac010ac000ac006b000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004b000160000060170b010aa0168b0080a0000700006000ac0000600020000ac0484c,
  0x108c0008c0000600670000200484c000060008c00006000600000100e6a00c6a0e6080c6080007200006001000010000001000060008c0002c00006000a000000014ac000ac00000004ac010ac000ac,
  0x80a00007000060004500006000450000601704016ea016ca010aa0000700006000b000006000200244c0204c0108a0000600111000060007100006000000048c0108c0008c00006000000148c0048c,
  0x10ac000ac00000014ac004ac010ac000ac004b000160000060170b010aa0168b0080a0000700006000ac0000600020000ac0484c00006000ac0000200006004ac000ac002b000160000060170b010aa,
  0x100e6a00c6a0e6080c6080007200006001000010000025000060170a00006000a000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006b000000014ac000ac00000004ac,
  0x600111000060007100006000200484c000060008c00006000200204c000060008c0000600270000000046c0106c0006c000000146c0046c0106c0006c0067000060000000148c0008c0000600060,
  0xac0484c00006000ac0000200006004ac000ac002b000160000060000c010aa0080a00007000060004500006000450000601704016ea016ca010aa0000700006000b000006000200244c0204c0108a,
  0x6000a000000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006b0000a0000ac0000600000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004b000020,
  0x6c0047000072000320000600060000000146c0006c00060000600000100e6a00c6a0e6080c60800072000060010000100017040150a0130a010ea010ca0168b00a0a0080a00007000060008c0000c,
  0x60000100006000700000600c6a0c60800072000000048c0108c0008c000000148c0048c0108c0008c00c6a0c6080007200670000000146c0006c000000046c0106c0006c000000146c0046c0106c,
  0x2c000000042c0102c0002c004700164a0144a0124a144281242800006000400001800051000060005100006000180004000018000200006000060000000148c0008c00c6a0c608000720006000001,
  0x42c0102c0002c000000142c0042c0102c0002c000000042c0102c0002c000000142c0042c0102c0002c00670000000142c0002c000000142c0002c000000042c0102c0002c000000142c0042c0102c,
  0x60046c0006c000200046c0006c00230000000146c0006c000000046c0106c0006c000000146c0046c0106c0006c006300084c0002000c4c0184c0084c0000001c4c00c4c0184c0084c0085000000,
  0x75010eb010cb00ecb0142a0122a00a0a0080a00007000060008c000140170a0150a0130a010ca010aa00006010eb0108b00e8b0142a0122a00a0a00007000060008c00270000060046c0006c00025,
  0x46c0106c0006c0063000006001110002000025000060006c0006000001000060008c000140170a0150a010ca010aa0108a000060130b012eb010eb0142a00a0a0080a00007000060008c0000100006,
  0x10cb0108a0142a0122a0080a000070308c0000600002000060308c00006000000348c0308c00050000060046c0006c000200046c0006c00230000000146c0006c000000046c0106c0006c000000146c,
  0x8c00002000060008c00270000060046c0006c00040000250088c0002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a50000250308c00001000060308c0108a00006,
  0x10eb0108a0142a00a0a0080a00007000060008c0101400015010eb010cb00ecb0108a0142a0122a00a0a0080a00007000060008c0000100006010eb010ab00eab0108a0142a0122a0080a0000700006,
  0x60588c0108a000060170b0108a0080a000070588c0000600002000060588c00006000000588c00050000060006c0006000001000060008c000140170a0150a010ca010aa0108a000060130b012eb,
  0x200046c0006c00230000060084c000060002000040000250088c0002000c8c0188c0088c0002000c8c0188c0088c0000001c8c00c8c0188c0088c00a50000250588c000140150a0130a010ea010ca,
  0x146c0046c0106c0006c00630017040150a0130a010ea010ca00e0a00c0a00a0a0080a00007000060006c00001000060046c0006c010c40142a0122a00e0a00a0a0080a00007000060046c0006c,
  0x142c0042c0102c0002c006300162a0142a0122a0000600040000400004000060000000142c0002c000000142c0002c000400010000100001000000600020000000146c0006c000000046c0106c0006c,
  0x106c0006c000000046c0106c0006c000000046c0106c0006c004700080a00007000060284c001000284c000000284c00010000060042c0002c000200042c0002c00230000000042c0102c0002c00000,
  0x6000000046c0106c0006c000000046c0106c0006c000000046c0106c0006c0067000001000060006c0174a014ea014ca0148a000060284c0150b014ab000060006c00006001200006c000000046c,
  0x1c4c00c4c0184c0084c008100006000001000060006c0174a014ea014ca0148a000060284c0000c014ab000060006c00006001200006c000140000c0170a0150a010ea010ca0108a000060284c010ab,
  0x6c006b0001200006c00006000140000c0170a0150a0130a010ea0108a000060084c00c6b000060046c0006c000800046c0006c000000146c0046c0006c004b0010ab0080a00007000060084c00000,
  0x2000020000000000000c4c0184c0084c000a0001200006c00006000a00006c000140000c0170a0150a0130a010ea0108a000060084c00c6b000060046c0006c000800046c0006c000000146c0046c,
  0x20
]
set_option maxHeartbeats 0 in
private lemma start0 : ((orbits4Lo.drop 13).take 1).map (fun o => mkBase 4 o.1 o.2) = [s7] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkOrbits 4 ((orbits4Lo.drop 13).take 1) certs = true := by
  have h0 : chkP s0 2957 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 2508 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 3869 w2 [s0, s1] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_nil _⟩⟩)
  have h3 : chkP s3 2962 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3070 w4 [] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_nil _)
  have h5 : chkP s5 3256 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 2515 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 993 w7 [s2, s3, s4, s5, s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩⟩⟩⟩⟩)
  apply exists_orbits 4
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 :=
  out0
