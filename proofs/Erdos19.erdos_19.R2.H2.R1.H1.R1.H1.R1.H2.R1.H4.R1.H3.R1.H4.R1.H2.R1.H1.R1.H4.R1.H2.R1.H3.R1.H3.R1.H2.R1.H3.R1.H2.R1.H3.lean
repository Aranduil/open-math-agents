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

private def s0 : State := State.mk 4 7254822722021696014366859955771649504268538 15044566249766736751925316830882989231353605 3305152413697094661107 12635148 45317737910 50312437174 2363490210343943147811 292733975779082780 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w0 : List Nat := [
  0x850000cc0002500006000cc00006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000006001110011100032000060023000030,
  0xc6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0000100c6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec,
  0x6000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00001,
  0xe6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0000100c6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec00850000cc0002500006000cc,
  0xec00470008cc0002000ccc018cc008cc00850000060011100006001110000600060000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec0000100c6a0c60800006008ec00001,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000,
  0x2000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025,
  0x14ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec,
  0x670000740ec090c609000750e609000f601504010aa0168a1442900007000060015601504010aa0168a152291442900007000060085512429001360006c00006000400002000ccc018cc008cc00020,
  0xcec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec008500002500025000250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x2500025000250002500250000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc0004000020,
  0x8ec00a500002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850,
  0x7000060085512429001360006c0000600060000d4000cc000400002000cec018ec008f5008ec0002000cec018ec008f5008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec,
  0x4cc010cc000d5000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670000740ec090e609000750c609000d601504010aa0168a1442900007000060015601504010aa0168a1522914429,
  0x14cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec008500002500025000250002500250000cc00000,
  0x18ec008f5008ec00025008ec00025008ec0002000cec018ec008ec008500002500025000250002500250000cc00000004cc010cc000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000,
  0x8ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec,
  0x168a1442900007000060015601504016aa0168a15229144290000700006008551242900136000060006c000060010000060000d4000cc000400002000cec018ec008f5008ec0002000cec018ec008f5,
  0x8ec00025008ec00025008ec0002000cec018ec008ec008500002500025000250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067001504016aa,
  0x250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047001504010ea010ca016aa0168a0000700006000cc000400002000cec018ec,
  0x2000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec0085000025000250002500025,
  0x4cc010cc000cc004700000600100001000000600060000d4000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025008ec00025008ec0002000cec018ec008ec00a50,
  0x6000cc00e6a00c6a0e6080c6080000600000004cc010cc000cc00c6a0c6080000600000004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc,
  0x4cc010cc000cc00e6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc0067000000014cc000cc00025000cc00e6a00c6a0e6080c6080000600001,
  0x8ec0002500e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0002500c6a0c60800006008ec0002500e6a0e60800006008ec0002000cec018ec008ec008500108a00000,
  0x108400007000060108400007000060108400c0a00007000060000200006000900000600111000060007100006000730000600073000060007300006010840000700006002700002500c6a0c60800006,
  0x650012c00025000060012c000060012c000000052c0112c0012c000000052c0112c0012c000000052c0112c00490010840000700006010840000700006000020000600290010840142a0000700006,
  0x6c00006000800007300007000060092c00073000060092c00073000060092c0002001d2c0092c00890000650012c00025000060012c000060012c000000052c0112c0012c000000052c0112c00690,
  0xc60800006000400002000cec018ec008ec0002000cec018ec008ec00060000600006000060008f4000cc0106c0007500e6a00c6a0e6080c60800072000060010000100000060002500006008ec000cc,
  0x8cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc00850000060006c000060006000025000cc00e6a00c6a0e6080c608000060000100006000cc00e6a00c6a0e608,
  0x32000060010000100000060010000006000400002000ccc018cc008cc0002000ccc018cc008cc0004000025000060002500006000250000600250008cc00025008cc00025008cc0002000ccc018cc,
  0x12428000520000600250000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc00850,
  0x14ec000ec000400002000d0c0190c0090c0000600053000060002001d0c0090c000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a,
  0x530000600a500002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670,
  0x60010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec000400002000d0c0190c0090c0000600053000060002001d0c0090c000060005300006,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc00a500002000ccc018cc008cc001000000600100,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec,
  0x6000750006c00e6a0e60800006000060006000000014ec000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec00000,
  0xec00e6a0e60800006008d40106c0007500e6a00c6a0e6080c6080000600000014ec004ec010ec000ec004700108a0000600111008cc001000000600100000060010000025000060006c0000600001,
  0x7500e6a00c6a0e6080c608000060108400007000060027000000014ec000f5000ec008d40007500e6a00c6a0e6080c60800006008d40106c0007500e6a00c6a0e6080c6080000600000004ec010ec,
  0x60025000006008cc0006c0000600060008d40106c0007500e6a00c6a0e6080c6080000601084001120000700006000600007300006000730000600073000060067000e6a0e60800006008d40106c,
  0xcc00000014cc004cc010cc000cc0047000006001110011100032000060023000020000400002000ccc018cc008cc0002000ccc018cc008cc001000010000006000400002500006000250000600025,
  0x100c6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec00850000cc0002500006000cc00006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc,
  0xcc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec0000100c6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec,
  0x100e6a0e60800006008ec0002000cec018ec008ec00850000cc0002500006000cc00006000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc,
  0x8ec0002000cec018ec008ec0002001cec008ec0000100c6a0c60800006008ec0000100e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0000100c6a0c60800006008ec,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00850000060011100006001110000600060000400002000cec018ec,
  0x10ec000ec00470008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec,
  0x4ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0x8cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0xec00000014ec004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470,
  0x1442900007000060085512429001360006c00006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670000740ec090c609000750e609000f601504010aa0168a1442900007000060015601504010aa0168a15229,
  0x14cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000250002500025000250002500250,
  0x18ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000250002500025000250002500250000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x8ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec,
  0x1504010aa0168a1442900007000060015601504010aa0168a152291442900007000060085512429001360006c0000600060000d4000cc000400002000cec018ec008f5008ec0002000cec018ec008f5,
  0xcec018ec008ec00850000250002500025000250002500250000cc00000004cc010cc000d5000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670000740ec090e609000750c609000d6,
  0xcc00000004cc010cc000d5000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470010a40168a0000700006000cc000400002000cec018ec008f5008ec00025008ec00025008ec00020,
  0x8ec0002000cec018ec008ec00850000cc000400002000cec018ec008f5008ec00025008ec00025008ec0002000cec018ec008ec00850000250002500025000250002500250000cc00000004cc010cc,
  0x400002000cec018ec008f5008ec0002000cec018ec008f5008ec0002001cec008f5008ec00025008ec00025008ec0002000cec018ec008ec00a500002000cec018ec008f5008ec00025008ec00025,
  0x10cc000cc00000014cc004cc010cc000cc0067001504016aa0168a1442900007000060015601504016aa0168a15229144290000700006008551242900136000060006c000060010000060000d4000cc,
  0x16aa0168a0000700006000cc000400002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000250002500025000250002500250000cc00000004cc010cc000cc00000004cc,
  0xcec018ec008ec00850000250002500025000250002500250000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047001504010ea010ca,
  0x8ec00025008ec0002000cec018ec008ec00a500002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec00025008ec00025008ec00020,
  0xcc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc004700000600100001000000600060000d4000cc000400002000cec018ec008ec0002000cec018ec008ec0002001cec008ec00025,
  0x25000cc00e6a00c6a0e6080c608000060000100006000cc00e6a00c6a0e6080c6080000600000004cc010cc000cc00c6a0c6080000600000004cc010cc000cc00e6a0e6080000600000004cc010cc,
  0x8ec0002000cec018ec008ec008500108a00000004cc010cc000cc00e6a0e6080000600000004cc010cc000cc00e6a00c6a0e6080c6080000600000014cc004cc010cc000cc0067000000014cc000cc,
  0x10840000700006000700002500c6a0c60800006008ec0002500e6a0e60800006008ec0002000cec018ec008ec00a500002000cec018ec008ec0002500c6a0c60800006008ec0002500e6a0e60800006,
  0xc0a0000700006000020000600290010840142a000070000601084000070000601084000070000600002000060009000006001110000600071000060007300006000730000600073000060007300006,
  0x112c0012c000000052c0112c00690000650012c00025000060012c000060012c000000052c0112c0012c000000052c0112c0012c000000052c0112c0049001084000070000601084000070000601084,
  0x100000060002500006008ec000cc0006c00006000800007300007000060092c00073000060092c00073000060092c0002001d2c0092c00890000650012c00025000060012c000060012c000000052c,
  0x100006000cc00e6a00c6a0e6080c60800006000400002000cec018ec008ec0002000cec018ec008ec00060000600006000060008f4000cc0106c0007500e6a00c6a0e6080c608000720000600100,
  0x8cc00025008cc0002000ccc018cc008cc00a500002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc00850000060006c000060006000025000cc00e6a00c6a0e6080c60800006,
  0x10cc000cc004700007200032000060010000100000060010000006000400002000ccc018cc008cc0002000ccc018cc008cc00040000250000600025000060002500006000250000600250008cc00025,
  0x152a00072000060170a016aa0168a000070000600c0a00072008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x70000600c0a00072008ec0002000cec018ec008ec00a500002000cec018ec008ec000a000006000cc0152a00072000060170a016aa0168a00072000070000600e0a00072008ec000a000006000cc,
  0xe6a00c6a0e6080c608000720000600070008ec000a000006000cc0152a00072000060170a016aa0168a00072000070000600e0a00072008ec000a000006000cc0152a00072000060170a016aa0168a,
  0x6008ec000750174a0170a016aa0168a00e6a0e608000720000700006000a000006008ec0006c00c6a0c6080007200006008f4000750006c010ea00e6a00c6a0e6080c60800072000060000100006,
  0x70000600c0a00072008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec00060008f4000750006c010ea00e6a00c6a0e6080c6080007200006000c0,
  0x8ec00a500002000cec018ec008ec000a0000060508c0174a00072000060170a0150b016aa0168a0142a000070000600e0a00072008ec000200508c0174a00072000060170a0150b016aa0168a0142a,
  0x508c0174a00072000060170a0150b016aa0168a0142a000070000600e0a00072008ec000200508c0174a00072000060170a0150b016aa0168a0142a000070000600c0a00072008ec0002000cec018ec,
  0x700006000e000006008ec000750150a00c6a0c6080007200006000740150a010ea00e6a00c6a0e6080c6080007200006000010000600e6a00c6a0e6080c608000720000600070008ec000a000006,
  0x7000072000320000600060000400002000cec018ec008ec0002000cec018ec008ec00060000740150a010ea00e6a00c6a0e6080c6080007200006017440170a016aa0168a00e6a0142a0e60800072,
  0x10ec000ec0007200000014ec004ec010ec000ec0007200470000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec00072,
  0x2000d0c0190c0090c00a500002001d0c00d0c0190c0090c000250090c00001000060090c000060002005d0c00d0c0190c0090c0085000006000ec0007200000004ec010ec000ec0007200000004ec,
  0x32000060023000020000600006000060054cc0508c0150b00006000ec00006000400002001d0c00d0c0190c0090c0002000d0c0190c0090c00073000060090c000250090c00001000060090c00006,
  0x12428000520000600250000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc00850,
  0x14ec000ec000400002000d0c0190c0090c0000600053000060002001d0c0090c000060005300006000530000600a500002500052000060002500006000250124a124280005200006000250124a,
  0x530000600a500002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00670,
  0x60010000025000060006c000060000100006000750006c00e6a0e60800006000060006000000014ec000ec000400002000d0c0190c0090c0000600053000060002001d0c0090c000060005300006,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000111008cc0002000ccc018cc008cc00a500002000ccc018cc008cc001000000600100,
  0x4ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec,
  0x6000750006c00e6a0e60800006000060006000000014ec000ec000400002500052000060002500006000250124a124280005200006000250124a12428000520000600250000ec00025000ec00000,
  0xec00e6a0e60800006008d40106c0007500e6a00c6a0e6080c6080000600000014ec004ec010ec000ec004700108a0000600111008cc001000000600100000060010000025000060006c0000600001,
  0x7500e6a00c6a0e6080c608000060108400007000060007000000014ec000f5000ec008d40007500e6a00c6a0e6080c60800006008d40106c0007500e6a00c6a0e6080c6080000600000004ec010ec,
  0x106c0007500e6a00c6a0e6080c60800006008d40106c0007500e6a00c6a0e6080c6080000601084001120000700006000600007300006000730000600073000060067000e6a0e60800006008d40106c,
  0xec0007200270000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc001000010000006000400002500006000250000600025000060025000006008cc0006c0000600060008d4,
  0x850000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec,
  0x190c0090c00073000060090c000250090c00001000060090c000060002000d0c0190c0090c00a500002005d0c00d0c0190c0090c000250090c00001000060090c000060002005d0c00d0c0190c0090c,
  0x20000200006000060000200548c0508c0150b00006000ec00006000400002000d0c0190c0090c0002000d0c
]
private def s1 : State := State.mk 4 7254820063565704483230182801822492432093434 15044568908222728283061993983706246128250629 3286705884010972656627 12635148 44246318518 50310110646 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w1 : List Nat := [
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0047000006002500088c0002000c8c0188c0088c00a500168400007000060088c0002000c8c0188c0088c0085000006000510000600051,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00045000cc00000004cc010cc000cc00000004cc010cc000cc,
  0xc0a00007000060108400e0a00c0a00007000060108400c0a00007000060108400c0a00a0a00007000060108400c0a0000700006000900108a000060011100000004cc010cc000cc00000004cc010cc,
  0x10ec000ec00000014ec004ec010ec000ec004900108400c0a00007000060108400e0a00c0a00007000060108400c0a00a0a00007000060108400c0a0000700006002900108400c0a000070000601084,
  0x146a00006008ec0089000025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00045000ec00000004ec010ec000ec00000004ec,
  0x100001000000600100000060002500006000cc0006c00006000800000100006008ec018940106c000750146a00a6a0a6080000600cec008ec00073000070000600cec008ec018940106c00075016aa,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470000520000600051000060006000000014cc000cc00025000cc00045000cc,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc00025000cc,
  0x70000601084000070000600290010840000700006010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a0000700006010840000700006000900108a0000600111,
  0x10ec000ec0069000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec004900108400e0a00007000060108400c0a00007000060108400a0a,
  0xcc0006c0000600080018940106c0007500a6a0a6080000600cec008ec0000100006008ec0089000025000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec,
  0x10cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700144a00052000060006000000014cc000cc00025000cc00025000cc0010000100000060010000006010740007500006,
  0x60011100000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc00025000cc00000004cc,
  0x700006010840144a000070000600290010840144a0000700006010840144a0122a0000700006010840144a00c0a0000700006010840144a00a0a0000700006010840144a0000700006000900108a,
  0x4ec010ec000ec00000014ec004ec010ec000ec0069000000014ec000ec00025000ec00000004ec010ec000ec00000014ec004ec010ec000ec00490010840144a00c0a0000700006010840144a00a0a,
  0x188c0088c000400006000000014cc000cc00000014cc000cc00025000cc001000010000006000250000600006000800107400075000060000100006008ec0089000000014ec000ec00025000ec00000,
  0x100006000ac00895000750174a0170a016aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c,
  0x1504016aa0168a00112000070000600025000060025000000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac,
  0x48c0108c0008c00470001110000600071000060005100006000400006000000014ac000ac0000100006000ac00895000750174a0170a016aa0168a0000700006000ac00025000ac000400002500006,
  0x6008ac0002000cac018ac008ac0002001cac008ac00025008ac00a50016840000700006008ac00001008ac008500008c00025000060008c000060008c00006000000148c0048c0108c0008c00000,
  0x8ac00001008ac008500008c00025000060008c000060008c00006000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000400168400007,
  0x108c0008c000000048c0108c0008c00470000060006c0000600060000000148c0008c00040016840000700006008ac0002000cac018ac008ac0002001cac008ac00025008ac00a50016840000700006,
  0x70000600025002500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c00001000060008c00006000000148c0048c,
  0x88c0085000a6a0a6080000600100001000000600060000000148c0008c00001000060008c00001000060008c00006000400009400075000060000100006008ac00075010aa00850000250168400112,
  0xac004700088c0002000c8c0188c0088c0010000100000060000100006000750006c00006000250106c000750108a00006001110088c0002001c8c0088c00a500168400007000060088c0002001c8c,
  0x4ac010ac000ac0067000000014ac000ac0000100006000ac00895000750174a0170a016aa0168a0000700006000ac00001000ac0000600000014ac004ac010ac000ac0000600000014ac004ac010ac,
  0x14ac000ac0000100006000ac00895000750174a0170a016aa0168a0000700006000ac00001000ac00006000010000600000014ac004ac010ac000ac0000600000014ac004ac010ac000ac00000014ac,
  0x1cac008ac00001008ac00a50016840000700006008ac00001008ac008500008c000000048c0108c0008c000000148c0048c0108c0008c00470000060007100071000060007100006000400006000000,
  0x8c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00040008b40108c000950174a0170a016aa0168a0000700006008ac0002001cac00cac018ac008ac00020,
  0x8b40108c000950174a0170a016aa0168a0000700006008ac0002001cac00cac018ac008ac0002001cac008ac00001008ac00a50016840000700006008ac00001008ac008500008c000000048c0108c,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac00000004ac010ac00000014ac004ac010ac000ac00470016aa0088c008500146a0000600060000000148c0008c00040,
  0x14ac000ac00001000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002001c8c0088c0006000000014ac000ac00001000ac00000004ac010ac00000014ac004ac,
  0x400002001c8c0088c0002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00001000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x600111000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c004700146a00006,
  0x7000060108400a0a000070000601084000070000600290010840146a00007000060108400007000060108400c0a00007000060108400a0a00007000060108400007000060009000006001110108a,
  0xac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac0069000001000ac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac004900108400007000060108400c0a,
  0x8c00100001000000600001000060008c0006c000060010000140000060008c000750006c00006000800002001cac008ac0002001cac00cac008ac00140008ac0008c0106c00075010aa0089000001,
  0x108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700146a000060006000060000000148c,
  0x108c0008c000000148c0048c0108c0008c004700124a1242800006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x8c00040016840000700006008ac0002000cac018ac008ac00001008ac00850000250002500025002500008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c,
  0x700006000900108a0000600111000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c,
  0x108400c0a00007000060108400a0a000070000601084000070000600290010840000700006010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a000070000601084,
  0x4ac010ac000ac0069000025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00490010840122a00007000060108400e0a0000700006,
  0x10000600cac008ac001400008c0106c000750146a00a6a0a6080000600cac008ac0000100006008ac0089000025000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x700006008ac0002000cac018ac008ac00001008ac00850000250002500025002500008c000000148c0008c001000010000006001000000600025000060008c0006c00006000800000100006008ac,
  0x4ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00470016aa0088c0085000111017440170a016aa0168a146490000700006001560144a0000600060000000148c0008c0004001684,
  0x4ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00000014ac000ac00001000ac00000004ac010ac000ac00000014ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002000c8c0188c0088c0006000000014ac000b5000ac00000014ac000ac00001000ac00000004ac010ac000ac00000014ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x47000006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c0006000000014ac000ac00000014ac000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x146a00a6a0a60800006000000048c0108c0008c0146a00a6a0a60800006000000148c0048c0108c0008c0146a00a6a0a60800006000000048c0108c0008c0146a00006000000148c0048c0108c0008c,
  0xa6a0a60800006000000048c0108c0008c0146a00006000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c00a6a0a6080000600001000060008c,
  0x148c0008c000000148c0008c00a6a0a6080000600001000060008c0146a00a6a0a6080000600094000750108a000000048c0108c0008c0146a00a6a0a60800006000000148c0048c0108c0008c0146a,
  0x148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700144a0124a12428000060010000100000060010000006000740a6090000600075000060006000000,
  0x1074000750170a016aa008ac00850000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c00000,
  0x148c0008c0004000100001000000600025000060000600040000250005200006000450005200006002500108a00006001110002000cac018ac008ac00025008ac00a500002000cac018ac008ac,
  0xc8c0188c0088c0002000c8c0188c0088c00a5001704016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060004000060000000148c0008c000000148c0008c,
  0x14ac000ac00025000ac00045000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470000060011100006000510088c00020,
  0x700006002500108a0000600071000060011100000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x60108400e0a00a0a0000700006002900108400e0a00007000060108400e0a00007000060108400e0a00007000060108400e0a00c0a00007000060108400e0a00a0a0000700006000900000601084,
  0x14ec000ec00000014ec000ec006900005300006000ec0005300006000ec010840000700006000ec00000014ec000ec00000014ec000ec004900108400e0a00007000060108400e0a00c0a00007,
  0x600090000060008000025008ec0002000cec018ec008ec0002000cec018ec008ec0000100006008ec000ac0106c00075010aa008900005300006000ec0005300006000ec010840000700006000ec,
  0x4900108400e0a00007000060108400c0a00007000060108400a0a000070000600290010840000700006010840122a00007000060108400e0a00007000060108400c0a00007000060108400a0a00007,
  0x75010aa008900005300006000ec00025000ec0005300006000ec00000014ec000ec00000014ec000ec006900005300006000ec00025000ec0005300006000ec00000014ec000ec00000014ec000ec,
  0x6001110146a00006010840146b0000700006000ac0106c00075010aa00a6a0a60800006000400008000025008ec0002000cec018ec008ec0002000cec018ec008ec0000100006008ec000ac0106c,
  0xa0a0000700006010840080a0000700006002d0010840000700006010840146a00007000060108400007000060108400e0a00007000060108400a0a0000700006010840080a0000700006000d0010ca,
  0x14cc000cc00001000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004d00108400007000060108400007000060108400e0a000070000601084,
  0x18cc008cc018940106c00075010aa0002000ccc018cc008cc008d000000014cc000cc00001000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006d0,
  0x10000006010840146b0000700006000ac000750006c0000600060000600006000100010740007500006000ac0006c00006000c0018940106c00075010aa008cc0002001ccc008cc0002001ccc00ccc,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470000060006c000060006000000014ac000ac00025000ac00045000ac00100,
  0x250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025,
  0xac00000004ac010ac000ac004700144a0124a124280000600100001000000600100000060006000000014ac000ac001530000700006000ac00025000ac00040000250000600025000060002500006,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x14cc004cc000cc0069000000014cc000cc00000014cc000cc000250108a004cc000cc00000014cc004cc000cc0049000025000060002500025000250004500090000060011100000004ac010ac000ac,
  0x800008000080000800000600290010840000700006008cc00006000010000600ccc008cc01074000750170a016aa008cc0089000000014cc000cc00000014cc000cc000250108a004cc000cc00000,
  0x14ac000ac00000014ac000ac001000010000006000250000600006000800000100006008cc00006000800000600ccc008cc00006000800000600ccc008cc000060000100006008cc0000600a9000080,
  0x168a0000700006000ac0002500006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c000400006000000014ac000ac00000,
  0x60025000000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00895000750174a0170a016aa,
  0x895000750174a0170a016aa0168a0000700006000ac0002500006000ac00040000250000600006000520000601504016aa0168a0011200007000060000100006000060124a12428000520000600025,
  0x148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c004700124a124280000600051000060005100006000400006000000014ac000ac0000100006000ac,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c0004001704016aa0168a0000700006008ac00001008ac0002000cac018ac008ac00850000250002500025002500008c,
  0xac004d0000250002500025000250002500045002d000025000250002500025000250002500045000d0000060011100006001110000600111000000148c0048c0108c0008c000000048c0108c0008c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac006d000000014ac000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x10aa008ac0170a00001008ac000010000600cac008ac00001000060008c0106c00075010aa008ac010aa000010000600cac008ac008d000000014ac000ac00025000ac00000014ac000ac00000014ac,
  0x600100000c00000100006008ac00006000c00000600cac008ac00006000c00000600cac008ac000060000100006008ac00006000c00000600cac008ac0000600ad000140000060008c0106c00075,
  0x700006008ac00001008ac0002000cac018ac008ac00850000250002500025002500008c000000148c0008c00100001000000600025000060008c0006c000060010000001000060008c000750006c,
  0x10ac00000004ac010ac000ac00470016aa0088c0002000c8c0188c0088c0085000111017440170a016aa0168a146490000700006001560144a0000600060000000148c0008c0004001704016aa0168a,
  0x4ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00000014ac000ac00001000ac00000014ac004ac010ac000ac00000004ac,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500006000000014ac000b5000ac00000014ac000ac00001000ac00000014ac,
  0x14ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00025000ac,
  0x148c0008c000250008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac,
  0x2500025000250002500045000d000006001110000600111000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c,
  0x6d000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004d0000250002500025000250002500045002d00002500025,
  0xcac008ac00074010aa008ac010aa000010000600cac008ac008d000000014ac000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x6008ac00006000c00000600cac008ac00006000c00000600cac008ac000060000100006008ac00006000c00000600cac008ac0000600ad000094000750170a010840000700006008ac0000100006,
  0x48c0108c0008c004700144a0124a1242800006001000010000006000740a60900006000750000600060000000148c0008c000000148c0008c000250008c00100000740000600100000c000001,
  0x48c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x2000cac018ac008ac00a500002000cac018ac008ac01074000750170a016aa008ac0002000cac018ac008ac00850000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x4cc000cc000250108a004cc000cc00490000250005300025000530004500025000520000600290000250000600025000250002500025000450009000006001110002000cac018ac008ac00025008ac,
  0x89000000014cc000cc00000014cc000cc000250108a004cc000cc00000014cc004cc000cc000250108a004cc000cc0069000000014cc000cc00000014cc000cc000250108a004cc000cc00000014cc,
  0x600ccc008cc00006000800000600ccc008cc000060000100006008cc0000600a90010840000700006008cc00006000010000600ccc008cc000010000600ccc008cc01074000750170a016aa008cc,
  0x400004000060000000148c0008c000000148c0008c000000148c0008c000400010000100000060010000006000250000600006000800000100006008cc00006000800000600ccc008cc0000600080,
  0x40
]
private def s2 : State := State.mk 4 7254822722023597490276644797945910684635386 15044566249766736751915874403760259154489093 3305152416978449675251 12635148 45317967286 50312207798 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w2 : List Nat := [
  0x16a4010aa0108a0a6090000700006000b600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0063000006001110000600111,
  0x8ec000060002000cec018ec008ec0000600a50000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc00850,
  0x470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x8cc0002000ccc018cc008cc0002001ccc008cc00040000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0x25016aa00006000250000600250008cc0002000ccc018cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc0085000032000060003300006000400002000ccc018cc,
  0x18ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec000060002000cec018ec008ec0000600a50000250000600025000060002500006,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec,
  0x16aa00006000250000600250008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec,
  0x850000320000600230016a4010aa0108a0a6090000700006000b600020000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0004000025000060002500006000250000600025,
  0x60002000cec018ec008ec0000600a500002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc,
  0x8cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec000060002000cec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470,
  0x18cc008cc0002001ccc008cc000400002500006000250000600025000060002500006000250000600250008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000,
  0xa500002000ccc018cc008cc00025008cc0002000ccc018cc008cc016840108a000720000700006008cc0002000ccc018cc008cc00850000720003200006000400002000ccc018cc008cc0002000ccc,
  0x2000ccc018cc008cc00060000000050c0110c0010c00072000000050c0110c0010c0007201704010ca016aa0108a0000700006000000050c0110c0010c0007200270008cc0002000ccc018cc008cc,
  0x4cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc00025008cc,
  0x14cc000cc00060054ec0508c00072000060150b010ca016aa0108a0142a0000700006000cc00072000a000006000cc0152a0007200006010ca016aa0108a000720000700006000cc0007200000,
  0x8cc00a500002000ccc018cc008cc00025008cc0002000ccc018cc008cc016840108a000720000700006008cc000060002000ccc018cc008cc008500007200032000060003300006002300002000060,
  0x60000000050c0110c0010c00072000000050c0110c0010c00072000000050c0110c0010c0007201704010ca016aa0108a0000700006000000050c0110c0010c0007200070008cc0002000ccc018cc,
  0x4cc010cc000cc0007200000004cc010cc000cc0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc00025008cc0002000ccc018cc008cc,
  0x60150b010ca016aa010aa0108a0142a0000700006000cc00072000c000006000cc0152a010aa0007200006010ca016aa010aa0108a000720000700006000cc0007200000004cc010cc000cc00072,
  0x250008cc0002000ccc018cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc00850000320000600230000200006000000014cc000cc00060054ec0508c010aa00072,
  0xcec018ec008ec000060002001cec008ec000060002000cec018ec008ec0000600025008ec000060002000cec018ec008ec0000600a5000025000060002500006000250000600025000060002500006,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc000400002000cec018ec008ec0000600020,
  0x250008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x4cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0004000025000060002500006000250000600025000060002500006,
  0x700006000cc016aa00072000a000006000cc0152a0007200006010ca016aa0108a0000700006000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000,
  0x4cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc00072004700007200032000060006000000014cc000cc000200548c0508c00072000060150b010ca016aa0108a0142a,
  0x200548c0508c010aa00072000060150b010ca016aa010aa0108a0142a0000700006000cc00072000c000006000cc0152a010aa0007200006010ca016aa010aa0108a0000700006000cc0007200000,
  0xa6090000700006000b600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006300000600020000200006000000014cc000cc,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc00850016a4010aa0108a,
  0x2000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0xec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a50,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x8cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x2000ccc018cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc0085000032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec,
  0xccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x230016a4010aa0108a0a6090000700006000b600020000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc008500003200006,
  0xa500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x10ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec,
  0x1ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x25000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc00020,
  0x8ec000730000700006008ec0002000cec018ec008ec008500002500025000250000100006000cc0508c0174a0152a014ea014ca000060150b0108a0142a000070000600a6a000720002500250000cc,
  0x4cc010cc000cc000720047000072000320000600060000400002000cec018ec008ec000a0000060508c0174a00072000060150b016aa0108a0142a000070000600e0a00072008ec0002000cec018ec,
  0x16aa0108a0142a0000700006000cc00072000a000006000cc0152a012ca0007200006016aa0108a000720000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc00060054ec0508c00072000060150b,
  0xe0a00072008ec0002000cec018ec008ec000730000700006008ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072000250002500250000cc00025000cc00000004cc,
  0x4cc010cc000cc0007200000004cc010cc000cc000720047000072000320000600060000400002000cec018ec008ec000200508c0174a00072000060150b016aa0108a0142a00a0a0000700006,
  0x72000060150b016aa010aa0108a0142a0000700006000cc000720000100006000cc0152a012ca010aa0007200006016aa010aa0108a000720000700006000cc0007200000004cc010cc000cc00072,
  0xec00470008cc0002000ccc018cc008cc010a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc00850000320000600230000200006000000014cc000cc00060054ec0508c010aa,
  0xec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025,
  0x470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x16aa0007200000004cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec,
  0x16aa0108a0142a0000700006000cc016aa00072000a000006000cc0152a012ca0007200006016aa0108a0000700006000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc,
  0x6000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc00072004700007200032000060006000000014cc000cc000200548c0508c00072000060150b,
  0x200006000000014cc000cc000200548c0508c010aa00072000060150b016aa010aa0108a0142a0000700006000cc000720000100006000cc0152a012ca010aa0007200006016aa010aa0108a00007,
  0x48c0108c0008c000000148c0048c0108c0008c00670000250a609008551242900136000740ea090a609000750e609000f601504016aa010aa0108a144290000700006001560006c0000600020,
  0xcac018ac008ac00025016aa008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c000950008c000000048c0108c0008c000000048c0108c0008c,
  0x950008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000000148c000950008c0108400007000060008c000400002000cac018ac008b5008ac00025008ac00020,
  0x8c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c,
  0x25008ac0002000cac018ac008ac00065008ac0002000cac018ac008ac00a500002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac008ac00850,
  0x48c0108c0008c000000148c0048c0108c0008c0063000006001110000600060000000148c000950008c000400002000cac018ac008b5008ac0002000cac018ac008b5008ac0002001cac008b5008ac,
  0x2000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc00850016a40108a0a6090000700006000b600032000060023000030000000148c0008c000000048c0108c0008c00000,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x8cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x8cc0085000032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc,
  0x18cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0xccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec,
  0x470008cc0002000ccc018cc008cc016840108a0000700006008cc0002000ccc018cc008cc00850000320000600230016a40108a0a6090000700006000b600020000400002000ccc018cc008cc00020,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec,
  0xccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x4cc010cc000cc00470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x700006008ec0002000cec018ec008ec00850000250002500025000250000600a6a000720002500250000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x720047000072000320000600060000400002000cec018ec008ec000c0000060508c0174a00072000060150b010ca016aa0108a0142a000070000600e0a00072008ec0002000cec018ec008ec00073,
  0x700006000cc00072000c000006000cc0152a0007200006010ca016aa0108a000720000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc00060054ec0508c00072000060150b010ca016aa0108a0142a,
  0xcec018ec008ec000730000700006008ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072000250002500250000cc00025000cc00000004cc010cc000cc00000004cc,
  0x4cc010cc000cc000720047000072000320000600060000400002000cec018ec008ec000200508c0174a00072000060150b010ca016aa0108a0142a00a0a000070000600e0a00072008ec00020,
  0x16aa0108a0142a0000700006000cc00072000c000006000cc0152a012aa0007200006010ca016aa0108a000720000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc00072,
  0x2000ccc018cc008cc016a40168a0108a00a8b00a0a0000700006008cc0002000ccc018cc008cc00850000320000600230000200006000000014cc000cc00060054ec0508c00072000060150b010ca,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec,
  0xccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x4cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x700006000cc016aa00072000c000006000cc0152a0007200006010ca016aa0108a0000700006000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000,
  0x4cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc00072004700007200032000060006000000014cc000cc000200548c0508c00072000060150b010ca016aa0108a0142a,
  0x14cc000cc000200548c0508c00072000060150b010ca016aa0108a0142a0000700006000cc00072000c000006000cc0152a012aa0007200006010ca016aa0108a0000700006000cc0007200000,
  0x1522914429000070000600855124290013601504010ca016aa0108a144290000700006000750e609000f6016a4014ab0108a00a8b144290000700006000750a609000b60006c00006000200002000060,
  0x2500008c000940008c000000048c0108c0008c000940008c000000048c0108c0008c000000148c0048c0108c0008c0067001504010ca016aa0108a1442900007000060015601504010ca016aa0108a,
  0x48c0108c0008c00470000940008c0108400007000060008c00040008b4008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00850000250002500025000250002500025,
  0x8b4008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000940008c000000048c0108c0008c000940008c00000,
  0x8b4008ac00025008ac0002000cac018ac008ac00045008ac0002000cac018ac008ac00a50008b4008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac008500008c00040,
  0x148c0048c0108c0008c00670008541242900136000740ea090e609000750a609000b601504016aa0108a144290000700006001560006c0000600060000940008c00040008b4008ac008b4008ac,
  0x25008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c000950008c000000048c0108c0008c,
  0x48c0108c0008c000000048c0108c000950008c000000048c0108c0008c00470000940008c0108400007000060008c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac,
  0x8c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c,
  0x8ac00025008ac0002000cac018ac008ac00045008ac0002000cac018ac008ac00a500002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00850,
  0x10000060000940008c000400002000cac018ac008b5008ac0002000cac018ac008b5008ac0002001cac008b5
]
private def s3 : State := State.mk 4 7254820062916667337227703120588046797721850 15044566249766736713230248176092125563367173 3286129212152436700147 12635148 44110003638 50312207798 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w3 : List Nat := [
  0xac00006000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00470016aa0088c0002000c8c0188c0088c008500142a00006000180122a000060003100e2a0e2080000600031,
  0x6000ac00140000ac0106c000750170a00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac0000100006000b5,
  0x6002500002500136000060005100006000510088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac0000100006000b5000ac,
  0xcc0067000000014cc000cc000250124a0005200006000cc0000100006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470,
  0x70000600045000060004500045000450126a000060009000000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x5200006000ec0000100006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec00490000450011300007000060004500045000450126a0000600290000450004500113,
  0x750170a016aa008ec00890000d400075000060124a0005200006000ec0000100006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec00690000d400075000060124a,
  0x60000100006000cc0006c000060006000cec008ec000cc0006c000060006000cec008ec000cc0006c0000600a900006000cec008ec0006000cec008ec0006000cec008ec00140000cc008950106c,
  0x10cc000cc00000014cc004cc010cc000cc00470000060006000000014cc000cc000250124a0005200006000cc0000100006000cc000800006000cec008ec000cc0006c0000600060008ec000cc0006c,
  0x600025016a40142a0080a001120000700006000250002500025000010126a0000600090000cc0000100006000cc00006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x10ec000ec0126a00006006900000100006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec0049000025000250002500025000010126a0000600290016a40080a00007,
  0x16aa008ec00890016a40168a00007000060000100006000ec016a4010aa0168a0142a00112000070000600000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec004ec,
  0xcc00080000800000600cec0000600060008ec0000600060008ec000060006000cec008ec000060006000cec008ec0000600a90000010000600cec008ec0006000cec008ec0006000cec008ec00025,
  0x16a4010aa0168a00112000070000600000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc,
  0x25000250002500025000010126a0000600290016a40080a000070000600025016a40142a0080a001120000700006000250002500025000010126a0000600090000cc0000100006000cc00006000cc,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec00690016a40168a00007000060000100006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec00490,
  0x8ec000060006000cec008ec0000600a90000010000600cec008ec0006000cec008ec0006000cec008ec00025016aa008ec008900000100006000ec016a4010aa0168a0142a00112000070000600000,
  0x4cc010cc000cc00000014cc004cc010cc000cc0047000111000520000600051000060006000000014cc000cc00080000800000600cec0000600060008ec0000600060008ec000060006000cec,
  0x4900000100006000060002500025000010000600290016a40080a001520000700006000250000100006000060002500025000010000600090000cc0000100006000cc00000014cc004cc010cc000cc,
  0x6000ec00025000060000600000014ec004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec0126a00006006900000100006000ec00000014ec004ec010ec000ec00000004ec010ec,
  0xcc00080000800000600cec0000600060008ec000060002001cec008ec000060006000cec008ec0000600a900006000cec008ec00025016aa008ec00890016a4014aa0168a00152000070000600001,
  0x60002500025000010000600090000cc0000100006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc,
  0x168a0015200007000060000100006000ec00000014ec004ec010ec000ec00000004ec010ec004900000100006000060002500025000010000600290016a40080a001520000700006000250000100006,
  0x1cec008ec000060006000cec008ec0000600a900006000cec008ec00025016aa008ec008900000100006000ec00025000060000600000014ec004ec010ec000ec00000004ec010ec00690016a4014aa,
  0x10cc000cc00000014cc004cc010cc000cc004700144a144280005200006001000000600100000010000600075000060006000000014cc000cc00080000800000600cec0000600060008ec0000600020,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc0000100006000d5000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x144a0124a1442800006000400006000000014cc000cc00000014cc000cc0000100006000d5000cc000d4000750000600000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470,
  0x4ac010ac000ac00000004ac010ac000ac0047000006000400006000000014ac000ac00000014ac000ac00000014ac000ac0002500000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250124a00006000ac0000100006000b50144a1442800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x60004500006001130000700006000450000600045000060004500006000450126a0000600090000060025000000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x5200006000ec0000100006000ec016a4010ab00eab0168a0108b0144a0124a14428000520000700006004ec000ec00000014ec004ec000ec016a4010ab0168a0108b0000700006004ec0049000045,
  0x100006000ec016a4010ab00eab0168a0108b0144a0124a14428000520000700006004ec000ec00000014ec004ec000ec016a4010ab0168a0108b0000700006004ec00690000b400075000060124a,
  0x6000cec008ec000ac0006c0000600a90000060006000cec008ec0006000cec008ec0006000cec008ec00140000ac0106c000750170a016aa008ec00890000b400075000060124a0005200006000ec,
  0x6000b400075000060144a0124a144280005200006000800006000cec008ec000ac0006c0000600060008ec000ac0006c000060000100006000ac0006c000060006000cec008ec000ac0006c00006,
  0x188c0088c00040000400006000000014ac000ac000250124a00006000ac0000100006000b50144a1442800006000ac00040000b400075000060144a144280005200006016a4010aa0168a0011200007,
  0xac0067000000014ac000ac00045000ac0000100006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470000060011100006001110088c0002000c8c,
  0x108a0000600071000060005100006000b400075000060108a00006000510000600111000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x4500045000450004500045000d00000600040000250144a0124a1442800006000600006000060010740007500006010ca0126a00006008940106c00075010aa00a6a0a60800006010740007500006,
  0x14cc000cc000250124a00006000cc0000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004d0000450004500045000450004500045002d00004500045,
  0x750108a0126a00a6a0a6080000600ccc008cc008d000000014cc000cc000250124a00006000cc0000100006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006d0,
  0x600ccc008cc0000600ad000074010aa00006008cc0170a000010000600ccc008cc008940106c000750108a0126a00a6a0a6080000600ccc008cc008940106c00075010aa008cc010aa008940106c,
  0xb40007500006000ac0006c000060004000040000c0000c00000600ccc008cc000060012000006008cc00006000c00000600ccc008cc00006000b400075000060108a0126a00006008cc00006000c0,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470000060006c000060010000894000750006c000060006000000014ac000ac00045000ac0000100006000ac00006000ac00100,
  0xb40007500006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac000010000600006000ac00000,
  0x142a0122a00006000400002000c8c0188c0088c0002500006000060088c0010000100000060006000000014ac000ac010a40168a0a6090000700006000ac00075000060000100006000ac00006000ac,
  0x6000b600032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630000060011100006001110000600018000060011100111,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a4010aa0168a0000700006008cc0002000ccc018cc008cc00850016a4010aa0168a0a60900007,
  0x8cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x14ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000,
  0xccc018cc008cc010a40168a00a0a0000700006008cc0002000ccc018cc008cc0085000032000060003300006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000025,
  0xec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a500002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec,
  0x18cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc,
  0x16a4010aa0168a0a6090000700006000b600020000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a4010aa0168a0000700006008cc0002000ccc018cc008cc00850000320000600230,
  0xccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000020,
  0xec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x6000025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc0002001ccc008cc,
  0x700006008ec0002000cec018ec008ec0085000025000250002501704010ca0168a000060508c0174a000060170a0150b010ca0168a0142a000070000600a6a000720002500250000cc00025000cc,
  0x720047000072000320000600060000400002000cec018ec008ec00001000060508c0174a000060170a0150b010ca016aa0168a0142a000070000600e0a00072008ec0002000cec018ec008ec00073,
  0x60150b010ca016aa0142a0000700006000cc000720002500006010ca016aa000720000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc010cc000cc,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000000014cc000cc00060054ec0508c,
  0xa0a000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec000060002000cec018ec008ec008500002500025000250000600e6a0e60800072000250002500250000cc00025,
  0xcc0007200000004cc010cc000cc0007200000004cc010cc000cc000720047000072000320000600060000400002000cec018ec008ec000200508c0174a000060170a0150b010ca016aa0168a0142a,
  0x6000000014cc000cc00060054ec0508c010aa000060150b010ca016aa010aa0142a0000700006000cc0007200025010aa00006010ca016aa010aa000720000700006000cc0007200000004cc010cc,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc010a40168a00a0a0000700006008cc0002000ccc018cc008cc0085000032000060023000020,
  0xccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000,
  0x67000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000020,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x1ccc008cc0006000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x4cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200000004cc010cc000cc016aa0007200470000720003200006000400002000ccc018cc008cc0002000ccc018cc008cc00020,
  0x10cc000cc00072004700007200032000060006000000014cc000cc000200548c0508c000060150b010ca016aa0142a0000700006000cc016aa0007200025010ca016aa0000700006000cc016aa00072,
  0x10aa000060150b010ca016aa010aa0142a0000700006000cc0007200025010aa010ca016aa010aa0000700006000cc0007200000004cc010cc000cc0007200000004cc010cc000cc0007200000004cc,
  0x670000250a609008551242900136000740ea090a609000750e609000f601504010ca016aa010aa0168a144290000700006001560006c0000600020000200006000000014cc000cc000200548c0508c,
  0x8ac00850000250002500025000250002500025002500008c000000048c0108c000950008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x108c0008c00470000000148c000950008c01504010ca010aa0168a00007000060008c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac,
  0x8ac00025016aa008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c000950008c000000048c0108c0008c000000048c0108c0008c000000048c,
  0xa500002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac008ac008500008c000400002000cac018ac008b5008ac00025008ac0002000cac018ac,
  0x8ac0002000cac018ac008ac000400005300006000a0000250000600025008ac0000600025000060002500006000b10000600053000060005300006000530000600250008ac0002000cac018ac008ac,
  0x13601504016aa010aa0168a144290000700006001560006c0000600060000000148c000950008c000400002000cac018ac008b5008ac0002000cac018ac008b5008ac0002001cac008b5008ac00025,
  0x25000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000250a6090085512429,
  0x148c000950008c01504010ea010aa0168a00007000060008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac008ac008500002500025,
  0x16aa008ac0002000cac018ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470,
  0xa500002000cac018ac008ac00025008ac0002000cac018ac008ac00025016aa008ac0002000cac018ac008ac008500008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00025,
  0x8ac0002000cac018ac008ac000400005300006000a0000250000600025008ac0000600025000060002500006000b10000600053000060005300006000530000600250008ac0002000cac018ac008ac,
  0xa609000b601504010ca016aa0168a14429000070000600156000060006c000060010000060000000148c000950008c000400002000cac018ac008ac0002000cac018ac008ac0002001cac008ac00025,
  0x2500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c000950008c000000048c0108c0008c000000148c0048c0108c0008c00670008541242900136000740ea090e60900075,
  0x10ea010ca016aa0168a00007000060008c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00850000250002500025000250002500025,
  0x18ac008ac00850000250002500025000250002500025002500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c000950008c000000048c0108c0008c00470000940008c01504,
  0x8b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac008500008c000400002000cac018ac008b5008ac00025008ac0002000cac018ac008ac00025008ac0002000cac,
  0x8ac0002001cac008b5008ac00025008ac0002000cac018ac008ac000400005300006000250000600053000060005300006000530000600250008ac0002000cac018ac008ac00a500002000cac018ac,
  0xc8c0188c0088c00065016aa0088c0002000c8c0188c0088c00850000060011100006001110000600100001000000600060000940008c000400002000cac018ac008b5008ac0002000cac018ac008b5,
  0x4ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a0e60800006004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000450088c00020,
  0x4ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac0067000000014ac000ac0000100006000ac00e6a0e608000060012000006000ac00e6a0e6080000600000004ac010ac000ac00006,
  0x400006500006016a4010aa0108a00007000060004500006000450000600065000060025000000004ac010ac000ac0000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000,
  0x4ac010ac000ac00000004ac010ac000ac004700088c000450088c0002000c8c0188c0088c0006000000014ac000ac0000100006000ac00e6a0e608000060012000006000ac00e6a0e60800006,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00045000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x7500006010aa00a6a00006000b400075000060108a000060007100006000b400075000060108a0000600051000b40007500006010aa0a609000b60088c000060011100000004ac010ac000ac00000,
  0x2d000045000450004500045000450004500045000d00000600060000600006000040000010144a0124a1442812428000060006500006008940106c00075010ca000060005100e6a0e60800006000b4,
  0x14cc000cc000250124a1242800006000cc000010144a1442800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004d0000450004500045000450004500045,
  0xa6a0e6080000600ccc008cc008d000000014cc000cc000250124a1242800006000cc000010144a1442800006000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc006d0,
  0x6000c00000600ccc008cc0000600ad0000b40007500006008cc0170a000010000600ccc008cc008940106c00075010ea008cc010ea000b40007500006010aa008cc008940106c000750108a00e6a,
  0x144a0124a144281242800006000c0000c00000600ccc008cc00006000c00000600ccc008cc00006000b400075000060108a00a6a00006008cc00006008940106c000750108a00e6a0e60800006008cc,
  0xc8c0188c0088c008500006c00006000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00045000ac00025000ac000b40007500006000ac0006c00006000400004000025,
  0x4500006000450150a00006000450000600045000060004500006002500088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c00020,
  0x14ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000250088c0002000c8c0188c0088c00040,
  0x60002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0xc8c0188c0088c00850000060006c0000600100000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac010840000700006000ac0000600025000ac00040000250000600025,
  0x4ac010ac000ac004700088c000250088c0002000c8c0188c0088c000450088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c00020,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x2000c8c0188c0088c0006000000014ac000ac0108400e8b0e6090000700006000ac000750000600025000ac000b40007500006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c00850000060006c00006001000010000006000400002000c8c0188c0088c,
  0x1000ac00e6a0e6080000600000004ac010ac000ac0000600000004ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a0e60800006004700088c0002000c8c,
  0x4ac010ac000ac00e6a0e6080000600000004ac010ac000ac00000004ac010ac000ac00e6a0e6080000600000014ac004ac010ac000ac0067000000014ac000ac00025000ac00e6a0e60800006,
  0x4700088c000250088c0002000c8c0188c0088c0006000000014ac000ac0000100006000ac0007500e6a0e6080000600001000ac00e6a0e608000060002500006000ac00000004ac010ac000ac00006,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x6000ac0000600025000ac00040000250000600025000060002500006000250000600025000060025000006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x200010000100000060010000006000400002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac01504010ea010ca010aa0168a00007
]
private def s4 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766419800580188812898737878773509 3286129208853901816819 12635148 44042632630 50312469942 2363490210343943147811 292733975779082268 5445847098889256656315426201155677457412 83441912337585486388456585334620928 9680453707 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 8, 2)]
private def w4 : List Nat := [
  0x4ac010ac000ac004700188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000006001110011100c2a0c208000060003100a2a0a20800006000310006c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x2000c8c0188c0088c0002000c8c0188c0088c00a50016840108a00007000060188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0xac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c,
  0x88c0002001c8c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x174a016aa0108a0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c00025000060088c000060188c,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac010840000605c2c0170a016aa0168a00006,
  0x2000c8c0188c0088c0002000c8c0188c0088c00850000060006c00006000400006000000014ac000ac010840000605c2c0170a016aa0168a000060174a016aa0108a0000700006000ac00025000ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c,
  0x17040150a010ca016aa0168a00007000060188c0088c0006000000014ac000b5000ac010e4010ca016aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x14ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50,
  0x6000000014ac000b5000ac010e4010ca016aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x10ca016aa0168a0000700006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700188c0088c00001000060088c000060188c0088c0002001c8c0088c,
  0x25000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac01704010ea010ca016aa0168a000060174a0150a,
  0x188c0088c0002001c8c00c8c0188c0088c0085000006001110000600071000060011100006001000010000006000400006000000014ac000b5000ac01504010ea010ca016aa0168a0000700006000ac,
  0x88c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500108400007000060188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c,
  0x14ac004ac010ac000ac0067000000014ac000b5000ac00045000ac000c00000600006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700108a,
  0xc00000600006000ac00006000ac010840146b0142b0000700006000ac000750006c00006000b40088c00075000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c008500006c0000600040000450188c0088c001200188c0088c0006000000014ac000b5000ac00045000ac,
  0x4ac010ac000ac00000004ac010ac000ac004700088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002001c8c00c8c0188c0088c00a500108400007000060188c0088c00045,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac000010000600006000ac00000004ac010ac000ac00000,
  0xc0a00007000060108400a0a0000700006010840000700006002900108400007000060108400007000060108400e0a00007000060108400c0a00007000060108400a0a000070000600090000ac00000,
  0x18cc008cc00a90000b40007500006010840146b0142b0000700006018cc008cc00075010ea0002000ccc018cc008cc0002000ccc018cc008cc008900108400007000060108400e0a000070000601084,
  0xcc0004000053000060005300006000530000601084000070000600250000cc0049000025018cc008cc00001000060124a00006018cc008cc00025018cc008cc0002000ccc018cc008cc0002000ccc,
  0xe608000060010000040000450188c0088c001200188c0088c0006000000014ac000b5000ac010840000700006000ac0000100006000ac00006000ac0008000053000cc00025000cc00025000cc00025,
  0x88c0002001c8c00c8c0188c0088c0002000c8c0188c0088c00a500002001c8c0188c0088c0002001c8c0188c0088c0002001c8c00c8c0188c0088c0002000c8c0188c0088c008500146a0126a00e6a,
  0x10ca000060011100006018940106c000750108a000060005100000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000004ac010ac000ac004700088c0002001c8c0188c,
  0x600006000060000400002001c8c0188c0088c0002001c8c0188c0088c0006000000014ac000ac0004000040000010144a0124a1464812648000060010001894000750006c00006018940106c00075,
  0x188c0088c0002000c8c0188c0088c00a50016840108a00007000060188c0088c000450188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060006c00006,
  0xac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c000450188c0088c0002000c8c0188c0088c0002000c8c,
  0x60007500e2a0e2080000600031000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5,
  0x6000000014ac000b5000ac010840000700006000ac00025000ac000b4000750142a000060004000025000060002500006000250000600025000060002500006002500122a00006010840146b00007,
  0x48c0108c0008c000000148c0048c0108c0008c0063000006000510142a0122a00006001000010000006001000000600100001000000600040000450188c0088c00001000060088c000060188c0088c,
  0x4ac010ac000ac0047000006001110088c0002000c8c0188c0088c00a500002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0085000006000510000600018000000148c0008c00000,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000650124a1242800006000ac000450144a1442800006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x108a0000700006010a40108a00a0a0000700006010a40108a00007000060009000052000060025000006001110124a12428000060005100000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0xcec008ec000010000600cec008ec00025008ec0108400e6a00c6a0e6080c608000070000600cec008ec00a9000025008ec00890010a40108a0142a0000700006010a40108a0122a0000700006010a4,
  0x6000400008000080000000150c0010c00006000000150c0050c0010c00006000800050c0010c0000600690000ec00000014ec000ec00000014ec004ec000ec00080004ec000ec004900000100006,
  0xc0a000920000700006000900005200006010840142a0005200007000060025000006000710108a00006000710088c000060011100006001110144a1442800006001000002500006000ac0088c0006c,
  0x14ec000ec00490010840142a000920000700006010840142a00c0a00092000070000600290010840142a000920000700006010840142a000920000700006010840142a000920000700006010840142a,
  0xe60800006010740007500c6a0c60800006000400008000000014ec000ec0000100006000ec00000014ec000ec00000014ec000ec0069000000014ec000ec0000100006000ec00000014ec000ec00000,
  0x6000ac001000004000025000520000600025000520000600025000520000600250000060088c00006001000006000060000600000100e6a00c6a0e6080c608000060006000060010740007500e6a,
  0x1242800006000400002000c8c0188c0088c0124a12428000060002000c8c0188c0088c0144a14428000060010000100000060006000000014ac000ac000650124a1242800006000ac000450144a14428,
  0x148c0048c0108c0008c00670000000148c000950008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700144a0124a14428,
  0x600111000060011100025008ac0002000cac018ac008ac00a5000025008ac0002000cac018ac008ac00850000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00000,
  0x10840142a00052000070000600290010840142a0000700006010840142a0122a0000700006010840142a0000700006010840142a0000700006010840142a00a0a0000700006000900108a0000600071,
  0xccc018cc008cc00a900002000ccc018cc008cc00025008cc00025008cc0002000ccc018cc008cc00890010840142a0122a0000700006000530000700006010840142a0000700006000530000700006,
  0x14cc000cc00025000cc00000014cc000cc000400005300006010840142a00052000070000600250000cc004900002000ccc018cc008cc0002000ccc018cc008cc00025008cc00025008cc00020,
  0x148c0008c000000148c0008c0004000100001000000600100000060010000100000060002500006008ac000060006000060000600000100e6a00c6a0e6080c608000060008000000014cc000cc,
  0x20000200001800c2a0c208000060002000040000400004000060000000148c000950008c
]
private def s5 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566250415298451572013737789862833073925 3286200140548032902131 12635148 44042632630 50312469942 2363561142038074233123 292733975779082268 5445847747767907648140351092280631757828 83441912337585486388456585334620928 9797894219 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 9, 2)]
private def w5 : List Nat := [
  0x25000060002500006002500188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600131000060013100006001310013100c2a0c208000060003100a2a0a20800006000310006c,
  0x88c000400002500006018ac008ac000060002001cac008ac00006000010142a00006018ac008ac000060002000cac018ac008ac000060002000cac018ac008ac0000600a5000025000060002500006,
  0x2001c8c0088c000250188c0088c000400002500006000250000600025000060002500006002500188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50016840128a00007000060188c,
  0xc8c0188c0088c0002000c8c0188c0088c00a50016840128a00007000060188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500006c0000600040000250188c0088c,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060006c000060012000040000250188c0088c0002001c8c0088c000250188c0088c000250188c0088c00020,
  0x188c0088c0002001c8c0088c000250188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a50016840128a00007000060188c0088c000250188c,
  0xa50016840128a00007000060188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060006c0000600120001200000600120000060012000120000060004000025,
  0x2000c8c0188c0088c008500142a00006001200012000006001200000600040000250188c0088c000250088c000250188c0088c000250188c0088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x4ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700000600131001310088c,
  0x6c00006001200012000006001200006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700000600131001310088c0002000c8c0188c0088c00a500002000c8c0188c0088c001200012000006001200002500006,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac,
  0x88c00025000060088c0006c000060088c0002000c8c0188c0088c0012000120000060012000025000060006c00006001200012000006001200006000000014ac000ac00025000ac00025000ac00000,
  0x6000250000600250016aa0088c0002000c8c0188c0088c0085000006001310000600131000060013100131000060003100e2a0e208000060003100c2a0c2080000600020000400002000c8c0188c,
  0x2001cac008ac000060002000cac018ac008ac000060002000cac018ac008ac000060002000cac018ac008ac000060002000cac018ac008ac0000600a5000025000060002500006000250000600025,
  0x4ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a50016840128a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0004000025008ac00006,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x12000040000250088c0002001c8c0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000,
  0x88c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a50016840128a00007000060088c0002000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c00850000060006c00006,
  0x8c000250008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c00470000060006c000060012000040000250088c0002001c8c008950088c0002000c8c0188c,
  0x148c0008c01524012ea012ca012aa0168a00007000060008c000250008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c,
  0x16840128a00007000060088c0002000c8c0188c0088c0000100075016aa0088c0002000c8c0188c0088c00850000250002500025000250002500250000060006c000060012000120000060006000000,
  0xcac018ac008ac0000600a50000250000600025000060002500006000250000600250016aa0088c0002000c8c0188c0088c008500000600131001310142a00006001200012000006001200000600040,
  0x188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c000400002000cac018ac008ac000060002001cac008ac0000600001008b50170a008ac000060002000cac018ac008ac0000600020,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c,
  0x6000400002000c8c0188c0088c0002001c8c0088c000250088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x88c000250088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00a500002000c8c0188c0088c0002000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c00850000060006c,
  0x8c006300000600131000060013100006001310000600131001310142a00006001200012000006001200000600025000060006c00006001200012000006000400002000c8c0188c0088c0002001c8c,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000032000060023000030000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x600033000060006000025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc,
  0x10cc000cc00000004cc010cc000cc0067000000014cc000cc00025000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000032,
  0x25000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470000200006000000014cc000cc00025000cc00025000cc00000004cc,
  0x4ac010ac000ac004700006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac0067000000014ac000ac,
  0x20000600007200032000060006000072000320000600033000060023000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x4ac010ac000ac00000004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00470,
  0x2000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c008500006c00006000200006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c,
  0x700006000ac0000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025,
  0x16aa0088c0002000c8c0188c0088c008500006c00006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c0006000000014ac000ac01284,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac,
  0x60006c0000600120000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c0006000000014ac000ac012840000700006000ac0000600025,
  0x6000250000600025000060002500006002500088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c00850,
  0x188c0088c00850000060006c00006001200012000006000400002000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c00040000250152a0000600025,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c0002000c8c,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x2000c8c0188c0088c0002001c8c0088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c0006000000014ac000ac012a40168a0000700006000ac0000600025000ac00000004ac010ac,
  0x2000c8c0188c0088c00a500002000c8c0188c0088c000250088c0002000c8c0188c0088c00025016aa0088c0002000c8c0188c0088c00850000060006c00006001200012000006001200000600040,
  0x20000200002000120001200000600120000060012000006000400002000c8c0188c0088c000250088c0002000c8c0188c0088c000250088c0002000c8c0188c0088c000250088c
]
private def s6 : State := State.mk 4 7254820063565862900869585102829545929920762 15044574225134236092436026240577072460902149 3309762977096970220531 12635148 48488857014 49238465974 2368100770462463693091 292733975779082780 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w6 : List Nat := [
  0x8cc0002000ccc018cc008cc016a4014ab0168a0000700006008cc0002000ccc018cc008cc008500085410429008551242900136016a4014ab0168a0a6090000700006000b600032000060023000030,
  0x10ec000ec00000004ec010ec000ec0067000000014ec000f5000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470,
  0x6008cc0006000000000ec008d50106c000750380c014eb0000605cac05c2c0170a016aa0168a000060174a016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0047000006002500000600051001510000600051008cc0002000ccc018cc008cc00a50017440170a016aa0168a00007,
  0x50c0110c0010c000000150c0050c0110c0010c00670000000150c001150010c0000100006000060104a1042800052000060010c000250124a00052000060010c000000050c0110c0010c00000,
  0x110c0010c000000050c0110c0010c000000150c0050c0110c0010c0047000006000600000100006000060104a1042800052000060010c000250124a00052000060010c000000150c0050c0110c0010c,
  0x6000073000060007300006000000052c0112c0012c0000600073000060067000025000060007300006000730000600073000060007300006002700010c000000050c0110c0010c000000150c0050c,
  0x600073000060007300006002700010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00670000000150c001150010c00001000060000600052000060010c,
  0x50c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000060006000001000060000600052000060010c000600002500006000730000600073,
  0x150c001150010c000250010c0006000001000060007300006000000052c0112c0012c0000600073000060067000025000060000100006000010000600001000060027000052000060010c00000,
  0x4000060000250010c0006000025000060000100006000010000600001000060027000052000060010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00670,
  0x14ec000f5000ec000250104a1042800006000ec000250124a00006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0047000006,
  0x10ec000ec004700124a0104a104280000600060000250104a1042800006000ec000250124a00006000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000,
  0xf5000ec00000014ec004ec010ec000ec00670000f4000ec00000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000f5000ec00000014ec004ec,
  0x10ec000ec008d50106c0007500e6a0e608000060047000001008d50106c0007500e6a0e6080000600006000400006000000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec,
  0xe608000060000100006000ec008d50007500e6a0e6080000600000004ec010ec000ec0000600000004ec010ec000ec008d50106c0007500e6a0e6080000600000004ec010ec000ec00000014ec004ec,
  0x60006c0000600060014a40168a000070000600073000060007300006000730000600000004ec010ec000ec00073000060067000000014ec000f5000ec0000100006000ec008d50106c0007500e6a,
  0x6000ec000250124a00006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004700000600140000060014000006001400000600025,
  0x700006000250104a1042800006000ec000250124a00006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000f5000ec000250104a10428,
  0x14ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec010f4010ec000f5000ec00000004ec010ec000ec004700124a0104a104280000600060016a4014ab0168a,
  0xccc018cc008cc000400004000060016a4014ab0168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec010f4010ec000f5000ec00000004ec010ec000ec00670000f4000ec,
  0x4ec010ec000ec0067000000014ec000f5000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc00020,
  0x6000000000ec008d50106c000750380c014eb0000605cac05c2c0170a016aa0168a000060174a016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xccc018cc008cc008500003200006000330000600040000250000605cac05c2c0170a016aa0168a000060174a016aa0168a0000700006008cc0002000ccc018cc008d5008cc0002000ccc018cc008cc,
  0x25000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a4014ab0168a00a0a0000700006008cc00020,
  0x8cc00a500000200006008cc0006000000014ec000ec01744016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec,
  0x52000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000060025000006000510000600051008cc0002000ccc018cc,
  0x10c000250124a1242800052000060010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c0010c0000100006000060104a1042800052000060010c000250124a12428,
  0x10c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600060000000150c0010c016a40168a00007000060000100006000060104a104280005200006,
  0x60010c00060000000152c0012c0000600001000060007300006000730000600073000060067000073000060007300006000730000600025016aa000060007300006002700010c000000050c0110c,
  0x6000073000060007300006000730000600025016aa000060007300006002700010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c0010c00001000060000600052,
  0x110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600060000000150c0010c016a40168a000070000600001000060000600052000060010c,
  0x10c000250010c00060000000152c0012c000060000100006000010000600073000060007300006006700000100006000010000600025016aa0000600001000060027000052000060010c000000050c,
  0x168a0000700006000250010c000600000100006000010000600025016aa0000600001000060027000052000060010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c,
  0xec000250124a1242800006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470000060004000060000000150c0010c016a4,
  0xec016a40168a0000700006000250104a1042800006000ec000250124a1242800006000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec000250104a1042800006,
  0x14ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004700124a0104a1242810428000060006000000014ec,
  0x47000006000400006000000014ec000f5000ec016a40168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000f5000ec,
  0xec0067000000014ec000ec000250104a1042800006000ec000250124a1242800006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4700124a0104a1242810428000060006000000014ec000ec016a40168a0000700006000250104a1042800006000ec000250124a1242800006000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x4ec010ec000ec0067000000014ec000f5000ec00000014ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00040000400006000000014ec000f5000ec016a40168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec,
  0x600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x1242900136016a40168a0a6090000700006000b6000200004001744016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000000014ec000ec01744016aa0168a00007,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc016a40168a0000700006008cc0002000ccc018cc008cc00850000320000600230008541042900855,
  0x600025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000f5000ec00025000ec00025000ec00000004ec010ec000ec00000004ec,
  0x51008cc0002000ccc018cc008cc00a50017440170a016aa0168a0000700006008cc0006000000000ec008d50106c000750380c014eb0000605c2c0170a016aa0168a000060174a016aa0168a00007,
  0x60010c000250124a00052000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000060025000006000510015100006,
  0x60010c000250124a00052000060010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00670000000150c001150010c0000100006000060104a1042800052,
  0x60007300006000700010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0047000006000600000100006000060104a1042800052,
  0x10c00670000000150c001150010c00001000060000600052000060010c0006000073000060007300006000000052c0112c0012c0000600073000060067000025000060007300006000730000600073,
  0x1000060000600052000060010c0006000025000060007300006000730000600073000060007300006000700010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c,
  0x60000100006000010000600001000060007000052000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600060,
  0x50c0110c0010c000000150c0050c0110c0010c00670000000150c001150010c000250010c0006000001000060007300006000000052c0112c0012c00006000730000600670000250000600001,
  0xec00000014ec004ec010ec000ec00470000060004000060000250010c00060000250000600001000060000100006000010000600001000060007000052000060010c000000150c0050c0110c0010c,
  0xec00000014ec004ec010ec000ec0067000000014ec000f5000ec000250104a1042800006000ec000250124a00006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x4ec010ec000f5000ec00000014ec004ec010ec000ec004700124a0104a104280000600060000250104a1042800006000ec000250124a00006000ec00000004ec010ec000ec00000004ec010ec,
  0xec00000004ec010ec000ec00000004ec010ec000f5000ec00000014ec004ec010ec000ec00670000f4000ec00000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x600000004ec010ec000ec00000014ec004ec010ec000ec008d50106c0007500e6a0e608000060047000001008d50106c0007500e6a0e6080000600006000400006000000014ec000ec00000014ec,
  0xec0000100006000ec008d50106c0007500e6a0e608000060000100006000ec008d50007500e6a0e6080000600000004ec010ec000ec0000600000004ec010ec000ec008d50106c0007500e6a0e608,
  0xe6a0e6080000600000004ec010ec000ec008d50106c0007500e6a0e6080000600000004ec010ec000ec00000014ec004ec010ec000ec008d50106c0007500e6a0e608000060067000000014ec000f5,
  0x4700000600140000060014000006001400000600025000060006c0000600060016a40168a00007000060000100006000ec008d50106c0007500e6a0e608000060000100006000ec008d50106c00075,
  0xec0067000000014ec000f5000ec000250104a1042800006000ec000250124a00006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0xec004700124a0104a104280000600060016a40168a0000700006000250104a1042800006000ec000250124a00006000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec,
  0x10ec000f5000ec00000004ec010ec000ec00670000f4000ec00000014ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec010f4010ec000f5000ec00000004ec010ec,
  0x4ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc000400004000060016a40168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec010f4,
  0xec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0067000000014ec000f5000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x700006008cc0002000ccc018cc008d5008cc0002000ccc018cc008cc0006000000000ec008d50106c000750380c014eb0000605c2c0170a016aa0168a000060174a016aa0168a000070000600025,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000072000320000600040000250000605c2c0170a016aa0168a000060174a016aa0168a,
  0xa50000730000700006008ec000600510c0174a000060170a0150b016aa0168a00072000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec0002000cec018ec008ec00850,
  0x18ec008ec000600510c0174a000060170a0150b016aa0168a00072000070000600e0a00072008ec0002000cec018ec008ec017040150b016aa0168a000070000600072008ec0002000cec018ec008ec,
  0x72000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec0002000cec018ec008ec00850000cc00040000730000700006008ec0002000cec018ec008f5008ec0002000cec,
  0x72008ec0002000cec018ec008ec017440152b0170a016aa0168a000070000600072008ec0002000cec018ec008ec00a50000730000700006008ec000600510c0174a012ca000060152b016aa0168a,
  0x72000700007200032000060006000040000730000700006008ec0002000cec018ec008f5008ec0002000cec018ec008ec000600510c0174a012ca000060152b016aa0168a00072000070000600e0a,
  0x16aa00072000070000600000014ec000f5000ec016aa0168a00072000070000600000014ec000f5000ec0007200000014ec000f5000ec0007200000014ec000f5000ec0007200000014ec000f5000ec,
  0x18ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470000720003200006000330000600230000200006000060050cc00006,
  0x8ec0000005cac05c2c0170a016aa0168a000060174a00072000060170a0150b016aa0168a00a0a000070000600e0a00072008ec0002000cec018ec008ec000730000700006008ec000060002000cec,
  0x170a0150b016aa0168a00a0a000070000600e0a00072008ec0002000cec018ec008ec017040150b016aa0168a00072000070000600a0a00072008ec0002000cec018ec008ec00a50000730000700006,
  0x6008ec000060002000cec018ec008ec00850000cc00040000730000700006008ec0002000cec018ec008ec0002000cec018ec008ec0000005cac05c2c0170a016aa0168a000060174a0007200006,
  0x72008ec0002000cec018ec008ec00a50000730000700006008ec00001000060174a012ca00072000060152b016aa0168a00a0a000070000600e0a00072008ec0002000cec018ec008ec0007300007,
  0x2000cec018ec008ec00001000060174a012ca00072000060152b016aa0168a00a0a000070000600e0a00072008ec0002000cec018ec008ec017440152b0170a016aa0168a00072000070000600a0a,
  0x70000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec00072000700007200032000060006000040000730000700006008ec0002000cec018ec008ec,
  0x8cc016a4014ab0168a00a0a0000700006008cc0002000ccc018cc008cc00850000320000600230000200006000060050cc00006016aa00072000070000600000014ec000f5000ec016aa0168a00072,
  0x4ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc,
  0x510000600051008cc0002000ccc018cc008cc00a500000200006008cc0006000000014ec000ec00160000060548c016aa0168a000070000600025000ec00025000ec00000004ec010ec000ec00000,
  0x1042800052000060010c000250124a1242800052000060010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470000060025000006,
  0x100006000060104a1042800052000060010c000250124a1242800052000060010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c0010c0000100006000060104a,
  0x7300006000700010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600060000000150c0010c016a40168a0000700006,
  0x10c00001000060000600052000060010c00060000000152c0012c00006000010000600073000060007300006000730000600670000010000600073000060007300006000730000600025016aa00006,
  0x52000060010c00060000010000600073000060007300006000730000600025016aa000060007300006000700010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c,
  0x10c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600060000000150c0010c016a40168a0000700006000010000600006,
  0x250010c00060000000152c0012c00006000010000600001000060007300006000730000600670000010000600001000060000100006000010000600025016aa000060000100006000700005200006,
  0x60000010000600001000060000100006000010000600025016aa0000600001000060007000052000060010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000000150c0010c,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470000060004000060000000150c0010c016a40168a0000700006000250010c,
  0x250104a1042800006000ec000250124a1242800006000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000ec000250104a1042800006000ec000250124a1242800006,
  0xec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004700124a0104a1242810428000060006000000014ec000ec016a40168a0000700006,
  0x14ec000f5000ec016a40168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0067000000014ec000f5000ec00000014ec000ec00000014ec,
  0x250104a1042800006000ec000250124a1242800006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec0047000006000400006000000,
  0x60006000000014ec000ec016a40168a0000700006000250104a1042800006000ec000250124a1242800006000ec00000014ec004ec010ec000ec00000004ec010ec000ec0067000000014ec000ec,
  0x14ec000f5000ec00000014ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004700124a0104a1242810428,
  0x470008cc0002000ccc018cc008cc00040000400006000000014ec000f5000ec016a40168a000070000600000014ec000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec000ec00670,
  0x4ec010ec000ec00000004ec010ec000ec0067000000014ec000ec00025000ec00025000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec,
  0x4000160000060548c016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000000014ec000ec00160000060548c016aa0168a000070000600025000ec00025000ec,
  0x72000320000600060000200548c0007200006016aa00a0a000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200270000720003200006,
  0x200002000060000200548c0007200006016aa000070000600000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200000014ec000ec0007200270
]
private def s7 : State := State.mk 4 7254820062916667337218258387622307507032314 15044568908222252914086906091837671354707717 3290739768972422362099 12635148 44042632630 50312469942 2368100770462463693091 292733975779082268 5448505554722370163032705140089153391620 83441912337585486388456585334620928 10737418315 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 10, 2)]
private def w7 : List Nat := [
  0x188c0088c0002000c8c0188c0088c0085000e2a0e20800006000310000005c2c0170a016aa0168a000060174a016aa0168a00007000060015600c2a0c208000060003100a2a0a20800006000310006c,
  0x124a000060010000100000060089400006008940108a000060011100006000510088c0002000c8c0188c0088c0002000c8c0188c0088c00a50017440170a016aa0168a00007000060088c0002000c8c,
  0xac004700088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600040000250000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c00894000060088c0004000025,
  0x60005300006000530000600a500002500052000060002500006000250124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x14ac004ac010ac000ac0067000000014ac000b5000ac0000100006000b500006000ac0004000001000060174a0170a016aa0168a0126a0000700006008cc0000600053000060002000ccc018cc008cc,
  0x6000530000600a500002500052000060002500006000250124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x174a016aa0168a00007000060000100006000b5000ac0006c00006000ac0004000001000060174a0170a016aa0168a0126a0000700006008cc0000600053000060002000ccc018cc008cc0000600053,
  0x4700088c0002000c8c0188c0088c0002000c8c0188c0088c00a50017440170a016aa0168a00007000060088c0006000000014ac000b5000ac000000380c014eb0000605c2c0170a016aa0168a00006,
  0x6000b500006000ac000400002500052000060002500006000250124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0x124a0005200006000250124a000520000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00001,
  0x14ac000b5000ac000000380c014eb0000605c2c0170a016aa0168a000060174a016aa0168a00007000060000100006000b5000ac0006c00006000ac00040000250005200006000250000600025,
  0x58ac00006000000200c0148b00006058ac00006002500000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0000100006008950088c000060088c0002000c8c0188c0088c00060,
  0x88c0002000c8c0188c0088c0002000c8c0188c0088c0085000006000510122a0000600040000400002500006058ac00006000250150b00006058ac0000600025058ac00006000000300c014cb00006,
  0x14ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470,
  0x605c2c0170a016aa0168a000060174a016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c0002000c8c0188c0088c00a500168400007000060088c0006000000014ac000b5000ac00001,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x188c008950108a00006001110088c0006000000014ac000b5000ac000010000605c2c0170a016aa0168a000060174a016aa0168a000070000600025000ac00025000ac00000004ac010ac000ac00000,
  0x240c0200c0000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c00100001000000600100000060000100006008950088c0000600001000060e609,
  0x6000250088c0124a0104a12428000060002000c8c0188c0088c00a50017440170a016aa0168a00007000060088c000250088c0124a0104a12428000060002000c8c0188c0088c008500000600040,
  0x200c0148b00006058ac00006002500000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c0104a0000600040000250005200006002500088c0124a12428,
  0x188c0088c008500124a0104a124280000600040000400000100006058ac0104a0005200006000010000605cac058ac0124a124280005200006000e00088c000750124a0104a12428000520000600000,
  0x750174a0170a016aa0168a0104a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00a50017440170a016aa0168a0104a00007000060088c0002000c8c0188c0088c0002000c8c,
  0x5100854104290085512429001360000005c2c0170a016aa0168a000060174a016aa0168a0000700006001560088c0002000c8c0188c0088c0085000006000510122a0000600040000400004001074,
  0x6017440170a0150b0168a00a0a00007000060000100e6a0e60800006000b0000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000006000710015100006,
  0x60000600025000010088c00006000000240c0200c0170a0150b014ab0168a00a0a00007000060000100e6a0e60800006002b00168400a0a00007000060002500025000060000600025000010088c,
  0x10cc000cc00000014cc004cc010cc000cc00e6a0e60800006006b00000100006000cc00000004cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc010cc000cc004b00002500025,
  0x100006008cc0002001ccc00ccc008cc008b00168400007000060000100006000cc016840000700006000cc0000600000004cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc,
  0x88c000060006000ccc008cc0088c00006000a00000600ccc008cc0088c0000600060008cc0088c000060000100006008cc0088c000060002001ccc00ccc008cc0088c0000600ab00002001ccc008cc,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac000010000600006000ac000a00002001ccc008cc,
  0x7000060000100e6a0e60800006002b00168400a0a0000700006000250000100006000ac0006c0000600025000010088c00006017440170a0168a00a0a00007000060000100e6a0e60800006000b0,
  0x4cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc010cc000cc004b0000250000100006000ac0006c0000600025000010088c00006000000240c0200c0170a014ab0168a00a0a,
  0x8b00168400007000060000100006000cc00000004cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc010cc000cc006b00000100006000cc016840000700006000ac0000600000,
  0x60008cc000ac0088c0006c000060000100006008cc000ac0088c0006c000060002001ccc00ccc008cc000ac0088c0006c0000600ab00002001ccc008cc0000100006008cc0002001ccc00ccc008cc,
  0x14ac000b5000ac0000100006000ac0006c00006000ac000a00002001ccc008cc000ac0088c0006c000060006000ccc008cc000ac0088c0006c00006000a00000600ccc008cc000ac0088c0006c00006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000e6a0e608000060006000000,
  0x14ac004ac010ac000ac004700000600140000060014000006001400000600025000060006c00006000010106c0007500e6a0e608000060000600060000600006000000014ac000b5000ac00000004ac,
  0x14ac004ac010ac000ac0067000000014ac000b5000ac000250104a1042800006000ac000250124a00006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000,
  0x16aa0168a0000700006000250104a1042800006000ac000250124a00006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000,
  0xac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700124a0104a10428000060006000000014ac000b5000ac000010000605c2c0170a016aa0168a000060174a,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000b4000ac00000014ac000ac00000014ac000ac00000004ac010ac,
  0x188c0088c00a500168400007000060088c0004000060000b4000ac001000000605c2c0170a016aa0168a000060174a0170a016aa0168a000070000600000014ac000ac00000014ac000ac00000004ac,
  0xac00000014ac004ac010ac000ac00470000060007100151000060005100854104290085512429001360000005c2c0170a016aa0168a000060174a016aa0168a0000700006001560088c0002000c8c,
  0x168400a0a00007000060002500025000060000600025000010088c00006017440170a0150b0168a00a0a00007000060000100e6a0e60800006000b0000ac00000004ac010ac000ac00000004ac010ac,
  0x10cc000cc0088c0000600000014cc004cc010cc000cc004b000025000530000600025000010088c00006000000240c0200c0170a0150b014ab0168a00a0a00007000060000100e6a0e60800006002b0,
  0x4cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00e6a0e60800006006b00000100006000cc00000004cc010cc000cc00000004cc,
  0xccc008cc0088c0000600ab00002001ccc008cc0000100006008cc00001008cc0088c000060002001ccc00ccc008cc008b00168400007000060000100006000cc016840000700006000cc0000600000,
  0x10ac000ac0067000000014ac000b5000ac000010000600006000ac000a00002001ccc008cc0088c000060006000ccc008cc0088c00006000a00000600ccc0088c0000600060008cc000060002001ccc,
  0x25000010088c00006017440170a0168a00a0a00007000060000100e6a0e60800006000b0000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x4b000025000530000600025000010088c00006000000240c0200c0170a014ab0168a00a0a00007000060000100e6a0e60800006002b00168400a0a0000700006000250000100006000ac0006c00006,
  0xcc0088c0000600000014cc004cc010cc000cc006b00000100006000cc016840000700006000ac0000600000004cc010cc000cc00000004cc010cc000cc0088c0000600000014cc004cc010cc000cc,
  0x88c0006c0000600ab00002001ccc008cc0000100006008cc00001008cc0088c000060002001ccc00ccc008cc008b00168400007000060000100006000cc00000004cc010cc000cc00000004cc010cc,
  0xa00002001ccc008cc000ac0088c0006c000060006000ccc008cc000ac0088c0006c00006000a00000600ccc000ac0088c0006c0000600060008cc000ac0006c000060002001ccc00ccc008cc000ac,
  0x4ac010ac000ac0067000000014ac000b5000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000e6a0e608000060006000000014ac000b5000ac0000100006000ac0006c00006000ac,
  0x6001400000600025000060006c00006000010106c0007500e6a0e608000060000600060000600006000000014ac000b5000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x250104a1042800006000ac000250124a00006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000006001400000600140,
  0x250124a00006000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac,
  0x14ac004ac010ac000ac004700124a0104a10428000060006000000014ac000b5000ac000010000605c2c0170a016aa0168a000060174a016aa0168a0000700006000250104a1042800006000ac,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000b4000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac,
  0xb4000ac001000000605c2c0170a016aa0168a000060174a0170a016aa0168a000070000600000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x188c0088c0085000006000510000600040000000240c0200c0000605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0004000060,
  0x168a00007000060088c0002000c8c0188c0088c0104a10428000060002000c8c0188c0088c0124a12428000060002000c8c0188c0088c00a50017440170a016aa0168a00007000060088c0002000c8c,
  0x600040000400000100006058ac0104a104280005200006000010000605cac058ac0124a124280005200006000000200c0148b00006058ac000060025005c2c0170a016aa0168a000060174a016aa,
  0x48c0108c0008c00670000000148c000950008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c004700124a0104a1242810428,
  0x5c2c0170a016aa0168a000060174a0170a016aa0168a0000700006000000148c0008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c,
  0x10ac00000004ac010ac000ac00470016aa0088c0002000c8c0188c0088c00850000060003100e2a0e208000060003100c2a0c208000060002000040000400004000060000000148c000950008c00025,
  0x4ac010ac000ac00000004ac010ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac0000100006000b500006000ac00025000ac00000004ac010ac000ac00000004ac,
  0x88c00a50017440170a016aa0168a00007000060088c0002000c8c0188c0088c0006000000014ac000ac016a4014ab0168a00007000060014000006000b5000ac0006c00006000ac00025000ac00000,
  0x16a40080a000070000600025000250002500025000250126a00006000900000600051000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c,
  0x126a00006008cc0006000ccc008cc00025016aa008cc008900000100006000cc00000004cc010cc000cc00000004cc010cc0049000025000250000600006000520002500025000250126a0000600290,
  0x4cc010cc000cc0000600000004cc010cc0000600000014cc004cc010cc000cc0126a0000600690000250126a00006008cc0000100006008cc000250126a0000600ccc0006000ccc008cc00a9000025,
  0x10ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250000600006000ac00040000250124a0000600080016a400007000060000100006000cc00006000250126a000060000600000,
  0x520002500025000250126a0000600290016a40080a000070000600025000250002500025000250126a00006000900000600051000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x8cc00a90000250126a00006008cc0006000ccc008cc00025016aa008cc00890016a40168a00007000060000100006000cc00000004cc010cc000cc00000004cc010cc0069000025000250000600006,
  0x800000100006000cc00006000250126a000060000600000004cc010cc000cc0000600000004cc010cc0000600490000250126a00006008cc0000100006008cc000250126a0000600ccc0006000ccc,
  0x60088c0002500006000060088c0002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac016a40168a00007000060000100006000ac0006c00006000ac00040000250124a00006,
  0x88c0002000c8c0188c0088c008500000005c2c0170a016aa0168a000060174a016aa0168a0000700006001560122a0000600040000250000605c2c0170a016aa0168a000060174a016aa0168a00007,
  0x10ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000b5000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000004ac010ac000ac00470016aa,
  0xa50017440170a016aa0168a00007000060088c0002000c8c0188c0088c0006000000014ac000b5000ac016a4014ab0168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac,
  0xac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700088c0002000c8c0188c0088c,
  0x60025000006001110088c0002000c8c0188c0088c0006000000014ac000ac016a40168a000070000600025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac,
  0x605c2c0170a016aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c001000010000006000250a6090000600895000060004000025000060002500006000250000600025,
  0x148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006300000005c2c0170a016aa0168a000060174a016aa0168a0000700006001560122a000060004000025,
  0x2000020000200001800000
]
private def s8 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766261344255160284223550789824261 3286128082953994974195 12635148 44042632630 50312469942 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w8 : List Nat := [
  0x146c0006c
]
private def s9 : State := State.mk 4 7254820062916667337218258387622307507032314 15044566249766261344255160284223550789824261 3286128082953994974195 12635148 44042632630 50312469942 2363489084444036304931 292733975779083036 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w9 : List Nat := [
  0x20
]
private def s10 : State := State.mk 4 7254820062916667375913329347693230435356922 15044566249766261344255162590629509957136133 3286128297358493955059 12635148 44044987830 50310114742 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w10 : List Nat := [
  0x25000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac004700168a0088c008500006c0142a00006000000046c0106c0006c000000146c0046c0106c0006c004300000600031,
  0x25000ac000b40007500006000ac0006c0000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac,
  0x14ac004ac010ac000ac00000004ac010ac000ac0047000006001310000600051000060005100131001310088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x600120001200000600040000250152a000060002500006000250000600250000060006c000060006000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700000600040000400002500052000060000100006000060005200006002500144a0104a1442810428,
  0x4ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac000250104a1042800006000ac000250144a1442800006000ac00000004ac,
  0x60006c0000600120001200000600025000060006c0000600040000400006000000014ac000ac000250104a1042800006000ac000250144a1442800006000ac00000004ac010ac000ac00000014ac,
  0x10ac004700168a0088c008500006c0122a00006000400002000c8c0188c0088c00025000060006c000060088c0002000c8c0188c0088c0002000c8c0188c0088c001200012000006001200000600025,
  0x10ac000ac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac,
  0x156000060005100006000510088c00a50017440170a016aa0168a00007000060088c0002000c8c0188c0088c0006000000014ac000ac016840148b000070000600025000ac00025000ac00000004ac,
  0x6000cc000250124a124280005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700000600250016840000700006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0000100006000060104a1042800052,
  0x4cc010cc000cc00000004cc010cc000cc00470000060006000000014cc000cc0168400e0a00007000060000100006000060104a104280005200006000cc000250124a124280005200006000cc00000,
  0x14cc000cc0000100006000060005200006000cc0008000080000250000600025000060002500006000250000600091000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x25000060002500006000250000600091000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470000060006000000014cc000cc0168400007000060000100006000060005200006000cc00080000800002500006,
  0x4cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00025000cc0008000080000250000600025000060002500006000910005200006000cc00000004cc010cc000cc00000,
  0xcc01684000070000600025000cc0008000080000250000600025000060002500006000910005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x14ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700124a0104a124281042800006000400006000000014cc,
  0x6000000014ac000ac01684000070000600000014ac000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x14ac000ac000250104a1042800006000ac000250124a1242800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac004700000600040,
  0x1042800006000ac000250124a1242800006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000,
  0x16aa0168a000060174a016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00040000400006000000014ac000ac016840000700006000250104a,
  0x4ac010ac000ac00470016aa0088c0085000006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a0000600020000000146c0006c00040000250000605c2c0170a,
  0x10ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac00000014ac,
  0x6016a4010ab0168a000070000600370016a4010ab0168a0000700006016a4010ab0168a00c0a0000700006016a4010ab0168a0000700006016a4010ab0168a0000700006001700170a00000004ac,
  0xccc0097000025010cc00000004cc010cc00000004cc010cc0077000025010cc00000004cc010cc00570016a4010ab0168a0000700006016a4010ab0168a00c0a0000700006016a4010ab0168a00007,
  0x4cc010cc000cc00470000060025000006000510088c00a500002000c8c0188c0088c0002000c8c0188c0088c0006000000014ac000ac00025000ac00025000ac0016000140000ac0106c000750168a,
  0x10cc000cc0067000000014cc000cc000250124a124280005200006000cc000250144a1442800006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x144a14428000060002500006000060124a1242800052000060005100000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x75000001010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec0055000025000060011300007000060002500006000250000600025000060002500006000010000600150,
  0x600b50000060006000cec008ec0006000cec008ec01074000750170a016aa008ec0000100006008ec0095000001010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec,
  0x14cc000cc000250124a124280005200006000cc000250144a1442800006000cc001400006000cec008ec000060000100006000060006000cec008ec000060006000cec008ec0000600060008ec,
  0x6000250000600025000060002500006000b1000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700000600060,
  0x70000600000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000a0000a000025,
  0x14cc004cc010cc000cc00470000520000600051000060006000000014cc000cc000a0000a00002500006000250000600025000060002500006000b1000cc00025000cc016a4010aa0168a00112,
  0x10cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000a0000a0000250000600025000060002500006000b1000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x60006000000014cc000cc000a0000a0000250000600025000060002500006000b1000cc00025000cc00025000060000600000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0xcc0067000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004700144a1442800052,
  0x14cc000cc00000014cc000cc00025000cc00025000060000600000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x67000000014ac000ac00000014ac000ac00000014ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700144a0124a144281242800006000400006000000,
  0x188c0088c000400006000000014ac000ac00000014ac000ac00000014ac000ac0002500000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0xac00025000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700000600111000060011100006001110088c0002000c8c,
  0x860800006000710000600051000060011100000004ac010ac000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac,
  0x10e4010aa0108a0142a0000700006010e4010aa0108a0000700006010e4010aa0108a00e0a0000700006010e4010aa0108a0080a0000700006000d00000600250000060107400075000060108a0086a,
  0x6004ec000ec00000014ec004ec000ec006d000000014ec000ec00001000ec00001000ec010c4010aa0108a0000700006004ec000ec00000014ec004ec000ec004d0010e4010aa0108a0000700006,
  0xd000006000c00000100006008ec0170a0002001cec00cec018ec008ec0002001cec00cec018ec008ec00001008ec0108a008d000000014ec000ec00001000ec00001000ec010c4010aa0108a00007,
  0x4ec000ec00000014ec004ec000ec006d000000014ec000ec00001000ec00001000ec0000100006004ec000ec00000014ec004ec000ec004d0000250002500025002d00002500025000250002500025,
  0x1000f0008ec0000600ad00000100006008ec0170a0002001cec00cec018ec008ec0002001cec00cec018ec008ec00001008ec0108a008d000000014ec000ec00001000ec00001000ec0000100006,
  0x150c0050c0010c006f0000000150c0010c00001000060010c00001000060010c00006000000150c0050c0010c000000150c0050c0010c004f0000010000100001002f00000100001000010000600001,
  0x1000060090c0170a0002001d0c00d0c0190c0090c000010090c010aa00001000060090c0108a008f0000000150c0010c00001000060010c00001000060010c00006000000150c0050c0010c00000,
  0x1cec00cec018ec008ec00006000e00002001d0c00d0c0190c0090c0144a1442800052000060002001d0c00d0c0190c0090c0144a14428000520000600001000060090c0144a14428000520000600af0,
  0x71000060005100a6a0a60800006000b400075000060108a0086a08608000060007100006000600006000040000c00002001cec00cec018ec008ec000060002001cec00cec018ec008ec0000600020,
  0x6010c4010aa0108a00a0a0000700006010c4010aa0108a0080a0000700006000d000006010ca00006000250144a1442800006000250124a12428000060006000060010740007500006010ca00006,
  0x108a00a0a0000700006010c4010aa0108a0080a0000700006002d0010c4010aa0108a0000700006010c4010aa0108a0142a0000700006010c4010aa0108a0000700006010c4010aa0108a00e0a00007,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc004d0010c4010aa0108a0000700006010c4010aa0108a0000700006010c4010aa0108a00e0a0000700006010c4010aa,
  0xb4000750108a008d000000014cc000cc00025000cc00001000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006d000000014cc000cc00025000cc00001000cc,
  0x6000ac0006c0000600040000250144a0124a144281242800006000600006000060000c000074010aa0108a008cc0002001ccc00ccc018cc008cc0002001ccc00ccc018cc008cc0107400075010aa,
  0x4ac010ac000ac00000014ac004ac010ac000ac00470000060006c00006001000006000000014ac000ac00025000ac00025000ac00040000250000600025000060002500006000250000600250,
  0x6000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00025000ac00000004ac010ac000ac,
  0xac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470000060006c00006001000006000000014ac000ac01074000750000600025000ac0107400075,
  0xac000750000600025000ac000b40007500006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025,
  0x86a0860800006000710124a124280000600051000060005100006000400002000c8c0188c0088c0002000c8c0188c0088c0010000100000060006000000014ac000ac010a40168a0a6090000700006,
  0x88c00a500002000c8c0188c0088c000400002000cac018ac008ac00052000060005300006000530000600a5000025000520000600025000520000600250016aa0088c0002001c8c0088c0085000111,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002001c8c,
  0x148c0048c0108c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00025000ac00000014ac000ac00000014ac004ac010ac,
  0x106c000750170a016aa008ac0002001cac008ac00850000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000250008c000000148c0008c,
  0x25000250002500290000250002500025000060002500090000520000600025010aa000520000600250000060011100025008ac0002001cac008ac00a500002000cac018ac008ac00140008b50008c,
  0x25018ec0000600a9000000014ec000ec00000014ec004ec000ec000250108a004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec004ec000ec000250108a004ec000ec00490,
  0x6c0000600060000000148c0008c000250008c000000148c0008c000400002000cac018ac008ac00100008b40008c000750006c0000600040000800002000cec018ec000060002000cec018ec00006,
  0xac0067000000014ac000ac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000004ac010ac004700168a0088c00850000710000600071000060010000100000060002500006,
  0x4ac010ac000ac004700088c00a500002000c8c0188c0088c0006000000014ac000ac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000004ac010ac00000014ac004ac010ac,
  0x14ac000ac0000600000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00001000ac0000600000014ac000ac0000600000004ac010ac000ac00000,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00001000ac0000600000,
  0x100001000060000100001000060000100006000d000006001110005200006000010000600006008cc000520000600a50002500002001cac00cac018ac008ac00001008ac00850000000048c0108c,
  0x14ec000ec00001000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec004d000001000010000100006000010000100006002d00000100001,
  0x2001cec00cec018ec008ec0000100006008ec00006008d000000014ec000ec00001000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec006d0,
  0x6c010aa000060002001cec00cec018ec008ec0008c0006c010aa000060000100006008ec0008c0006c010aa000060000100006008ec0008c0006c010aa0000600ad00000100006008ec0170a016aa,
  0x2001ccc00ccc018cc008cc0005200006001000010000006008d40008c000750006c010aa00006000c00002001cec00cec018ec008ec0008c0006c010aa000060002001cec00cec018ec008ec0008c,
  0x8c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c00470000060006000060000000148c0008c00040001400008c0106c000750170a016aa0168a000070000600040,
  0x88c00850001110086a0860800006000710144a1442800006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c,
  0x400002000cac018ac008ac00052000060002001cac008ac00052000060002001cac008ac000520000600a5000025000520000600025000520000600025000520000600250016aa0088c0002001c8c,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac00001000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c0002001c8c0088c00a50,
  0x48c0108c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000014ac000ac00000014ac000ac00001000ac00000014ac004ac010ac000ac00000,
  0x170a016aa008ac0002001cac008ac00850000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000250008c000000148c,
  0x94000750108a004ec000ec0049000025000250029000025000060002500025000060002500090000520000600025010aa000520000600250000060011100025008ac0002001cac008ac00a5000074,
  0x2000cec018ec0000600025018ec0000600a9000000014ec000ec00000014ec004ec000ec00094000750108a004ec000ec00000014ec004ec000ec0069000000014ec000ec00000014ec004ec000ec,
  0x740a60900006000750000600060000000148c0008c000000148c0008c000250008c000400002000cac018ac008ac0010000074000060004000025010aa0005200006000800002000cec018ec00006,
  0x4ac010ac000ac0067000000014ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac004700168a0088c0085000071000060007100006001000010000006,
  0x600000004ac010ac000ac00000004ac010ac000ac004700088c00a500006000000014ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac00000014ac,
  0x14ac000ac00000014ac000ac0000600001000ac0000600000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0067000000014ac000ac00000014ac000ac0000600001000ac,
  0x1500000600111000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c0047000006000400002000c8c0188c0088c0002001c8c0088c0006000000,
  0x10eb010cb016aa0108a0000700006000020000601704010eb010cb016aa0108a00c0a000070000601704010eb010cb016aa0108a00a0a000070000601704010eb010cb016aa0108a0080a0000700006,
  0x8ac00001008ac00001008ac0108a0095000001010ac00000004ac010ac00000004ac010ac00000004ac010ac0075000001010ac00000004ac010ac00000004ac010ac00000004ac010ac0055001704,
  0x148c0048c0108c0008c00670000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c00470000060006000060000000148c0008c001000010000006001400002001cac00cac018ac,
  0x48c0108c0008c000000048c0108c0008c004700144a0124a144281242800006000600006000060000600006000060000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c00000,
  0x108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000148c0008c000000148c0008c000000048c0108c0008c000000148c,
  0x60002500006000250000600025000060002500006001500005200006002500002000cac018ac008ac00025008ac00a500002000cac018ac008ac00094000750170a0168a008ac00850000000048c,
  0x7500000100006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec005500002500006000740170a010ea010ca010aa0168a0142a00a0a0080a000070000600025,
  0x60000100006008ec0000600b5000006001400000600cec008ec0000100006008ec00006009500000100006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec,
  0x148c0008c000000148c0008c000000148c0008c000400004000025000520000600140001400000600cec008ec00006001400000600cec008ec00006001400000600cec008ec000060000100006008ec,
  0x2000020000000146c0006c0004000040000400006000000
]
private def s11 : State := State.mk 4 7254820062916667337227703120025096844235002 15044566249766261344255162590629509957136133 3286128082953726538739 12635148 44042628534 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w11 : List Nat := [
  0x200002000020000000146c0006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a0122a000060001800e2a0e208000060003100c2a0c20800006
]
private def s12 : State := State.mk 4 7254820062916825793543286915734544642494714 15044566249766261382950233551263382838947589 3286128082953726538739 12635148 44042628534 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w12 : List Nat := [
  0x20
]
private def s13 : State := State.mk 4 7254820063565704444535111840625669596795130 15044566249766419839275262079938569927896837 3286128082953726538739 12635148 44042628534 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w13 : List Nat := [
  0x20
]
private def s14 : State := State.mk 4 7254822721372658907050004194673478118428922 15044566250415456946592115533504881971146501 3286128082953726538739 12635148 44042628534 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w14 : List Nat := [
  0x20
]
private def s15 : State := State.mk 4 5861023487846244114043062631627256949133562 16438362824836684567430356039655651394236165 3249225587607052694515 12635148 42952109494 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w15 : List Nat := [
  0x16000006
]
set_option maxHeartbeats 0 in
private lemma start0 : subLeaves4.drop 14 = [s4, s5, s7, s8, s9, s11, s12, s13, s14, s15] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (subLeaves4.drop 14) certs = true := by
  have h0 : chkP s0 3346 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 3265 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 3634 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 3961 w3 [s1, s2] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_nil _⟩⟩)
  have h4 : chkP s4 1583 w4 [s0, s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩⟩)
  have h5 : chkP s5 1565 w5 [] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_nil _)
  have h6 : chkP s6 3355 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 2661 w7 [s6] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_cons.mpr ⟨r6, List.forall_mem_nil _⟩)
  have h8 : chkP s8 3 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 1 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 3274 w10 [] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_nil _)
  have h11 : chkP s11 31 w11 [s10] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩)
  have h12 : chkP s12 1 w12 [] = true := by decide +kernel
  have r12 : CanRefute s12 := chkP_sound h12 (List.forall_mem_nil _)
  have h13 : chkP s13 1 w13 [] = true := by decide +kernel
  have r13 : CanRefute s13 := chkP_sound h13 (List.forall_mem_nil _)
  have h14 : chkP s14 1 w14 [] = true := by decide +kernel
  have r14 : CanRefute s14 := chkP_sound h14 (List.forall_mem_nil _)
  have h15 : chkP s15 2 w15 [] = true := by decide +kernel
  have r15 : CanRefute s15 := chkP_sound h15 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r4, List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_cons.mpr ⟨r11, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r14, List.forall_mem_cons.mpr ⟨r15, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 :=
  out0
