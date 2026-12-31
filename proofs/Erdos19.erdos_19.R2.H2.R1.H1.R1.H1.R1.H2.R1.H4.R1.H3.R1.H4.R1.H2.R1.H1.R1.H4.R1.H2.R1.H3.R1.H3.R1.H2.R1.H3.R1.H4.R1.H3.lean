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

private def s0 : State := State.mk 4 10020635805864053060715950688665863989973242 12278750506818875620766915023114642986675973 4471981037251796612083 12635148 44177145270 50312175030 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w0 : List Nat := [
  0x8ac0002000cac018ac008ac008500008c0170a000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000006,
  0x112000520000700006002500011300052000060005300006000530000600a50000060005100006000510000600051008ac016840108b0000700006018ac008ac00025018ac008ac0002000cac018ac,
  0x10000854000060000600854000060000600025000060000600510001000010000100001000031000113000070000600113000070000600113000070000600113000070000600110000520000601684,
  0x8540172a0144a0124a0000600025008550144a00006016840108b0000700006008550172a0124a00006000510000600025008550144a00006016840108b0000700006008550172a0124a0000600040,
  0x8ac00a500004000040008540172a0144a0124a0000600040008540172a0144a0124a0000600025008550144a00006016840108b0000700006008550172a0124a000060005100006000510000600040,
  0x80a000070000600045000900000600250000060002500006008ac0008c0000600051000060002500006008ac0008c0000600071018ac00025018ac008ac0002000cac018ac008ac0002000cac018ac,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0049000025001130000700006000250002500045002900002500025001130000700006000250002501084,
  0xec008550172a00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006900005300006000ec0005300006000ec016840000700006008ac0008c0000600000004ec010ec,
  0x1cec00cec008ec008ac0008c0000600a900000100006008ec0000100006008ec018b40108c000950146a00e6a0e6080000600cec008ec0002001cec00cec008ec008900005300006000ec0000100006,
  0x70000600053000060005300006000800000100006008ec008ac0008c000060000100006008ec008ac0008c000060000100006008ec0008c00006000800000600cec008ec008ac0008c0000600020,
  0x25018ac008ac00025008550172a018ac008ac000600006000060018b40108c000950146a00e6a0e60800006000400004001074008550172a0144a0124a000060004001704016aa010ab0168a0108b,
  0x48c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470016840146b0142b0000700006008550172a0170a0008c0168400007000060008c00040,
  0x168400a0a0000700006000900000600071000060005100006000510000600111008ac016840000700006018ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac008500008c,
  0x102a00007000060168400007000060168400c0a00007000060168400a0a000070000600290016840000700006016840000700006016840102a00007000060168400007000060168400c0a0000700006,
  0x8cc0002000ccc018cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc00a9000025008cc00025008cc0002000ccc018cc008cc0002000ccc018cc008cc0089001684000070000601684,
  0x10ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec004900170a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0069000025008cc00025,
  0x2500025002d0001730000700006000250000600025000250002500025000d000e6a0e6080000600080016840000700006000cc0000600025000cc0172a0008000025000ec00025000ec00000004ec,
  0x8cc00ad00002001ccc008cc0002001ccc008cc0002000ccc018cc008cc008d000001000cc00001000cc00000004cc010cc000cc00000014cc004cc010cc000cc004d00017300007000060002500025,
  0x2500006002500170a0000600000004cc010cc000cc0000600000014cc004cc010cc000cc00006006d00002001ccc008cc0002001ccc008cc0002000ccc018cc0002001ccc008cc0002000ccc018cc,
  0x100006000cc0000600001000cc0172a00006000400002001cec008ec000060002001cec008ec00006018f4018ec008f5000060002001cec008ec0000600a500002500006016840146a0000700006,
  0xc0a0000700006016840108a00a0a0000700006016840108a00007000060009000006001110172a0124a000060005100006000600006000060000c0008540172a0170a016aa0168a0146a0000700006,
  0x700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0000700006016840108a0124a0000700006016840108a0000700006016840108a,
  0x14cc004cc010cc000cc0069000025000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0124a0000700006016840108a,
  0x800000100006008cc0000100006008cc0000100006008cc0000100e6a0e60800006008cc00890008b4008550000600000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x144a0000700006016840108a0144a00c0a0000700006016840108a0144a00a0a0000700006016840108a0144a00007000060009000006001110144a0000600100001000000600001000060085500006,
  0x700006016840108a0144a00c0a0000700006016840108a0144a00a0a0000700006016840108a0144a000070000600290016840108a0144a0000700006016840108a0144a0000700006016840108a,
  0x4cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0144a0000700006016840108a0144a,
  0x100006008cc0000100006008cc0000100006008cc0000100e6a0e60800006008cc0089000000014cc000cc008b4008550172a00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x100006008cc00052000060005300006000530000600a500172a0124a000060005100006000510000600040008b4008550172a0144a0124a000060010000100000060000100006008550000600080,
  0x4ec000ec00000014ec004ec000ec00000014ec004ec000ec006b000025000ec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b0000520000600250,
  0xa0000a0000a0000b000006008b40085500006008ec00025008ec000010000600cec008ec000010000600cec008ec008b0008b4008550000600000014ec000ec0000100006008550000600000014ec,
  0x6000710005200006000a00008000006008ec00855000060008000006008ec0085500006000800000600cec008ec0085500006000a00000600cec008ec008550000600ab0000a0000a0000a0000a0,
  0x16840102a00a0a000070000600290016840102a0000700006016840124a0102a00007000060000200006016840102a0000700006016840102a00c0a0000700006016840102a00a0a000070000600090,
  0x14ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490016840124a0102a0000700006016840102a0000700006016840102a00c0a0000700006,
  0x2000cec018ec008ec00890008b4008550000600000014ec000ec0168400112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0069000025000ec,
  0x14ec004ec000ec004b000025000250002500025002b0000250168400a0a001120000700006000250002500025000b00000600080008540150a00006008ec00025008ec0002000cec018ec008ec,
  0x8b000000014ec000ec0168400112000070000600000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b000000014ec000ec00000014ec004ec000ec00000014ec004ec000ec,
  0x108a0144a00007000060009000006001110144a00006000400006000060000600000100e6a0e60800006000a00000100006008ec000060002000cec018ec008ec000060002000cec018ec008ec00006,
  0x144a000070000600290016840108a0144a0000700006016840108a0144a0000700006016840108a0144a0000700006016840108a0144a00c0a0000700006016840108a0144a00a0a000070000601684,
  0x4cc010cc000cc00000004cc010cc000cc00490016840108a0144a0000700006016840108a0144a0000700006016840108a0144a00c0a0000700006016840108a0144a00a0a0000700006016840108a,
  0x14cc000cc008b4008550172a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc,
  0x18cc008cc000520000600a50000530000600025000520000600025000520000600250000060011100006000800000100006008cc0000100006008cc0000100006008cc0000100006008cc0089000000,
  0x144a0124a0000600040008b4008550172a0144a0124a0000600100001000000600001000060085500006001000000100855000060004000053000060002000ccc018cc008cc00052000060002000ccc,
  0x108a0000700006016840108a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600090000060004000040008b4008550172a,
  0x4cc010cc000cc00000004cc010cc000cc00490016840108a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a00007000060029001684,
  0x8cc00890010840000700006000cc0000600025000cc0172a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0069000025000cc00025000cc00000004cc010cc000cc00000,
  0x8ac0002000cac018ac008ac00a500010000100000060010000006000250000600006000800000100e6a0e60800006008cc0002500006008cc0002500e6a0e60800006008cc0002500e6a0e60800006,
  0x60002500025010840080a000070000600045000900000600250000060002500006008ac0000600051000060002500006008ac00006000710170a018ac008ac00025018ac008ac0002000cac018ac,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490000250168400a8b00a0a0080a0011200007000060002500025000450029000025000250168400a0a0080a0011200007,
  0x100006000ec008550172a016840000700006000ec008ac0000600000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006900005300006000ec0005300006000ec00000,
  0x8ec008ac000060002001cec00cec008ec008ac0000600a900000100006008ec0000100006008ec018b4000950146a00e6a0e6080000600cec008ec0002001cec00cec008ec008900005300006000ec,
  0x124a000060004001704016aa010ab0168a0108b000070000600053000060005300006000800000100006008ec008ac000060000100006008ec008ac000060000100006008ec00006000800000600cec,
  0xcac018ac008ac0002000cac018ac008ac00a500008c0004000025018ac008ac000250172a018ac008ac000600006000060018b4000950146a00e6a0e60800006000400004001074008550172a0144a,
  0x600051016840000700006018ac008ac00025018ac008ac0002000cac018ac008ac0002000cac018ac008ac00850016840000700006018ac008ac000250170a018ac008ac00025018ac008ac00020,
  0x6016840000700006016840104a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007000060009000006000710170a0104a00052000060005100006002500000600051,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490016840000700006016840104a00007000060168400c0a00007000060168400a0a00007000060029000002,
  0x16840015200007000060000100006000ec008550172a00000014ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00000014ec000ec,
  0x71000520000600051000060006000060000600000100e6a0e60800006000800012000006008ec000950085500006018ec00001018ec008ec0002000cec018ec008ec0002000cec018ec008ec00890,
  0x7000060168400c0a00007000060168400a0a00007000060029000002000060168400007000060168400007000060168400007000060168400c0a00007000060168400a0a00007000060009000006,
  0x152000070000600025000ec0172a01684001120000700006000ec0000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069001684000070000601684,
  0x8ec00025018ec008ec0002000cec018ec008ec0002000cec018ec008ec00a900109400095008550150a00006018ec00025018ec008ec0002000cec018ec008ec0002000cec018ec008ec0089001684,
  0x14ec004ec010ec000ec004d00000100006000010000100001002d0000010000600001000060000100001000060000100001000d000e6a0e60800006000800012000006008ec008550150a00006018ec,
  0x172a016aa0168a0106a0000700006000010000600001000010000600000014ec004ec010ec000ec00000014ec004ec010ec000ec006d000001000ec00001000ec00000014ec004ec010ec000ec00000,
  0x2001cec018ec008ec000060002001cec018ec008ec000060002000cec018ec008ec0000600ad001854008550150a00006018ec0002001cec018ec008ec0002000cec018ec008ec008d0008540174a,
  0x200002500006000250000600230000300168400152000070000600000014ec000ec0000100006000ec008550000600000004ec010ec000ec006300172a0124a0005200006000600006000060000c0,
  0x7000060168400c0a00a0a00007000060009000006000710005200006002500170a0104a0000600051000060004000020016840015200007000060002501684001520000700006008550000600025,
  0x16840104a00c0a00007000060168400c0a00007000060168400c0a00a0a00007000060029000002000060168400c0a0000700006016840104a00c0a00007000060168400c0a00007000060168400c0a,
  0x10ec000ec00000014ec004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec004900168400c0a0000700006,
  0x25018ec008ec0002000cec018ec008ec0002000cec018ec008ec008900168400c0a0015200007000060000100006000ec008550172a00000014ec000ec00000014ec004ec010ec000ec00000004ec,
  0x104a00007000060168400007000060168400c0a00007000060168400a0a000070000600090000060007100052000060006000060000600000100e6a0e608000060008001094000950085500006018ec,
  0x4ec010ec000ec00000014ec004ec010ec000ec00490016840104a00007000060168400007000060168400c0a00007000060168400a0a000070000600290000020000601684000070000601684,
  0x6000ec008550000600000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec,
  0x104a00006000400006000060000600000100e6a0e6080000600080008540152a00006018ec00025018ec008ec0002000cec018ec008ec0002000cec018ec008ec008900168400152000070000600001,
  0x14ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b000006001510005200006002500170a0104a0000600051000060005100006016840000700006008550172a0170a0124a,
  0x8ec008b00168400a0a001520000700006008b4008550000600000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b0008b4008550000600000014ec000ec,
  0x85500006008b40085500006008b4008550000600ab0000a0000a0000a0000a0000a0000a0000a0000b000006016840142a000070000600cec00025008ec000010000600cec008ec000010000600cec,
  0xc0a0000700006016840142a00a0a000070000600090000060007100006001510005200006001400000600140000060014000006010940009500855000060002500006000a0008b40085500006008b4,
  0x16840142a0000700006016840142a00c0a0000700006016840142a00a0a0000700006002900000200006016840142a0000700006016840104a0142a0000700006016840142a0000700006016840142a,
  0x10ec000ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00490016840104a0142a0000700006,
  0x2000cec018ec00025008ec0002000cec018ec008ec0002000cec018ec008ec0089001684001520000700006008b4008550000600000014ec000ec00000014ec004ec010ec000ec00000014ec004ec,
  0xec00000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec004b000025000250002500025002b0008b4008550000600025000250002500025000b00000600080,
  0x60002000cec018ec008ec000060002000cec018ec008ec00006008b0008b4008550000600000014ec000ec00000014ec004ec000ec00000014ec004ec000ec00000014ec004ec000ec006b000025,
  0x16840000700006008550172a0170a0124a0104a0000600040001400000600140000060014000006008540152a0000600025000060006000060000600000100e6a0e60800006000a00000100006008ec,
  0x600004000040016840000700006008550172a0170a0124a0104a00006
]
private def s1 : State := State.mk 4 10020635805864053099401574609365088191992058 12278750506818875620766917328957652200500997 4471981037234616742899 12635148 44177112502 50312207798 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w1 : List Nat := [
  0x530000600a500000600051016840144b0000700006001560000600051016aa0088c0168400007000060088c0002000c8c0188c0088c0085000006000510000600051000060003100e2a0e20800006,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000520000600250016840102a0000700006008ac00052000060005300006,
  0xcc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a016aa0168a0102a000070000600100010cc000d5000cc0089400855000060000100006000cc008550000600000,
  0xec00000014ec004ec010ec000ec004900089400855000060002500025000250029000025008940085500006016840080a00112000070000600025000250002500090000cc00000014cc004cc010cc,
  0x8ec008900000100006000ec0089400855000060168400112000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00894008550000600000014ec004ec010ec,
  0x5200006000600000100006000d5000cc0089400855000060008000894008550000600894008550000600894008550000600a900000100006008550150a00006008ec000010000600cec008ec00025,
  0x10cc000d5000cc0089400855000060000100006000cc008550170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670,
  0x6008550000600025000250002500090000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a0170a016aa0168a000070000600120,
  0x4ec010ec000ec0069000025000ec00025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049000001000060085500006000250002500025002900002500894008550000600001,
  0x8550000600a9000894008550152a00006008ec000010000600cec008ec00025008ec008900000100006000ec0089400855000060000100006008550000600000014ec004ec010ec000ec00000014ec,
  0x8550172a0124a0000600025008550104a104280000600040000600000100006000d5000cc00025000cc000800012000006008ec0085500006000800000600cec008ec00855000060012000006008ec,
  0x1000ac008550170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a0000600894,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa0168a0144a000070000600000014ac000ac00894008550172a,
  0xac0004000001008cc00052000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a5000025000520000600025000520000600025000520000600250000ac00000004ac,
  0x600006008550144a00006000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700104a10428000060006000000014ac000ac00025,
  0x14ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016840000700006008550172a0124a00006000ac00001,
  0x88c00a500004000894008550172a0144a0124a0000600060008540174a0172a0170a016aa0168a00007000060000100006010ac000b5000ac00855000060014000006010ac000b5000ac008550172a,
  0xac00490016840080a001320000700006000250002500025000450029000025016840080a00132000070000600025000250002500045000900172a0088c0002000c8c0188c0088c0002000c8c0188c,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000025000ac00025000060000600025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x600cac008ac000060000100006008ac0000600a9000025008ac000010000600cac008ac00001008ac00895016aa0089000025000ac0002500006000ac0000600025000ac0170a00000004ac010ac,
  0xac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c000800000100006008ac00006000800000600cac008ac0000600080,
  0x700006000ac00025000ac0172a00025000ac0170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016840000700006,
  0x60008c00006000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000006000710104a1042800006000510000600051000060004000060000250172a0170a000ac01684,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c006700004000025016aa008ac016840000700006008ac00001008ac016aa008500168400007000060002500025002500008c0002500006,
  0xa500168400007000060007400855000060000100006008ac00855016aa008500172a0008c0168400007000060008c00001000060008c000060008c00006000000148c0008c000000148c0048c0108c,
  0x250088c0000100895008550172a0088c0002001c8c0088c00a5000a6a0a60800006000600004000025008ac000010000600006008ac000400168400172000520000700006000530000600250008ac,
  0x14ac004ac010ac000ac0067000025000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0168400007000060088c0002001c8c0088c00850,
  0x170a016aa0168a00007000060000100006010ac000b5000ac008550000600140010ac000b5000ac008550172a00000014ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x6008ac000010085000001000060000100001002500008c000000048c0108c0008c000000148c0048c0108c0008c00470000060007100006000710000600071000060004000060008540174a0172a,
  0x855000060000100006008ac00855016aa008500172a0008c00001000060008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700004000001008ac00001,
  0x148c0048c0108c0008c006700146a00006000600004000001008ac0002001cac008ac000400000100006000010000600250008ac00a50008540174a0172a0170a016aa0168a000070000600074,
  0x60000100001002500008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550172a000060008c000010008c0172a000000048c0108c0008c000000148c0048c0108c0008c,
  0x8c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c004700146a00006000600004000001008ac0002001cac008ac000010085000001,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700146a00006000600006000074008550172a000060008c000000148c0008c000000048c0108c0008c000000148c0048c0108c,
  0x6000060000600006000074008550172a000060008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0048c,
  0x16840000700006008cc0000600850000320000600030002300168400007000060008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c006300172a0124a000060006000060,
  0x25008cc0002000ccc018cc008cc00040008540174a0172a0170a0168a00a0a000520000700006000530000600250008cc00a50008d40085500006008cc0168400a0a001520000700006008cc00006,
  0x40008540174a0170a016aa0168a0124a000520000700006000530000600250008cc00a50008d400855016aa00006008cc0000100006008d5008cc0000600025008cc016aa00850000320000600040,
  0x6008cc00140008cc00006000400005300006000530000600a50016a40168a00a8b000520000700006000530000600250008cc016aa0085000032000060004000025008cc0002000ccc018cc008cc,
  0x530000600a50002500002000040016840000700006008cc0002000ccc018cc008cc00040008540174a0172a0170a016aa0168a000520000700006000530000600250008cc00a50008d400855016aa,
  0x7000060004000020008d400855000720003200006008d4008550174a000720003200006008d4008550174a00032000060003000006008cc000520000600053000060005300006008500005300006,
  0x8b4008550174a000720003200006008b4008550174a00032000060003000006008ac0168400a0a0000700006008ac016840000700006008ac0000600850008540174a0172a0170a016aa0168a00a0a,
  0x520000700006000530000600250008ac00a50008b400855016aa008ac016840124a0000700006008ac00854008b5008ac00855016aa0085000025001560004000020008b400855000720003200006,
  0x70000600053000060005300006002500088c00a5001684146490000700006001560144a00006000200004000025008ac0002000cac018ac008ac00040008540174a0172a0170a016aa0168a0124a,
  0x52000070000600053000060005300006002500088c016aa0085000894000750a609008950172a0088c0002000c8c0188c0088c00025016aa00006008ac00052008540174a0172a0170a016aa0168a,
  0x8550172a00001000ac008550170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c00040016a40168a00a8b,
  0x25000520000600250000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa0168a0144a000070000600000014ac000ac00894,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700104a1042800006000400006000000014ac000ac00025000ac00040000250005200006000250005200006,
  0x8ac0002000cac018ac008ac00025008ac016aa00850008540174a0172a0170a016aa0168a0144a0000700006000250002500025002500144a000060008c000000148c0008c000000048c0108c0008c,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000250172a0124a000060008c0004000001000060000600855016aa00006,
  0x7400855000060002000cac018ac008ac0000100006008ac00855016aa008500172a0008c016840124a00007000060008c000250144a000060008c0172a000000148c0008c000000048c0108c0008c,
  0x8ac000060002000cac018ac008ac00040008540174a0172a0170a016aa0168a001720000700006000250005200006000250000600250008ac00a50008540174a0172a0170a016aa0168a0000700006,
  0x174a001720005200006000530000600a50016a40168a00a8b0144a00052000070000600053000060005300006002500088c016aa008500172a0144a0124a00006000600004000025008ac0000600025,
  0x4cc010cc000cc00000014cc004cc010cc000cc0047000052000060005300006002500088c00a500089400855016aa000060088c0002000c8c0188c0088c000400002000cac018ac008ac0089500855,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x16aa0168a0144a000520000700006000600002500006000cc00000014cc000cc00000014cc000cc016840144a0000700006000cc0000600000004cc010cc000cc00000014cc004cc010cc000cc00000,
  0x16aa000060088c0002000c8c0188c0088c0107400855016aa008500172a0144a0124a0104a104280000600040000400002000c8c0188c0088c0002000c8c0188c0088c00040008540174a0172a0170a,
  0xc8c0188c0088c008500000600051000060004000040000400002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0144a000520000700006000250005200006002500088c00a5000854,
  0x25008550104a104280000600051017440172a0170a016aa0168a0144b0000700006001560000600051016aa0088c017440172a0170a016aa0168a00007000060088c0002000c8c0188c0088c00020,
  0x172a00001000ac008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700144a0000600894008550172a0124a00006,
  0x520000600250000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470008540172a0170a016aa0168a0144a000070000600000014ac000ac0089400855,
  0x60006000000014ac000ac00025000ac0004000001008cc00052000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a5000025000520000600025000520000600025,
  0xac000010000600006008550144a00006000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700104a10428,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670017440172a0170a016aa0168a0000700006008550172a0124a00006,
  0x144a0124a0000600060008540174a0172a0170a016aa0168a00007000060000100006010ac000b5000ac00855000060014000006010ac000b5000ac008550172a00000014ac000ac00000004ac010ac,
  0x17240170a016aa0168a0000700006000530000600053000060004500006002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500004000894008550172a,
  0xac000250104a1042800006000ac000250172a0124a00006000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac004700088c00040,
  0x170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670017440172a0170a016aa0168a0000700006,
  0x8500172a0144a0124a0104a10428000060004000060000250172a0170a000ac017440172a0170a016aa0168a0000700006000ac000010104a1042800006000ac0172a000250172a0124a00006000ac,
  0x4700104a1042800006000510000600051000060004000040000400002000c8c0188c0088c0002000c8c0188c0088c00a5000854016aa000060088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x8540174a0172a0170a016aa0168a0144a0000700006000250002500025002500144a000060008c000000148c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c00670000250172a0124a000060008c0004000001000060000600855016aa00006008ac00025008ac016aa0002000cac018ac008ac00850,
  0x2000cac018ac008ac008500172a0008c017440172a0170a016aa0168a0124a00007000060008c000250144a000060008c0172a000000148c0008c000000148c0048c0108c0008c000000048c0108c,
  0x16aa0168a0017200007000060005300006000250000600250008ac0002000cac018ac008ac00a50008540174a0172a0170a016aa0168a00007000060007400855000060000100006008ac00855016aa,
  0x52000070000600053000060005300006002500088c016aa0002000c8c0188c0088c008500172a0144a0124a00006000600004000025008ac0000600025008ac0000600040008540174a0172a0170a,
  0x170a016aa0168a0144a00052000070000600053000060005300006002500088c0002000c8c0188c0088c00a500089400855016aa000060088c000400005300006000530000600a50016a40168a0144a,
  0x854016aa000060088c0002000c8c0188c0088c0107400855016aa0002000c8c0188c0088c008500172a0144a0124a0104a104280000600040000400002000c8c0188c0088c00040008540174a0172a,
  0x40000400004000040000400002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0144a0005200007000060005300006000250005200006002500088c0002000c8c0188c0088c00a50,
  0x8c0170a000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00670017440172a0170a016aa0168a144290000700006001560142a0000600040,
  0xa500008c000000048c0108c0008c000000048c0108c0008c000000048c0108c0008c0047000074008550172a0170a0008c017440172a0170a016aa0168a00007000060008c00094000750a60900095,
  0x2000cac018ac008ac008500002000cac018ac008ac0000100006000750a609008b50172a008ac00094000750a609000950170a008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac,
  0x2000cac018ac008ac00a500008c00040000400002500006000250000600025000060002500006000250000600250016aa008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac016aa,
  0xcac018ac008ac0002000cac018ac008ac00025008ac016aa0002000cac018ac008ac008500002000cac018ac008ac0000100006000750a609008b50170a008ac0002000cac018ac008ac00025008ac,
  0x290016840080a0015200007000060000100006008550000600001000060085500006000250002500025000900005200006002500000600051000060005100006000510000600051016aa008ac00020,
  0xec00000014ec004ec010ec000ec006900000100006000ec008550000600025000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049000001000060085500006000250002500025,
  0x6008ec008550000600a900002500cec000010000600cec008ec00025008ec00890016840015200007000060000100006000ec00855000060000100006000ec008550000600000014ec004ec010ec,
  0x25000060002500090000060025000006008540172a0170a0124a0104a0000600001008550170a0104a0000600040000800010000006008ec0085500006000800000600cec008ec008550000600001,
  0x172a0124a0005200006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0049000025000250002500025002900168400a0a0080a0000700006000250002500025,
  0xcec008ec016840000700006008ec008900168400a0a00007000060000100006000ec008550170a00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006900010000855,
  0x6000800008000cec000060000100006008ec00006000800000600cec008ec00006000800000600cec008ec000060000100006008ec0000600a900002500cec000010000600cec008ec0000100006,
  0x170a016aa0080a000070000600025000060002500006000250000600025000060009000006002500000600040000400000100006008550172a0124a0005200006008540172a0170a0124a0104a00052,
  0x100006000ec008550170a0000100006004ec000ec00000014ec004ec000ec0069000100008550172a0124a0005200006000ec0000100006004ec000ec00000014ec004ec000ec00490008540172a,
  0x100006008ec00006000800000600cec008ec000060002500006008ec0000600a90000060008000cec000800000600cec008ec00025008ec00890017440172a0170a016aa0168a0080a0000700006,
  0x600004000040008540172a0170a0124a0104a00006000400000100006008550172a0124a0005200006008540172a0170a0124a0104a0005200006000800008000cec00006
]
private def s2 : State := State.mk 4 10020635806513248624357830363938453733069050 12278750506818875659452543556625785791622917 4471981037234616742899 12635148 44193889718 50312207798 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w2 : List Nat := [
  0x168a0a6090000700006000b600032000060003000230017440172a0170a016aa0168a00007000060008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0063000006,
  0x25008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470016a4,
  0x8ec001530000700006008ec0000600025008ec0002000cec018ec008ec016a40168a0000700006008ec0002000cec018ec008ec0085000025008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x10c00006006900015300007000060010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c0049000025000250002500025000250000600290000060005100006,
  0x90c000250090c0000100e6a0e6080000600d0c0090c0168400007000060090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c,
  0x8000d0c0000600001000060090c00006000800000600d0c0090c00006016840146a00e6a0e60800007000060090c0000600a900008000080000800008000080000800000600090001530000700006,
  0x25000060002500025000250002500090000060007100006008f4008550124a1242800006000510000600051000060005100006000800007300007000060090c00006000800000600d0c0090c00006,
  0x8550172a008f4008550170a000000150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c00490,
  0x80a0000700006002b000006000400008000052000060008000052000060008000006002500015300007000060090c000250090c0002000d0c0190c0090c016840144a00007000060090c00890008f4,
  0x10c000000050c0110c0010c004b0017040168a0144a0122a0000700006017040168a0144a0102a0000700006017040168a0144a0000700006017040168a0144a00c0a0000700006017040168a0144a,
  0x190c008b0008f4008550172a008f4008550170a000000150c0050c0110c0010c000000050c0110c0010c006b0000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c,
  0x8550124a124280000600040008f4008550124a12428000060006000060000600000100e6a0e60800006000a0016a40168a00a0a0015200007000060190c000250190c0002000d0c0190c0002000d0c,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc00670017440172a0170a016aa0168a001520000700006000cc00040000400004000040008f4008550124a12428000060004000040008f4,
  0x18ec008ec00a50008f40085500006008ec008f4008ec008550000600025008ec0002000cec018ec008ec016a4010ab0168a0000700006008ec0002000cec018ec008ec00850000cc0170a00000004cc,
  0x3200006000600146414469001520000700006008550172a0170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00025008ec0002000cec,
  0xcec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470017440172a0170a016aa0168a0146b00152000070000600156,
  0x8ec0002000cec018ec008ec00025008ec016aa0002000cec018ec008ec0085000025008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00020,
  0x60010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c004900002500025000250002500025002900000600051016aa008ec001530000700006008ec00025,
  0x100e6a0e6080000600d0c0090c000250090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00006006900015300007,
  0xd0c0000600001000060090c00006000800000600d0c0090c000060000100e6a0e608000060090c0000600a9000080000800008000080000800008000006000900015300007000060090c000250090c,
  0x60002500025000250002500090000060007100006008f4008550124a1242800006000510000600051000060005100006000800007300007000060090c00006000800000600d0c0090c0000600080,
  0x172a008f4008550170a000000150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c0049000025,
  0x2b000025000250002500025000b000006000400008000052000060008000052000060008000006002500015300007000060090c000250090c0002000d0c0190c0090c000250090c00890008f400855,
  0xab0000250190c0002000d0c0190c0002000d0c0190c008b0000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004b00002500025000250002500025,
  0x8f4008550124a12428000060006000060000600000100e6a0e60800006000a00002000d0c0190c000060002000d0c0190c00006000250190c000060002000d0c0190c000060002000d0c0190c00006,
  0xcc00000004cc010cc000cc00670017440172a0170a016aa0168a001520000700006000cc00040000400004000040008f4008550124a12428000060004000040008f4008550124a124280000600040,
  0x855016aa008ec001530000700006008ec00025008ec0002000cec018ec008ec0085412429008ec00855016aa0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc,
  0x32000060006000074008550172a0170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f4,
  0x8ec00025008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470,
  0x6008ec00140008ec0000600025008ec0002000cec018ec008ec00045008ec016aa0002000cec018ec008ec0085001704016aa0168a0000700006008ec0002000cec018ec008ec0002000cec018ec,
  0x152c0052c0112c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c0049000025000250002500025002900005200006002500000600051000060005100006000510000600051016aa,
  0x890001400012c00006008f4008550172a01684001120000700006000000152c0052c0112c0012c000000152c0052c0112c0012c0000600690016840102a0015200007000060012c000250012c00000,
  0x92c00006000800000600d2c0092c0000600001000060092c0000600a9000080000800008000080000800008000006000900015300007000060092c000250092c000010000600d2c0092c000250092c,
  0x12c000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c00490008f40085500006000250002500025002900005200006000800008000d2c000060000100006,
  0x92c000250092c00890001400012c00006008f40085500006008f40085500006000000152c0052c0112c0012c000000152c0052c0112c0012c0000600690016840122a0015200007000060012c00025,
  0x4000080008f40085500006008f40085500006008f40085500006008f4008550000600a9000080000800008000080000800008000006000900015300007000060092c000250092c000010000600d2c,
  0x6700085405c2c0172a0170a016aa0168a0144a00172000070000600025000060002500006000250000600025000060002500006000700005200006002500144a00006008f4008550124a1242800006,
  0x25000520000600060008540172a0170a016aa0168a0144a0000700006000000152c0012c00006008f4008550172a00006000000152c0052c0112c0012c00006000000152c0052c0112c0012c00006,
  0x50c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004900002500025000250002500025002900144a00006008f4008550124a1242800006000510000600040000250005200006,
  0xd0c0090c000250090c00890000000150c0010c008f4008550172a008f4008550170a000000050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c000250010c000000150c,
  0x60008000d0c0000600001000060090c00006000800000600d0c0090c0000600001000060090c0000600a900008000080000800008000080000800000600090001400090c000250090c0000100006,
  0x25000250002500025002900144a00006008f4008550124a12428000060005100006000510000600040008f4008550144a0124a12428000060008000140000060090c00006000800000600d0c0090c,
  0x150c0050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0049000025,
  0x90c0000600a900008000080000800008000080000800000600090001400090c000250090c000010000600d0c0090c000250090c00890000000150c0010c008f4008550172a008f4008550170a00000,
  0x600040008f4008550144a0124a12428000060008000140000060090c00006000800000600d0c0090c000060008000d0c0000600001000060090c00006000800000600d0c0090c000060000100006,
  0x150c0050c0010c0049000025000250002500025000250009000006000710144a00006008f4008550124a12428000060005100006000510000600051000060004000040008f4008550144a0124a12428,
  0x90c000250090c00890000000150c0010c008f4008550172a008f4008550170a000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c00000,
  0x50c0110c0010c004b000025000250002500025002b000025000250002500025000b00000600040000800005200006000800005200006000800000600250001400090c000250090c0002000d0c0190c,
  0xd0c0190c000060002000d0c0190c000060002000d0c0190c0000600ab0001400190c0002000d0c0190c0002000d0c0190c008b0000000150c0010c000250010c000000150c0050c0110c0010c00000,
  0x60004000040008f4008550144a0124a124280000600040008f4008550144a0124a12428000060006000060000600000100e6a0e60800006000a0001400190c000060002000d0c0190c0000600020,
  0xcec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00670008540172a0170a016aa0168a0000700006000cc00040000400004000040008f4008550144a0124a12428,
  0x18ec00025008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50008f400855016aa00006008ec00140008ec0000600025008ec0002000cec018ec008ec00025008ec016aa00020,
  0x600030016a40168a0a6090000700006000b6000200006000074008550172a0170a00006000cc00140000cc000060004001704016aa0168a0000700006008ec0002000cec018ec008ec0002000cec,
  0x25008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000032,
  0x8ec001530000700006008ec0000600025008ec0002000cec018ec008ec016a40168a0000700006008ec0002000cec018ec008ec0085000025008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x6900015300007000060010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c00490000250000600025000250002500025000250000600090000060005100006,
  0x90c0000100e6a0e6080000600d0c0090c0168400007000060090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00006,
  0xd0c0000600001000060090c00006000800000600d0c0090c00006016840146a00e6a0e60800007000060090c0000600a90000800008000080000800008000006002900015300007000060090c00025,
  0x250002500025000250000600090000060007100006008f4008550124a1242800006000510000600051000060005100006000800007300007000060090c00006000800000600d0c0090c0000600080,
  0x8550170a000000150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c00490000250000600025,
  0xb000006000400008000052000060008000052000060008000006002500015300007000060090c000250090c0002000d0c0190c0090c016840144a00007000060090c00890008f4008550172a008f4,
  0x144a0000700006017040168a0144a0122a0000700006017040168a0144a0102a0000700006017040168a0144a0000700006017040168a0144a00c0a0000700006017040168a0144a0080a0000700006,
  0x150c0050c0110c0010c000000050c0110c0010c006b0000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004b0017040168a,
  0x12428000060006000060000600000100e6a0e60800006000a0016a40168a00a0a0015200007000060190c000250190c0002000d0c0190c0002000d0c0190c008b0008f4008550172a008f4008550170a,
  0x10cc000cc00670017440172a0170a016aa0168a001520000700006000cc00040000400004000040008f4008550124a12428000060004000040008f4008550124a124280000600040008f4008550124a,
  0x8ec008550000600025008ec0002000cec018ec008ec016a4010ab0168a0000700006008ec0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x8550172a0170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f40085500006008ec008f4,
  0x174a00072008540174a0172a0170a0168a00a0a00007000060174a00072008540174a0172a0170a016aa0080a00007000060174a0007200070000720003200006000600146414469001520000700006,
  0x70000720003200006000600085405c2c0174a0172a0170a0168a0000700006008540174a0172a016aa0168a0102a00007000060174a00072008540174a0172a0170a016aa0168a00c0a0000700006,
  0x102a000070000600072008540174a0172a0170a016aa0168a00c0a000070000600072008540174a0172a0170a0168a00a0a000070000600072008540174a0172a0170a016aa0080a000070000600072,
  0x4cc010cc000cc00470017440172a0170a016aa0168a0146b0015200007000060015600032000060003000020000600085405c2c0174a0172a0170a0168a0000700006008540174a0172a016aa0168a,
  0x8ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x25000250002500025000900000600051016aa008ec001530000700006008ec00025008ec0002000cec018ec008ec00025008ec016aa0002000cec018ec008ec0085000025008ec0002000cec018ec,
  0x50c0110c0010c000000150c0050c0110c0010c00006006900015300007000060010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c0010c00490000250000600025,
  0x8000080000800008000006002900015300007000060090c000250090c0000100e6a0e6080000600d0c0090c000250090c00890008f4008550172a008f4008550170a000000050c0110c0010c00000,
  0x6000800007300007000060090c00006000800000600d0c0090c000060008000d0c0000600001000060090c00006000800000600d0c0090c000060000100e6a0e608000060090c0000600a9000080,
  0x50c0010c000000150c0050c0010c000000150c0050c0010c004900002500006000250002500025000250002500090000060007100006008f4008550124a12428000060005100006000510000600051,
  0x90c000250090c0002000d0c0190c0090c000250090c00890008f4008550172a008f4008550170a000000150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c,
  0x110c0010c000000050c0110c0010c004b000025000250002500025002b00002500025000250002500025000b00000600040000800005200006000800005200006000800000600250001530000700006,
  0x6000250190c000060002000d0c0190c000060002000d0c0190c0000600ab0000250190c0002000d0c0190c0002000d0c0190c008b0000250010c000000150c0050c0110c0010c000000150c0050c,
  0x8550124a12428000060004000040008f4008550124a124280000600040008f4008550124a12428000060006000060000600000100e6a0e60800006000a00002000d0c0190c000060002000d0c0190c,
  0x18ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670017440172a0170a016aa0168a001520000700006000cc00040000400004000040008f4,
  0x2000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855016aa008ec001530000700006008ec00025008ec0002000cec018ec008ec0085412429008ec00855016aa0002000cec,
  0x8540174a0172a0170a00a0a0080a00007000060174a00072000700007200032000060006000074008550172a0170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec,
  0x8540174a0172a0168a0102a00a0a00007000060174a00072008540174a0172a0170a0168a00e0a00a0a00007000060174a00072008540174a0172a0170a0168a00c0a00a0a00007000060174a00072,
  0x172a0170a016aa0168a00c0a000070000600072008540174a0172a0170a016aa0080a00007000060007200070000720003200006000600085405c2c0174a0172a0170a016aa0168a00a0a0000700006,
  0x20000600085405c2c0174a0172a0170a016aa0168a0000700006008540174a0172a016aa0168a0102a000070000600072008540174a0172a0170a016aa0168a00e0a000070000600072008540174a,
  0x20
]
private def s3 : State := State.mk 4 10020638464969240194180131438586835007262970 12278750506818875659461988289591525082312453 4490427778009791411187 12635148 45401587126 49238728118 2658636989623389393251 292733975779082780 16334882840200831162114884963922618649604 83441912337585486388456585334620928 18253611603 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2), (1, 3, 0)]
private def w3 : List Nat := [
  0xcc017440172a0170a016aa0168a0000700006000cc0085412429000cc008550170a00000004cc010cc000cc00000004cc010cc000cc00670016a40168a0a6090000700006000b6000320000600230,
  0xcec018ec008ec00045008ec016a40168a0000700006008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470008540172a0170a,
  0x16840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c00052000060005300006000530000600a500000600051000060005100006000510000600051008ec00020,
  0x690016840122a0102a00a0a0000700006016840102a00a0a000070000600290016840142a0102a00a0a0000700006016840122a0102a00a0a00007000060000200006016840102a00a0a0000700006,
  0x2000d2c0192c0092c000250092c016840102a00007000060092c00890016840102a00a0a0015200007000060012c008f4008550172a0168400a0a001120000700006000000152c0052c0112c0012c,
  0x700006016840122a0102a00007000060000200006016840102a0000700006016840102a0080a0000700006000b000006000800002000d2c0192c000250092c016840102a00007000060092c00a90,
  0x8f4008550172a0168400a0a001120000700006000000152c0052c0112c0012c006b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0016840142a0102a,
  0x6008f4008550000600071000520000600060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c0002000d2c0192c008b0016840102a00a0a0015200007000060012c,
  0x152c0052c0112c0012c004b0016840108a0142a0122a0000700006016840108a0122a0000700006016840108a0122a0000700006016840108a0122a0000700006016840122a0080a0000700006000b0,
  0xd2c0192c008b0016840122a00a0a0015200007000060012c008f40085500006008f40085500006000000152c0052c0112c0012c006b0000650012c000650012c000000152c0052c0112c0012c00000,
  0x6016840142a00a0a00007000060009000006000710144a00006008f4008550124a12428000060004000060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c00020,
  0x16840142a00a0a000070000600290016840142a00a0a0000700006016840142a0122a00a0a0000700006016840142a0102a00a0a0000700006016840142a00a0a0000700006016840142a00a0a00007,
  0x150c0010c008f4008550172a008f4008550170a000000150c0050c0110c0010c00690016840142a0122a00a0a0000700006016840142a0102a00a0a0000700006016840142a00a0a0000700006,
  0xd0c0190c0090c0002000d0c0190c00001000060090c000250090c016840142a00007000060090c00a900002000d0c0190c0090c00001000060090c000250090c016840142a00007000060090c00890,
  0x6016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a0000700006016840142a0080a0000700006000b000006000800002000d0c0190c0090c00020,
  0x8f4008550170a000000150c0050c0110c0010c006b0000000150c0010c000650010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c004b0016840142a00007,
  0x8550144a0124a12428000060006000060000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000250190c000250190c0002000d0c0190c008b0000000150c0010c008f4008550172a,
  0x60027000052000060025000053000060005300006016840142a0122a0102a00007000060090c000520000600a500144a00006008f4008550124a12428000060005100006000510000600040008f4,
  0x114c0014c000000154c0054c0114c0014c000000054c0114c0014c00490000250002500290000250000600025016840142a00a0a0080a00112000070000600025000250002500006000900000600065,
  0x94c000250094c00001000060094c00890000000154c0014c008f4008550172a016840142a00a0a001120000700006000000054c0114c0014c00690000000154c0014c000250014c000000154c0054c,
  0x600065000060011100052000060006001704016aa0168a0142a0102a00a0a0000700006000650000600080000730000600073000060007300006000730000600a900006000d4c0094c0000100006,
  0x600071000060027000006000710144a00006008f4008550124a1242800006000510000600051000060005100006000400004000040008f4008550144a0124a12428000060004000100008f400855,
  0x112c0012c006b0016840142a0000700006016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00c0a0000700006016840142a0080a0000700006000b0,
  0xd2c0192c000250192c000250192c0002000d2c0192c00ab00002000d2c0192c000250192c000250192c0002000d2c0192c008b0000000152c0012c008f4008550172a008f4008550170a000000052c,
  0x400002000d2c0192c0092c00052000060005300006000530000600a50000650005200006000650005200006002500000600060000600007300006000a00002000d2c0192c0002000d2c0192c00020,
  0x700006017040168a0142a0102a0000700006017040168a0142a0000700006017040168a0142a0080a0000700006000b00000600060008540174a0172a0170a016aa0168a0142a00a0a0000700006,
  0x8f4008550170a000000050c0110c0010c006b0000000150c0010c000650010c000000150c0050c0110c0010c000000050c0110c0010c004b0017040168a0142a0000700006017040168a0142a0122a,
  0x4000040008f4008550144a0124a124280000600060000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c008f4008550172a,
  0x18ec008ec00045008ec00040000730000700006000530000600045000060005300006000530000600250008ec0002000cec018ec008ec00a500004000040008f4008550144a0124a124280000600040,
  0x600051008ec0002000cec018ec008ec00045008ec016a4014ab0168a0000700006008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002000cec,
  0x8f4008550104a104280005200006000510000600051000060005100006002500002000d0c0190c0090c000060002000d0c0190c0090c00006000250090c000060168400007000060090c0000600a50,
  0x6016840102a00a0a0000700006000900000600071000520000600051000060005100006000510000600040008540124a0104a12428104280005200006008540124a0104a12428104280005200006,
  0x112c0012c00690016840122a0102a00a0a0000700006016840102a00a0a0000700006002900000200006016840122a0102a00a0a0000700006016840102a00a0a0000700006016840102a00a0a00007,
  0x16840102a00007000060092c00a900002000d2c0192c000250092c016840102a00007000060092c00890016840102a00a0a001520000700006008f4008550172a008f40085500006000000152c0052c,
  0x112c0012c004b00000200006016840122a0102a0000700006016840102a0000700006016840102a0000700006016840102a0080a0000700006000b000006000800002000d2c0192c0092c000250092c,
  0x192c008b0016840102a00a0a001520000700006008f4008550172a008f40085500006000000152c0052c0112c0012c006b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c,
  0x60004000040008f4008550124a12428000520000600040008f4008550124a12428000520000600060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c0002000d2c,
  0x12428104280005200006008f4008550104a104280005200006000510000600051000060005100006002500002000d0c0190c0090c00006000530000600053000060002000d0c0190c0090c0000600a50,
  0x250008ec0002000cec018ec008ec00a5000040008540124a0104a12428104280000600040008f4008550124a124280005200006008540124a0104a1242810428000520000600040008540124a0104a,
  0x4cc010cc000cc00000004cc010cc000cc00670000320000600060000400002000cec018ec008ec0002000cec018ec008ec00045008ec00040000730000700006000530000600053000060005300006,
  0x45008ec0002000cec018ec008ec00a50008f400855016aa008ec0002000cec018ec008ec00025008ec00025008ec0085412429008ec00855016aa0002000cec018ec008ec00850000cc0170a00000,
  0x10cc000cc0047000074008550172a0170a000cc017440172a0170a016aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002000cec018ec00025008ec00025008ec,
  0x8ec0002000cec018ec008ec00045008ec00045008ec00045008ec016aa0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x6016840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c00052000060005300006000530000600a500000600051000060005100006000510000600051016aa,
  0x700006016840102a0000700006016840102a00a0a000070000600290016840142a0102a0000700006016840122a0102a00007000060000200006016840102a0000700006016840102a00c0a00007,
  0xd2c0192c0092c000250092c000250092c000650092c00890016840102a0015200007000060012c008f4008550172a01684001120000700006000000152c0052c0112c0012c00690016840122a0102a,
  0x152c0052c0112c0012c004b00006500065002b000065000650168400a0a0011200007000060006500065000b000006000800002000d2c0192c000250092c000250092c000650092c00a9000020,
  0x6000a00002000d2c0192c00006000250192c000060002000d2c0192c0000600ab00002000d2c0192c000250192c0002000d2c0192c008b0000650012c000650012c000000152c0052c0112c0012c,
  0x12c004b0008f4008550000600065002b000065008f40085500006008f400855000060006500065000b000006008f400855000060007100052000060006000060000600000100e6a00c6a0e6080c608,
  0x8f40085500006008f40085500006008f4008550000600ab00002000d2c0192c000250192c0002000d2c0192c008b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c,
  0x6016840142a00c0a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a1242800006000400006000060000600000100e6a00c6a0e6080c60800006000a0,
  0x16840142a0102a0000700006016840142a0000700006016840142a00a0a000070000600290016840142a0000700006016840142a0122a0000700006016840142a0102a0000700006016840142a00007,
  0x2000d0c0190c0090c00001000060090c000250090c000650090c00890000000150c0010c008f4008550172a008f4008550170a000000150c0050c0110c0010c00690016840142a0122a0000700006,
  0x650006500065002b0000650000600065000650006500065000b000006000800002000d0c0190c0090c0002000d0c0190c0090c0002000d0c0190c00001000060090c000250090c000650090c00a90,
  0x190c000060002000d0c0190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c000650010c000000150c0050c0110c0010c000000150c0050c0110c0010c004b0,
  0x144a00006008f4008550124a124280000600051000060006000060000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000060002000d0c0190c000060002000d0c0190c0000600025,
  0x2500025000450000600290000250000600025016840142a00c0a0080a001120000700006000250002500006000250009000052000060025000053000060005300006000250090c000520000600a50,
  0x16840142a00c0a001120000700006000000052c0112c0012c00690000000152c0012c000250012c000000152c0052c0112c0012c000000052c0112c0012c000000152c0052c0112c0012c0049000025,
  0x60008000d2c0000600001000060092c0000600001000060092c0000600a90000010000600d2c0092c000250092c00001000060092c00006000250092c00890000000152c0012c008f4008550172a,
  0x52c0112c0012c00490008f4008550000600025000250004500006002900002500006008f40085500006008f400855000060002500025000060002500090000520000600080000800000600d2c0092c,
  0x92c00890000000152c0012c008f40085500006008f40085500006000000052c0112c0012c00690000000152c0012c000250012c000000152c0052c0112c0012c000000052c0112c0012c000000152c,
  0x8f4008550144a0124a12428000060004000080008f40085500006008f40085500006008f40085500006008f4008550000600a90000010000600d2c0092c000250092c00001000060092c0000600025,
  0x102a0000700006016840142a0000700006016840142a00c0a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a12428000060005100006000510000600040,
  0x690016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00a0a000070000600290016840142a0000700006016840142a0122a0000700006016840142a,
  0x250090c000250090c000450090c00a900002000d0c0190c0090c000250090c000250090c000450090c00890000000150c0010c008f4008550172a008f4008550170a000000150c0050c0110c0010c,
  0x50c0110c000000050c0110c005500006500006000650000600065000060006500006000650000600065000060015000006000800002000d0c0190c0090c0002000d0c0190c0090c0002000d0c0190c,
  0x60090c0002001d0c0090c001400000600d0c0090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000650110c000000050c0110c000000050c0110c00000,
  0xc60800006001400006000d0c0090c00006001400000600d0c00006000600090c00006000600090c000060002001d0c0090c00006001400000600d0c0090c0000600b500000600001000060090c00001,
  0x8550124a12428000060005100006000510000600051000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a12428000060006000060000600000100e6a00c6a0e608,
  0x6016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a000070000600090000060011100006000710144a00006008f4,
  0x150c0050c0010c00690016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00a0a0000700006016840108a0142a00052000070000600290016840108a0142a00007,
  0x2001d0c00d0c0190c0090c000520000600a500005300006000800005200006002500002000d0c0190c0090c000250090c000250090c000450090c00890000000150c0010c008f4008550172a00000,
  0x52c0112c005500002500006008f4008550000600025000060002500006000250000600025000060015000006000650000600270000060004000053000060002000d0c0190c0090c000920005200006,
  0x60092c0002001d2c00d2c0092c00950008f4008550172a008f40085500006000000052c0112c000000052c0112c00750000250112c000000052c0112c000000052c0112c000000052c0112c00000,
  0x172a0170a016aa010aa0168a0142a00172000070000600065000060014000073000060007300006000730000600073000060007300006000730000600b5000006000250092c00001000060092c00073,
  0x10c000000150c0050c0110c0010c000000050c0110c0010c004b0000650006500065002b0000650000600065000650006500065000b000006001000010000006008f4008550000600060008540174a,
  0xd0c0190c000060002000d0c0190c000060002000d0c0190c00006000250190c000060002000d0c0190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c00065,
  0x8f4008550144a0124a12428000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a12428000060006000060000600000100e6a00c6a0e6080c60800006000a000020,
  0x8ec00045008ec00045008ec00040008540174a0172a0170a016aa0168a0000700006000530000600045000060005300006000530000600250008ec0002000cec018ec008ec00a50000400004000040,
  0x51016aa008ec0002000cec018ec008ec00045008ec00045008ec00045008ec016aa0002000cec018ec008ec00850000cc000400002000cec018ec008ec0002000cec018ec008ec0002000cec018ec,
  0x6008f4008550104a10428000520000600051000060005100006002500002000d0c0190c0090c000060002000d0c0190c0090c00006000250090c00006000250090c0000600a50000060005100006,
  0x102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006000900000600071000520000600051000060005100006008540124a0104a124281042800052,
  0x8f40085500006000000152c0052c0112c0012c00690016840122a0102a0000700006016840102a0000700006016840102a00a0a0000700006002900000200006016840122a0102a000070000601684,
  0xb000006000800002000d2c0192c0092c000250092c000250092c000650092c00a900002000d2c0192c000250092c000250092c000650092c00890016840102a001520000700006008f4008550172a,
  0x192c008b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b00006500065002b0016840102a00a0a00152000070000600065008f400855000060006500065,
  0x1242800052000060006000060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c00006000250192c000060002000d2c0192c0000600ab00002000d2c0192c000250192c0002000d2c,
  0x520000600051000060005100006002500002000d0c0190c0090c0000600053000060005300006000450090c0000600a50000060004000040008f4008550124a124280005200006008f4008550124a,
  0x40008540124a0104a12428104280000600040008f4008550124a124280005200006008540124a0104a12428104280005200006008540124a0104a12428104280005200006008f4008550104a10428,
  0x6008f4008550104a104280005200006000510000600051000060005100006002500002000d0c0190c0090c000060005300006000530000600053000060002000d0c0190c0090c0000600a5000006,
  0x104a12428104280000600040008f4008550124a124280005200006008540124a0104a1242810428000520000600040008540124a0104a12428104280005200006008540124a0104a124281042800052,
  0xcec018ec008ec00045008ec00045008ec00040017440172a0170a016aa0168a000070000600053000060005300006000530000600250008ec0002000cec018ec008ec00a500004000040008540124a,
  0x2000060000400002000cec018ec008ec00020
]
private def s4 : State := State.mk 4 10020635805864211517031532177406402399129850 12278750506818875659461988289591525082312453 4471981033936081859571 12635148 44176850358 50312469942 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w4 : List Nat := [
  0x6000b60003200006002300001800030000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630017440172a0170a016aa0168a144290000700006001560142a00006,
  0xcc00470008540172a0170a000cc017440172a0170a016aa0168a0000700006000cc0085412429000cc008550170a00000004cc010cc000cc00000004cc010cc000cc00670016a40168a0a60900007,
  0x510000600051008ec0002000cec018ec008ec00045008ec016a40168a0000700006008ec0002000cec018ec008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc,
  0xa0a00007000060000200006016840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c00052000060005300006000530000600a500000600051000060005100006,
  0x152c0052c0112c0012c00690016840122a0102a00a0a0000700006016840102a00a0a0000700006016840102a00a0a000070000600290016840142a0102a00a0a0000700006016840122a0102a,
  0x102a00007000060092c00a900002000d2c0192c0092c000250092c016840102a00007000060092c00890016840102a00a0a0015200007000060012c008f4008550172a0168400a0a001120000700006,
  0x112c0012c000000152c0052c0112c0012c004b0016840122a0102a0000700006016840102a0000700006016840108b0102a0080a0000700006002b000006000800002000d2c0192c000250092c01684,
  0x2000d2c0192c008b0016840102a00a0a0015200007000060012c008f4008550172a0168400a0a001120000700006000000152c0052c0112c0012c006b0000650012c000650012c000000152c0052c,
  0x16840108a0122a0000700006016840122a0080a0000700006002b000006008f4008550000600071000520000600060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c,
  0x8f40085500006008f40085500006000000152c0052c0112c0012c006b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0016840108a0122a0000700006,
  0x6008f4008550124a12428000060004000060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c0002000d2c0192c008b0016840122a00a0a0015200007000060012c,
  0x290016840142a00a0a0000700006016840142a0122a00a0a0000700006016840142a0102a00a0a0000700006016840142a00a0a0000700006016840142a00a0a00007000060009000006000710144a,
  0x150c0050c0110c0010c00690016840142a0122a00a0a0000700006016840142a0102a00a0a0000700006016840142a00a0a0000700006016840142a00a0a0000700006016840142a00a0a0000700006,
  0x90c016840142a00007000060090c00a900002000d0c0190c0090c00001000060090c000250090c016840142a00007000060090c00890000000150c0010c008f4008550172a008f4008550170a00000,
  0x6016840142a0000700006016840142a0000700006016840142a0080a0000700006002b000006000800002000d0c0190c0090c0002000d0c0190c0090c0002000d0c0190c00001000060090c00025,
  0x110c0010c006b0000000150c0010c000650010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c004b0016840142a0122a0000700006016840142a0102a00007,
  0x60000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000250190c000250190c0002000d0c0190c008b0000000150c0010c008f4008550172a008f4008550170a000000150c0050c,
  0x142a0102a00a0a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a12428000060005100006000510000600040008f4008550144a0124a124280000600060,
  0xa0a0000700006016840142a0102a00a0a0000700006016840142a00a0a0000700006016840142a00a0a000070000600290016840142a00a0a0000700006016840142a0122a00a0a000070000601684,
  0x60090c00a900002000d0c0190c0090c000250090c016840142a00007000060090c00890000000150c0010c008f4008550172a008f4008550170a000000050c0110c0010c00690016840142a0122a,
  0x50c0110c00550000650000600065000060006500006000650000600073000060015000006000800002000d0c0190c0090c0002000d0c0190c0090c0002000d0c0190c000250090c000b300007,
  0x1000060090c0002001d0c0090c001400000600d0c0090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000650110c000000050c0110c000000050c0110c,
  0x600060000600000100e6a00c6a0e6080c60800006001400006000d0c0090c00006001400000600d0c00006000600090c000060002001d0c0090c00006001400000600d0c0090c0000600b5000006,
  0x6016840142a0080a0000700006002b0000060007100006000710144a00006008f4008550124a1242800006000510000600051000060005100006000400004000040008f4008550144a0124a12428,
  0x190c0002000d0c0190c008b0000000150c0010c008f4008550172a008f4008550170a000000050c0110c0010c006b0016840142a0122a0000700006016840142a0102a0000700006016840142a00007,
  0x7000060007300006000730000600073000060007000c6a0c60800006000a00002000d0c0190c0002000d0c0190c0002000d0c0190c000250190c0002000d0c0190c00ab00002000d0c0190c00025,
  0x700006017040168a0142a0102a0000700006017040168a0142a0000700006017040168a0142a0080a0000700006002b0000060006000060000600085405c2c0172a0170a016aa0168a0142a00a0a,
  0x150c0010c008f4008550172a008f4008550170a000000050c0110c0010c006b0000000150c0010c000650010c000000150c0050c0110c0010c000000050c0110c0010c004b0017040168a0142a0122a,
  0x144a0124a1242800006000400004000040008f4008550144a0124a124280000600060000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000250190c0002000d0c0190c008b000000,
  0xcec018ec008ec0002000cec018ec008ec00045008ec00040000730000700006000530000600045000060005300006000530000600250008ec0002000cec018ec008ec00a500004000040008f400855,
  0x600051000060005100006000510000600051008ec0002000cec018ec008ec00045008ec016a40168a0000700006008ec0002000cec018ec008ec00850000cc000400002000cec018ec008ec00020,
  0x6016840122a0102a00a0a0000700006016840102a00a0a0000700006016840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c0005200006000530000600a50,
  0x700006008f4008550172a008f40085500006000000152c0052c0112c0012c00690016840122a0102a00a0a0000700006016840102a00a0a0000700006016840102a00a0a00007000060029000002,
  0x700006002b000006000800002000d2c0192c0092c000250092c016840102a00007000060092c00a900002000d2c0192c000250092c016840102a00007000060092c00890016840102a00a0a00152,
  0x52c0112c0012c006b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0016840122a0102a0000700006016840102a0000700006016840148b0102a0080a,
  0x60000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c000250192c0002000d2c0192c008b0016840102a00a0a001520000700006008f4008550172a008f40085500006000000152c,
  0x60005100006002500002000d0c0190c0090c00006000530000600053000060168400007000060090c0000600a5000006008540124a0104a124281042800006008f4008550104a104280000600040,
  0x600a50000060004000040008f4008550124a124280005200006008540124a0104a12428104280005200006008540124a0104a12428104280005200006008f4008550104a10428000520000600051,
  0x124a0104a12428104280005200006008f4008550104a104280005200006000510000600051000060005100006002500002000d0c0190c0090c00006000530000600053000060002000d0c0190c0090c,
  0x530000600250008ec0002000cec018ec008ec00a5000040008540124a0104a12428104280000600040008f4008550124a124280005200006008540124a0104a124281042800052000060004000854,
  0x174a0172a0170a00a0a0080a0000700006000720007000072000320000600060000400002000cec018ec008ec0002000cec018ec008ec00045008ec0004000073000070000600053000060005300006,
  0xa0a0000700006008540172a0170a0168a0142a00a0a000070000600072008540174a0172a0168a0102a00a0a000070000600072008540174a0172a0170a0168a00c0a00a0a00007000060007200854,
  0x85412429008ec00855016aa0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc0067000032000060023000020000600085405c2c0172a0170a016aa0168a,
  0x18ec008ec0002000cec018ec008ec0002000cec018ec00025008ec00025008ec00045008ec0002000cec018ec008ec00a50008f400855016aa008ec0002000cec018ec008ec00025008ec00025008ec,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000074008550172a0170a000cc017440172a0170a016aa0168a0000700006000cc000400002000cec,
  0x6000530000600a500000600051000060005100006000510000600051016aa008ec0002000cec018ec008ec00045008ec00045008ec00045008ec016aa0002000cec018ec008ec00850000cc00000,
  0x102a0000700006016840122a0102a00007000060000200006016840102a0000700006016840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c000520000600053,
  0x1684001120000700006000000152c0052c0112c0012c00690016840122a0102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a000070000600290016840142a,
  0x6000800002000d2c0192c000250092c000250092c000650092c00a900002000d2c0192c0092c000250092c000250092c000650092c00890016840102a0015200007000060012c008f4008550172a,
  0x2000d2c0192c008b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0000650006500065002b000065000650168400a0a00112000070000600065000b0,
  0x855000060007100052000060006000060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c00006000250192c000060002000d2c0192c0000600ab00002000d2c0192c000250192c,
  0x650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0008f400855000060006500065002b000065008f40085500006008f4008550000600065000b000006008f4,
  0x1242800006000400006000060000600000100e6a00c6a0e6080c60800006000a0008f40085500006008f40085500006008f4008550000600ab00002000d2c0192c000250192c0002000d2c0192c008b0,
  0x290016840142a0000700006016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a,
  0x8550170a000000150c0050c0110c0010c00690016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00c0a0000700006016840142a00a0a0000700006,
  0x190c0090c0002000d0c0190c00001000060090c000250090c000650090c00a900002000d0c0190c0090c00001000060090c000250090c000650090c00890000000150c0010c008f4008550172a008f4,
  0x650010c000000150c0050c0110c0010c000000150c0050c0110c0010c004b000065000650006500065002b00006500006000650006500065000b000006000800002000d0c0190c0090c0002000d0c,
  0x2000d0c0190c000060002000d0c0190c000060002000d0c0190c00006000250190c000060002000d0c0190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c,
  0x6016840142a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a124280000600051000060006000060000600000100e6a00c6a0e6080c60800006000a0,
  0x142a0102a0000700006016840142a0000700006016840142a00c0a0000700006016840142a00a0a000070000600290016840142a0000700006016840142a0122a0000700006016840142a0102a00007,
  0xa900002000d0c0190c0090c000250090c000250090c000650090c00890000000150c0010c008f4008550172a008f4008550170a000000050c0110c0010c00690016840142a0122a000070000601684,
  0x10c004b000065000650006500065002b00006500006000650006500065000b000006000800002000d0c0190c0090c0002000d0c0190c0090c0002000d0c0190c000250090c000250090c000650090c,
  0x190c00006000250190c000060002000d0c0190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c000650010c000000050c0110c0010c000000150c0050c0110c,
  0x60005100006000510000600040008f4008550144a0124a12428000060006000060000600000100e6a00c6a0e6080c60800006000a00002000d0c0190c000060002000d0c0190c000060002000d0c,
  0x16840142a0000700006016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00a0a00007000060009000006000710144a00006008f4008550124a12428,
  0x170a000000150c0050c0110c0010c00690016840142a0122a0000700006016840142a0102a0000700006016840142a0000700006016840142a00c0a0000700006016840142a00a0a000070000600290,
  0xd0c0190c0090c0002000d0c0190c000250090c000250090c000450090c00a900002000d0c0190c0090c000250090c000250090c000450090c00890000000150c0010c008f4008550172a008f400855,
  0x50c0110c000000050c0110c000000050c0110c000000050c0110c005500006500006000650000600065000060006500006000650000600073000060015000006000800002000d0c0190c0090c00020,
  0xb500000600001000060090c00001000060090c0002001d0c0090c001400000600d0c0090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000650110c00000,
  0x60000600000100e6a00c6a0e6080c60800006001400006000d0c0090c00006001400000600d0c00006000600090c00006000600090c000060002001d0c0090c00006001400000600d0c0090c00006,
  0x11100006000710144a00006008f4008550124a12428000060005100006000510000600051000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a124280000600060,
  0x6016840108a0142a00052000070000600290016840108a0142a0000700006016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00a0a00007000060009000006,
  0x150c0010c008f4008550172a000000150c0050c0010c00690016840108a0142a0122a0000700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a00007,
  0xd0c0190c0090c0009200052000060002001d0c00d0c0190c0090c000520000600a500005300006000800005200006002500002000d0c0190c0090c000250090c000250090c000450090c0089000000,
  0x52c0112c000000052c0112c000000052c0112c000000052c0112c005500002500006008f400855000060002500006000250000600150000060006500006000700000600040000530000600020,
  0x730000600b5000006000250092c00001000060092c00073000060092c0002001d2c00d2c0092c00950008f4008550172a008f40085500006000000052c0112c000000052c0112c00750000250112c,
  0x10000006008f40085500006000600085405c2c0172a0170a016aa010aa0168a0142a001720000700006000650000600065000060014000073000060007300006000730000600073000060007300006,
  0x2000d0c0190c008b0000000150c0010c000650010c000000150c0050c0110c0010c000000050c0110c0010c004b000065000650006500065002b00006500006000650006500065000b00000600100,
  0x100e6a00c6a0e6080c60800006000a00002000d0c0190c000060002000d0c0190c000060002000d0c0190c00006000250190c000060002000d0c0190c0000600ab00002000d0c0190c000250190c,
  0x2000cec018ec008ec00a50000400004000040008f4008550144a0124a12428000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a1242800006000600006000060,
  0xcec018ec008ec0002000cec018ec008ec00045008ec00045008ec00040008540174a0172a0170a016aa0168a00007000060005300006000450000600053000060005300006000530000600250008ec,
  0x51000060005100006000510000600051016aa008ec0002000cec018ec008ec00045008ec00045008ec00045008ec016aa0002000cec018ec008ec00850000cc000400002000cec018ec008ec00020,
  0x102a0000700006016840102a0000700006016840102a0000700006016840102a00a0a00007000060009000006000710005200006002500002000d0c0190c0090c0005200006000530000600a5000006,
  0x85500006000000152c0052c0112c0012c00690016840122a0102a0000700006016840102a0000700006016840102a00c0a0000700006016840102a00a0a0000700006002900000200006016840122a,
  0x6000800002000d2c0192c0092c000250092c000250092c000650092c00a900002000d2c0192c000250092c000250092c000650092c00890016840102a001520000700006008f4008550172a008f4,
  0x8b0000650012c000650012c000000152c0052c0112c0012c000000152c0052c0112c0012c004b0000650006500065002b0016840102a00a0a00152000070000600065008f4008550000600065000b0,
  0x6000400006000060000600000100e6a00c6a0e6080c60800006000a00002000d2c0192c00006000250192c000060002000d2c0192c0000600ab00002000d2c0192c000250192c0002000d2c0192c,
  0x2500002000d0c0190c0090c0000600053000060005300006000450090c0000600a5000006008540124a0104a124281042800006008f4008550104a10428000060005100006008f4008550104a10428,
  0x600040008f4008550124a124280005200006008540124a0104a12428104280005200006008540124a0104a12428104280005200006008f4008550104a10428000520000600051000060005100006,
  0x6000510000600051000060005100006002500002000d0c0190c0090c000060005300006000530000600053000060002000d0c0190c0090c0000600a500000600040008540124a0104a1242810428,
  0x104a12428104280005200006008540124a0104a1242810428000520000600040008540124a0104a12428104280005200006008540124a0104a12428104280005200006008f4008550104a1042800052,
  0x530000600053000060005300006000530000600250008ec0002000cec018ec008ec00a500004000040008540124a0104a12428104280000600040008f4008550124a124280005200006008540124a,
  0x16aa0080a0000700006016aa000720007000072000320000600060000400002000cec018ec008ec0002000cec018ec008ec00045008ec00045008ec00040017440172a0170a016aa0168a0000700006,
  0x170a016aa0168a0142a0000700006016aa00072008540174a0172a016aa0168a0102a0000700006016aa00072008540174a0172a0170a0168a00a0a00007000060007200006008540174a0172a0170a,
  0x172a0170a016aa0168a00e0a000070000600072008540174a0172a0170a016aa0080a00007000060007200070000720003200006000600085405c2c0172a0170a0168a00a0a0000700006008540172a,
  0x2000020000600085405c2c0172a0170a016aa0168a0000700006008540172a0170a016aa0168a0142a000070000600072008540174a0172a016aa0168a0102a000070000600072008540174a
]
private def s5 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620766915023114642986675973 4471981033936081859571 12635148 44176850358 50312469942 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w5 : List Nat := [
  0x8550170a0188c0088c0172a0144a0124a0000601074008550172a0170a0144a0124a0104a000060002000c8c0188c0088c00a5000006000180005100c2a0c208000060003100a2a0a2080000600031,
  0x124a0104a0000601074008550172a0170a0144a0124a0104a000060002000c8c0188c0088c00850017440172a0170a016aa0168a00007000060188c0088c008550172a0170a0124a0104a0000601074,
  0x144a0124a0005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000006002500088c001400188c0088c008550172a0170a,
  0x4cc010cc000cc00000014cc004cc010cc000cc00670017440172a0152a0170a0150a016aa0168a0080a001520000700006008550172a0170a0124a0104a0005200006000cc0085400006008550172a,
  0x168a0124a0104a0080a00152000520000700006000cc00006008540172a0144a0124a0005200006000cc0170a00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x168a0144a001120000700006008550172a0144a0124a0005200006008540172a0170a0144a0124a0104a000520000600060008540174a0172a0170a016aa0080a0000700006017440172a0170a016aa,
  0x16aa0168a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c00630000060003100006000400004001074008550172a0170a0144a0124a0104a00006000400004001704016aa,
  0x18ec008ec00025008ec00025008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000032000060003000230017440172a0170a,
  0x60009000006000710000600051000060005100006008ec001530000700006008ec0000600025008ec00025008ec0002000cec018ec008ec0085000045008ec0002000cec018ec008ec0002000cec,
  0x102a00007000060168400007000060168400c0a00007000060168400a0a000070000600290016840000700006016840122a0000700006016840102a00007000060168400007000060168400a0a00007,
  0x60090c000250090c000250090c0002000d0c0190c0090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000150c0050c0110c0010c00690016840122a000070000601684,
  0x6000060000600002500e6a00c6a0e6080c60800006000800015300007000060090c0002000d0c0190c0090c0002000d0c0190c000250090c000250090c0002000d0c0190c0090c00a900015300007,
  0x16840144a0122a0000700006016840144a0102a0000700006016840144a0000700006016840144a00a0a000070000600090000060007100006008f4008550124a124280000600051000060005100006,
  0x110c0010c00690016840144a0122a0000700006016840144a0102a0000700006016840144a0000700006016840144a00c0a0000700006016840144a00a0a000070000600290016840144a0000700006,
  0x90c0002000d0c0190c0090c00a900015300007000060090c000250090c000250090c0002000d0c0190c0090c00890008f4008550172a008f4008550170a000000150c0050c0110c0010c000000050c,
  0x16aa0168a0144a000070000600073000060007300006000000150c0050c0110c0010c000060067000006000800015300007000060090c0002000d0c0190c0090c0002000d0c0190c000250090c00025,
  0x85405c2c0172a0170a016aa0168a0144a00172000070000600073000060007300006000730000600040000650005200006000650005200006000650005200006002500000600070008540172a0170a,
  0x40000400004000040008f4008550124a12428000060004000040008f4008550124a124280000600040008f4008550124a12428000060006000060000600000100e6a00c6a0e6080c6080000600060,
  0x8ec008550000600025008ec00025008ec0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00670017440172a0170a016aa0168a001520000700006000cc,
  0x6008550172a0170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec00025008ec0002000cec018ec008ec00a50008f40085500006008ec0000100006018ec008f5,
  0x2000cec018ec008ec0002000cec018ec008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc0047000032000060006001464144690015200007,
  0x6016840108a000070000600070000060011100006000510000600051000060005100006008ec00140008ec0000600045008ec0002000cec018ec008ec0085001704016aa0168a0000700006008ec,
  0x10000006008f4008550000600060010840000700006000730000600073000060007300006000000150c0050c0110c0010c000060067001084000070000600073000060007300006000730000600073,
  0x6016840144a0000700006016840144a00a0a00007000060009000006000710144a00006008f4008550124a12428000060005100006000510000600040008f4008550144a0124a124280000600100,
  0x110c0010c00690016840144a0122a0000700006016840144a0102a0000700006016840144a0000700006016840144a00a0a000070000600290016840144a0122a0000700006016840144a0102a00007,
  0x190c0090c0002000d0c0190c000250090c0002000d0c0190c0090c00a90001400090c000250090c0002000d0c0190c0090c00890000000150c0010c008f4008550172a008f4008550170a000000050c,
  0x6000650005200006002500000600070008540172a0170a016aa0168a0144a000070000600073000060007300006000000150c0050c0110c0010c00006006700000600080001400090c0002000d0c,
  0x144a0124a124280000600060000600000100e6a00c6a0e6080c60800006000600085405c2c0172a0170a016aa0168a0144a000070000600073000060007300006000400006500052000060006500052,
  0x18ec008ec00850000cc0170a00000004cc010cc000cc00670008540172a0170a016aa0168a0000700006000cc000400004000040008f4008550144a0124a1242800006000400004000040008f400855,
  0x1704016aa0168a0000700006008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00a50008f40085500006008ec00140008ec008550000600025008ec0002000cec,
  0x10cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000032000060003000006000510002000060008540172a0170a00006000cc00140000cc0000600040,
  0x600025008ec00025008ec0002000cec018ec008ec0085000045008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec0002000cec018ec008ec00a50000cc00000004cc,
  0x700006016840122a0000700006016840102a00007000060168400007000060168400c0a00007000060168400a0a0000700006000900000600071000060005100006008ec001530000700006008ec,
  0x8550172a008f4008550170a000000050c0110c0010c000000150c0050c0110c0010c00690016840122a0000700006016840102a00007000060168400007000060168400a0a00007000060029001684,
  0x60090c0002000d0c0190c0090c0002000d0c0190c000250090c000250090c0002000d0c0190c0090c00a900015300007000060090c000250090c000250090c0002000d0c0190c0090c00890008f4,
  0x700006016840144a00a0a000070000600090000060007100006008f4008550124a1242800006000510000600051000060006000060000600002500e6a00c6a0e6080c60800006000800015300007,
  0x6016840144a0000700006016840144a00a0a000070000600290016840144a0000700006016840144a0122a0000700006016840144a0102a0000700006016840144a0000700006016840144a00c0a,
  0x250090c0002000d0c0190c0090c00890008f4008550172a008f4008550170a000000150c0050c0110c0010c000000050c0110c0010c00690016840144a0122a0000700006016840144a0102a00007,
  0x110c0010c000060067000006000800015300007000060090c0002000d0c0190c0090c0002000d0c0190c000250090c000250090c0002000d0c0190c0090c00a900015300007000060090c000250090c,
  0x7300006000730000600040000650005200006000650005200006000650005200006002500000600270008540172a0170a016aa0168a0144a000070000600073000060007300006000000150c0050c,
  0x40008f4008550124a124280000600040008f4008550124a12428000060006000060000600000100e6a00c6a0e6080c6080000600060008540174a0172a0170a016aa0168a0144a001720000700006,
  0x25008ec00025008ec0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067001684001520000700006000cc0004000040,
  0x170a000cc0004000025008ec0002000cec018ec008ec0002000cec018ec00025008ec00025008ec0002000cec018ec008ec00a50008f40085500006008ec0000100006018ec008f5008ec0085500006,
  0x8540174a0172a0170a0168a00a0a00007000060174a00072008540174a0172a0170a016aa0080a00007000060174a0007200070000720003200006000600146414469001520000700006008550172a,
  0x6000600085405c2c0174a0172a0170a016aa0168a0000700006008540174a0172a016aa0168a0102a00007000060174a00072008540174a0172a0170a016aa0168a00c0a00007000060174a00072,
  0x72008540174a0172a0170a016aa0168a00c0a000070000600072008540174a0172a0170a0168a00a0a000070000600072008540174a0172a0170a016aa0080a000070000600072000700007200032,
  0x8550144a0124a0104a1242810428000060002000cac018ac008ac00a500000600020000600085405c2c0174a0172a0170a016aa0168a0000700006008540174a0172a016aa0168a0102a0000700006,
  0x104a1242810428000060002000cac018ac008ac00850017440172a0170a016aa0168a0000700006008ac008550124a0104a1242810428000060002000cac018ac008ac0144a0124a124280000601074,
  0x144a0124a1242800006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470008ac00140008ac008550124a0104a12428104280000601074008550144a0124a,
  0x144a0124a1242800006000cc0170a00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00670001530000700006008550124a0104a124281042800006000cc008b400855,
  0x5100006000510142a0000600020000400004001074008550144a0124a0104a1242810428000060004000060008540174a0172a0170a016aa0168a0000700006001530000700006000cc0000600854,
  0x188c0088c012840013200007000060088c0002000c8c0188c0088c000250088c00a500013600001000750e609000f60002510429000750c609000d60168414429000070000600156000060005100006,
  0x6000060000600040001330000700006016840128b0000700006000250144a0005200006002501042901855017240124a1264900006001310002000c8c0188c0088c000250088c008500002000c8c,
  0x6008550144a14428000060008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c004700104a104280000600854104290085500040001200012000006001200000600001,
  0x8c008550172a000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670016840000700006008550172a0124a000060008c000010000600006,
  0x88c0002000c8c0188c0088c008500000600051000060004000854008550172a0144a0124a144280000600060008540172a000060008c012441264900007000060008c0085500006144230000700006,
  0x6000400013300052000060005300006000530000600a50001330005200007000060185400006000520000600250008550104a10428000060005101684144290000700006001560002000c8c0188c,
  0x8550172a00025000ac008550170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a0000600894008550172a0124a,
  0x6000900000600111000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000600000014ac000ac00894,
  0x6016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00a0a0000700006016840108a0142a00007,
  0xcc0069000000014cc000cc00045000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00a0a00007,
  0x1110000600080000730000700006008cc0000100006008cc0000100e6a00c6a0e6080c60800006008cc0089000000014cc000cc00894008550172a00000014cc004cc010cc000cc00000004cc010cc,
  0x14cc000cc00025000cc00000014cc004cc010cc000cc00000004cc010cc000cc004900002500025000250002500045002900002500006000250002500025000250004500090000060011100006,
  0xa90000010000600ccc008cc00025008cc000010000600ccc008cc0089000000014cc000cc00894008550172a0000100006008550170a00000014cc004cc010cc000cc00000004cc010cc000cc00690,
  0x100000250000600855000060010000025008550000600080000800000600ccc008cc000060012000006008cc000060008000ccc008cc000060000100006008cc00006000800000600ccc008cc00006,
  0x10cc00000004cc010cc00000004cc010cc0055000894008550000600065000060006500006000650000600065000060000100e6a00c6a0e6080c60800006001500000600894008550000600071000ac,
  0x2001ccc00ccc008cc001400000600ccc008cc00950008940085500006000010000600006010cc008550170a00000004cc010cc00000004cc010cc00000004cc010cc0075000065010cc00000004cc,
  0x100e6a00c6a0e6080c60800006001400089400855000060006000ccc008cc0000600060008cc000060002001ccc00ccc008cc00006001400000600ccc008cc0000600b50000060000100006008cc,
  0x188c00895008550144a1442800006016840128b0000700006008550104a1042800006000510172a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500006000000014ac000ac0006000060,
  0x8c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700104a1042800006000400002000c8c0188c0088c00001,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670016840000700006008550172a0124a000060008c000250000600006008550144a1442800006,
  0x144a0124a144280000600060008540172a000060008c012441264900007000060008c00855000061442300007000060008c008550172a000000148c0008c000000048c0108c0008c000000148c0048c,
  0x14428000060008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c00470000060004000040008540172a0144a0124a0104a1442810428000060004000854008550172a,
  0x108c0008c00670017440172a0170a016aa0168a0000700006008550172a0124a0104a10428000060008c000250000600006008550144a0104a1442810428000060008c00854008550172a0144a0124a,
  0x8540144a0104a1442810428000060008c0172a008540172a0144a0124a14428000060008c0170a000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x142a00006000180003100006000180003100c2a0c208000060002000040000400004000060008540172a0170a000060008c017440172a0170a016aa0168a0124a0104a1042800007000060008c00006,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c0085000006000510000600051017440172a0170a016aa0168a14429000070000600156,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x104290011600001000750e609000f6016aa0088c0002000c8c0188c0088c0006000074008550172a0170a000ac016840000700006000ac00025000ac0172a00025000ac0170a00000004ac010ac000ac,
  0x25000ac000250000600006000ac00025000ac00000004ac010ac000b5000ac00000004ac010ac000ac00000014ac004ac010ac000b5000ac00000014ac004ac010ac000ac00470008550002500855,
  0xac00133000070000600025000ac00000004ac010ac000b5000ac00000004ac010ac000ac00000014ac004ac010ac000b5000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670,
  0x10ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c0002000c8c0188c0088c00a500006001724016aa0168a0128b0124b0000700006016840128b0124b0000700006,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00025000ac00000004ac010ac000ac00000004ac,
  0x600025000060088c00006000710172a0088c0002000c8c0188c0088c0006000074008550172a0170a000ac016840000700006000ac00025000ac0172a00025000ac0170a00000004ac010ac000ac,
  0xc8c0188c0088c000250088c00855016aa008500104a104280000600051000060005100006000400002000c8c0188c0088c000600006000060000010089500e6a0e60800006008940085500a6a0a608,
  0x16aa0168a0005200007000060005300006002500088c00a50000400013300052000060005300006000530000600a5000133000520000700006018540000600052000060025000855016aa0088c00020,
  0x88c00a500089400855016aa0088c0002000c8c0188c0088c008540088c00855016aa008500172a0124a00006000400002000c8c0188c0088c00074008550172a0088c00040008540174a0172a0170a,
  0x53000060005300006002500088c016aa008500144a00006000400002000c8c0188c0088c0002000c8c0188c0088c00040008540174a0172a0170a016aa0168a000520000700006000530000600250,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c000400005300006000530000600a50016a40168a00a8b0142a000520000700006,
  0x14ac004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000600000014ac000ac00894008550172a00025000ac008550170a00000014ac004ac010ac000ac00000014ac004ac,
  0xc0a0000700006016840108a0142a00a0a0000700006016840108a0142a0000700006000900000600111000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a0000700006016840108a0142a0000700006016840108a0142a,
  0xcc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490016840108a0142a0000700006016840108a0142a0000700006016840108a0142a00c0a,
  0x6008cc0000100006008cc0000100006008cc0089000000014cc000cc00894008550172a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc,
  0x10cc00000004cc010cc00000004cc010cc00000004cc010cc0075000025010cc00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc0055000006000800000100006008cc00001,
  0x14000140000060014000140001400014000140001500000600025008cc000010000600ccc008cc00025008cc000010000600ccc008cc0095000894008550172a0000100006008550000600000004cc,
  0x85500006001400012000006008cc00006001400000600ccc008cc00855000060000100006008cc00006001400000600ccc008cc000060000100006008cc00006001400000600ccc008cc0000600b50,
  0x10cc00000004cc010cc00000004cc010cc00000004cc010cc0075000025010cc00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc00550000ac0010000100000060000100006,
  0x6001400014000140001400014000140001500000600025008cc000010000600ccc008cc00025008cc000010000600ccc008cc009500089400855000060000100006010cc008550170a00000004cc,
  0x14ac000ac00140008940085500006001200000600ccc008cc000060012000006008cc00006001200000600ccc008cc000060012000006008cc00006001400000600ccc008cc0000600b5000140,
  0x52000070000600053000060005300006002500172a0088c0002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0142a000070000600053000060005300006002500088c00a5000060,
  0x148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700104a10428000060004000040017240170a016aa0168a0128b0142a00a0a,
  0x48c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550172a0008c016840124a00007000060008c00074008550172a000000148c0008c000000048c0108c0008c,
  0x8ac00025008ac00025008ac00a5000001000060000600855016aa008ac00025008ac0000100006008ac00855016aa008500144a000060008c000000148c0008c000000048c0108c0008c000000148c,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700172a0144a0124a000060006000074008550172a0124a000060008c0004000074008550172a,
  0x108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550170a0008c000000148c0008c000000148c0008c00074008550170a000000048c0108c0008c000000148c0048c,
  0x148c0008c000400002000cac018ac008ac00025008ac00025008ac00a50008b400855016aa008ac00025008ac00854008ac00855016aa008500008c000000048c0108c0008c000000148c0048c,
  0x8c0170a000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000060004000060000000148c0008c,
  0x148c0048c0108c0008c0047000074008550172a0170a0008c016840124a0104a1042800007000060008c00074008550144a0104a10428000060008c0172a00074008550172a0144a0124a00006,
  0xa50008b400855016aa008ac0002000cac018ac008ac00854008ac00855016aa008500172a0144a0124a000060008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x1000060000600855016aa008ac0002000cac018ac008ac0000100006008ac00855016aa008500144a0104a10428000060008c000400002000cac018ac008ac0002000cac018ac008ac00025008ac,
  0x6000400004000074008550172a0144a0124a0104a10428000060006000074008550172a0124a0104a10428000060008c0004000074008550172a008ac0002000cac018ac008ac00025008ac00a50,
  0x530000600a50001330005200007000060185400006000520000600250008550104a104280000600051016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000006000510000600051,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac006700144a0000600894008550172a0124a00006000400013300052000060005300006,
  0x4ac010ac000ac00000004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000600000014ac000ac00894008550172a00025000ac008550170a00000014ac004ac010ac000ac00000,
  0x10cc0075000025010cc00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc005500000600111000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x1500000600025008cc000010000600ccc008cc00025008cc000010000600ccc008cc0095000894008550172a00001008550170a00000004cc010cc00000004cc010cc00000004cc010cc00000004cc,
  0x6008cc000060014000ccc000060000100006008cc00006001400000600ccc008cc000060000100006008cc00006001400000600ccc008cc0000600b5000140001400014000140001400014000140,
  0x1008cc00052000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a50000250005200006000250005200006000250005200006002500000600111000060014000120,
  0x4cc010cc0075000025010cc00000004cc010cc00000004cc010cc00000004cc010cc00000004cc010cc00550000ac001000010000006000010000600855000060010000001008550000600040,
  0x1500000600025008cc000010000600ccc008cc00025008cc000010000600ccc008cc009500089400855000060000100006010cc008550170a00000004cc010cc00000004cc010cc00000004cc010cc,
  0x1400000600ccc008cc000060000100006008cc00006001400000600ccc008cc000060000100006008cc00006001400000600ccc008cc0000600b500014000006001400014000140001400014000140,
  0x250000600025000060002500006000250000600045000060009000006002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500006000000014ac000ac00140008940085500006,
  0x5300006000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc004900002500006017240170a012ea012ca016aa012aa0080a001320000700006,
  0x2500006000cc0088c0000600074008550170a00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc006900005300006000cc00025000060088c00006,
  0x6000800000600ccc008cc0088c000060000100006008cc0088c0000600a9000006000800000600ccc008cc00025008cc000800000600ccc008cc0089400855016aa00890000530000700006000cc,
  0x1042800006000400002000c8c0188c0088c00040017240170a016aa0168a0000700006000530000600080000800000600ccc008cc0088c00006000800000600ccc008cc0088c000060000100006008cc,
  0x8c00074008550172a000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006700104a,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000074008550172a0008c017440172a0170a016aa0168a0124a0000700006,
  0x60008c0004000074008550172a008ac00025008ac0002000cac018ac008ac00a5000001000060000600855016aa008ac00025008ac0002000cac018ac008ac008500144a000060008c000000148c,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006700172a0144a0124a000060006000074008550172a0124a,
  0x48c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c0047000074008550170a0008c000000148c0008c000000148c0008c00074008550170a00000,
  0x60000000148c0008c000000148c0008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00a50008b400855016aa008ac00025008ac0002000cac018ac008ac008500008c00000,
  0x172a0124a0104a104280000600074008550172a0088c0144a0104a10428000060002000c8c0188c0088c0172a0144a0124a000060002000c8c0188c0088c0002000c8c0188c0088c00a500000600040,
  0x10ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470016aa0088c00074008550172a0124a0104a10428000060002000c8c0188c0088c0002000c8c0188c0088c008500007400855,
  0xac00670008540172a0124a0104a1042800006000ac000010000600006008550144a0104a1042800006000ac00894008550172a0144a0124a00006000ac00000014ac004ac010ac000ac00000004ac,
  0x8550172a017240144a0124a1264900006000ac008550170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x6000400004000074008550172a0144a0124a0104a10428000060004000060008540172a0170a016aa0168a0000700006017440172a0170a016aa0168a0124a0104a104280000700006000ac00894,
  0x172a0144a0124a000060008c0170a000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006700000600051,
  0x8c000000048c0108c0008c0047000074008550172a0170a0008c017440172a0170a016aa0168a0124a0104a1042800007000060008c00074008550144a0104a10428000060008c0172a0007400855,
  0xa50008b400855016aa008ac00854008ac00855016aa0002000cac018ac008ac008500172a0144a0124a000060008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000048c0108c,
  0x1000060000600855016aa008ac0000100006008ac00855016aa0002000cac018ac008ac008500144a0104a10428000060008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac,
  0x6000400004000074008550172a0144a0124a0104a10428000060006000074008550172a0124a0104a10428000060008c0004000074008550172a008ac00025008ac0002000cac018ac008ac00a50,
  0x20000180002000040000400004000074008550172a0144a0124a0104a10428
]
private def s6 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620766915023114642986675973 3286704543706298397683 12635148 44176850358 50312469942 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w6 : List Nat := [
  0x180006c
]
private def s7 : State := State.mk 4 10020635805864053060706503648731215310180602 12278750506818875620766915023114642986675973 3286704543706298397683 12635148 44176850358 50312469942 2363489084444036304931 292733975779083036 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w7 : List Nat := [
  0x20
]
private def s8 : State := State.mk 4 10020635805864211555726603137477325327454458 12278750506818875620766917329520602153987845 3286704758110797378547 12635148 44195982774 50310114742 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w8 : List Nat := [
  0x174a016aa0168a00007000060088c0002000c8c0188c0088c0002000c8c0188c0088c00a50000060005100006000510006c000000046c0106c0006c000000146c0046c0106c0006c004300000600031,
  0x10ac000ac00000014ac004ac010ac000ac00670016aa0168a0088c017440172a0170a016aa0168a00007000060088c0002000c8c0188c0088c00850000250000605c2c0172a0170a016aa0168a00006,
  0x10ac000ac00000014ac004ac010ac000ac00470017440172a0170a016aa0168a0000700006000ac017440172a0170a016aa0168a000070000600025000ac00000004ac010ac000ac00000014ac004ac,
  0x168a0146a0017200032000070000600033000060023000030008540172a0170a016aa0168a0146a000070000600000014cc004cc010cc000cc00630001510000600051000ac00025000ac00000004ac,
  0x85405c2c0172a0170a016aa0168a0146a00172000070000600020017440172a0170a016aa0146a0080a0017200072000320000700006000330000600033000060023000020017440172a0170a016aa,
  0x104a1042800006000510000600051000060004000060017440172a0170a016aa0168a0000700006008550124a0104a12428104280000600140000060014000006000250000600006000250000600020,
  0x10ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0168a0088c017440172a0170a016aa0168a00007000060088c00025016aa0088c00850,
  0x4ac010ac000ac00000014ac004ac010ac000ac00470017440172a0170a016aa0168a0000700006000ac017440172a0170a016aa0168a000070000600025000ac00000014ac000ac00000014ac004ac,
  0x168a0122a00a0a0000700006008cc00052000060005300006000530000600a5000025000520000600025000520000600250000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000,
  0xac0067000025000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a500006000040017440172a0170a016aa,
  0x16a40168a0000700006000ac016a40168a000070000600025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x60088c0002000c8c0188c0088c00025016aa0088c008500124a0104a12428104280000600040008940106c00075008550174a0170a016aa0168a00007000060088c0002000c8c0188c0088c00060,
  0x174a0172a0170a016aa0168a00007000060088c0002000c8c0188c0088c000250088c00a50017440172a0170a016aa0168a000070000600855016aa0168a0088c017440172a0170a016aa0168a00007,
  0xa50017440172a0170a016aa0168a000070000600855016aa0168a0088c017440172a0170a016aa0168a00007000060088c000250168a0088c008500124a0104a124281042800006000400004000854,
  0x17440172a0170a016aa0168a00007000060008c000000048c0108c0008c000000148c0048c0108c0008c006300006c0004000040008540174a0172a0170a016aa0168a00007000060088c000250088c,
  0x4cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470017440172a0170a016aa0168a0146b00152000070000600156016840860900007000060009600032000060003000230,
  0xcec018ec008ec0002000cec018ec008ec00025008ec00025008ec00a5000025016aa008ec001530000700006008ec0002000cec018ec008ec00025008ec016aa016840000700006008ec00850000cc,
  0x700006008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00670017440172a0170a016aa0168a001520000700006000cc0004000025008ec0002000cec018ec008ec00020,
  0x18ec008f50002000cec018ec008ec00025008ec00025008ec00a50008f400855016aa008ec001530000700006008f5008ec0002000cec018ec008ec0085412429008f5008ec00855016aa016840108b,
  0x172a0170a016aa0168a0146b0144b000070000600156000060005100032000060006000074008550172a0170a000cc00040008f4000d50085512429008f5008ec0002000cec018ec008ec0002000cec,
  0x670016a40168a0000700006000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a500000005cac05c2c0172a0170a016aa0168a00006,
  0x2000d0c0190c0090c0000600850008540174a0172a0170a016aa0168a00172000070000600025000060002500006002500172a0170a000ec00140000ec00025000ec0170a00000004ec010ec000ec,
  0x470008cc016aa00850008540172a0170a016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000040008540172a0170a016aa0168a0000700006001400090c00006,
  0x172a0170a000ec00140000ec00025000ec0170a00000004ec010ec000ec00670016a40168a0000700006000ec00025000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec,
  0xec00470008540172a0170a016aa0168a000070000600140000ec00006008d4008550170a00000004ec010ec000ec00670016aa0168a008cc00140008cc0002000ccc018cc008cc000600007400855,
  0x60008540172a0170a016aa0168a0000700006000ec00040000250000600025000060002500006000250000600250000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec,
  0x8540172a0170a016aa0168a0144a00007000060004500045002500144a0124a1242800006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700000600040,
  0x4cc010cc000cc00000014cc004cc010cc000cc00670008540172a0170a016aa0168a0124a0104a12428104280000700006000cc00040008f400855016aa0168a00006008ec00025008ec0168a00850,
  0x16aa0168a000070000600140008ec000060002000cec018ec008ec0000600074008550168a008500172a0170a00006000cc0014000006000cc00006000450144a0124a1242800006000cc0170a00000,
  0x2000cec018ec008ec000060002000cec018ec008ec0000600040008540174a0172a0170a016aa0168a00172000070000600053000060005300006000250000600250008ec00a50008540172a0170a,
  0x17440172a0170a016aa0168a0146b0015200007000060015600032000060003001684086090000700006000960002000040000400006000040008540172a0170a016aa0168a0000700006008ec00006,
  0x16aa008ec001530000700006008ec0002000cec018ec008ec00025008ec016aa016840000700006008ec00850000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00470,
  0xcc00670017440172a0170a016aa0168a001520000700006000cc0004000025008ec0002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec00025008ec00a5000025,
  0x16aa008ec001530000700006008f5008ec0002000cec018ec008ec0085412429008f5008ec00855016aa016840108b0000700006008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc,
  0x6000074008550172a0170a000cc00040008f4000d50085512429008f5008ec0002000cec018ec008ec0002000cec018ec008f50002000cec018ec008ec00025008ec00025008ec00a50008f400855,
  0x168a0102a00a0a00007000060174a00072008540174a0172a0170a0168a00c0a00a0a00007000060174a00072008540174a0172a0170a00a0a0080a00007000060174a0007200070000720003200006,
  0x16aa0168a00c0a000070000600072008540174a0172a0170a016aa0080a00007000060007200070000720003200006000600085405c2c0174a0172a0170a016aa00a0a0000700006008540174a0172a,
  0x146c0046c0106c0006c004300142a00006000200002000020000600085405c2c0174a0172a0170a016aa0000700006008540174a0172a016aa0168a0102a000070000600072008540174a0172a0170a,
  0x10ac000ac00000014ac004ac010ac000ac004700000600051016aa0168a0088c0002000c8c0188c0088c0002000c8c0188c0088c00850000060005100006000510006c000000046c0106c0006c00000,
  0xccc018cc008cc000060002000ccc018cc008cc0000600a5000025000060002500006000250000600250000060013100131000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac,
  0x10ac000ac00000014ac004ac010ac000ac0067000120001200000600120000060002500006001200012000006000250000600006000400002000ccc018cc008cc000060002001ccc008cc0000600020,
  0x132000070000600025000060002500006002500172a000ac00025000ac00140000ac008950106c000750172a00025000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac,
  0x400002000ccc018cc008cc00006015240170a016aa0168a144290000700006008d5008cc000060002000ccc018cc008cc000060002000ccc018cc008cc0000600a50017240170a016aa0168a0142a,
  0xac00000014ac004ac010ac000ac004700000600131000060005100006001310088c0002000c8c0188c0088c0002000c8c0188c0088c00a500004000025008550144a0104a14428104280000600060,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670000250172a000ac00025000ac00025000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x25000cc00000004cc010cc000cc00000014cc004cc010cc000cc004d00002500025000250002500045002d0000250002500025000250002500045000d0000060013100025000ac00000004ac010ac,
  0x600ccc008cc000010000600ccc008cc000250128a008cc0128a008d000025000cc00025000cc00025000cc00000004cc010cc000cc00000014cc004cc010cc000cc006d000025000cc00025000cc,
  0xc00000600ccc008cc00006000c00000600ccc008cc00006000c00000600ccc008cc000060002500006012aa00a6a0a60800006008cc0000600ad0008940106c00075012aa0128a008cc0172a00001,
  0x188c0088c00120001200000600040000250144a0104a14428104280000600120001200000600025000060006c0000600060000250172a000ac00025000ac001200002500006000ac0006c00006000c0,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0168a0088c0002000c8c0188c0088c00025016aa0088c00850001310104a104280000600051000060005100006000400002000c8c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550172a000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0xac004700088c00a5000060000400002000ccc018cc008cc00052000060005300006000530000600a5000025000520000600025000520000600250000ac00025000ac00000014ac000ac00000014ac,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac,
  0x188c0088c00025016aa0088c0085000006000400002000c8c0188c0088c0002001c8c0088c00060000250172a000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x144a144280000600120001200000600025000060006c00006000400002000c8c0188c0088c000400002500052000060005300006002500088c000250088c00a5000025016aa0168a0088c0002000c8c,
  0x14ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016aa0168a0088c00025016aa0088c0085000131,
  0x520000600025000520000600250000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0047000894008550172a000ac00000,
  0x10ac000ac00000014ac004ac010ac000ac004700088c00a5000060000400002001ccc008cc00052000060002000ccc018cc008cc000520000600001008cc000520000600a5000025000520000600025,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00000014ac000ac00025000ac00000014ac004ac010ac000ac00000004ac,
  0x88c000250088c00a5000025016aa0168a0088c00025016aa0088c0085000006000400002001c8c0088c0002000c8c0188c0088c00060000250172a000ac00000014ac000ac00025000ac00000014ac,
  0x88c00025016aa0088c008500144a0104a144281042800006001200012000006000740a609000060007500006000400004000025000520000600053000060005300006002500088c0002000c8c0188c,
  0x600040000400004000040000400002500052000060005300006000250172a0005200006002500088c0002000c8c0188c0088c000250088c00a500002500855016aa0168a0088c0002000c8c0188c,
  0x60015600006000510006c000400004000040000400002500052000060005300006002500088c000250088c00a500002500855016aa0168a0088c000250168a0088c008500144a0104a1442810428,
  0x52000060005300006000530000600a5000006000510000600051016aa0168a0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051017440172a0170a016aa0168a1442900007,
  0xcc0089400855000060000100006000cc008550000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc006700005200006002500002000cac018ac008ac,
  0x6000250000600111000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a016aa0168a0102a0000700006017440172a0170a016aa0168a0102a001520000700006,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0063000052000060006000140000060000100006008550150a00006000250000600151000cc00894008550000600100000010000600855,
  0x104a104280000600040000200089400855000060002000894008550172a00072000320000600894008550172a0003200006002300002000894008550172a00032000060023000030008940085500006,
  0xac008550170a00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a0000600894008550172a0124a000060002500855,
  0x250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000600000014ac000ac00894008550172a00001,
  0x14ac000ac00025000ac0004000001008cc00052000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a50000250005200006000250005200006000250005200006,
  0x6000250000600131000060004500006002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500004000894008550172a0144a0124a0000600025008550104a104280000600060,
  0x16a40168a0005200007000060005300006002500088c016aa008500104a104280000600051000060005100006000400002000c8c0188c0088c00040017240170a016aa0168a00007000060012000120,
  0x16aa0168a0000700006000400005300006000530000600a50000400005300006000530000600a50002500002500855016aa0168a0088c0002000c8c0188c0088c000400005300006000530000600a50,
  0x16aa0168a0088c0002000c8c0188c0088c000400005300006000530000600a50016a40168a0005200007000060005300006002500088c016aa008500172a0124a0000600040008540174a0172a0170a,
  0x86a0860800006000710144a00006000400002000c8c0188c0088c0002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0005200007000060005300006002500088c00a500089400855,
  0x88c016aa0085000001008950172a0088c0002000c8c0188c0088c00025016aa00006008ac00052008540174a0172a0170a016aa0168a0142a000070000600053000060005300006002500088c00a50,
  0x8550170a00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00670016aa0088c00040016a40168a00a8b0142a0005200007000060005300006000530000600250,
  0x600025000520000600250000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000600000014ac000ac00894008550172a00001000ac,
  0x2001c8c0088c0085000001008950172a0088c0002000c8c0188c0088c0002001c8c0088c00a5000a6a0a60800006000400006000000014ac000ac00025000ac000400002500052000060002500052,
  0x168a0142a000070000600000014ac000ac00894008550172a00001000ac008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700168a0088c,
  0x14ac000ac00025000ac0004000025000520000600025000520000600025000520000600250000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa,
  0x148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000060007100006000710000600071000060004000060,
  0x1000060000100006000010000600250008ac00a50008540172a0170a016aa0168a0142a00007000060007400855016aa008500172a0170a0008c000000148c0008c000000048c0108c0008c00000,
  0x16a4014ab00eab00cab0168a0142a00052000070000600053000060005300006002500088c016aa008500000100006001360000600060000400002001cac008ac0002001cac00cac018ac008ac00040,
  0x2001c8c00c8c0188c0088c00040017440172a0170a016aa0168a0142a000070000600053000060005300006002500088c00a500185400855016aa0168a0088c000400005300006000530000600a50,
  0x188c0088c0000100006008ac00052017440172a0170a016aa0168a0142a000070000600053000060005300006002500088c00a50000060004000040000010000600001000060000100006002500088c,
  0x14ac004ac010ac000ac00670016aa0168a0088c00040016a4014ab00eab00cab0168a0142a00052000070000600053000060005300006002500088c016aa008500002001c8c0088c0002000c8c,
  0x250000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016aa0168a0142a000070000601854008550170a00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x148c0048c0108c0008c00670000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c004700000600060000400006000040000010000600001000060000100006,
  0x250008ac00a50008540172a0170a016aa0168a0142a00007000060007400855016aa008500172a0170a0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c,
  0x4ac010ac000ac004700088c016aa008500104a1042800006000600006000060000600006000060000400002001cac008ac0002001cac00cac018ac008ac00040000010000600001000060000100006,
  0x14ac004ac010ac000ac0067000074008550172a0124a00006000ac000250144a00006000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac,
  0xac016a4014ab0168a0124a0000700006000ac00074008550172a00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000,
  0x4ac010ac000ac00000014ac004ac010ac000ac004700088c00a500002500855016aa0168a0088c0002000c8c0188c0088c0172a0124a000060002000c8c0188c0088c0006000074008550172a,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac00670000250172a0124a00006000ac000250144a00006000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x2500006002500172a000ac016a40168a0124a0000700006000ac000250144a00006000ac0172a00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac,
  0x400002000c8c0188c0088c0172a0124a00006000250172a0088c0144a000060002000c8c0188c0088c0006000040008540174a0172a0170a016aa0168a0142a001720000700006000250005200006,
  0x188c0088c000400002000cac018ac008ac0174a001720005200006000530000600a50016a40168a0142a00052000070000600053000060005300006002500088c016aa008500172a0144a0124a00006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000052000060005300006002500088c00a500089400855016aa0168a0088c0002000c8c,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc00000014cc000cc00025000cc00000,
  0xc8c0188c0088c00040008540174a0172a0170a016aa0168a0142a000520000700006000600002500006000cc00000014cc000cc00000014cc000cc016a40168a0142a0000700006000cc0000600000,
  0x6000250005200006002500088c00a5000854016aa0168a0088c0002000c8c0188c0088c0007400855016aa008500172a0144a0124a0104a104280000600040000400002000c8c0188c0088c00020,
  0x530000600850002500172a0124a00006000510104a1042800006000510000600051000060004000040000400002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0142a0005200007,
  0x5300006000530000600a500088c0168a00850008540174a0172a0170a016aa0168a0142a0000700006000400005300006000530000600a50008b400855016aa00006008ac00052000060005300006,
  0x5300006000530000600a50016840142a00052000070000600053000060005300006002500088c0168a008500144a1442800006000400089400855016aa0168a0088c0002000c8c0188c0088c00040,
  0x124a144280000600040000250172a0088c00040008540174a0172a0170a016aa0168a0142a00a0a00052000070000600053000060005300006002500088c00a500002500855016aa0168a0088c00040,
  0x60005300006002500088c00a500089400855016aa0168a0088c000400005300006000530000600a50016840142a00052000070000600053000060005300006002500088c0168a008500172a0144a,
  0x188c0088c00074008550168a008500172a0144a0124a0104a14428104280000600040000400002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0142a00a0a00052000070000600053,
  0x40000400002000c8c0188c0088c00040008540174a0172a0170a016aa0168a0142a00a0a0005200007000060005300006000250005200006002500088c00a5000854016aa0168a0088c0002000c8c,
  0x2000040000400004000040
]
private def s9 : State := State.mk 4 10020638464969240194189576170989624344465658 12278750506818875659452543557188735745109765 4490427781308057859059 12635148 45401845174 49238470070 2658636989623389131043 292733975779082780 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w9 : List Nat := [
  0x85412429008f5008ec00855016aa016840108b0000700006008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00670016840860900007000060009600032000060023000030,
  0x2000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00045008ec00045008ec00a50008f400855016aa008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000074008550172a0170a000cc017440172a0170a016aa0168a0000700006000cc000400002000cec018ec008ec,
  0x16840000700006008ec008500002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00045008ec00a50000cc00000004cc010cc,
  0xa0a00007000060009000006000710005200006002500000600051000060005100006000510000600051016aa008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec016aa,
  0x52c0112c0012c0049001704016aa0142a0102a000070000601704016aa0122a0102a0000700006000020000601704016aa0102a000070000601704016aa0102a00c0a000070000601704016aa0102a,
  0x60012c008f4008550172a016840080a001120000700006000000152c0052c0112c0012c00690000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c,
  0xd2c0192c00060016840108b0102a0080a001720000700006000250000600025000060002500006016840108b0102a0080a000b20000700006002700192c00890016840108b0102a0080a0015200007,
  0x60006000060000600000100e6a0e608000060006001704016aa0168a0102a0080a0017200007000060007300006000730000600073000060027000006000800002000d2c0192c000250192c00020,
  0x6008f4008550124a12428000060004000100000060010000006008f4008550000600060016840108a0122a0080a00172000070000600025000060002500006000250000600270000060011100052,
  0x50c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c00550000250000600025000060002500006000250000600025000060002500006001500144a,
  0x600001000060090c0000600b500000600001000060090c001400000600d0c0090c000250090c016840142a00007000060090c00950008f4008550172a008f4008550170a000000050c0110c00000,
  0x6001500144a00006008f4008550124a1242800006000510000600140001400000600d0c0090c000060014000d0c0000600001000060090c00006001400000600d0c0090c0000600001000060090c,
  0x50c0110c000000050c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c005500002500006000250000600025000060002500006000250000600025,
  0x600001000060090c0000600001000060090c0000600b5000006000250090c001400000600d0c0090c000250090c016840142a00007000060090c00950008f4008550172a008f4008550170a00000,
  0x8550124a12428000060005100006000510000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001000060090c00006001400000600d0c0090c,
  0x750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c00550000250000600025000060002500006000250000600025000060002500006001500144a00006008f4,
  0x1000060090c0000600b5000006000250090c001400000600d0c0090c000250090c016840142a00007000060090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c,
  0x124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001000060090c00006001400000600d0c0090c0000600001000060090c00006,
  0x250000600025000060002500006000250000600025000060002500006001500144a00006008f4008550124a1242800052000060005100006000510000600051000060004000040008f4008550144a,
  0x7000060090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c00550,
  0x60014000d0c0000600001000060090c00006001400000600d0c0090c0000600001000060090c0000600001000060090c0000600b5000006000250090c001400000600d0c0090c000250090c00093,
  0xa50000cc00040000400004000040008f4008550144a0124a12428000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c,
  0x8ec0002000cec018ec008ec00045008ec016aa016840148b0000700006008ec008500002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00045008ec,
  0xc0a0000700006017440172a0170a016aa0102a00a0a00007000060009000006000710005200006002500000600051000060005100006000510000600051016aa008ec0002000cec018ec008ec00025,
  0x52c0112c0012c004900000200006017440172a0170a016aa0122a0102a0000700006017440172a016aa0102a0000700006017440172a0170a016aa0102a0000700006017440172a0170a016aa0102a,
  0x80a001520000700006008f4008550172a008f40085500006000000152c0052c0112c0012c00690000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c,
  0x192c000250192c0002000d2c0192c00060016840148b0102a0080a001720000700006000250000600025000060002500006016840148b0102a0080a000b20000700006002700192c00890016840102a,
  0x1042800006000400006000060000600000100e6a0e6080000600060017440172a0170a016aa0168a0102a0080a0017200007000060007300006000730000600073000060027000006000800002000d2c,
  0x6000060002500006000250000600025000060015100006000450000600270000060025000006008540124a0104a124281042800006008f4008550104a10428000060005100006008f4008550104a,
  0x104280000600040008f4008550124a124280005200006008540124a0104a1242810428000520000600060017440172a0170a016aa0168a00a0a0080a0017200007000060004500006001400000600025,
  0x124a0104a1242810428000520000600040008f4008550124a1242800006008540124a0104a124281042800006008540124a0104a12428104280000600250000520000600040008540124a0104a12428,
  0x8ec00045008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470000060005100032000060006000040000400004000854,
  0x8ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec016aa008500002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec,
  0x52c0112c0012c000060067001704016aa0168a0108a0102a0017200007000060002500006000250000600025000060002500006002700000600250000060005100006001110000600051016aa0168a,
  0x25000060002500006002700000600060008540172a016aa0108a0102a0000700006016840108a0102a00007000060012c00006008f4008550172a00006000000052c0112c0012c00006000000152c,
  0x7000060012c00006008f40085500006000000052c0112c0012c00006000000152c0052c0112c0012c0000600670008540174a0172a0170a016aa0168a0108a0122a0017200007000060002500006,
  0x174a0172a0170a016aa0168a0108a00172000070000600045000060004500006000450000600045000060027000006000400006000854016aa0108a0122a0000700006016840108a0122a0015200052,
  0x60008540172a016aa0108a0000700006016840108a0124a1242800007000060010c00006008f4008550172a00006000000150c0050c0110c0010c00006000000050c0110c0010c000060067000854,
  0x6000250000600025000060002500006001500144a00006008f4008550124a124280000600051000060005100006001000010000006008f4008550000600040008f4008550144a0124a1242800006,
  0x170a000000050c0110c000000050c0110c000000050c0110c0000600750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c005500002500006000250000600025,
  0x6001400000600d0c0090c0000600001000060090c0000600001000060090c0000600b5000006000250090c001400000600d0c0090c000250090c000250090c00950008f4008550172a008f400855,
  0x45008ec00a50000cc000400004000040008f4008550144a0124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001000060090c,
  0x51016aa0168a008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec016aa008500002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec,
  0x8f4008550170a00006000000052c0112c0012c00006000000052c0112c0012c0000600670017440172a0170a016aa0168a00c0a0017200007000060004500006000450000600270000060025000006,
  0x2500290016840102a0080a00152000070000600025008f40085500006000250002500090000060007100052000060005100006000510000600060008540172a0170a016aa0168a00c0a0000700006,
  0x192c000060002000d2c0192c0000600a900002000d2c0192c000250192c0002000d2c0192c00890000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c0049000025,
  0x6002700000600250000060004000040008f4008550124a124280005200006008f4008550124a1242800052000060006000060000600000100e6a0e60800006000800002000d2c0192c0000600025,
  0x700006008f4008550170a00006000000052c0112c0012c00006000000152c0052c0112c0012c0000600670017440172a0170a016aa0168a00a0a0017200007000060004500006000450000600045,
  0xcc0170a00000004cc010cc000cc00000004cc010cc000cc006700004000040008540124a0104a12428104280000600040008f4008550124a12428000520000600060008540172a0170a0168a00a0a,
  0x8ec0002000cec018ec00025008ec0002000cec018ec008ec00045008ec00a50008f400855016aa0168a008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00025008ec016aa00850,
  0xcec018ec008ec00025008ec0002000cec018ec008ec0007400855016aa008500172a0170a000cc017440172a0170a016aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec,
  0x6000250000600025000060025000006000b1000060002500e6a0e60800006000710000600074008550086a086080000600071008ec00a50008540172a0170a016aa0168a0142a000070000600020,
  0x25008ec0002000cec018ec008ec00060000600002500e6a0e6080000600060000a000074008550000600025008ec0000600040008540174a0172a0170a016aa00caa0168a0142a00e0a0017200007,
  0x14ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec00470008cc0168a008500104a10428000060005100006000510000600060000400002000cec018ec008ec0002000cec018ec008ec,
  0x14ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a1242800006000ec000250144a00006000ec00000014ec000ec00000014ec004ec010ec000ec00000,
  0x600250008cc00a50008d400855016aa0168a008cc0002000ccc018cc008cc0124a12428000060006000074008550172a000ec016840148b0124a124280000700006000ec00074008550172a00000,
  0x600040000400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a0000600040008540174a0172a0170a016aa0168a000070000600053000060005300006000530000600051,
  0x174a0172a0170a016aa0168a0142a000070000600040000530000600025008ec000520000600a500025000854016aa0168a008cc00025008cc00074008550168a008500144a0124a0104a1242810428,
  0x250000600025000060002500006000250000600150008cc00a5000854016aa0168a008cc0002000ccc018cc008cc00074008550168a008500144a0124a0104a124281042800006000400004000854,
  0x10ec00000004ec010ec00000004ec010ec00750016840108b0000700006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000004ec010ec005500002500006,
  0x1400000600cec008ec000060000100006008ec0000600b500000600025008ec001400000600cec008ec0007400855016aa00074008550168a00950016840108b0000700006014ec010ec00000004ec,
  0xcc00000004cc010cc000cc006700003200006002300168408609000070000600096000200004000040000400002000ccc018cc008cc00140001400000600cec008ec000060000100006008ec00006,
  0xa50008f400855016aa008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec0085412429008f5008ec00855016aa016840108b0000700006008ec00850000cc0170a00000004cc010cc,
  0x170a000cc017440172a0170a016aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00045008ec00045008ec,
  0x25008ec0002000cec018ec008ec00045008ec00045008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000074008550172a,
  0x16aa008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec016aa016840000700006008ec008500002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec,
  0x601704016aa0102a000070000601704016aa0102a00c0a000070000601704016aa0102a00a0a00007000060029000006000710005200006002500000600051000060005100006000510000600051,
  0x6000000152c0052c0112c0012c00690000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c0049001704016aa0122a0102a00007,
  0x60002500006000250000600025000060002500006016840102a0080a000b20000700006000700192c00890016840102a0080a0015200007000060012c008f4008550172a016840080a0011200007,
  0x16aa0168a0102a0080a00172000070000600073000060007300006000730000600073000060007000006000800002000d2c0192c000250192c0002000d2c0192c00060016840102a0080a0017200007,
  0x122a0080a0017200007000060002500006008f4008550000600025000060002500006000250000600070000060011100052000060006000060000600000100e6a0e60800006000600085405c2c0172a,
  0x25000060002500006000250000600025000060002500006000700005200006002500144a00006008f4008550124a12428000060004000100000060010000006008f4008550000600060016840108a,
  0x50c0110c005500144a00006008f4008550124a1242800006000510000600040000250005200006000250005200006000600085405c2c0172a0170a016aa0168a0142a0080a001720000700006,
  0x250090c016840142a00007000060090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c,
  0x60090c00006001400000600d0c0090c0000600001000060090c0000600001000060090c0000600b50001400014000140001400014000140000060015000006000250090c000010000600d0c0090c,
  0x50c0110c005500144a00006008f4008550124a12428000060005100006000510000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001,
  0x250090c016840142a00007000060090c00950008f4008550172a008f4008550170a000000050c0110c000000050c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c,
  0x60090c00006001400000600d0c0090c0000600001000060090c0000600001000060090c0000600b50001400014000140001400014000140000060015000006000250090c000010000600d0c0090c,
  0x60005100006000510000600051000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001,
  0x172a008f4008550170a000000050c0110c000000050c0110c00750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c005500144a00006008f4008550124a12428,
  0x60090c0000600001000060090c0000600b50001400014000140001400014000140000060015000006000250090c000010000600d0c0090c000250090c0009300007000060090c00950008f400855,
  0x8f4008550144a0124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001000060090c00006001400000600d0c0090c0000600001,
  0x2000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00045008ec00a50000cc00040000400004000040008f4008550144a0124a12428000060004000040,
  0x710005200006002500000600051000060005100006000510000600051016aa008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec016aa016840000700006008ec00850,
  0x172a0170a016aa0122a0102a0000700006017440172a0170a016aa0102a0000700006017440172a0170a016aa0102a00c0a0000700006017440172a0170a016aa0102a00a0a00007000060029000006,
  0x8550172a008f40085500006000000152c0052c0112c0012c00690000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c000000152c0052c0112c0012c0049001744,
  0x60016840102a0080a0017200007000060002500006008f4008550000600025000060002500006016840102a0080a000b20000700006000700192c00890016840102a0080a001520000700006008f4,
  0xe60800006000600085405c2c0172a016aa0168a0102a0080a00172000070000600073000060007300006000730000600073000060007000006000800002000d2c0192c000250192c0002000d2c0192c,
  0x4500006000450000600070000060025000006008540124a0104a124281042800006008f4008550104a10428000060005100006008f4008550104a1042800006000400006000060000600000100e6a,
  0x124a0104a12428104280005200006000600085405c2c0172a0170a0168a00a0a0080a001720000700006000450000600140000060002500006000060002500006000250000600025000060015100006,
  0x60002500006000250000600025000060015100006000450000600045000060007000006002500000600040008540124a0104a12428104280000600040008f4008550124a12428000520000600854,
  0x5200006008540124a0104a12428104280005200006008540124a0104a12428104280005200006000600085405c2c0172a0170a016aa0080a001720000700006000450000600140000060002500006,
  0x700006016aa00072008540174a0172a0170a00a0a000070000600072000060007000072000320000600060000400004000040008540124a0104a12428104280000600040008f4008550124a12428,
  0x85405c2c0172a0170a0168a00a0a0000700006008540172a0170a016aa0142a0000700006016aa00072008540174a0172a016aa0102a0000700006016aa00072008540174a0172a0170a016aa00c0a,
  0x72008540174a0172a016aa0102a000070000600072008540174a0172a0170a016aa00e0a000070000600072008540174a0172a0170a016aa00c0a0000700006000720007000072000320000600060,
  0x4cc010cc000cc00000014cc004cc010cc000cc00470000060005100032000060023000020000600085405c2c0172a0170a016aa0168a0000700006008540172a0170a016aa0142a0000700006,
  0x16aa008500002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x600025000060002500006000700005200006002500000600051000060005100006001110000600051016aa0168a008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec,
  0x8f4008550172a00006000000152c0052c0112c0012c00006000000152c0052c0112c0012c00006006700085405c2c0172a016aa0168a0108a0102a0017200007000060002500006000250000600025,
  0x7000060002500006008f4008550000600025000060002500006000250000600070000520000600060008540172a016aa0108a0102a0000700006016840108a0102a0015200007000060012c00006,
  0x16840108a0122a0015200007000060012c00006008f40085500006000000152c0052c0112c0012c00006000000152c0052c0112c0012c00006006700085405c2c0170a016aa0168a0108a0122a00172,
  0x45000060004500006000700000600040000250005200006000250005200006000250005200006002500144a00006008f4008550124a1242800006000400006000854016aa0108a0122a0000700006,
  0x8f4008550172a00006000000150c0050c0110c0010c00006000000050c0110c0010c00006006700085405c2c0172a0170a016aa0168a0108a001720000700006000450000600045000060004500006,
  0x51000060005100006001000010000006008f4008550000600040008f4008550144a0124a124280000600060008540172a016aa0108a0000700006016840108a0124a1242800007000060010c00006,
  0x50c0110c000000050c0110c000000050c0110c0000600750000250110c000000050c0110c000000050c0110c000000050c0110c000000050c0110c005500144a00006008f4008550124a1242800006,
  0x1000060090c0000600b50001400014000140001400014000140000060015000006000250090c000010000600d0c0090c000250090c000250090c00950008f4008550172a008f4008550170a00000,
  0x124a124280000600040008f4008550144a0124a124280000600140001400000600d0c0090c000060014000d0c0000600001000060090c00006001400000600d0c0090c0000600001000060090c00006,
  0x2000cec018ec008ec00045008ec016aa008500002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00045008ec00a50000cc000400004000040008f4008550144a,
  0x16840102a0080a00152000070000600025008f4008550000600025000900000600071000520000600250000060005100006000510000600051016aa0168a008ec0002000cec018ec008ec00025008ec,
  0xd2c0192c0000600a900002000d2c0192c000250192c0002000d2c0192c00890000250012c000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c0049000025000250002500290,
  0x124281042800006008f4008550104a10428000060005100006008f4008550104a1042800006000400006000060000600000100e6a0e60800006000800002000d2c0192c00006000250192c0000600020,
  0x6000000152c0052c0112c0012c00006006700085405c2c0172a0170a0168a00a0a001720000700006000450000600045000060004500006000450000600070000060025000006008540124a0104a,
  0x104280000600040008f4008550124a124280005200006008540124a0104a1242810428000520000600060008540172a0170a0168a00a0a0000700006008f4008550170a00006000000052c0112c0012c,
  0x8ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00025008ec016aa00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc006700004000040008540124a0104a12428,
  0x172a0170a016aa0168a0000700006000cc000400002000cec018ec008ec0002000cec018ec008ec0002000cec018ec00025008ec0002000cec018ec008ec00045008ec00a50008f400855016aa0168a,
  0x86a086080000600071008ec00a50008540172a0170a016aa0168a0142a00007000060002000cec018ec008ec00025008ec0002000cec018ec008ec0007400855016aa008500172a0170a000cc01744,
  0x600040008540174a0172a0170a016aa00caa0168a0142a00e0a0017200007000060002500006000250000600025000060025000006000b1000060002500e6a0e6080000600071000060007400855,
  0x6000510000600060000400002000cec018ec008ec0002000cec018ec008ec00025008ec0002000cec018ec008ec00060000600002500e6a0e6080000600060000a000074008550000600025008ec,
  0x250144a00006000ec00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec00470008cc0168a008500104a104280000600051,
  0x172a000ec016840148b0124a124280000700006000ec00074008550172a00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a1242800006000ec,
  0x172a0170a016aa0168a0000700006000530000600053000060005300006000510000600250008cc00a50008d400855016aa0168a008cc0002000ccc018cc008cc0124a1242800006000600007400855,
  0x168a008cc00025008cc00074008550168a008500144a0124a0104a12428104280000600040000400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a0000600040008540174a,
  0x124a0104a124281042800006000400004000025008cc00040008540174a0172a0170a016aa0168a0142a00e0a00a0a000520000700006000530000600025000520000600250008cc00a5000854016aa,
  0x4ec010ec00000004ec010ec005500002500006000250000600025000060002500006000450000600150008cc00a5000854016aa0168a008cc0002000ccc018cc008cc00074008550168a008500144a,
  0x16840108b0000700006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00750016840108b0000700006014ec010ec00000004ec010ec00000004ec010ec00000004ec010ec00000,
  0x600cec008ec000060000100006008ec00006001400000600cec008ec000060000100006008ec0000600b500000600025008ec001400000600cec008ec0007400855016aa00074008550168a00950,
  0x172a0170a016aa0168a00c0a00007000060168a00072008540174a0172a0170a016aa0080a00007000060007200006000700007200032000060004000040000400002000ccc018cc008cc0014000140,
  0x20000600085405c2c0172a0170a016aa0080a0000700006008540172a0170a016aa0168a0142a00007000060168a00072008540174a0172a016aa0168a0102a00007000060168a00072008540174a,
  0x20
]
private def s10 : State := State.mk 4 10020635805864053060715948381134004647383290 12278750506818875620766917329520602153987845 3286704543706029962227 12635148 44176846262 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w10 : List Nat := [
  0x144290000700006001560006c000000046c0106c0006c000000046c0106c0006c000000146c0046c0106c0006c004300142a000060002000018000060003100e2a0e208000060003100c2a0c20800006,
  0x200002000018000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00630017440172a0170a016aa0168a
]
private def s11 : State := State.mk 4 10020635805864211517031532176843452445643002 12278750506818875659461988290154475035799301 3286704543706029962227 12635148 44176846262 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w11 : List Nat := [
  0x20
]
private def s12 : State := State.mk 4 10020638464320044630538249455782385921577210 12278750507468071223103870272395974167998213 3286704543706029962227 12635148 44176846262 50312474038 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w12 : List Nat := [
  0x20
]
private def s13 : State := State.mk 4 5839245416363304052381406656751589423862010 16460140896319624629092012014531318919507717 3249225587607052694515 12635148 42952109494 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w13 : List Nat := [
  0x16000006
]
private def s14 : State := State.mk 4 1480908861002183489169356864915645359214842 12452975078682396114062524005361143133548293 3249225587572692956147 12635148 42952076726 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w14 : List Nat := [
  0x16000006
]
private def s15 : State := State.mk 4 5665020844499783559085797674505089276989690 16634365468183145122387620996777819066380037 3249225587572692956147 12635148 42952076726 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w15 : List Nat := [
  0x16000006
]
private def s16 : State := State.mk 4 1393796575070423242522732388952360393658618 12540087364614156360709148481324428099104517 3249225587572156085235 12635148 42952072630 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w16 : List Nat := [
  0x16000006
]
private def s17 : State := State.mk 4 5577908558568023312439173198541804311433466 16721477754114905369034245472741104031936261 3249225587572156085235 12635148 42952072630 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w17 : List Nat := [
  0x16000006
]
private def s18 : State := State.mk 4 19347536633520259789246714 11157179825447422821438968627792932935610117 149019608070066484211 12635148 3510 58902408630 148726874094283391011 292733975779082256 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 5), (0, 10, 0), (0, 11, 1)]
private def w18 : List Nat := [
  0x1c0c00c0c0180c0080c00e0a00c0a00a0a0080a00006
]
set_option maxHeartbeats 0 in
private lemma start0 : ((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).drop 9 = [s6, s7, s10, s11, s12, s13, s14, s15, s16, s17, s18] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates (((c4HiLeaves.drop 5).take 4 ++ subLeaves10 ++ c4HiLeaves.drop 11).drop 9) certs = true := by
  have h0 : chkP s0 2668 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 3004 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2785 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 2920 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 3071 w4 [s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩)
  have h5 : chkP s5 4589 w5 [s0, s1, s2, s4] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_nil _⟩⟩⟩⟩)
  have h6 : chkP s6 2 w6 [s5] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_cons.mpr ⟨r5, List.forall_mem_nil _⟩)
  have h7 : chkP s7 1 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 3525 w8 [] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_nil _)
  have h9 : chkP s9 4129 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 54 w10 [s8, s9] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_nil _⟩⟩)
  have h11 : chkP s11 1 w11 [] = true := by decide +kernel
  have r11 : CanRefute s11 := chkP_sound h11 (List.forall_mem_nil _)
  have h12 : chkP s12 1 w12 [] = true := by decide +kernel
  have r12 : CanRefute s12 := chkP_sound h12 (List.forall_mem_nil _)
  have h13 : chkP s13 2 w13 [] = true := by decide +kernel
  have r13 : CanRefute s13 := chkP_sound h13 (List.forall_mem_nil _)
  have h14 : chkP s14 2 w14 [] = true := by decide +kernel
  have r14 : CanRefute s14 := chkP_sound h14 (List.forall_mem_nil _)
  have h15 : chkP s15 2 w15 [] = true := by decide +kernel
  have r15 : CanRefute s15 := chkP_sound h15 (List.forall_mem_nil _)
  have h16 : chkP s16 2 w16 [] = true := by decide +kernel
  have r16 : CanRefute s16 := chkP_sound h16 (List.forall_mem_nil _)
  have h17 : chkP s17 2 w17 [] = true := by decide +kernel
  have r17 : CanRefute s17 := chkP_sound h17 (List.forall_mem_nil _)
  have h18 : chkP s18 10 w18 [] = true := by decide +kernel
  have r18 : CanRefute s18 := chkP_sound h18 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r7, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_cons.mpr ⟨r11, List.forall_mem_cons.mpr ⟨r12, List.forall_mem_cons.mpr ⟨r13, List.forall_mem_cons.mpr ⟨r14, List.forall_mem_cons.mpr ⟨r15, List.forall_mem_cons.mpr ⟨r16, List.forall_mem_cons.mpr ⟨r17, List.forall_mem_cons.mpr ⟨r18, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 :=
  out0
