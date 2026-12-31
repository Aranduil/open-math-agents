import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

open private State State.mk State.m State.rYes State.rNo State.uYes State.uNo State.rdLo State.rdHi
  State.aMask State.aNo State.aNbr State.aForb State.acCnt State.cap8 State.aEdges
  PackedStream checkStream unpackChunk unpackStream runStep runBranchAW runBranchE
  getAEdge addAEdge setRdLo setRdHi setRNoSameW setANoSameC or12
  runMatchRemAC runMatchRemAW runMatchRemA runBranchTY runBranchTX runBranchTC
  checkStates
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
open private subLeaves9 from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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

private def s0 : State := State.mk 4 4791176391023070802558397773273877814399226 17508209921659857917610094166174762753371909 4430475861986438493171 12635148 43103407542 50312437174 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w0 : List Nat := [
  0x200006016840000700006000b000006001110008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000006000710000600051000060003100e2a0e20800006,
  0x4b00168400007000060168400e0a00007000060168400c0a00007000060000200006016840000700006002b00168400007000060168400007000060168400e0a00007000060168400c0a0000700006,
  0x4ac010ac000ac00000014ac004ac010ac000ac006b000001000060146a00006000ac0002500006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x250146a00006008ac016ca0002001cac008ac008b00000100006000ac0008c0146a00006000ac0002500006000ac00006000ac0172a00000004ac010ac000ac00000004ac010ac000ac00000014ac,
  0x8ac0000100006008ac00006008ac0002000cac018ac008ac00001008ac00855016ca00850000060008c00006000a0000010000600c6a0144a0c60800006008ac000250146a00c6a0c60800006008ac,
  0x8c00025000060008c000060008c00100001000000600040000010000600006008ac000740085500006008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac00a500002500855016ca,
  0xcac018ac008ac00025008ac00855016ca008500008c0170a000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000250000600006,
  0x8ac0002000cac018ac0002000cac018ac008ac000400168400007000060005300006016840000700006000530000600250008ac00a500002500855016ca008ac0000100006008ac00006008ac00020,
  0x2001c8c0088c00a5000c6a0c608000060006000074008550172a0170a0008c00001000060008c000060008c00025000060008c000060008c0172a00040000010000600006008ac000740085500006,
  0x4ac010ac000ac0067000025000060088c0002000c8c0188c0088c0002001c8c0088c0085000025000060088c01854008550172a0146a000060088c0002000c8c0188c0088c0002000c8c0188c0088c,
  0x170a016ca016aa0168a000070000600025000ac0000601854008550172a0146a0000601854008550170a0146a0000600000004ac010ac000ac0146a0000600000014ac004ac010ac000ac00000014ac,
  0xc0a0000700006016840108a00a0a0000700006016840108a0000700006000900000600111000ac0146a0000600000004ac010ac000ac0146a0000600000014ac004ac010ac000ac00470008540172a,
  0x16840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0146a0000700006016840108a0126a0000700006016840108a00e0a0000700006016840108a,
  0x4cc010cc000cc0069000001000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0126a0000700006016840108a00e0a0000700006,
  0x1ccc008cc0002001ccc008cc00040000250000600025000060002500006000250000600250008cc0089000001000cc00894008550172a00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x60012000120000060012000006000400002500006000250000600025000060002500006002500000600131000ac0146a00006001000010000006018540085500006000800002001ccc008cc00020,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000048c0108c0008c000000148c0048c0108c0008c004700146a00006000400006000025000ac,
  0x88c0002000c8c0188c0088c00850000250088c00074008550172a0088c0002000c8c0188c0088c00a500104a1042800006000510000600051000060006000060000600006000074008550172a0170a,
  0x188c0088c00a500089400855016ca0088c000250088c0002000c8c0188c0088c008500172a0124a00006000400004000133000520000700006018540000600052000060025000855016ca0088c00025,
  0x4ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c0002000c8c0188c0088c008500144a0000600040000250088c0002000c8c0188c0088c0002000c8c,
  0x10ac000ac00470008540172a0170a016ca016aa0168a000070000600000014ac000ac00894008550172a00025000ac008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000,
  0x700006016840108a00a0a0000700006016840108a0000700006000900000600111000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac,
  0x16840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0144a0000700006016840108a0000700006016840108a00e0a0000700006016840108a00c0a,
  0x10cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490016840108a0000700006016840108a00e0a0000700006,
  0x800000100006008cc0000100006008cc0000100006008cc0000100006008cc0089000000014cc000cc00894008550172a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x1000000100855000060004000053000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a50000530000600025000520000600025000520000600250000060011100006,
  0xcc00000014cc004cc000cc00000014cc004cc000cc004b00002500894008550000600025000250002500025000b00000600894008550000600071000ac00100001000000600001000060085500006,
  0x14cc000cc0089400855000060000100006000cc008550170a00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc006b000000014cc000cc00025000cc00000014cc004cc,
  0x8cc00052000060089400855000520000600a50000a00005200006000a00005200006000a000006002500000100006008cc0002000ccc018cc008cc0000100006008cc0002000ccc018cc008cc008b0,
  0x6002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500006000000014ac000ac000600006000060000010146a146480000600040000a0008cc00052000060002000ccc018cc,
  0x74008550172a0088c0144a000060002000c8c0188c0088c0002000c8c0188c0088c00a500104a10428000060004000040017240170a016ca016aa0168a0128b000520000700006000530000600053,
  0x4ac010ac000ac00000014ac004ac010ac000ac0047000855016ca0088c00074008550172a0124a000060002000c8c0188c0088c0002000c8c0188c0088c0085000074008550172a0124a00006,
  0xac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700000100006000ac00001000060144a00006000ac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0x4000060017240170a016ca016aa0168a0128b0124b00007000060000100006000ac00133000070000600000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac,
  0x40000400002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500089400855016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c008500172a0144a0124a00006,
  0x8550172a0144a0124a000060008c0170a000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000006,
  0x48c0108c0008c000000148c0048c0108c0008c0047000074008550172a0170a0008c00074008550172a0124a0104a10428000060008c00074008550144a0104a10428000060008c0172a00074,
  0x2000cac018ac008ac00a50008b400855016ca008ac00854008ac00855016ca0002000cac018ac008ac008500172a0144a0124a000060008c000000148c0048c0108c0008c000000048c0108c0008c,
  0xcac018ac008ac00a5000001000060000600855016ca008ac0000100006008ac00855016ca0002000cac018ac008ac008500144a0104a10428000060008c000400002000cac018ac008ac00025008ac,
  0x5100006000510142a00006000400004000074008550172a0144a0124a0104a10428000060006000074008550172a0124a0104a10428000060008c0004000074008550172a008ac00025008ac00020,
  0x67000006002500002000cac018ac008ac0000600001008b5008550170a008ac000060002000cac018ac008ac0000600a50016ca0088c0002000c8c0188c0088c0002000c8c0188c0088c0085000006,
  0x168a00e0a000070000600025000cc0000100006010cc000d5000cc008550170a00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x6000d5000cc0085500006000250000600025000250002500090000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a0170a016ca016aa,
  0x5200006000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00490000250000100006000d5000cc008550000600025000250002500290000250002500001,
  0x6000ec008550172a0014000006000ec000d5000cc008550000600000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006900000100006000ec000010144a14428,
  0xd5000cc0085500006000800000600cec008ec000d5000cc008550000600a90000010000600cec008ec000010000600cec008ec00025008ec000010000600cec008ec008900000100006000ec00001,
  0x800000600cec008ec000d5000cc0085500006000a000006008ec000d5000cc00855000060000100006000d5000cc0085500006000800000600cec008ec000d5000cc0085500006000a000006008ec,
  0x100006010cc000d5000cc008550000600000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000060006000025000cc00080,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a0170a016ca016aa0168a000070000600025000cc0000100006010cc000d5000cc008550172a,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049000025000250002500025000250029000025000250011300007000060002500025000250002500090000cc,
  0xcec008ec0089000025000ec0000100006000ec008550172a00113000070000600000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0069000025000ec00025000ec,
  0xd5000cc0085500006000a000006008ec000d5000cc0085500006000800000600cec008ec000d5000cc008550000600a90000010000600cec008ec000010000600cec008ec00025008ec0000100006,
  0x2500025000250002500090000cc00080000800000600cec008ec000d5000cc0085500006000a000006008ec000d5000cc00855000060000100006000d5000cc0085500006000800000600cec008ec,
  0x10ec000ec00000014ec004ec010ec000ec004900000100006000d5000cc00855000060002500025000250002500290000250000100006000d5000cc00855000060000100006000cc000060085500006,
  0x100006000ec008550000600000004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006900000100006000ec00025000ec00000004ec010ec000ec00000014ec004ec,
  0xcec008ec000d5000cc008550000600a90000010000600cec008ec000010000600cec008ec00025008ec000010000600cec008ec008900000100006000ec0014000006000ec000d5000cc0085500006,
  0x855000060010000006000d5000cc0085500006000a000006008ec000d5000cc0085500006000800000600cec008ec000d5000cc0085500006000a000006008ec000d5000cc00855000060008000006,
  0x188c0088c000600006000060018540085500c6a0c60800006000250000600006000710170a0088c0002000c8c0188c0088c00a50000400006000025000cc00080000800000600cec008ec000d5000cc,
  0x530000600a5000133000520000700006018540000600052000060025000855016ca0088c0002000c8c0188c0088c000250088c00855016ca008500170a0104a000060005100006000400002000c8c,
  0xac0067000025000ac00025000ac00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004700088c00a50000400013300052000060005300006,
  0x88c0006000074008550172a000ac00025000ac00074008550172a00000014ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac,
  0x170a000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700144a1442800006000400002000c8c0188c0088c00074008550172a,
  0x6000250002500025002500008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550172a0170a0008c000000148c0008c00001000950008c,
  0x48c0108c0008c000000148c0048c0108c0008c004700170a0104a0000600060000000148c0008c0004000025016ca008ac00025008ac016ca00850008540172a0170a016ca016aa0168a0142a00007,
  0x108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000074008550172a0124a000060008c000250144a14428000060008c000000148c0008c000000048c0108c0008c00000,
  0x188c0088c0002000c8c0188c0088c0085000006000400006000074008550172a0008c00074008550172a0124a000060008c00074008550172a000000148c0008c000000048c0108c0008c000000048c,
  0x10cc000cc0067000006002500002000cac018ac008ac0000600001008b5008550170a008ac000060002000cac018ac008ac0000600a500000600051016ca0088c0002000c8c0188c0088c0002000c8c,
  0x600025000cc0000100006010cc000d5000cc008550170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x25000060002500090000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470008540172a0170a016ca0168a00a0a00007,
  0xec00000014ec004ec010ec000ec00000004ec010ec000ec00490000250000100006000d5000cc00855000060002500025000250029000025000250000100006000d5000cc00855000060002500025,
  0xd5000cc008550000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec006900000100006000ec000010144a144280005200006000ec00000014ec004ec010ec,
  0x8ec000d5000cc008550000600a90000010000600cec008ec000010000600cec008ec00025008ec000010000600cec008ec008900000100006000ec0000100006000ec008550172a0014000006000ec,
  0x60012000006008ec000d5000cc00855000060000100006000d5000cc0085500006000800000600cec008ec000d5000cc00855000060012000006008ec000d5000cc0085500006000800000600cec,
  0x14cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00670000060006000025000cc00080000800000600cec008ec000d5000cc00855,
  0x16ca016aa0168a00007000060000100006008550172a0124a0005200006000cc0000100006010cc000d5000cc008550172a0000100006010cc000d5000cc008550000600000014cc004cc010cc000cc,
  0x11300007000060002500025000250002500090000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00470008540172a0170a,
  0x6000ec00001000060144a144280005200006000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec004900002500025000250002500025002900002500025,
  0x10000600cec008ec008900000100006000ec0000100006000ec008550172a00113000070000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0069000001,
  0xcec008ec000d5000cc00855000060012000006008ec000d5000cc0085500006000800000600cec008ec000d5000cc008550000600a90000010000600cec008ec000010000600cec008ec00025008ec,
  0xd400855000060144a144280005200006000cc00080000800000600cec008ec000d5000cc00855000060012000006008ec000d5000cc00855000060000100006000d5000cc00855000060008000006,
  0x18ac008ac000060002000cac018ac008ac0000600a50001330005200007000060002500006000250000600250008550170a0104a0000600040000600000100006008550172a0124a0005200006000cc,
  0x25000250002500045000900170a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500004000040017240124a1264900052000060000100006008ac0144a1442800052000060002000cac,
  0x14ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac0049000025016840080a00112000070000600025000250002500045002900002500025016840080a001120000700006,
  0xac00000004ac010ac000ac00000014ac004ac010ac000ac0069000074008550172a0124a00006000ac00001008950144a1442800006000ac0002500006000ac0000600000004ac010ac000ac00000,
  0x89500855016ca018540085500c6a0c6080000600cac008ac0089000074008550172a0124a00006000ac00074008550172a0002500006000ac0000600000004ac010ac000ac00000014ac004ac010ac,
  0xcac008ac000060000100006008ac00006000800000600cac008ac000060000100006008ac00006000800000600cac008ac0000600a90000010000600cac008ac000010000600cac008ac00001008ac,
  0x124a14428000060008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000006000400002000c8c0188c0088c000800008000006,
  0x108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000074008550172a0170a0124a0104a000060008c000250172a0144a,
  0x170a0144a0124a0104a14428000060006000074008550172a0170a0008c00074008550172a0170a0124a0104a000060008c00074008550172a0144a0124a14428000060008c0170a000000148c0048c,
  0x4000074008550172a
]
private def s1 : State := State.mk 4 4791176391023229220197800074280931312226554 17508209921659857956295720393842896344493829 4430475861986438493171 12635148 43120184758 50312437174 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w1 : List Nat := [
  0xcc00000014cc004cc010cc000cc00670016ca008ac000520000600053000060085000053000060002000cac018ac008ac000520000600a50002500000600051000060005100006000510000600031,
  0x16ca016aa0168a0102a00007000060000100006000cc00006000cc00006008b4008550172a008b4008550000600000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x6016840102a00a0a0000700006016840102a0000700006000900000600111000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470008540172a,
  0x10840102a00c0a0000700006010840102a00a0a0000700006010840102a000070000600290016840102a0000700006016840122a0102a0000700006016840102a0000700006016840102a00c0a00007,
  0xcc0146a00006000ec008b4008550172a00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00690010840122a0102a0000700006010840102a0000700006,
  0x6008ec000010146a00e6a0e60800006008ec00a900014000006008ec0000100006008ec008b4008550146a00e6a0e60800006008ec000010146a00e6a0e60800006008ec008900000100006000ec,
  0x6000010000600001000060009000006001310146a00e6a0e60800006008b4008550000600071000cc001000010000006008b40085500006000800000100006008ec008b4008550146a00e6a0e608,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0049000001000060000100006000010000600001000060029000001000060000100006000010000600001,
  0x8ec0002001cec008ec0002001cec008ec00001008ec0089000001000010000600000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec006900000100001000ec,
  0x520002000c8c0188c0088c00a50008540172a0170a016ca016aa0168a00007000060004000060008b4008550150a00006000cc0000600060000600006000120000060012000006000800002001cec,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0067000006000710104a10428000060004000025016ca00006008ac0088c,
  0x148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c0047000074008550172a0008c00001000060008c000060008c0000600074008550172a000000148c,
  0x7000060168400a0a000070000600290016840000700006016840122a0000700006016840102a00007000060168400007000060168400c0a00007000060168400a0a0000700006000900008c00000,
  0xac00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00490016840122a0000700006016840102a00007000060168400007000060168400c0a,
  0x8ac00855016ca0002000cac018ac008ac0089000045000ac00074008550172a00000014ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0069000045,
  0x6000600000100006000060008c00006000800000100006008ac0008c00006008ac00040008d400855016ca008cc0014000006008cc00850016840000700006000450004500250008ac0085400006,
  0x400002001c8c0088c0002001c8c00c8c0188c0088c0002001c8c0088c00a500185400855016ca0088c0002001c8c0088c0002001c8c0088c008500146a00e6a0e60800006008540085500c6a0c608,
  0x2000cac018ac008ac0002000cac018ac008ac00045008ac00a500008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c004700144a00006000600006000060,
  0x6016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a0000700006000900000600111016ca008ac00045008ac00850,
  0x4cc010cc000cc00490016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0144a00007,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0069000000014cc000cc00065000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc,
  0x800000100006008cc0000100006008cc000010146a00e6a146480e60800006008cc000010146a00e6a146480e60800006008cc0089000000014cc000cc008b4008550172a00000004cc010cc000cc,
  0x8c0170a000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c00040001000010000006008b40085500006,
  0x104a104280000600051000060006000074008550172a0170a0008c000000148c0008c000400002000cac018ac008ac0002000cac018ac00025008ac00a50008b400855016ca008ac00025008ac00850,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc006700005200006002500088c00a500089400855016ca0088c00001000060088c000060088c008540088c00855016ca008500000600071,
  0xcc00000014cc004cc010cc000cc00470000740085500006000cc0000100006000cc00006000cc0000600074008550000600000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x16840122a0102a0000700006016840122a0000700006016840122a00c0a0000700006016840122a00a0a000070000600090000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc,
  0x14ec004ec010ec000ec00490016840122a0102a0000700006016840122a0000700006016840122a00c0a0000700006016840122a00a0a000070000600290016840122a00007000060000200006,
  0x70000600000014ec000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec0069000001000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec,
  0x88c00040016840005200007000060006000074008550152a00006000cc00006000800000100006008ec0168400132000070000600855016ca0002000cec018ec008ec0089000001000ec0168400132,
  0x48c0108c0008c00670000000048c0108c0008c000000148c0048c0108c0008c004700146a00e6a0e60800006008540085500c6a0c608000060004000001000060088c000060088c0002000c8c0188c,
  0x8c000000048c0108c0008c000000148c0048c0108c0008c004700144a000060006000060000600006000074008550172a0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x16840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a0000700006000900000600111016ca008ac00065008ac016ca008500008c000000148c0048c0108c,
  0x122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a000070000600290016840108a0144a0000700006016840108a0122a0000700006,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0069000000014cc000cc00065000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a,
  0x8cc000010146a00e6a146480e60800006008cc000010146a00e6a146480e60800006008cc0089000000014cc000cc008b4008550172a00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x2000cac018ac008ac00040008540172a0170a016ca016aa0168a00007000060005300006000530000600250008ac00a50001000010000006008b40085500006000800000100006008cc0000100006,
  0x16ca008500008c0170a000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000000148c0008c000400002000cac018ac008ac,
  0x8c006700104a10428000060006000074008550172a0170a0008c000000148c0008c000400002000cac018ac008ac0002000cac018ac00065008ac00a50008b400855016ca008ac00854008ac00855,
  0x8550172a0008c00074008550124a12428000060008c00074008550172a000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c,
  0x8b400855016ca008ac00025008ac00854008ac00855016ca008500144a000060008c000000148c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074,
  0x2500088c0002000c8c0188c0088c008500104a104280000600051000060005100006000400006000074008550124a12428000060008c000400002000cac018ac008ac00025008ac00065008ac00a50,
  0x2000c8c0188c0088c0002000c8c0188c0088c00a500089400855016ca0088c000400005300006000530000600a50008540172a0170a016ca016aa0168a00052000070000600053000060005300006,
  0xc8c0188c0088c008500002000c8c0188c0088c0002000c8c0188c0088c00a500144a000060004000040008540172a0170a016ca016aa0168a00052000070000600053000060005300006002500088c,
  0xac00894008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00670016ca0088c00020,
  0x111000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016ca016aa0168a000070000600000014ac,
  0x600290016840108a0144a0000700006016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a00007000060009000006,
  0x14cc004cc010cc000cc00000004cc010cc000cc00490016840108a0122a0000700006016840108a0000700006016840108a00c0a0000700006016840108a00a0a0000700006016840108a00007,
  0x89000000014cc000cc00894008550172a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00065000cc00000014cc004cc010cc000cc,
  0x2500025000250002500045000900000600111000060011100006000800000100006008cc0000100006008cc000010146a00e6a146480e60800006008cc000010146a00e6a146480e60800006008cc,
  0x10cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490000250002500025000250002500045002900002500025,
  0x25008cc00025008cc00045008cc000010000600ccc008cc0089000000014cc000cc00894008550172a00894008550170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x800014000006008cc00006000800000600ccc008cc000060008000ccc008cc000060000100006008cc00006000010146a00e6a146480e60800006008cc00006000800000600ccc008cc0000600a90,
  0x148c0048c0108c0008c000000148c0048c0108c0008c006700104a1042800006000400006000000014ac000ac00100001000000600894008550000600100008940085500006008940085500006,
  0x108c0008c0047000074008550172a0008c00074008550124a12428000060008c00074008550172a000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c,
  0x855016ca008ac00025008ac0002000cac018ac008ac008500144a000060008c000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c,
  0x148c0048c0108c0008c000000148c0048c0108c0008c0067000006000400006000074008550124a12428000060008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00a50008b4,
  0x170a0008c00074008550124a0104a1242810428000060008c00074008550144a0124a12428000060008c0170a000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c00000,
  0x2000cac018ac008ac008500144a0124a12428000060008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550172a,
  0x1242810428000060006000074008550124a0104a1242810428000060008c000400002000cac018ac008ac00065008ac0002000cac018ac008ac00a50008b400855016ca008ac00854008ac00855016ca,
  0x700006000b000006001110008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c00470000060007100006000510142a000060004000074008550144a0124a0104a,
  0x7000060168400007000060168400c0a00007000060000200006016840000700006002b0016840142a00007000060168400007000060168400007000060168400c0a0000700006000020000601684,
  0x14ac004ac010ac000ac00000014ac004ac010ac000ac006b000045000ac0002500006000ac00006000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac004b001684,
  0x2500c6a0c60800006008ac0002500e6a0e60800006008ac016ca0002001cac008ac008b000045000ac0002500006000ac00006000ac0172a00000004ac010ac000ac00000004ac010ac000ac00000,
  0x8ac00025008ac00025008ac00a500002500855016ca008ac0002000cac018ac008ac00025008ac00001008ac00855016ca00850000060008c00006000a00000100e6a00c6a0e6080c60800006008ac,
  0x6008ac0002000cac018ac008ac00025008ac00045008ac00a500008c00025000060008c000060008c001000010000006000400002000cac018ac008ac000740085500006008ac0002000cac018ac,
  0x142a0000700006016840142a00c0a00007000060000200006000900000600151016ca008ac0002000cac018ac008ac00025008ac00025008ac016ca008500002000cac018ac008ac0000100006008ac,
  0x142a0000700006016840142a0102a0000700006016840142a0000700006016840142a00c0a00007000060000200006002900000200006016840142a0000700006016840142a0102a000070000601684,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00690008b40085500006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0049001684,
  0x600006000800002000ccc018cc0000100006008cc0000100e6a0e60800006008cc0002000ccc018cc00890001530000700006008b4008550172a0000100006000cc008550170a00000004cc010cc,
  0x855016ca008500008c0170a000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700004000140000060014000006001400000600025,
  0x8ac0002000cac018ac00025008ac000400168400007000060005300006016840000700006000530000600250008ac00a500002500855016ca008ac0002000cac018ac008ac00025008ac00025008ac,
  0xcac018ac008ac0000100006008ac00006008ac0002000cac018ac008ac00025008ac00045008ac00a500008c00025000060008c000060008c0172a000400002000cac018ac008ac000740085500006,
  0x16840142a0102a0000700006016840142a0000700006016840142a00c0a00007000060000200006000900000600151016ca008ac0002000cac018ac008ac00025008ac00025008ac016ca0085000020,
  0x14cc004cc010cc000cc00490016840142a0000700006016840142a0102a0000700006016840142a0000700006016840142a00c0a00007000060000200006002900000200006016840142a0000700006,
  0x4cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00690001530000700006008b40008c0085500006000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x6008540172a0170a000060008c00006000800002000ccc018cc0000100006008cc0000100e6a0e60800006008cc0002000ccc018cc00890008b4008550172a0000100006000cc008550170a00000,
  0x60088c0002000c8c0188c0088c0002001c8c0088c0002001c8c0088c00a5000e6a0e608000060007100c6a0c608000060006000074008550172a0170a0008c000400014000006001400000600140,
  0x250000600250000ac00000014ac004ac010ac000ac00470000060007100006000710002000c8c0188c0088c0002001c8c0088c0002001c8c0088c008500002000c8c0188c0088c01854008550172a,
  0x168a000070000600040000250000600025000060002500006000250000600250000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000040000250000600025000060002500006,
  0x10ac000ac00470008540172a0170a016ca016aa0168a000070000601854008550172a00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700000600060008540172a0170a016ca016aa,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000006000600012000120000060012000006000400002500006000250000600025000060002500006002500000600131000ac00000014ac004ac,
  0x16840108a00a0a0000700006016840108a0000700006000900000600111000ac00000014ac004ac010ac000ac00470008540172a0170a016ca016aa0168a000070000601854008550170a00000014ac,
  0x700006016840108a00a0a0000700006016840108a000070000600290016840108a0142a0000700006016840108a0126a0000700006016840108a00e0a0000700006016840108a00c0a0000700006,
  0x69000001000cc00025000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00490016840108a0126a0000700006016840108a00e0a0000700006016840108a00c0a,
  0x1ccc008cc00040000250000600025000060002500006000250000600250008cc0089000001000cc00894008550172a00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x48c0108c0008c00670000000048c0108c0008c000000148c0048c0108c0008c0047000006000400006000060001000010000006018540085500006000800002001ccc008cc0002001ccc008cc00020,
  0x670000000048c0108c0008c000000148c0048c0108c0008c0047000e6a0e60800006000600006000060008540172a0170a0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c,
  0x88c0002000c8c0188c0088c008500000600051000060006000060000600006000074008550172a0170a0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c,
  0x8550172a0124a00006000400013300052000060005300006000530000600a50001330005200007000060185400006000520000600250008550104a104280000600051016ca0088c0002000c8c0188c,
  0xac008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac006700144a144280000600894,
  0xac00000014ac004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a0170a016ca016aa0168a0142a000070000600000014ac000ac00894008550172a00025,
  0x700006016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a0000700006000900000600111000ac00000014ac004ac010ac,
  0x6016840108a0142a0000700006016840108a0142a00c0a0000700006016840108a0142a00a0a0000700006016840108a0142a000070000600290016840108a0142a0000700006016840108a0142a,
  0x4cc010cc000cc00000004cc010cc000cc0069000000014cc000cc00025000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00490016840108a0142a00007,
  0x600250000060011100006000800000100006008cc0000100006008cc0000100006008cc0000100006008cc0089000000014cc000cc00894008550172a00000014cc004cc010cc000cc00000014cc,
  0x600001000060085500006001000000100855000060004000053000060002000ccc018cc008cc00052000060002000ccc018cc008cc000520000600a5000053000060002500052000060002500052,
  0xcc00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc004b0000250000600894008550000600025000250002500025000b00000600894008550000600071000ac0010000100,
  0xccc018cc008cc008b000000014cc000cc0089400855000060000100006000cc008550170a00000014cc004cc000cc00000014cc004cc000cc00000014cc004cc000cc006b000000014cc000cc00025,
  0x60002000ccc018cc008cc00052000060089400855000520000600a50000a00005200006000a00005200006000a000006002500002000ccc018cc008cc0000100006008cc0000100006008cc00020,
  0x4500006000450009000006002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a500006000000014ac000ac0006000060000600000100e6a0e6080000600040000a0008cc00052,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc004900168400a0a0080a0013200007000060004500045000450004500290000450168400a0a0080a001320000700006000450004500045,
  0x10cc000cc00000014cc004cc010cc000cc0069000074008550104a104280005200006000cc0002500006000cc0088c000060005300006000cc00000014cc004cc010cc000cc00000014cc004cc010cc,
  0x70000600ccc008cc0089000074008550104a104280005200006000cc0002500006000cc0088c0000600074008550170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x60000100006008cc0088c00006000800000600ccc008cc0088c0000600a90000010000600ccc008cc00025008cc00001008cc0188c0089500855016ca016840128b00c8b00e6a00c6a0e6080c608,
  0x400002000c8c0188c0088c00040017240170a016ca016aa0168a0128b0000700006000530000600080000800000600ccc008cc0088c00006000800000600ccc008cc0088c000060000100006008cc,
  0x8550172a000000148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700104a1042800006,
  0x148c0008c000000048c0108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550172a0008c00074008550172a0124a000060008c00074,
  0x60008c0004000074008550172a008ac00025008ac0002000cac018ac008ac00a5000001000060000600855016ca008ac00025008ac0002000cac018ac008ac008500144a14428000060008c00000,
  0x108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c006700172a0144a0124a14428000060006000074008550172a0124a,
  0x108c0008c000000148c0048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c0047000074008550170a0008c000000148c0008c000000148c0008c00074008550170a000000048c,
  0x148c0008c000000148c0008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00a50008b400855016ca008ac00025008ac0002000cac018ac008ac008500008c000000048c,
  0x124a14428000060008c0170a000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c000000148c0048c0108c0008c00670000060004000060,
  0x148c0048c0108c0008c0047000074008550172a0170a0008c00074008550172a0124a0104a10428000060008c00074008550144a0104a1442810428000060008c0172a00074008550172a0144a,
  0x8b400855016ca008ac00854008ac00855016ca0002000cac018ac008ac008500172a0144a0124a14428000060008c000000148c0048c0108c0008c000000048c0108c0008c000000048c0108c0008c,
  0x600855016ca008ac0000100006008ac00855016ca0002000cac018ac008ac008500144a0104a1442810428000060008c000400002000cac018ac008ac00025008ac0002000cac018ac008ac00a50,
  0x74008550172a0144a0124a0104a1442810428000060006000074008550172a0124a0104a10428000060008c0004000074008550172a008ac00025008ac0002000cac018ac008ac00a500000100006,
  0x4000040
]
private def s2 : State := State.mk 4 4791176391672266366200277448546467557495034 17508209921659857917610096472017771967196933 4430476073075491156979 12635148 43122245046 50310372790 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w2 : List Nat := [
  0x16aa0168a0000700006008ac0002000cac018ac008ac0002000cac018ac008ac00025008ac0002000cac018ac008ac00a500008c000000048c0108c0008c000000148c0048c0108c0008c0063000006,
  0x25000320000600030016ca016aa008ac008540172a0170a016ca016aa0168a0000700006008ac0002000cac018ac008ac00025008ac016aa0002000cac018ac008ac00850008540172a0170a016ca,
  0x4cc010cc000cc00000004cc010cc000cc00470016a40168a0a6090000700006000b6000320000600030002300004000020000250007200032000060002500032000060023000025000720003200006,
  0x8ec0002000cec018ec008ec0002000cec018ec008ec0002000cec018ec008ec00045008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x5100006000510000600051016ca008ec0002500006008ec00006008ec0002000cec018ec008ec00045008ec016ca016a40168a0000700006008ec0002000cec018ec008ec00850000250000600006,
  0x112c0012c0000600670008540172a016ca016aa0168a0102a00a0a001720000700006000250000600025000060002500006000250000600025000060007000006000520000600250000060005100006,
  0x7000006000520000600060008540172a016ca0168a0102a00a0a0000700006008f4008550172a00006000000152c0052c0112c0012c00006000000152c0052c0112c0012c00006000000152c0052c,
  0x52c0112c0012c00006000000152c0052c0112c0012c0000600670008540170a016ca016aa0168a0122a00a0a0017200007000060002500006008f40085500006000250000600025000060002500006,
  0x250002500006002900144a00006008f4008550124a12428000060004000060008540170a016ca0168a0122a00a0a0000700006008f40085500006000000152c0052c0112c0012c00006000000152c,
  0x110c0010c000000150c0050c0110c0010c0000600690000000150c0010c000250010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00490000250002500025,
  0x800008000006000900000100006000060090c000010000600d0c0090c000250090c0168400007000060090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000150c0050c,
  0x60008000001000060090c00006000800000600d0c0090c000060008000d0c00006000800000600d0c0090c0000600001000060090c0000600001000060090c0000600a9000080000800008000080,
  0x250010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00490000250002500025000250002500006002900144a00006008f4008550124a124280000600051,
  0x90c0168400007000060090c00890008f4008550172a008f4008550170a000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c,
  0x6000800000600d0c0090c0000600001000060090c0000600001000060090c0000600a9000080000800008000080000800008000006000900000100006000060090c000010000600d0c0090c00025,
  0x6002900144a00006008f4008550124a12428000060005100006000510000600040008f4008550144a0124a12428000060008000001000060090c00006000800000600d0c0090c000060008000d0c,
  0x150c0050c0110c0010c0000600690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004900002500025000250002500025,
  0x6000900000100006000060090c000010000600d0c0090c000250090c0168400007000060090c00890008f4008550172a008f4008550170a000000150c0050c0110c0010c000000050c0110c0010c,
  0x1000060090c00006000800000600d0c0090c000060008000d0c00006000800000600d0c0090c0000600001000060090c0000600001000060090c0000600a90000800008000080000800008000080,
  0x9000006000710144a00006008f4008550124a12428000060005100006000510000600051000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a124280000600080,
  0x150c0050c0010c000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c004900002500025000250002500025,
  0x670000060004000080000520000600080000520000600080000060025000001000060090c0002000d0c0190c0090c000250090c0168400007000060090c00890008f4008550172a008f4008550170a,
  0x730000600040000250005200006000250005200006000250005200006002500000600070008540172a0170a016ca0168a00a0a000070000600073000060007300006000000050c0110c0010c00006,
  0x8550144a0124a124280000600040008f4008550144a0124a1242800006000600006000060000010146a146480000600060016a40168a00a0a001720000700006000730000600073000060007300006,
  0x4cc010cc000cc00670008540172a0152a0170a0150a014ea016ca016aa0168a0148a001520000700006000cc00040000400004000040008f4008550144a0124a12428000060004000040008f4,
  0x8ec0002000cec018ec008ec0085412429008f5008ec00855016ca016a4010ab0168a0000700006008ec0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc,
  0x8f500006008ec0002000cec018ec008ec0002000cec018ec0002000cec018ec008ec00045008ec00045008ec0002000cec018ec008ec00a50008f400855016ca008ec0000100006008f5008ec00006,
  0x10ec000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008cc0002000ccc018cc008cc00a5000032000060006000074008550172a0170a000cc000400000100006,
  0x6000530000600053000060005300006000530000600850008540172a0170a016ca016aa0168a00007000060005300006000450000600053000060005300006000530000600250000ec00000004ec,
  0x6000710172a0170a000ec016a40168a0000700006000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec00670016a40168a0000700006000ec0004000045016ca016aa0090c,
  0x192c0092c0000600890001400012c00006000250012c00001000060052c0012c00690000250002500025000900007200006000700000600071000060007100006000740085500c6a0c6080000600071,
  0x2001d2c00d2c0192c0092c0002001d2c00d2c0192c0092c000250092c00a9000001000060092c000060002001d2c00d2c0192c0092c0007400855016ca01684000b200007000060002001d2c00d2c,
  0x250007400855000060009000072000060008000001000060012c0000600080000060052c0012c00006000800052c00006004900008000080000800008000080000060029000001000060092c00006,
  0x7400855000060002001d2c00d2c0192c0092c0000600890001400012c00006000250012c00001000060052c0012c00690000250012c00001000060052c0012c00001000060052c0012c0049000025,
  0x74008550000600074008550000600074008550000600074008550000600a900008000080000800008000080000060029000001000060092c000060002001d2c00d2c0192c0092c000740085500006,
  0x16aa0002001d0c00d0c0190c0090c00006008900168400007000060010c00006000250010c000250010c00001000060050c0010c006900002500025000250002500025000900146a000060006000080,
  0x1d0c0090c0002000d0c0190c0090c0002001d0c00d0c0190c0090c0002001d0c00d0c0190c0090c000250090c00a900002001d0c0090c0002001d0c00d0c0190c0090c0007400855016ca0007400855,
  0x600001000060010c0000600001000060010c0000600080000060050c0010c0000600080000060050c0010c00006000800050c0000600490000800008000080000800008000080000060029000020,
  0x16aa0002001d0c00d0c0190c0090c00006008900168400007000060010c00006000250010c00001000060050c0010c0069000025000250002500025000900146a00006000600008000001000060010c,
  0x80000800008000006002900002001d0c0090c0002001d0c00d0c0190c0090c0002000d0c0190c0090c000250090c00a900002001d0c0090c0002000d0c0190c0090c0007400855016ca0007400855,
  0x6000740085500c6a0c60800006000600008000001000060010c0000600001000060010c0000600080000060050c0010c0000600080000060050c0010c00006000800050c00006004900008000080,
  0x10c000000050c0110c0010c0069000001000060010c00006000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c00490000250002500025000250029000006000510146a,
  0x90c00006000250090c0000600a90000800008000080000800008000006000900002001d0c0090c0002001d0c00d0c0090c0007400855016ca0007400855016aa0089000001000060010c0000600025,
  0x172a0170a016ca016aa0168a0146a0000700006000530000600053000060002000d0c0190c0090c000060085000006000800002001d0c0090c000060002001d0c00d0c0090c000060002001d0c00d0c,
  0x144a146480000600040008540172a0170a016ca016aa0168a0146a001720000700006000530000600053000060006000025000720000600025000720000600025000720000600070000060025000854,
  0xec00470008cc016aa0002000ccc018cc008cc00850008540172a0170a016ca016aa0168a0000700006008cc0002000ccc018cc008cc0002000ccc018cc008cc000600006000060000400004000001,
  0xec0170a00000004ec010ec000ec00000004ec010ec000ec00670016a40168a0000700006000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec00000004ec010ec,
  0x4ec010ec000ec00670016ca016aa008cc008540172a0170a016ca016aa0168a0000700006008cc0002000ccc018cc008cc0006000074008550172a0170a000ec016a40168a0000700006000ec00045,
  0x4ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca016aa0168a0000700006001530000700006000ec008d4008550170a00000004ec010ec000ec00000,
  0x12c00006000250012c000000152c0052c0112c0012c000000152c0052c0112c0012c00490000250002500025002900005200006002500000600051000060005100006000510000600051000ec00000,
  0x800000600090001400092c00006000010000600d2c0092c000250092c0089000001000060012c00006008d4008550172a01684001120000700006000000152c0052c0112c0012c006900000100006,
  0x152c0052c0112c0012c00490008d400855000060002500025002900005200006000800008000d2c00006000800000600d2c0092c0000600001000060092c0000600a9000080000800008000080,
  0xd2c0092c000250092c0089000001000060012c00006008d40085500006008d40085500006000000152c0052c0112c0012c0069000001000060012c00006000250012c000000152c0052c0112c0012c,
  0x2900144a00006008d4008550124a12428000060004000080008d40085500006008d40085500006008d4008550000600a9000080000800008000080000800000600090001400092c000060000100006,
  0x150c0010c008d4008550172a008d4008550170a000000050c0110c0010c00690000000150c0010c000250010c000000050c0110c0010c000000150c0050c0110c0010c0049000025000250002500025,
  0xd0c00006000800000600d0c0090c0000600001000060090c0000600a90000800008000080000800008000006000900168400007000060090c00006000010000600d0c0090c000250090c0089000000,
  0x150c0050c0110c0010c004900002500025000250002500025002900144a00006008d4008550124a124280000600051000060008000001000060090c00006000800000600d0c0090c0000600080,
  0x250090c00890000000150c0010c008d4008550172a008d4008550170a000000150c0050c0110c0010c00690000000150c0010c000250010c000000150c0050c0110c0010c000000050c0110c0010c,
  0x600d0c0090c0000600001000060090c0000600001000060090c0000600a9000080000800008000080000800008000006000900168400007000060090c00006000010000600d0c0090c000250090c,
  0x600051000060004000040008d4008550144a0124a124280000600040008d4008550144a0124a12428000060008000001000060090c00006000800000600d0c0090c000060008000d0c0000600080,
  0x690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c00490000250002500025000250009000006000710144a00006008d4008550124a1242800006000510000600051,
  0x520000600080000520000600080000060025000001000060090c000060002000d0c0190c0090c000250090c00890000000150c0010c008d4008550172a008d4008550170a000000150c0050c0010c,
  0x2000d0c0190c008b0000000150c0010c000250010c000000150c0050c0110c0010c000000050c0110c0010c004b000025000250002500025002b000025000250002500025000b0000060004000080,
  0x600006000060000a000001000060190c000060002000d0c0190c000060002000d0c0190c000060002000d0c0190c000060002000d0c0190c0000600ab000001000060190c000060002000d0c0190c,
  0x30016a40168a0a6090000700006000b6000200004000060001530000700006000ec0004000040000400004000040008d4008550144a0124a124280000600040008d4008550144a0124a1242800006,
  0xcec018ec008ec00045008ec00045008ec0002000cec018ec008ec00a50000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700003200006,
  0x6008ec0002000cec018ec008ec00045008ec016ca016a40168a0000700006008ec0002000cec018ec008ec00850000250000600006008ec0002000cec018ec008ec0002000cec018ec008ec00020,
  0x168a0102a00a0a001720000700006000250000600025000060002500006000250000600270000060005200006002500000600051000060005100006000510000600051016ca008ec0002500006008ec,
  0x16ca0168a0102a00a0a0000700006008f4008550172a00006000000152c0052c0112c0012c00006000000152c0052c0112c0012c00006000000152c0052c0112c0012c000060067001704016ca016aa,
  0x6000000152c0052c0112c0012c0000600670008540172a0170a016ca016aa0168a0122a00a0a0017200007000060002500006000250000600025000060027000006000520000600060008540172a,
  0x900144a00006008f4008550124a12428000060004000060008540170a016ca0168a0122a00a0a0000700006008f40085500006000000152c0052c0112c0012c00006000000152c0052c0112c0012c,
  0x50c0110c0010c0000600690000000150c0010c000250010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c0049000025000250002500025000250002500006,
  0x100006000060090c000010000600d0c0090c000250090c0168400007000060090c00890008f4008550172a008f4008550170a000000050c0110c0010c000000150c0050c0110c0010c000000150c,
  0x60090c00006000800000600d0c0090c000060008000d0c00006000800000600d0c0090c0000600001000060090c0000600001000060090c0000600a9000080000800008000080000800000600290,
  0x50c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0049000025000250002500025000250002500006000900144a00006008f4008550124a124280000600051000060008000001,
  0x90c00890008f4008550172a008f4008550170a000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c000250010c000000150c,
  0xd0c0090c0000600001000060090c0000600001000060090c0000600a90000800008000080000800008000006002900000100006000060090c000010000600d0c0090c000250090c016840000700006,
  0x8f4008550124a1242800052000060005100006000510000600040008f4008550144a0124a12428000060008000001000060090c00006000800000600d0c0090c000060008000d0c000060008000006,
  0x12c00006000000152c0052c0112c0012c000060067001704016ca016aa0168a0102a00a0a0017200007000060002500006000250000600025000060002500006002700005200006002500144a00006,
  0x600025000060002500006000250000600270000520000600060008540172a016ca0168a0102a00a0a0000700006008f4008550172a00006000000152c0052c0112c0012c00006000000052c0112c,
  0x6008f40085500006000000152c0052c0112c0012c00006000000052c0112c0012c00006000000152c0052c0112c0012c0000600670008540172a0170a016ca016aa0168a0122a00a0a0017200007,
  0x12428000060005100006000510000600051000060004000040008f4008550144a0124a124280000600040008f4008550144a0124a12428000060004000060008540170a016ca0168a0122a00a0a00007,
  0x150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c00490000250002500025000250002500025000060009000006000710144a00006008f4008550124a,
  0x60025000001000060090c0002000d0c0190c0090c000250090c0168400007000060090c00890008f4008550172a008f4008550170a000000150c0050c0010c000000150c0050c0010c0069000000,
  0x5200006002500000600270008540172a0170a016ca0168a00a0a000070000600073000060007300006000000050c0110c0010c0000600670000060004000080000520000600080000520000600080,
  0x40008f4008550144a0124a1242800006000600006000060000010146a146480000600060016a40168a00a0a0017200007000060007300006000730000600073000060004000025000520000600025,
  0x8540172a0152a0170a0150a014ea016ca014aa0168a0148a001520000700006000cc00040000400004000040008f4008550144a0124a12428000060004000040008f4008550144a0124a1242800006,
  0x85412429008f5008ec00855016ca016a4010ab0168a0000700006008ec0002000cec018ec008ec00850000cc0170a00000004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00670,
  0x18ec008ec0002000cec018ec0002000cec018ec008ec00045008ec00045008ec0002000cec018ec008ec00a50008f400855016ca008ec0000100006008f5008ec00006008ec0002000cec018ec008ec,
  0xc0a00a0a000070000600072008540172a0170a016aa00c0a0080a000070000600072000700007200032000060006000074008550172a0170a000cc000400000100006008f500006008ec0002000cec,
  0x60008540172a0170a016ca0168a00c0a0000700006008540172a016aa0168a0102a00c0a000070000600072008540172a0170a016aa0168a00e0a00c0a000070000600072008540172a0170a0168a,
  0x8540172a0170a016ca016aa0168a00e0a000070000600072008540172a0170a016ca0168a00a0a000070000600072008540172a0170a016ca016aa0080a00007000060007200070000720003200006,
  0x200002000060008540172a0170a016ca0168a0000700006008540172a016ca016aa0168a0102a000070000600072
]
private def s3 : State := State.mk 4 4791179050128257897346397028492454531256570 17508209921659857956295722699685905558318853 4485816094190387278835 12635148 44328107446 50312469942 2658636989623389393251 292733975779082780 16334882840200831162114884963922618649604 83441912337585486388456585334620928 18253611603 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2), (1, 3, 0)]
private def w3 : List Nat := [
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a50000060005100006000510000600051016a40168a0a6090000700006000b6000320000600230,
  0x8cc0006000074008550172a0170a000ec00025000ec00025000ec0170a00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000025000ec00045000ec00000004ec010ec000ec00000,
  0x50c0110c0010c006700144a144280005200006008f4008550104a10428000520000600051016ca008ec000060002000cec018ec008ec0000600850002500002000ccc018cc008cc0002000ccc018cc,
  0x150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a0170a016ca0168a0142a00a0a0000700006000000150c0010c008f4008550170a000000150c0050c0110c0010c000000150c,
  0x150c0010c00060008540172a0170a016ca016aa0168a0142a00a0a001720000700006000250000600025000060002500006002700010c000000050c0110c0010c000000150c0050c0110c0010c00000,
  0x10c00053000060010c000250010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008ec0000600850000400006000000,
  0x60006000074008550172a000060010c00053000060010c00053000060010c0172a0168400007000060010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c006700005300006,
  0x150c0050c0110c0010c004700144a144280005200006008f4008550124a124280005200006008f4008550168400a0a000070000600116000520000600051016ca008ec000060002000cec018ec008ec,
  0x110c0010c000000150c0050c0110c0010c00670000000150c0010c000250010c000250010c000000050c0110c001150010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c00000,
  0x40008540172a0170a016ca016aa0168a00007000060004000060008540172a016ca0168a0142a0102a00a0a0000700006000000150c0010c008f4008550172a008f40085500006000000150c0050c,
  0x50c0110c0010c000000150c0050c0110c0010c00470000520000600250008cc00a50008d400855016ca008cc0002000ccc018cc008cc00854008cc00855016ca008500104a10428000060005100006,
  0x150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000250010c000450010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c,
  0x144a1442800006000400002000ccc018cc008cc0002000ccc018cc008cc00040008540172a0170a016ca016aa0168a000520000700006000600007400855000060010c000250010c000740085500006,
  0x2000cec018ec008ec0002000cec018ec008ec00045008ec00a50000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00470,
  0x250010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00490000250000600025000250002500025000250000600090016ca008ec00025008ec016ca00850,
  0x250090c016840142a00007000060090c00890000000150c0010c008f4008550172a008f4008550170a000000150c0050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c,
  0xd0c0090c000060008000d0c0000600001000060090c0000600001000060090c0000600001000060090c0000600a9000080000800008000080000800000600290000010000600d0c0090c000250090c,
  0x8ec00001008f5008ec00855016ca00850000cc0170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0004000080000800000600d0c0090c000060008000006,
  0x14cc004cc010cc000cc006700104a10428000060006000074008550172a0170a000cc00000014cc000cc000400002000cec018ec008ec0002000cec018ec00025008ec00a50008f400855016ca,
  0x14cc004cc010cc000cc00000014cc004cc010cc000cc0047000074008550172a000cc00074008550124a1242800006000cc00074008550172a00000014cc000cc00000014cc004cc010cc000cc,
  0x25008ec00025008ec00a50008f400855016ca008ec00025008ec00854008f5008ec00855016ca008500144a1442800006000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc,
  0x520000600051016ca008ec000060005300006016840102a0000700006008ec000060085000250000060005100006000400006000074008550124a1242800006000cc000400002000cec018ec008ec,
  0x142a0102a00a0a0000700006000000150c0010c008f4008550172a008f40085500006000000050c0110c0010c000000150c0050c0110c0010c006700144a144280005200006008f4008550124a12428,
  0x250000600025000060002500006002700010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470008540172a016ca0168a,
  0x172a0170a016ca016aa0168a0142a0102a00a0a001720000700006000250000600025000060002500006002700010c0006001704016ca016aa0168a0142a0102a00a0a0017200007000060002500006,
  0x10c000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c00470008ec0000600a5000060000000150c0010c0006000854,
  0x124a1242800052000060010c00053000060010c0172a0168400007000060010c00006000000050c0110c0010c000000150c0050c0110c0010c00670000250124a1242800052000060010c0005300006,
  0xa50016ca008cc0002000ccc018cc008cc016840000700006008cc00850008540172a0170a016ca016aa0168a000070000600040000530000600053000060006000074008550172a000060010c00025,
  0x14cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700104a104280000600040000400002000cec018ec008ec000060002000cec018ec008ec00006016840000700006008ec00006,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000074008550172a000cc00074008550124a1242800006000cc00074008550172a00000,
  0x6000cc000400002000cec018ec008ec00025008ec00025008ec00a50008f400855016ca008ec00025008ec016840142a0000700006008ec008500144a1442800006000cc00000014cc000cc00000,
  0x124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000004cc010cc000cc00000014cc004cc010cc000cc0067000006000400006000074008550124a12428,
  0x144a0124a144281242800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000074008550172a0170a000cc0007400855,
  0x8550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec00025008ec00a50008f400855016ca008ec00854008f5008ec00855016ca016840142a0000700006008ec00850,
  0x8cc008500002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000006000510000600051000060004000074008550144a0124a0104a144281242810428000060006000074,
  0xec008d4008550170a00000014ec004ec010ec000ec00000004ec010ec000ec006700144a1442800006008d4008550104a104280000600051016ca008cc0002000ccc018cc008cc0002000ccc018cc,
  0xec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca0168a0142a00a0a000070000600000014ec,
  0x50c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c0010c004900002500006000250002500025000250002500006000900000600071,
  0x60008000052000060008000006002500002000d0c0190c0090c000250090c000250090c016840142a00007000060090c00890000000150c0010c008d4008550172a008d4008550170a000000150c,
  0x100e6a0e6080000600060016a40168a0142a00a0a0017200007000060007300006000730000600073000060004000025000520000600025000520000600250000060027000006000400008000052,
  0x8550124a1242800006000cc00074008550172a00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006700104a1042800006000400006000000014ec000ec000600006000060,
  0x8500144a1442800006000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc0047000074008550172a000cc00074,
  0x67000006000400006000074008550124a1242800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855016ca008ec00025008ec0002000cec018ec008ec,
  0x47000074008550172a0170a000cc00074008550124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x8ec00855016ca0002000cec018ec008ec008500144a0124a144281242800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc,
  0x104a144281242810428000060006000074008550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855016ca008ec00854008f5,
  0x74008550124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000004cc010cc000cc00000004cc010cc000cc00670000060004000074008550144a0124a,
  0x18ec008ec008500144a0124a144281242800006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc0047000074008550172a0170a000cc,
  0x74008550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855016ca008ec016a40168a0142a0000700006008ec0002000cec,
  0x7000060004500090008ec000060085001684000070000600116002500000600051000060005100006000510003200006000400004000074008550144a0124a0104a1442812428104280000600060,
  0x69000053000060010c00053000060010c000450010c000000050c0110c000000150c0050c0110c0010c000000150c0050c0110c0010c0049000045000450004500290000450004500045016840080a,
  0x60090c0000600a90000010000600d0c0090c000250090c016aa0089000053000060010c00053000060010c0172a0168400e0a00007000060010c000000050c0110c000000150c0050c0110c0010c,
  0x855016ca016aa008ec000060002000cec018ec008ec0000600080000800000600d0c0090c00006000800000600d0c0090c00006000800000600d0c0090c000060168400007000060002500c6a0c608,
  0x10c000000050c0110c000000150c0050c0110c0010c000000150c0050c0110c0010c0049000045000450004500290000450004500045016840080a00007000060004500090008ec0000600a50008f4,
  0x1242800052000060010c00053000060010c0172a0168400e0a00007000060010c000000050c0110c000000150c0050c0110c0010c00690000250124a1242800052000060010c00053000060010c00045,
  0x90c00006000800000600d0c0090c00006000800000600d0c0090c000060002500c6a0c608000060090c0000600a90000010000600d0c0090c016840000700006000250090c016aa00890000250124a,
  0x60002000cec018ec008ec0000600850008cc00a50008540172a0170a016ca016aa0168a0000700006000400002000cec018ec008ec000060002000cec018ec008ec0000600080000800000600d0c,
  0x50c0110c0010c000000150c0050c0110c0010c00670000250010c000250010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470016ca016aa008ec,
  0x16ca008500104a10428000060005100006000400002000ccc018cc008cc0002000ccc018cc008cc0004000060008540172a0170a016ca016aa0168a00e0a0000700006000250010c008f4008550170a,
  0x470000520000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc000400005300006000530000600a50016c4016aa0168a00c8b000520000700006000530000600250008cc,
  0x150c0050c0110c0010c00670000250010c000450010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c,
  0x700006016840122a00c0a0000700006016840122a00a0a0000700006000900000600071000060010c000250010c0168400007000060010c00006000000150c0010c000000150c0050c0110c0010c,
  0x122a0102a0000700006016840122a00c0a0000700006016840122a00a0a000070000600290016840142a0122a0000700006016840122a0000700006016840122a0102a0000700006016840122a00e0a,
  0x12c000000152c0052c0112c0012c00690000250012c016840013200007000060012c000000152c0012c000000152c0052c0112c0012c000000052c0112c000000152c0052c0112c0012c0049001684,
  0x10000600001000060027000e6a0e60800006000740085500a6a0a6080000600080000250092c0007400855016ca0007400855016aa00890000250012c016840013200007000060012c000000152c,
  0x250008cc00a500144a1442800006000400002000ccc018cc008cc0002000ccc018cc008cc00040008540172a0170a016ca016aa0168a00052000070000600060000600006000060000600000100006,
  0x150c0050c0110c0010c00670016aa00006008ec00052002500002000ccc018cc008cc00025016ca016aa00006008ec00052008540172a0170a016ca016aa0168a0142a00007000060005300006,
  0x10c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a0170a016aa0168a0142a00c0a0000700006000000150c0010c008f4008550170a000000150c0050c0110c0010c,
  0x60000000150c0010c00060008540172a0170a016ca016aa0168a0142a00c0a001720000700006000250000600025000060002500006002700010c000000150c0050c0110c0010c000000050c0110c,
  0x142a0102a0000700006000000150c0010c008f4008550172a008f40085500006000000150c0050c0110c0010c000000150c0050c0110c0010c00670016ca016aa008ec0005200006000530000600850,
  0x600025000060002500006002700010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a016ca016aa0168a,
  0x8540172a0170a016ca016aa0168a0142a0102a001720000700006000250000600025000060002500006002700010c0006001704016ca016aa0168a0142a0102a001720000700006000250000600025,
  0x60005300006000530000600850002500124a1242800006000510104a104280000600040008540172a0170a016ca016aa0168a0142a00c0a0005200007000060004000060000000150c0010c00060,
  0x110c0010c000000150c0050c0110c0010c00470008540172a0170a016ca016aa0168a00e0a00c0a00172000070000600025000250002500270008ec000520000600a5000854016aa00006008ec00052,
  0x8540172a0170a016ca016aa0168a0000700006000400002000cec018ec008ec000520000600060000010010c000000150c0010c000000050c0110c0010c000000050c0110c0010c000000150c0050c,
  0x4cc010cc000cc00000014cc004cc010cc000cc004700144a14428000060004000854016ca016aa008cc0002000ccc018cc008cc000400005300006000530000600a50008cc0007400855016ca00850,
  0x18ec008ec00025008ec00025008ec00a50008f400855016ca016aa008ec00025008ec00025008ec016ca00850000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x168a0128b0142a0000700006016840142a00007000060004500250000cc0172a00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc000400002000cec,
  0x16ca016aa0168a0142a000070000600025008ec0007400855016ca008500172a000cc00000014cc000cc0004000854016ca016aa008ec00025008ec0007400855016ca00850017240170a016ca016aa,
  0x60004000060000400002000cec018ec008ec00025008ec00040008540172a0170a016ca016aa0168a0142a00e0a0017200052000070000600025000520000600250008ec00a50008540172a0170a,
  0x144a1442800006000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa008500104a104280000600051,
  0x172a000ec00074008550124a1242800006000ec00074008550172a00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a1242800006000ec00025,
  0x50c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a1242800006000600007400855,
  0x150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000250124a1242800052000060010c00053000060010c000000150c0010c000000150c0050c0110c0010c00000,
  0x168400e0a00c0a00007000060168400c0a00007000060168400c0a00a0a00007000060009000006000710005200006000510172a0010c000250124a1242800052000060010c00053000060010c0172a,
  0x52c0112c0012c000000052c0112c0012c000000052c0112c00490016840102a00c0a00007000060168400c0a00a0a000070000600290016840142a00c0a0000700006016840102a00c0a0000700006,
  0x85500c6a0c6080000600080000250092c0007400855000060007400855016aa00890000250012c000000152c0012c000000152c0052c0112c0012c00690000250012c000000152c0012c000000152c,
  0xccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a00007000060005300006000600005300006000600006000060000010000600001000060027000e6a0e6080000600074,
  0x8ec000520000600a500025000854016ca016aa008cc00025008cc0007400855016aa008500144a0124a0104a1442812428104280000600040000400002000ccc018cc008cc0124a124280000600020,
  0xccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a5000006000510000600051000060004000040008540172a0170a016ca016aa0168a0142a000070000600040000530000600025,
  0x14ec004ec010ec000ec00000004ec010ec000ec006700144a1442800006008d4008550104a104280000600051016ca016aa008cc0002000ccc018cc008cc0002000ccc018cc008cc0085000020,
  0x71000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca016aa0168a0142a000070000600000014ec000ec008d4008550170a,
  0x8550172a008d4008550170a000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c004900002500006000250002500025000250009000006,
  0x2b0000250000600025000250002500025000b000006000400008000052000060008000052000060008000006002500002000d0c0190c0090c000250090c000250090c00890000000150c0010c008d4,
  0x2000d0c0190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c000250010c000000150c0050c0110c0010c000000050c0110c0010c004b0000250002500025,
  0x2000ccc018cc008cc008500104a1042800006000400006000000014ec000ec000600006000060000a00002000d0c0190c000060002000d0c0190c000060002000d0c0190c00006000250190c00006,
  0x50c0110c0010c00470008540172a0170a016ca016aa0168a00e0a0080a0000700006000450004500045002700000600250000530000600053000060002000cec018ec008ec0000600a50008cc,
  0x600040008540172a0170a016ca016aa0168a00e0a000070000600053000060006000053000060010c00053000060010c000000150c0010c000000050c0110c0010c000000150c0050c0110c0010c,
  0x172a0170a016ca016aa0168a00e0a0080a0000700006000450004500045002700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a12428,
  0x700006000530000600060000010124a1242800052000060010c00053000060010c000000150c0010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c0047000854,
  0x18cc008cc008500104a1042800006000510000600040000400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a00e0a,
  0x6000ec000250144a1442800006000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008cc016ca0002000ccc,
  0x60006000074008550172a000ec00074008550124a1242800006000ec00074008550172a00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0067000074008550124a12428,
  0x50c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c004700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a12428,
  0x172a000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c00670000250124a1242800052000060010c00053000060010c000000150c0010c000000150c0050c0110c0010c00000,
  0x16c4016aa00e0a0000700006016c4016aa00c0a0000700006016c4016aa00a0a00007000060009000006000710005200006000510172a0010c000250124a1242800052000060010c00053000060010c,
  0x152c0052c0012c00690000250012c000000152c0012c000000152c0052c0012c0168400007000060052c000000152c0052c0012c00490016c4016aa0142a0000700006016c4016aa0102a0000700006,
  0x600006000060000010000600001000060027000e6a0e60800006000740085500a6a0a6080000600080000250092c0007400855016ca0007400855016aa00890000250012c000000152c0012c00000,
  0x104280000600040000400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a00007000060005300006000600005300006,
  0x52000070000600025000520000600250008cc0002000ccc018cc008cc00a5000854016ca016aa008cc00025008cc0007400855016ca0002000ccc018cc008cc008500144a0124a0104a1442812428,
  0x854016ca016aa008cc0007400855016aa0002000ccc018cc008cc008500144a0124a0104a14428124281042800006000400004000025008cc00040008540172a0170a016ca016aa0168a0142a00e0a,
  0x2000040000400004000040008540172a0170a016ca016aa0168a0142a00c0a0005200007000060005300006000530000600250008cc0002000ccc018cc008cc00a50
]
private def s4 : State := State.mk 4 4791179050128257897346397028492454531256570 17508209921659857956295722699685905558318853 4485816094190387278835 12635148 44328107446 50312469942 2658636989623389131043 292733975779082780 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w4 : List Nat := [
  0x10ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a50000060005100006000510000600051000320000600230016a40168a0a6090000700006000b60001800030,
  0x74008550172a0170a000ec00025000ec00025000ec0170a00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000025000ec00045000ec00000004ec010ec000ec00000014ec004ec,
  0x10c006700144a144280005200006008f4008550104a10428000520000600051016ca008ec000060002000cec018ec008ec0000600850002500002000ccc018cc008cc0002000ccc018cc008cc00060,
  0x110c0010c000000150c0050c0110c0010c00470008540172a0170a016ca0168a0142a00a0a0000700006000000150c0010c008f4008550170a000000150c0050c0110c0010c000000150c0050c0110c,
  0x16ca016aa0168a0142a00a0a00172000070000600025000060002500006000250000600025000060002500006000700010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c,
  0x50c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008ec00006008500004000060000000150c0010c00060008540172a0170a,
  0x10c00053000060010c00053000060010c0172a0168400007000060010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c0067000053000060010c00053000060010c000250010c,
  0x144280005200006008f4008550124a124280005200006008f4008550168400a0a000070000600116000520000600051016ca008ec000060002000cec018ec008ec000060006000074008550172a00006,
  0x10c00670000000150c0010c000250010c000250010c000000050c0110c001150010c00006000000150c0050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c004700144a,
  0x168a00007000060004000060008540172a016ca0168a0142a0102a00a0a0000700006000000150c0010c008f4008550172a008f40085500006000000150c0050c0110c0010c000000150c0050c0110c,
  0x50c0110c0010c00470000520000600250008cc00a50008d400855016ca008cc0002000ccc018cc008cc00854008cc00855016ca008500104a1042800006000510000600040008540172a0170a016ca,
  0x50c0110c0010c000000150c0050c0110c0010c00670000250010c000450010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c,
  0x2000ccc018cc008cc0002000ccc018cc008cc00040008540172a0170a016ca0168a000520000700006000600007400855000060010c000250010c000740085500006000000150c0010c000000150c,
  0x2000cec018ec008ec00045008ec00a50000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700144a144280000600040,
  0x150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c0049000025000250002500025000250000600290016ca008ec00025008ec016ca008500002000cec018ec008ec,
  0x16840142a00007000060090c00890000000150c0010c008f4008550172a008f4008550170a000000150c0050c0110c0010c000000150c0050c0110c0010c0000600690000000150c0010c000250010c,
  0x8000d0c0000600001000060090c0000600001000060090c0000600001000060090c0000600a900008000080000800008000080000800000600090000010000600d0c0090c000250090c000250090c,
  0x8ec00855016ca00850000cc0170a00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000000014cc000cc0004000080000800000600d0c0090c00006000800000600d0c0090c00006,
  0x10cc000cc006700104a10428000060006000074008550172a0170a000cc00000014cc000cc000400002000cec018ec008ec0002000cec018ec00025008ec00a50008f400855016ca008ec00001008f5,
  0x10cc000cc00000014cc004cc010cc000cc0047000074008550172a000cc00074008550124a1242800006000cc00074008550172a00000014cc000cc00000014cc004cc010cc000cc00000014cc004cc,
  0x8ec00a50008f400855016ca008ec00025008ec00854008f5008ec00855016ca008500144a1442800006000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc,
  0x600051016ca008cc0002000ccc018cc008cc016840000700006008cc00850000060005100006000400006000074008550124a1242800006000cc000400002000cec018ec008ec00025008ec00025,
  0x8540172a0170a016ca0168a0142a00a0a000070000600000014ec000ec008d4008550170a00000004ec010ec000ec00000014ec004ec010ec000ec006700144a1442800006008d4008550104a10428,
  0x50c0110c0010c0049000025000250002500025000250000600290000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470,
  0x90c00890000000150c0010c008d4008550172a008d4008550170a000000050c0110c0010c00690000000150c0010c000250010c000000150c0050c0110c0010c000000150c0050c0110c0010c00000,
  0x60090c0000600001000060090c0000600001000060090c0000600a900008000080000800008000080000800000600090000010000600d0c0090c000250090c000250090c016840142a0000700006,
  0x50c0110c0010c000000150c0050c0110c0010c004700000600250008cc00a500006000000014ec000ec00080000800000600d0c0090c00006000800000600d0c0090c000060008000d0c0000600001,
  0x50c0110c0010c000000150c0050c0110c0010c00670000250124a1242800052000060010c00053000060010c000450010c000000150c0050c0110c0010c000000150c0050c0110c0010c00000,
  0xccc018cc008cc00040008540172a0170a016ca0168a00007000060006000074008550172a000060010c000250124a1242800052000060010c00053000060010c0172a0168400007000060010c00006,
  0xcc00074008550124a1242800006000cc00074008550172a00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc006700104a1042800006000400002000ccc018cc008cc00020,
  0x6008ec008500144a1442800006000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc0047000074008550172a,
  0x4cc010cc000cc0067000006000400006000074008550124a1242800006000cc000400002000cec018ec008ec00025008ec00025008ec00a50008f400855016ca008ec00025008ec016840142a00007,
  0x4cc010cc000cc0047000074008550172a0170a000cc00074008550124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000004cc010cc000cc00000014cc,
  0x854008f5008ec00855016ca016840142a0000700006008ec008500144a0124a144281242800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc,
  0x74008550144a0124a0104a144281242810428000060006000074008550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec00025008ec00a50008f400855016ca008ec,
  0x600051016ca008cc0002000ccc018cc008cc0002000ccc018cc008cc008500002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00a50000060005100006000510000600040,
  0x8540172a0170a016ca0168a0142a00a0a000070000600000014ec000ec008d4008550170a00000014ec004ec010ec000ec00000004ec010ec000ec006700144a1442800006008d4008550104a10428,
  0x10c00490000250000600025000250002500025000900000600071000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470,
  0x90c00890000000150c0010c008d4008550172a008d4008550170a000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c000000150c0050c,
  0x25000520000600025000520000600250000060007000006000400008000052000060008000052000060008000006002500002000d0c0190c0090c000250090c000250090c016840142a0000700006,
  0x400006000000014ec000ec0006000060000600000100e6a0e6080000600060016a40168a0142a00a0a001720000700006000730000600073000060007300006000730000600040000250005200006,
  0x10cc000cc0047000074008550172a000cc00074008550124a1242800006000cc00074008550172a00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc006700104a1042800006,
  0x16ca008ec00025008ec0002000cec018ec008ec008500144a1442800006000cc00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc00000004cc,
  0x14cc004cc010cc000cc00000004cc010cc000cc0067000006000400006000074008550124a1242800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855,
  0x14cc004cc010cc000cc00000004cc010cc000cc0047000074008550172a0170a000cc00074008550124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000,
  0x8ec00a50008f400855016ca008ec00854008f5008ec00855016ca0002000cec018ec008ec008500144a0124a144281242800006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0xcc00670000060004000074008550144a0124a0104a144281242810428000060006000074008550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec,
  0x10cc000cc0047000074008550172a0170a000cc00074008550124a0104a124281042800006000cc00074008550144a0124a144281242800006000cc0170a00000004cc010cc000cc00000004cc010cc,
  0x16a40168a0142a0000700006008ec0002000cec018ec008ec008500144a0124a144281242800006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc,
  0x144a0124a0104a144281242810428000060006000074008550124a0104a124281042800006000cc000400002000cec018ec008ec00025008ec0002000cec018ec008ec00a50008f400855016ca008ec,
  0x168a0102a0000700006016ca00072008540172a0170a0168a00c0a00007000060007200006008540172a0170a016ca0080a0000700006016ca000720007000072000320000600040000400007400855,
  0x170a016ca0080a0000700006000720007000072000320000600060008540172a0170a016aa0168a00c0a0000700006008540172a0170a016ca0168a0142a0000700006016ca00072008540172a016ca,
  0x16aa0168a0000700006008540172a0170a016ca0168a0142a000070000600072008540172a016ca0168a0102a000070000600072008540172a0170a016ca0168a00e0a000070000600072008540172a,
  0x4ec010ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a500000600051000060005100006000510003200006002300002000060008540172a0170a016ca,
  0x168a00e0a00007000060002000d0c0190c0090c00006008500172a0170a000ec00025000ec00025000ec0170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000025000ec00045000ec,
  0xccc018cc008cc0002000ccc018cc008cc000600004000e040017200007000060006000025000060002500006000250000600025000060002500006000700000600250008540172a0170a016ca016aa,
  0x50c0110c0010c000000150c0050c0110c0010c006700144a144280005200006008f4008550104a10428000520000600051016ca016aa008ec000060002000cec018ec008ec00006008500025000020,
  0x50c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a0170a016ca016aa0168a0142a00e0a0000700006000000150c0010c008f4008550170a00000,
  0x4500090008ec00006008500004000060000000150c0010c00060008540172a0170a016ca016aa0168a0142a00e0a0017200007000060002500006000250000600025000060002500006000700010c,
  0x53000060010c000450010c000000050c0110c000000150c0050c0110c0010c000000150c0050c0110c0010c0049000045016840102a0080a000070000600045002900004500045000450000600045,
  0x600d0c0090c000250090c016aa0089000053000060010c00053000060010c0172a0168400e0a00007000060010c00006000000050c0110c000000150c0050c0110c0010c0069000053000060010c,
  0xcec018ec008ec0000600080000800000600d0c0090c00006000800000600d0c0090c00006000800000600d0c0090c00006016840102a00007000060002500c6a0c608000060090c0000600a9000001,
  0x110c0010c000000150c0050c0110c0010c004700144a144280005200006008f4008550124a124280005200006008f40085501684000070000600116000520000600051016ca016aa008ec0000600020,
  0x150c0010c008f4008550172a008f40085500006000000050c0110c0010c000000150c0050c0110c0010c00670000000150c0010c000250010c000250010c000000050c0110c0010c000000150c0050c,
  0x600250008cc016ca008500104a1042800006000510000600040008540172a0170a016ca016aa0168a00007000060004000060008540172a016ca016aa0168a0142a0102a00e0a000070000600000,
  0x50c0110c0010c00470000520000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc000400005300006000530000600a50016c4016aa0168a00c8b00052000070000600053,
  0x50c0110c0010c000000150c0050c0110c0010c00670000250010c000450010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c,
  0x16840122a0102a0000700006016840122a00c0a0000700006016840122a00a0a0000700006000900000600071000060010c000250010c0168400007000060010c00006000000150c0010c000000150c,
  0x12c00490016840122a0102a0000700006016840122a00e0a0000700006016840122a00c0a0000700006016840122a00a0a000070000600290016840142a0122a0000700006016840122a0000700006,
  0x12c000000152c0012c000000152c0052c0112c0012c00690000250012c016840013200007000060012c000000152c0012c000000152c0052c0112c0012c000000052c0112c000000152c0052c0112c,
  0x600000100006000010000600001000060007000e6a0e60800006000740085500a6a0a6080000600080000250092c0007400855016ca0007400855016aa00890000250012c01684001320000700006,
  0x6000530000600250008cc00a500144a1442800006000400002000ccc018cc008cc0002000ccc018cc008cc00040008540172a0170a016ca016aa0168a00052000070000600060000600006000060,
  0x50c0110c0010c000000150c0050c0110c0010c00670016aa00006008ec00052002500002000ccc018cc008cc00025016ca016aa00006008ec00052008540172a0170a016ca016aa0168a0142a00007,
  0x50c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a0170a016aa0168a0142a00c0a0000700006000000150c0010c008f4008550170a000000150c,
  0x60000000150c0010c00060008540172a0170a016aa0168a0142a00c0a00172000070000600025000060002500006000250000600025000060002500006000700010c000000150c0050c0110c0010c,
  0x142a0102a0000700006000000150c0010c008f4008550172a008f40085500006000000150c0050c0110c0010c000000150c0050c0110c0010c00670016ca016aa008ec0005200006000530000600850,
  0x600025000060002500006000700010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00470008540172a016ca016aa0168a,
  0x17200007000060002500006008f40085500006000250000600025000060002500006000700010c00060008540172a016ca016aa0168a0142a0102a0017200007000060002500006000250000600025,
  0x124a1242800006000510104a104280000600040008540172a0170a016ca016aa0168a0142a00c0a0005200007000060004000060000000150c0010c00060008540172a016ca016aa0168a0142a0102a,
  0xa5000854016ca016aa008cc0002000ccc018cc008cc0002001ccc008cc0007400855016ca0085000e6a0e60800006000740085500c6a0c60800006000740085500a6a0a60800006000710000600071,
  0xe0a00c0a00007000060168400e0a00a0a000070000600290016840142a00e0a0000700006016840102a00e0a00007000060168400e0a00c0a00007000060168400e0a00a0a000070000600090008cc,
  0x10ec000ec0069000001000ec00000014ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00490016840102a00e0a00007000060168400e0a00052000070000601684,
  0x47000006000400002000ccc018cc008cc0002001ccc008cc000800002000cec018ec008ec0002001cec008ec0007400855016ca0007400855016aa0089000001000ec00000014ec000ec00000004ec,
  0x90c0007400855000060085000006000720000600074008550000600072000060007000000004cc010cc000cc0067000000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x60000100006000010000600290000010000600001000060000100006000900092c000520000600a50000740085500006002500168400c0a00007000060002001d0c00d0c0190c0090c0000100006,
  0x8000001000060094c01684000d200007000060007400855016aa00890000010014c000000154c0014c000000054c0114c0014c00690000010014c000000154c0014c000000054c0114c0049000001,
  0x2001ccc008cc0007400855016ca0085000e6a0e60800006000740085500c6a0c60800006000740085500a6a0a60800006000600006000060000400168400c0a001720000700006000400005300006,
  0x4ec010ec00000004ec010ec00000004ec010ec005100000100006000010000100001003100000100001000010000100110008cc00a5000854016ca016aa008cc0002001ccc00ccc018cc008cc,
  0x1cec00cec018ec008ec000060002001cec008ec0000600001008ec000060002000cec018ec008ec0000600b1000001010ec00000004ec010ec00000004ec010ec0071000001010ec00000004ec010ec,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc004700144a14428000060006000060000400002001ccc00ccc018cc008cc0002001ccc008cc0010000020,
  0x67000000014cc000cc000400002000cec018ec008ec00025008ec00025008ec00a50008f400855016ca016aa008ec00025008ec00025008ec016ca00850000cc00000014cc000cc00000004cc010cc,
  0x16ca00850017240170a016ca016aa0168a0128b0142a0000700006016840142a0000700006000450004500250000cc0172a00000014cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc,
  0x250008ec00a50008540172a0170a016ca016aa0168a0142a000070000600025008ec0007400855016ca008500172a000cc00000014cc000cc0004000854016ca016aa008ec00025008ec0007400855,
  0x104a104280000600051000060004000060000400002000cec018ec008ec00025008ec00040008540172a0170a016ca016aa0168a0142a00e0a001720005200007000060002500052000060005300006,
  0x1242800006000ec000250144a1442800006000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa00850,
  0x60006000074008550172a000ec00074008550124a1242800006000ec00074008550172a00000014ec000ec00000014ec004ec010ec000ec00000014ec004ec010ec000ec0067000074008550124a,
  0x50c0110c0010c000000050c0110c0010c000000050c0110c0010c000000150c0050c0110c0010c004700000600250008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a12428,
  0x53000060010c0172a000000150c0010c000000150c0050c0110c0010c000000150c0050c0110c0010c00670000250124a1242800052000060010c00053000060010c000000150c0010c000000150c,
  0x142a00c0a0000700006016840102a00c0a00007000060168400c0a00007000060168400c0a00a0a00007000060009000006000710005200006000510172a0010c000250124a1242800052000060010c,
  0x152c0012c000000152c0052c0112c0012c000000052c0112c0012c000000052c0112c00490016840102a00c0a00007000060168400e0a00c0a00007000060168400c0a00a0a00007000060029001684,
  0xe6a0e60800006000740085500c6a0c6080000600080000250092c0007400855000060007400855016aa00890000250012c000000152c0012c000000152c0052c0112c0012c00690000250012c00000,
  0x60002000ccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a0000700006000530000600060000530000600060000600006000001000060000100006000010000600070,
  0x600025000520000600250008cc00a5000854016ca016aa008cc00025008cc0007400855016aa008500144a0124a0104a1442812428104280000600040000400002000ccc018cc008cc0124a12428,
  0x2000ccc018cc008cc0002000ccc018cc008cc00a500000600051000060005100006000400004000025008cc00040008540172a0170a016ca016aa0168a0142a00e0a00c0a00052000070000600053,
  0x10ec000ec00000004ec010ec000ec006700144a1442800006008d4008550104a104280000600051016ca016aa008cc0002000ccc018cc008cc0002000ccc018cc008cc008500002000ccc018cc008cc,
  0x14ec004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca016aa0168a0142a000070000600000014ec000ec008d4008550170a00000014ec004ec,
  0x8d4008550170a000000150c0050c0010c00690000000150c0010c000250010c000000150c0050c0010c000000150c0050c0010c004900002500006000250002500025000900000600071000ec00000,
  0x2500006000250002500025000b000006000400008000052000060008000052000060008000006002500002000d0c0190c0090c000250090c000250090c00890000000150c0010c008d4008550172a,
  0x190c0000600ab00002000d0c0190c000250190c0002000d0c0190c008b0000000150c0010c000250010c000000150c0050c0110c0010c000000050c0110c0010c004b000025000250002500025002b0,
  0x18cc008cc008500104a1042800006000400006000000014ec000ec000600006000060000a00002000d0c0190c000060002000d0c0190c000060002000d0c0190c00006000250190c000060002000d0c,
  0x470008540172a0170a016ca016aa00e0a0080a0000700006000450004500045000450004500006000700000600250000530000600053000060002000cec018ec008ec0000600a50008cc0002000ccc,
  0x170a016ca016aa0168a00e0a000070000600053000060006000053000060010c00053000060010c000000150c0010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c,
  0x700006000450004500045000450004500006000700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a124280000600040008540172a,
  0x124a1242800052000060010c00053000060010c000000150c0010c000000050c0110c0010c000000150c0050c0110c0010c000000050c0110c0010c00470008540172a0170a016ca016aa00e0a0080a,
  0x510000600040000400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a00e0a000070000600053000060006000001,
  0xec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008cc016ca0002000ccc018cc008cc008500104a1042800006,
  0x74008550124a1242800006000ec00074008550172a00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec0067000074008550124a1242800006000ec000250144a1442800006,
  0x110c0010c000000050c0110c0010c004700000600250008cc0002000ccc018cc008cc00a50008d400855016ca016aa008cc0002000ccc018cc008cc0124a12428000060006000074008550172a000ec,
  0x50c0110c0010c000000050c0110c0010c00670000250124a1242800052000060010c00053000060010c000000150c0010c000000150c0050c0110c0010c000000050c0110c0010c000000150c0050c,
  0x16aa00c0a0000700006016c4016aa00a0a00007000060009000006000710005200006000510172a0010c000250124a1242800052000060010c00053000060010c0172a000000150c0010c000000150c,
  0x52c0012c00690000250012c000000152c0012c000000152c0052c0012c0168400007000060052c000000152c0052c0012c00490016c4016aa0142a0000700006016c4016aa0102a0000700006016c4,
  0x100006000010000600001000060007000e6a0e60800006000740085500a6a0a6080000600080000250092c0007400855016ca0007400855016aa00890000250012c000000152c0012c000000152c,
  0x400002000ccc018cc008cc0124a12428000060002000ccc018cc008cc0144a144280000600040008540172a0170a016ca016aa0168a00007000060005300006000600005300006000600006000060,
  0x25000520000600250008cc0002000ccc018cc008cc00a5000854016ca016aa008cc00025008cc0007400855016ca0002000ccc018cc008cc008500144a0124a0104a1442812428104280000600040,
  0x855016aa0002000ccc018cc008cc008500144a0124a0104a14428124281042800006000400004000025008cc00040008540172a0170a016ca016aa0168a0142a00e0a0005200007000060005300006,
  0x600040000400004000040008540172a0170a016ca016aa0168a0142a00c0a0005200007000060005300006000530000600250008cc0002000ccc018cc008cc00a5000854016ca016aa008cc00074,
  0x172a016ca016aa0168a0102a0000700006016aa00072008540172a0170a016ca0168a00a0a00007000060007200006008540172a0170a016ca016aa0080a0000700006016aa00072000700007200032,
  0x200002000060008540172a0170a016ca0168a00a0a0000700006008540172a0170a016ca016aa0168a0142a0000700006016aa0007200854
]
private def s5 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091834624509012868187478940495621 3249811057757902550003 12635148 43103370678 58902404534 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w5 : List Nat := [
  0x25000750e6090e209000f6000060005100c2a0c2080000600031000060005100a2a0a20800006000310000600025000060084c05c2c0174a0172a0170a016ca016aa0168a0000700006001760006c,
  0x670000250088c0002000c8c0188c0088c0002000c8c0188c0088c00850000250088c000010188c00895008550170a0088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000e2a0000600031,
  0x170a016ca016aa0168a000070000600025000ac00001010ac000b5000ac008550170a00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac,
  0x185400855000060002500025000d00146a000060000100006000b5000ac008550000600071000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00470008540172a,
  0x6004cc000cc00000014cc004cc000cc006d000001000cc00025000cc0000100006004cc000cc00000014cc004cc000cc004d00002501854008550000600025000250004500006002d00002500025,
  0x601854008550000601854008550000600ad00002001ccc008cc0002001ccc00ccc018cc008cc0002000ccc018cc008cc008d000001000cc0000100006000cc008550172a01854008550000600001,
  0x6000250144a00006000250144a00006002501042901855017240124a12649001310013600006000400006000025000ac000600006000060000c00185400855000060185400855000060185400855,
  0x52000060002001c8c0088c0002000c8c0188c0088c00113000520000600113000520000600a5001704016ca016aa012ab010ab0168a0128b0108b0000700006001330000700006016840128b00007,
  0x48c0108c0008c000000148c0048c0108c0008c00630000010085514429001560142a000060085410429008550012000120000060012000006000010146a00e6a0000600006000060004000113,
  0x8550172a000720003200006008540172a0170a00032000060023000020016840104b0000700006008550172a0003200006008540172a0170a0003200006002300003000025000950008c008550170a,
  0x200006008550172a0007200070000720003200006016840104b0000700006008550172a000720003200006016840104b0000700006008550172a00032000060023000020016840104b0000700006,
  0x2000c8c0188c0088c00a5000006000200002000060008540172a0170a016ca016aa0168a00007000060000200006008550172a0007200002000060085500072000060000200006008550172a00072,
  0x14cc004cc010cc000cc004700000600053000060002000cac018ac008ac000060085000250008540172a0170a0124a0104a00006010840011200007000060188c0088c008550172a0144a0124a00006,
  0x670008540172a0170a0124a0104a0005200006000cc0085400006008550172a0144a0124a0005200006000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000,
  0x144a0124a12649122490005200006000cc008550170a00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc,
  0x16aa0168a000070000601684001120000700006008550172a0144a0124a000060004000060008540172a0170a016ca0168a00a0a0000700006008540172a0170a0124a0104a0005200006000cc01724,
  0x600074008550172a0170a0144a0124a0104a000060002000c8c0188c0088c00a50000060002000018000060001800040008540172a0170a0144a0124a0104a0000600040008540172a0170a016ca,
  0x170a0124a0104a0000600074008550172a0170a0144a0124a0104a000060002000c8c0188c0088c0085000074008550172a0170a0124a0104a0000600074008550170a0188c0088c0172a0144a0124a,
  0x8550172a0144a0124a0005200006000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700000600250016ca0088c00074008550172a,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00670008540172a0170a0124a0104a0005200006000cc0085400006,
  0x124a0104a000520000600060008540172a0170a016ca016aa0080a0000700006008540172a0170a0124a0104a0005200006000cc017240144a0124a12649122490005200006000cc008550170a00000,
  0xe2a0e20800006000400004000074008550172a0170a0144a0124a0104a00006000400004001704016ca016aa0168a001120000700006008550172a0144a0124a0005200006008540172a0170a0144a,
  0xac00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c016ca00850000060005100006000510142a0000600018000310000600031,
  0x172a00025000ac0170a00000004ac010ac000ac00000004ac010ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00025000ac00045,
  0x14ac004ac010ac000ac004700085500025008551042900116016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0006000074008550172a0170a000ac00025000ac00025000ac,
  0x4ac010ac000ac00000014ac004ac010ac000ac0067000025000ac000250152a00006000ac00006000ac00025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac,
  0xa500006001724016ca016aa0168a0128b0124b000070000600025000ac00133000070000600025000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac,
  0x16aa0168a000070000600053000060004500006000530000600250000ac00000004ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac004700088c,
  0x4ac010ac000ac00000004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac0067000025000ac00045000ac00040008540172a0170a016ca,
  0x6016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a00007000060009000006000710172a0170a000ac00025000ac00025000ac0172a00045000ac0170a00000,
  0x855016ca0007400855016aa00890016840000700006016840102a00007000060168400e0a00007000060168400c0a00007000060168400a0a000070000600290016840142a00007000060168400007,
  0x530000601684001120000700006000530000600250000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc004900002000ccc018cc008cc0002000ccc018cc008cc00074,
  0x530000601684001120000700006000530000600250000cc00000004cc010cc000cc00000004cc010cc00000014cc004cc010cc000cc0069000025000cc00025000cc0004001684001720000700006,
  0xc8c0188c0088c0002000c8c0188c0088c000600006000060000600007400855000b400075000b600006000740085500a6a0a608000060008000025000cc00025000cc0004001684001720000700006,
  0x60005100006000400002000c8c0188c0088c0012000120000060012000006000250000600006000400128400007000060004500006000450000600045000060025000006001310172a0088c00020,
  0x4cc010cc000cc00000014cc004cc010cc000cc00470008ac000520000600a500025000854016ca016aa0088c0002000c8c0188c0088c0007400855016aa008500172a0124a00006000510104a10428,
  0x4cc010cc000cc00000014cc004cc010cc000cc00000014cc004cc010cc000cc0067000025000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0xec00000014ec004ec010ec000ec00000004ec010ec00000004ec010ec000ec0049000025000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x7400855000060089000025000ec00000014ec000ec00000014ec000ec00000014ec004ec010ec000ec00000004ec010ec00000004ec010ec000ec0069000025000ec00000014ec000ec00000014ec,
  0x80000800000600cec008ec000060000100006008ec00006000800000600cec008ec00006000800000600cec008ec000060000100006008ec0000600a90000010000600cec008ec0007400855016ca,
  0xa50016a40168a00a8b0142a00052000070000600053000060005300006002500088c016aa008500144a144280000600040008540172a0170a016ca016aa0168a000070000600040000530000600060,
  0x250172a0088c00040008540172a0170a016ca016aa0168a0142a00c0a00052000070000600053000060005300006002500088c00a500002500855016ca016aa0088c0004000053000060005300006,
  0x89400855016ca016aa0088c000400005300006000530000600a50016a40168a00a8b0142a00052000070000600053000060005300006002500088c016aa008500172a0144a0124a144280000600040,
  0x172a0144a0124a0104a14428104280000600040000400002000c8c0188c0088c00040008540172a0170a016ca016aa0168a0142a00c0a00052000070000600053000060005300006002500088c00a50,
  0x40008540172a0170a016ca016aa0168a0142a00c0a0005200007000060005300006000250005200006002500088c00a5000854016ca016aa0088c0002000c8c0188c0088c0007400855016aa00850,
  0x104a1042800006000510000600051016ca016aa0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c008500000600051000060004000040000400002000c8c0188c0088c,
  0x14ac004ac010ac000ac006700144a144280000600894008550172a0124a00006000400013300052000060005300006000530000600a5000133000520000700006018540000600052000060025000855,
  0x170a016ca016aa0168a0142a000070000600000014ac000ac00894008550172a00001000ac008550170a00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00000,
  0x8cc000520000600a5000025000520000600025000520000600025000520000600250000ac00000014ac004ac010ac000ac00000014ac004ac010ac000ac00000004ac010ac000ac00470008540172a,
  0x5200007000060002500006000250000600250008550104a10428000060006000000014ac000ac00025000ac0004000001008cc00052000060002000ccc018cc008cc00052000060002000ccc018cc,
  0x894008550172a0144a0124a144280000600040017240124a1264900052000060000100006008ac0144a1442800052000060002000cac018ac008ac000060002000cac018ac008ac0000600a5000133,
  0x12aa0080a00132000070000600025000060002500006000250000600045000060009000006002500172a0088c0002000c8c0188c0088c0002000c8c0188c0088c0002000c8c0188c0088c00a5000040,
  0x60005300006000cc016840128b0144a0104a1442810428000520000700006004cc000cc00000014cc004cc000cc00000014cc004cc000cc004900002500006017240170a012ea016ca012ca016aa,
  0x6000cc0170a016840128b0144a0104a1442810428000520000700006004cc000cc00000014cc004cc000cc00000014cc004cc000cc00690000010104a104280005200006000cc0002500006000cc,
  0xccc008cc000060000100006008cc0000600a9000006000800000600ccc008cc000800000600ccc008cc00025008cc016aa00890000010104a104280005200006000cc0002500006000cc0000600053,
  0x5100006000400002000c8c0188c0088c00040017240170a016ca016aa0168a00007000060005300006000530000600080000800000600ccc008cc00006000800000600ccc008cc000060008000006,
  0x5200006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c0002000c8c0188c0088c0007400855016ca0002000c8c0188c0088c008500172a0124a00006000510104a1042800006,
  0x14cc004cc010cc000cc0067000025000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00470,
  0x14ec004ec000ec0049000025000cc00000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000,
  0x14ec000ec00000014ec004ec000ec016840000700006004ec00000014ec004ec000ec0069000025000ec00000014ec000ec00000014ec000ec00000014ec004ec000ec016840000700006004ec,
  0x8ec000060000100006008ec0000600a90000800008000080000800008000080000800009000006000010000600cec008ec0007400855016ca0007400855016aa0089000025000ec00000014ec000ec,
  0xc8c0188c0088c00040008540172a0170a016ca016aa0168a0005200007000060006000080000800000600cec008ec000060000100006008ec00006000800000600cec008ec00006000800000600cec,
  0x16aa0088c000400005300006000530000600a50016c4016aa0168a0142a00052000070000600053000060005300006002500088c016ca0002000c8c0188c0088c008500144a14428000060004000020,
  0x124a144280000600040000250172a0088c00040008540172a0170a016ca016aa0168a0142a00052000070000600053000060005300006002500088c0002000c8c0188c0088c00a500002500855016ca,
  0x89400855016ca016aa0088c000400005300006000530000600a50016c4016aa0168a0142a00052000070000600053000060005300006002500088c016ca0002000c8c0188c0088c008500172a0144a,
  0x104a14428104280000600040000400002000c8c0188c0088c00040008540172a0170a016ca016aa0168a0142a00052000070000600053000060005300006002500088c0002000c8c0188c0088c00a50,
  0x60005300006000250005200006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c0002000c8c0188c0088c0007400855016ca0002000c8c0188c0088c008500172a0144a0124a,
  0x7400855016aa0002000c8c0188c0088c008500172a0144a0124a0104a1442810428000060004000040000400002000c8c0188c0088c00040008540172a0170a016ca016aa0168a0142a0005200007,
  0x200004000040000400004000040008540172a0170a016ca016aa0168a0142a00c0a00052000070000600053000060005300006002500088c0002000c8c0188c0088c00a5000854016ca016aa0088c,
  0x2000018000000048c0108c0008c000000048c0108c0008c000000148c0048c0108c0008c006300142a00006
]
private def s6 : State := State.mk 4 4791176391023070763872769238636834834174202 11930301363091834624509012868187478940495621 3249811057757902550003 12635148 43103370678 58902404534 2363489084444036304931 292733975779083036 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w6 : List Nat := [
  0x20
]
private def s7 : State := State.mk 4 4791179050128257936032023255597638168891642 11930301363091834624518459907559177398497029 3305151501084995302387 12635148 44330200502 58900311478 2658636989623389131043 292733975779082268 16334882840200831162114884963785179663364 83441912337585486388456585334620928 18253611083 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5), (1, 11, 2)]
private def w7 : List Nat := [
  0x605cac05c2c0174a0172a0170a016ca016aa0168a000070000600176016840860900007000060009600032000060023000030000000048c0108c0008c000000148c0048c0108c0008c006300006c,
  0x4ec010ec000ec0067000025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a5000006000510000600001,
  0x700006016a400e0a0000700006016a400c0a0000700006016a400a0a0000700006000900086a00006000710172a0170a000ec00025000ec00045000ec0170a00000004ec010ec000ec00000014ec,
  0x890000250010c000250010c000000050c0110c0010c00690000250010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c00490016a40142a0000700006016a40102a,
  0x60002001d2c00d2c0192c0092c0000600850000060005100072000060027000006000740085500c6a0c60800006000800002000d0c0190c0002000d0c0190c0007400855016ca0007400855016aa,
  0x600025000060002500006008540172a0170a016ca0168a00a8a00e0a000b200007000060002500006000f00000600250008540172a0170a016ca00a0a00007000060002001d2c00d2c0192c0092c,
  0x14c00001000060014c000000154c0054c0014c006f000001000060014c00001000060014c016a40168a00a0a00007000060054c004f0008540172a0170a016ca00e0a00a0a00172000070000600025,
  0x94c0000600af000006008540172a0170a016ca00e0a00a0a00007000060002001d4c00d4c0194c0094c0007400855016ca016a400a8a00e0a000b2000070000600001000060094c008f00000100006,
  0x2500006008540172a016ca0168a00a8a0102a000b2000070000600025000060011000006000e00002001d4c00d4c0194c0094c000060002001d4c00d4c0194c0094c00006000250094c0000600025,
  0x94c00006000250094c0000600b100000600025001000054c001000054c0071000025010a40168a00a0a0011200007000060054c016a40168a00a0a00007000060054c0051000025000060002500006,
  0x170a016ca0168a00a8a00e0a000b2000070000600025000f00000600040016a40168a00a0a001720000700006001000002001d4c00d4c0194c0094c000060002001d4c00d4c0194c0094c0000600025,
  0x52c0112c004f0016a400eab0168a00e0a00a0a00172000070000600025000740085500006002f0008540172a0170a016ca00e0a00a0a0017200007000060002500025000740085500006008540172a,
  0x6016a400a8a000b2000070000600a8400a0a0009200007000060092c008f000001000060012c00001000060012c000000152c0052c0112c0012c006f000001000060012c00001000060012c00000,
  0x192c0092c000060002001d2c00d2c0192c0092c000060007400855000060007400855000060092c0000600af0008540172a0170a016ca00a0a00007000060002001d2c00d2c0192c0092c0007400855,
  0x8550000600850008540172a0170a016ca016aa00eaa0168a00c0a001720000700006000250000600025000060025000006000b1000720000600040000010144a1442800006000e00002001d2c00d2c,
  0xccc018cc008cc00060000600006000060000a000074008550000600040008540172a0170a00eaa00c0a00007000060002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c0000600074,
  0xec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa008500002000ccc018cc008cc0002000ccc018cc008cc00020,
  0x16aa008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000074008550172a0170a000ec00025000ec00025000ec0170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000025,
  0x10ec000ec00000014ec004ec010ec000ec00470008540172a0170a016ca016aa0080a000070000600025000ec008d4008550170a00000004ec010ec000ec00000014ec004ec010ec000ec00670016ca,
  0x16ca016aa0168a0142a0102a0080a00172000070000600025000060002500006000250000600270000520000600250000060005100006000510000600051000ec00000004ec010ec000ec00000004ec,
  0x250144a1442800006008d4008550124a12428000060004000060008540172a0170a016ca016aa0168a0142a0122a0080a001720000700006000250000600025000060027000052000060006001704,
  0x400006000025000ec0004000040008d4008550144a0124a14428124280000600040008d4008550144a0124a144281242800006000250144a1442800006008d4008550124a12428000060005100006,
  0xec008d4008550170a00000004ec010ec000ec00000004ec010ec000ec00670016ca016aa008cc0002000ccc018cc008cc0002000ccc018cc008cc016840000700006008cc00850000060005100006,
  0x53000060168400007000060090c0000600a50000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca016aa0080a000070000600025,
  0x142a0102a0080a0017200007000060002500006000250000600025000060027000006008d4008550144a0124a1442812428000520000600250000530000600053000060002000d0c0190c0090c00006,
  0x45000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec00470008cc00a500006000025000ec00040000250144a1442800052000060006001704016ca016aa0168a,
  0xa8a000060009100072000060027000006000740085500a6a0a60800006000710172a0170a000ec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000025000ec,
  0x18cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00060000600006000060000800002500006000400168400e8a00a0a0017200007000060002500006000250000600250000060007400855,
  0x6000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700104a10428000060005100006000400002000ccc,
  0x1242800006000cc00040008f400855016ca016aa008ec00025008ec016ca016840142a0000700006008ec00850008540172a0170a016ca016aa0168a0142a00007000060004500045002500144a14428,
  0x700006008ec008500172a000cc000450124a1242800006000cc000450144a1442800006000cc0172a00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00670000450124a,
  0x6000740085500c8a00006000740085500a8a000060009100006002700090c0000600a5000250008540172a0170a016ca016aa00007000060002000cec018ec008ec000060007400855016ca01684,
  0x16ca016aa0168a001720000700006000400005300006000530000600a500144a14428000060004000053000060005300006000600004500006000450000600045000060008000080000250000600025,
  0xcc00000004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700144a0124a0104a14428124281042800006000400006000040008540172a0170a,
  0xcec018ec008ec0007400855016ca016840142a0000700006008ec0085000000014cc000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00000014cc,
  0x170a016ca016aa0168a0142a001720000700006000400005300006000530000600a50000400005300006000250090c000520000600a5000250008540172a0170a016ca016aa0142a000070000600020,
  0x400005300006000530000600a500025000854016ca016aa008cc0007400855016aa016840142a0000700006008cc008500144a0124a0104a14428124281042800006000400006000040008540172a,
  0x5c8c05c2c0174a0172a0170a016ca016aa0168a000070000600176016840860900007000060009600032000060023000020000400004000040008540172a0170a016ca016aa0168a0142a0000700006,
  0x10ec000ec0067000025000ec00045000ec00000004ec010ec000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec00470008cc00a500000600051000060000100006,
  0x6016a400e0a0000700006016a400c0a0000700006016a400a0a0000700006002900086a00006000710172a0170a000ec00025000ec00045000ec0170a00000004ec010ec000ec00000014ec004ec,
  0x7400855016aa00890000250010c000250010c000000050c0110c0010c00690000250010c000250010c000000050c0110c0010c000000050c0110c0010c000000050c0110c00490016a40102a00007,
  0xd2c0192c0092c000060002001d2c00d2c0192c0092c0000600850000060005100072000060007000006000740085500c6a0c60800006000800002000d0c0190c0002000d0c0190c0007400855016ca,
  0x16a40168a00a0a00007000060054c004f0016a40168a00e0a00a0a001720000700006000250000600025000060002500006000f00000600250008540172a0170a016ca00a0a00007000060002001d2c,
  0x194c0094c0007400855016ca016a400a8a00e0a000b2000070000600001000060094c008f000001000060014c00001000060014c000000154c0054c0014c006f000001000060014c00001000060014c,
  0xe00002001d4c00d4c0194c0094c000060002001d4c00d4c0194c0094c00006000250094c00006000250094c0000600af000006008540172a0170a016ca00e0a00a0a00007000060002001d4c00d4c,
  0x600b100000600025001000054c001000054c0071000025016a40168a00a0a0011200007000060054c016a40168a00a0a00007000060054c005100002500006000250000600025000060011000006,
  0x740085500006000f00000600040008540172a0170a016ca00a0a001720000700006001000002001d4c00d4c0194c0094c000060002001d4c00d4c0194c0094c00006000250094c00006000250094c,
  0x16ca00e0a00a0a00172000070000600025000740085500006008540172a0170a016ca0168a00a8a00e0a000b2000070000600025002f0016a400eab0168a00e0a00a0a0017200007000060002500025,
  0xa8400a0a0009200007000060092c008f000001000060012c00001000060012c000000152c0052c0112c0012c006f000001000060012c00001000060012c000000052c0112c004f0008540172a0170a,
  0x192c0092c000060007400855000060007400855000060092c0000600af0008540172a0170a016ca00a0a00007000060002001d2c00d2c0192c0092c000740085500006016a400a8a000b20000700006,
  0xeaa00c0a001720000700006000250000600025000060007400855000060025000006000b1000720000600040000010144a1442800006000e00002001d2c00d2c0192c0092c000060002001d2c00d2c,
  0xa000074008550000600040008540172a0170a00eaa00c0a00007000060002001d2c00d2c0192c0092c000060002001d2c00d2c0192c0092c0000600074008550000600850008540172a0170a016aa,
  0x4ec010ec000ec00000004ec010ec00000014ec004ec010ec000ec00470008cc016aa008500002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc00060000600006000060,
  0xccc018cc008cc0006000074008550172a0170a000ec00025000ec00025000ec0170a00000004ec010ec000ec00000014ec004ec010ec000ec0067000025000ec00045000ec00000004ec010ec000ec,
  0x470008540172a0170a016ca016aa0080a000070000600025000ec008d4008550170a00000004ec010ec000ec00000014ec004ec010ec000ec00670016ca016aa008cc0002000ccc018cc008cc00020,
  0x250000600025000060002500006000250000600070000520000600250000060005100006000510000600051000ec00000004ec010ec000ec00000004ec010ec000ec00000014ec004ec010ec000ec,
  0x16aa0168a0142a0122a0080a0017200007000060002500006008d400855000060002500006000250000600070000520000600060008540172a016ca016aa0168a0142a0102a0080a001720000700006,
  0x8d4008550144a0124a144281242800006000250144a1442800006008d4008550124a12428000060005100006000250144a1442800006008d4008550124a12428000060004000060008540170a016ca,
  0x16aa008cc0002000ccc018cc008cc0002000ccc018cc008cc016840000700006008cc00850000060005100006000400006000025000ec0004000040008d4008550144a0124a14428124280000600040,
  0x14ec004ec010ec000ec00000004ec010ec000ec00470008540172a0170a016ca016aa0080a000070000600025000ec008d4008550170a00000004ec010ec000ec00000004ec010ec000ec00670016ca,
  0x470008cc00a500006000025000ec00040008d4008550144a0124a144281242800006000250144a1442800006008d4008550124a1242800006000510000600051000ec00000004ec010ec000ec00000,
  0xec00025000ec00045000ec0170a00000004ec010ec000ec00000004ec010ec000ec0067000025000ec00045000ec00000004ec010ec000ec00000014ec004ec010ec000ec00000004ec010ec000ec,
  0x8540172a0170a016ca00e8a00a0a001720000700006000250000600025000060025000006000740085500a8a000060009100072000060007000006000740085500a6a0a60800006000710172a0170a,
  0xcc00000004cc010cc000cc004700104a10428000060005100006000400002000ccc018cc008cc0002000ccc018cc008cc0002000ccc018cc008cc0006000060000600006000080000250000600040,
  0x8540172a0170a016ca016aa0142a0000700006000450004500045002500144a1442800006000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000014cc004cc010cc,
  0x14cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00670000450124a1242800006000cc00040008f400855016ca016aa008ec00025008ec016ca016840142a0000700006008ec00850,
  0x170a016ca016aa00007000060002000cec018ec008ec000060007400855016ca016840000700006008ec008500172a000cc000450124a1242800006000cc000450144a1442800006000cc0172a00000,
  0x45000060004500006000450000600045000060007400855000060008000080000250000600025000060002500006000740085500a8a000060009100006000700000600250008ec00a50008540172a,
  0x6000d100006000c000074008550000600025000060002500006000d100006000700005200006000510000600250008ec00040008540172a0170a016ca016aa001720000700006000530000600060,
  0x18ec008ec0144a144280000600040008540172a0170a016ca016aa0017200007000060005300006000530000600060000450000600045000060004500006000c0000740085500006000250000600025,
  0xcc00000004cc010cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc004700144a0124a0104a144281242810428000060004000060000400002000cec018ec008ec000060002000cec,
  0x855016ca016840142a0000700006008ec0085000000014cc000cc00000014cc000cc00000004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00000014cc000cc00000004cc010cc,
  0x8540172a0170a016ca016aa0142a00c0a00172000520000700006000530000600025000520000600250008ec00a50008540172a0170a016ca016aa0142a00007000060002000cec018ec008ec00074,
  0x104a144281242810428000060004000060000400002000cec018ec008ec00040008540172a0170a016ca016aa0142a0080a00172000520000700006000530000600025000520000600250008ec00040,
  0x14cc004cc010cc000cc00000004cc010cc000cc0067000000014cc000cc00000014cc000cc00000014cc004cc010cc000cc00000004cc010cc000cc00000004cc010cc000cc004700144a0124a,
  0x6000530000600a5000040000530000600a5000250008540172a0170a016ca016aa0142a00007000060007400855016aa016840142a0000700006008ec0085000000014cc000cc00000014cc000cc,
  0x6016aa00072008540172a0170a016ca00a0a0080a000070000600072000060007000072000320000600040000400006000040008540172a0170a016ca016aa0142a0017200007000060004000053,
  0x80a0000700006008540172a0170a016ca016aa0142a0080a0000700006016aa00072008540172a016ca016aa0102a0080a0000700006016aa00072008540172a0170a016ca016aa00e0a0080a00007,
  0x200002000060008540172a0170a016ca0168a00a0a
]
private def s8 : State := State.mk 4 4791176391023070802558395465742018471809274 11930301363091834624518459907559177398497029 3249811057757634114547 12635148 43103366582 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w8 : List Nat := [
  0x2000018000000046c0106c0006c000000146c0046c0106c0006c004300142a00e2a0e20800006
]
private def s9 : State := State.mk 4 4791176391023229220197797766749071969636602 11930301363091834663204086135227310989618949 3249811057757634114547 12635148 43103366582 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w9 : List Nat := [
  0x20
]
private def s10 : State := State.mk 4 4791179049479062333704515045688005445570810 11930301363741030226845968117468810121817861 3249811057757634114547 12635148 43103366582 58902408630 2363489084444036304931 292733975779082268 5445847098730800331286897525968588508164 83441912337585486388456585334620928 9663676483 0 [(0, 2, 0), (0, 10, 1), (0, 11, 5)]
private def w10 : List Nat := [
  0x20
]
set_option maxHeartbeats 0 in
private lemma start0 : (subLeaves9.drop 6).take 5 = [s5, s6, s8, s9, s10] := by decide +kernel

set_option maxHeartbeats 0 in
private lemma out0 : ∃ certs : List PackedStream, checkStates ((subLeaves9.drop 6).take 5) certs = true := by
  have h0 : chkP s0 2852 w0 [] = true := by decide +kernel
  have r0 : CanRefute s0 := chkP_sound h0 (List.forall_mem_nil _)
  have h1 : chkP s1 3746 w1 [] = true := by decide +kernel
  have r1 : CanRefute s1 := chkP_sound h1 (List.forall_mem_nil _)
  have h2 : chkP s2 2963 w2 [] = true := by decide +kernel
  have r2 : CanRefute s2 := chkP_sound h2 (List.forall_mem_nil _)
  have h3 : chkP s3 3579 w3 [] = true := by decide +kernel
  have r3 : CanRefute s3 := chkP_sound h3 (List.forall_mem_nil _)
  have h4 : chkP s4 4087 w4 [s3] = true := by decide +kernel
  have r4 : CanRefute s4 := chkP_sound h4 (List.forall_mem_cons.mpr ⟨r3, List.forall_mem_nil _⟩)
  have h5 : chkP s5 2226 w5 [s0, s1, s2, s4] = true := by decide +kernel
  have r5 : CanRefute s5 := chkP_sound h5 (List.forall_mem_cons.mpr ⟨r0, List.forall_mem_cons.mpr ⟨r1, List.forall_mem_cons.mpr ⟨r2, List.forall_mem_cons.mpr ⟨r4, List.forall_mem_nil _⟩⟩⟩⟩)
  have h6 : chkP s6 1 w6 [] = true := by decide +kernel
  have r6 : CanRefute s6 := chkP_sound h6 (List.forall_mem_nil _)
  have h7 : chkP s7 2505 w7 [] = true := by decide +kernel
  have r7 : CanRefute s7 := chkP_sound h7 (List.forall_mem_nil _)
  have h8 : chkP s8 16 w8 [s7] = true := by decide +kernel
  have r8 : CanRefute s8 := chkP_sound h8 (List.forall_mem_cons.mpr ⟨r7, List.forall_mem_nil _⟩)
  have h9 : chkP s9 1 w9 [] = true := by decide +kernel
  have r9 : CanRefute s9 := chkP_sound h9 (List.forall_mem_nil _)
  have h10 : chkP s10 1 w10 [] = true := by decide +kernel
  have r10 : CanRefute s10 := chkP_sound h10 (List.forall_mem_nil _)
  apply exists_states
  rw [start0]
  exact List.forall_mem_cons.mpr ⟨r5, List.forall_mem_cons.mpr ⟨r6, List.forall_mem_cons.mpr ⟨r8, List.forall_mem_cons.mpr ⟨r9, List.forall_mem_cons.mpr ⟨r10, List.forall_mem_nil _⟩⟩⟩⟩⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 :=
  out0
