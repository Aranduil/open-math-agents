import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-! Step H2: refuted by CaDiCaL LRAT resolution certificate. -/
-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h
set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x6e400c0cf5ca52044b286e40500ea100aa2085ba1144362f2b0030348329448f5a8401ca9b9084225cdb900328480f5104426232a00303c97233d4f500325c0f0300328c97234812000329c972344912,
  0x32fcc32acc400c0c04cc000c0c03cbc00ca042cb800ca041cb400a872bcb000ca329c9520448f548914a8b2b00325c0cf7a8400ca41f6e800ca51248328c0cf5a84026e4030172b105ba0942108d76,
  0xbe400be724c9afebe400be724c9afdbe400beb27be6fcbe400be727beefa00328c0ef9beaf900328c0ef9be400ca040cd000ca112ca5203d703cc82007c41109c1a902108c01019805d807ccc006e732,
  0x2c94e85e155366d991ee55ca718e67bf000c9723290a400325c8ca529400ca329c0d20448f50041fa9044a88215cc050098b115826f80809974bec00be4f548301be400be4f548300be400be727beaff,
  0x66aa92f8b90b6fe4fe172e28fa34a7bf400ca72329420ae6fe29d26a62fe00329c94a444c1f992651e15f796fe00325c0f29448f507d73014f844c20bf2beae6b12f8ad0b60fbf400be4a529323c08af,
  0x53a155366d891ee1fc6f7befd00329481123d41fa9020af9a74e9a700120c0f25ca5123d41f5c4285ccf8a9113082fd4eaacafafcbf000c970348329448f5c8c1f5c42715c5870c285cc053e113bf6ac,
  0x7ea4112a2085730140262f2b15c5860c08025825c4270a5c30aafc69efdab1984e85700328ca512c0d203d6f9294a4c0b335fc01cc81fa9044a88215cc050098b161830257109c5770c2a0a32b2bcb2,
  0x2f6feaa4265d0095c59a0a0b97294214a17648ca059fa5e42dbf400480f50441060d9f512fe001203d5980458366544bf400ca520448f5a882107d826f81109974bf000ca329c0d20448f5ccd7f00732,
  0xa17c7200a1498cbf000ca32948303448f50041fa9044a88215cc05a980262c45bf020ab13abf6b93315e7d8265d00806daebf000ca120ca7033d5120041fab2a4112a2085730140262c45080504eafd,
  0x15991988a6a78a740668bf800c8e6298ca798800ca329c0cf5481120041fa9044a88215cc050240a5d18c09c5b149c0bf400ca329481123d703be40107ea4112a20857301402082fcc094dae4af2ca15,
  0x4945650cbd2e696645fa3101b511b015c00c9728ca512c0d203d6f92932315f335fc01cc81fa904488aa2085730140262c4588c78886fc0aafd5c4275d00860850a94e270d130830253461ae4af2ca26,
  0xccafb0041fa90508621a1b4c400325ca329c0d203d72344b335fc01cc81fa9044a88215cc050098b114f844c5788e221e07b886fc0aafd5c4275d00860850a95c338816bf9d2ab0614ea6289998668a6,
  0x14020806117c5d3414d2cab934000ca329c0cf5481120041fa9044a88215cc050098b082ac3414233d8c0297109c295d1e8021821413aaa59a0b5fa70d444f858afd9106cd00032944b033d520ccd7f,
  0x4e9589c8a646a785546b66a67534a7a7a2100328ca512c0cf548057ccd7fccafb0041fa9050112211b624868d034000ca7253d4a448057ccd7fcaf3244e61860d088400c0f29481123d6a20840107d73,
  0x325c0f28ca4f548112c8ca407d710a4201746117de80a0271b6a41404408573014f844d56886ac536150aaa570c5815991bf2639a0a64069e88400c8ca429ca8a7afc00328c94a53d7232905d18524,
  0x2932bbf694536fe00325ca329c0d20448f5293231746134057ccd7fccafb0041fa9050112a2085730140262f2b44c6d8985c6300a5c4275d008886fd5314da52fc29a6388400481123d6a4ab1984eafd,
  0x112a2085730140262cf8cad131845f1762198220299259a4738985c6300a5c4270a174022fe406ac4e99abfcb934000c8ca649696bfc00290f5481121854c53615bf29e0aa68a95c3404581599140400,
  0x892611c06d1be227bc580a98370c080242609d6f34000ca32944b03480f5294a4ccd7fccafb0041fa90501132b15cc417cd09b6241b45700325ca329c0d20c8ca5448f534057ccd7fccafb0041fa9050,
  0x99ca75bc00c9728ca512c0cf548323343335fc01cc81fa9044a88215cc050098b115243e1131bc709ea1929c6199d0100325ca329c0ca4481123d7335ff32bec0107ea414044a88215cc050098bcad13,
  0x5ccf80816f1ece21f6a57982a0b43446e215c58709d1a1497472808162a9b694d53e94a72178293888400290bc2e69ca7000481123d6a4ab2a94eaa900329c0d123d40107c09381747a82788400c8e7a,
  0x5e02c1fc00c9728ca512c0cf548323343335ff32bec0107ea4112a2085730140262f2b44d018606117662880a6496211d87f9a87600328c0f23ca725481123d4a41845d44e622980107ea41404549021,
  0x17662898a61718c0297109c280a5740207f70d010a862729e80b11a46ea99a14f64876002a9536febf29c4e20a64800b56da1ed0100303ca120ca5123d41f5c4275d2a41100508058159926441606d79,
  0x448f51d8c41805f15f335ff32bec0107ea414044a88215cc050800902974630260ec5c792261cd9200325ca329c0f233d520448d015f335ff32bec0107ea414044a88215cc050098b115130807686861,
  0xca329c0cf52952044876310d01746017c57ccd7fccafb0041fa9050112a2085730140262d2444c2009c295d1e8884080242c1cc74aa6269c94c5354f1fefc70e6846efe001e87902c88400ca329c0d20,
  0x133207d7308c20caaa4110217104588e19180760032948303ca1123d7320801fccea25fc21004025cea40144462c45bec5015cd01d8c417c60175925c4270a029bf974884081ce261707f4045700325,
  0xcc82815c030101f5cc23caaa4110217145b1702071045312268947d31000ca329448f5c0d20cc82815c030101f5cc23caaa4110217145b09dbc081c4160761f6248686131000ca329448f5c0d2015c03,
  0x832aa9044085c409c280c5bc7145816cc46487634224868611d800ca120ca5123d703313320a05700c0407d7308f2aa9044085c516c5c0c4207104589a25341920006f1e5dd34000ca120ca5123d703,
  0xaf4e2b14e000785ed1d192001df7acd534000ca1123d703ca5201db320805700c0407d7308f2aa9044085c4115800097c02574099bb142188661a1bcc400328ca4f5c0d124805700c04cc81f5cc23,
  0x29153dcd017592355dd881dc9ac331d4a6a95c003052650588a538369dfab13a7cdf52e55cbfcd00014d53ddf77c00ae5b64fddf003293d520448a4ca973085bb08d78aa43a5354fa51386e2102e538,
  0x2574099bb141244551329e64994611747d89a204b0d5562764b000c8db82da8da3ca736800c9728c0f2929723480f5448c41db320805700c0407d7308f2aa9044085c4115800097c02574099bb1400b,
  0x30c43405f02c0a45513ab2a94e80f7cdf55e4be2e433700da4fdb04ed2ca60fc49a64994611f66849800c9728481123d703ca723290c43405f1db320805700c0407d7308f2aa9044085c4115800097c,
  0x5d0266ec5002c586292653abe4eab180e0903cbe5e6bf6c0330e94b7013b880d5561ea35400c9728ca7033d520448a52905700c04cc81f5cc230832aa9044085c416076115800097c02574099bb1418a,
  0x3405f3562288c611f62617194032a562833159797203a5e00e49aac4e9437cebf2f54467c570014e536b949800ca303ca4f548112310d017c76cc82015c030101f5cc23caaa41102171045600025f009,
  0x3d423084251003f5daa700c0410d8831000ca703480f5ca023084251003f014066232a10dc41d800ca728c0d20448f5cc81f0805700c045cea4ca82108c4471045600021d97c0240a02d74099bb140c4,
  0x10025ac1faa0bdab5970ccb72d19f39011a982e3542779dde5612c00328481120fdbf7d53135400ca3294811207c3f340276fdf74d0d000328c0d20448f501c020fdc27e5323399634000ca703ca120,
  0x5b585098467092c00325c0f28ca5123d4a40945710023085c41d8c401f2a010025aea8340bd4884117d210fc134b2ad17661b3a645611e8e2661f52c00303ca329448f50944008c217107631007ca813,
  0x84025ac1f094407084772428781588e1e78cc774ec00ca728c0cf5481121d8c401c3f62004084025ac1f5b585098467093800328c0f293d520448571d8c401c0208c21094400fdc41072a0116b07d2c,
  0x4481f098276fd3485209848c050c00ca30348329448f515c7631007008211885f0fd2c10d88012a8a896b07cd02f53804ead65c332dcb467ce44ec2609cd54b000ca728c0cf5481121d8c401c3f62004,
  0x6f14111eae64c0957000ca7281885f15c400942108d2c5704110dc44b000ca303ca520448f51d8c401c0208c21094400fd884e00404ea8a896b07d435b9c239047724314edf94c99665cbc57000ca520,
  0x38000c0f2548329ca0f5c8ca4295121885f15d21102a200c043dd73a8eab07c2410d6c7115c0e5d7760611747d1f95e989d5a4ca62f0b955e9b9bd1a2b1f89a11b5f000ca303481123d402a88041003f,
  0x6ad9c6ccc064c00ca70344b28480f51052ca8c0315c3f7041f5ac01aa0050906217dd77605d754e00c977b440a1218638000ca303481123d4010fce061aaa4d0e000328c0d203d4010fc0938189b3447,
  0x4570fea40900200c05aa2a25d96e3800802438618474d1c36699c4d8b47ca18001123d7035b16b00ddf00328ca703449203d52c15c3f5f041706a307c2401c03016a85d96b004e00e56e0200961934,
  0x4b05f15c400fddf00618a9024382a3aaf2a10d60711d80e4e000329ca303481123d52c77c0115c3fa90248600200c05a89763803938000c0d20448f54b05700618a8eabca95c86000ca728c0d203d512,
  0xa6d573fd009be1900120448f5ab6a550218003033d52044aa40056caac067042609d706fc134f5f57dcc0308b46919300329c0f28481123d52c15c3f3801fa91c101041a88e000303ca520448f5ca193,
  0x1885f15c400fd2c38022452a470401010061044362c07aad6c081937094111847ab982724e4044130a1918602a7c21a580b956e938c95e38000ca32529057485f05f9608655e986321ae1a000a429693,
  0xe52c00325ca303ca512480f5290a51003f08422452a470401010061044362c07aad6c64c207094113c47165f9609c904c280a6187182a0b5f071d604f20f2f8cca4d1400325ca303ca512480f5290a5,
  0x70424014075d81f12aa84d5212e4bc5f1d7760611755e5826275610a6d1a58000481120e0397c9c37e9325f000ca303481123d7293806217c57450400fea3aac4110ea25f004582a407c2477dd87115c,
  0x3d703449604b0033806217c57452a21043f7041f7c5df0904a12ea84d40575dd81847d5f03e0f6d958000c0cf50057785c0a2d8b56717c00325ca728481123d703290a54b0033806217c57452a21043f,
  0x4b0ea3aeee58000c9327952533b52c001203d7281003fca9887104313c00c0f28ca520448f53806217c57450400fd2c01c03016a21044a7041f091df5d9600e03970d6e13c47020096343800329ca120,
  0x4504f012a21053804c4aa942e0cc025ac1f12ea8454400fdc60e9c25b847391c961c285dde0580db560717e62c4c9576598d00303c972848112290570fdc23e46217d2179c5d9911e4ba661f4725bc6c,
  0xca703481120e0571d8c401c23094e01885f4504f012a21053804c4aa94025ac1faa03f0b98d119c209d436fcd04d1d57d58d000c0308b4691d500325ca329c0d20448f50e0571d8c401c23094e01885f,
  0x45038094231d8c40080713c04aa2a25ad351044a07d3804ea50cd8d85dc961c270a1c25b9777b8e404415175e0adab3794c5561a37e53204400ca3294811207c3f11d347082609e117d5d585c00ca0f5,
  0x2a12fa558d00325c0f29ca120448f52902715c3f7084608011102d7a9004cad210e1327e4bd562ad9846117474b242d7a1dd0a4e0003033d4070099665cbc0e000c0f28ca5203d51215c400fc5f188e0,
  0x13d8d0032848303448f5ca407008570fea40118d5b16b0858d00303ca512c9728480f5c8c570fea40132b6fc07008114844008027b5dc2118e0aa195084294caa37e523104b6608db8aa271b06bb6267,
  0x10d8b63400ca329c0d20448f50fc1f0882477c0161809029891199600ea8a89770f6ada953668c00c0f293d5204482207ddf006a3aaf2a861bb0c196001123d729c0c57008076341f088245b16b09404,
  0x4440a89bb00c0b03030a8eab13c43570395f6a60f859639c935cdc89cdc003290901f765db185c9000f548112c0f28310400fea4704041044362da3000f548112c0f2815c400fd8d311a3a91c101041,
  0x5ac250104f5f400ca72848303448f5634570fcc468c1f0882477c016180902989118dc1072a6f8030c1765b9770e43e724e2761da180dc00329c0d20448f5ca05768c223101f77c090043f6244602824,
  0x38000ca12044b030fd8d68dc201d9377400ca41f089df63400c0f28449203d4570fd8d370075f6a40101376ea364c4170982118dc00329481123d72808538a884176c00448f5ca70301c0207c220916c,
  0x8a0dc00328ca5203d5123705711c3f382a46241f0896baa2a2020094d16d6719a0c0bd2d1f238000ca303ca4f5481123705711c111003f005dd09421311db5aea8a897d04ce04d1c2b5df7098db561dc,
  0x480f50183fa90240881f0158810c76aad8dca8471213d625c5048090f59a670c0308b4800120030348328ca5123d41115c400fcdc120e000c04ca988a9043144220917d7158f3103e0f6ab7261835cdf,
  0x328ca703c94f5480a444857484400fc113700501876ca988a918daac4307c22092a27115c3dc39049860240a62446659bb030305f83e724d7986271845d1d1da75a365843256df804400ca72844b03,
  0x7343d0c07461847624085b57000c1200329ca0f5c0d204483fa917d3118d090220240a62577118036ef2a1d000ca728c0cf54811215c3fa901f0881172c051d812ca9cc635861bc09735890c0466ec12,
  0x8cdb371bf09c2870977118e38721d1e86b7807a00328481121043f706c611d3470835099f77395837000c0f29448f50100107c225ac7400328ca520448f5c0c1115c3fa901f0897d72c12311cc6346f,
  0x40401b2b1d1a3b18071e8217756c64dc1aac4611d2310541609bf7e6ae04cdb0a01a8621b8702a1c5581ad7e99d9538ca82da70a54fd04400c0cf5ca329449201d03fb1806010015aea2aa04170538,
  0x1058204c43019a301c015b020cac11c092110012a945371c2c45ed23713253695a4cb2048002928aa24ad37000ca325be4a40470215d210b5197a2661741200303ca725ca112480f5c8c574843f04412,
  0x4b412002f9ca7033d725ca12044b231d0570fdc110d23019a301c015b02001011c0921101e399ca72a26517ed84bc129c05e38d4f885aab494d04800c96f9ca728c0d20448f5290a515c46010740fdc1,
  0x58400c9728293231c47010d2315d219926629e671ae328d52d38000c96f9c0cf5ca120448a5290711c07415c3f6fc0668c070056c09dc2119c110c04cac11c0921100121ae2a17d4ea4d4d992328d666,
  0x70441608130a02908011484a79a16161ea50a91b85a0d2c0aeaf6bc0641900329c0f28481123d4a4294740fdbf019a301c015b02770846011c11058204c430804014d2d71d1b46975a6c1a2e991af418,
  0xc0cf5ca728481121d0570fdbf0840668c070056c09dc21180470441608130a02910d233e4110669f2c0bbaf5a40798caf13306400c9703ca728c8d20448f51d0570fdbf0840668c070056c09dc211804,
  0x49583822ab246b99ca79954ca7d412f161b482c8860e52c12002f9c085d535e88842dae961002f9c972848112ca723560711c0211d0570fdc148c11c092117d4e3805d536620655799e6529ce000325,
  0x5406c5d6708c8e42992ea6a7352d9600328c94a415d219906b1be328d6664b4e0002f9c97033d729ca12044b231d0570fdbf0840668c070056c09dc21180470441608130a44348c203e411c092110071,
  0x1f9578cde7064592f5c60b42cae81200325482f9ca303ca4a4448f5c8ca5048211d00615da301c015b0200fc40b5c11c094e1885f6fc2770846011c11058204c2810d233e521990a7381ef99de20a918,
  0x55d1a8cc199d859754be29dc6a611765800be725c0cf5ca72848112290a51d0570fdbf0840668c070056c09dc21180470441608130a5230832b3e411c092110012b5c5f539961845d5356f98a931ac6f,
  0xb02baa401e304b5af2952e41200325be7033d729ca120448a4c8ca50487415c3f6fc21019a301c015b02770846011c11058236c20102d7047025385f04c2948f2b3e5211845d534755be62a4de71ac6f,
  0x1d0570fdbf0840668c070056c09dc21180470441608130a02910d230832b3e411c09211001236ed717d4e65a64380a77be670a9501b2a55d63214d2d390594b9c7999c61c82c46273a60a6469d556a9d,
  0x48404cae610470217660534611d03f6fc21019a301c015b0277084670441608130a02948c203e440b5c5f5396fa4c7e1f5e746a9b2e8b9066bd2f41e692bc2d819002f9c9703ca728481123d4a4c8ca5,
  0x132b9854da4c5d980a9188a6184740fdc2119c11058204c0668c070056c080401f87d9be683f52f2b17571a9ba702d2eabd83c1e2babc2b0002966a9a4622d4003d72948112be703ca325290a504857,
  0xca512480f5293230847415c3f7044148c0668c070056c0132b04702484406fc2909c28708466081298461176602981936e272d45f2b267994a704800ca520c8f03ca325be5123d4a429411c094e15d21,
  0x15c471d03f70821019a301c015b0265c048704410101907583068510804071c4348c11c092199ca79945fb5cdb38de278ec90d03a0eea5a984e2b0003d729ca12044aa26302210dc106400be703c9728,
  0xfdc1104040181907847709a301c015b02609d83144430832b047020e83b3805f1894e392291ade953612a4d3d2e931694e000328be411c0857102d2175928a06b38000be725c0f29ca323481123d412,
  0x481123d4a52b07d047025386217c1215c48084740fdc110404018190745168c070056c0804071c43cacf9486648de6629d2da951b98d4ba6a92a64be3f400be4f5c0f2848112ca4a42941215c4808474,
  0xb5de436cac002f93d703ca12044b29290a52b0e004857120211d03f70441010060641e11dc268c070056c09d8314420cac11c0862538e48a4fd1754d8c29356157852bd2e8fd00325c0f28ca6f929323,
  0x185768c070132b00411c09210fc215b1c11041211c487081909c1e074ac18550182611c46c7a82a0aea5b02bd50012003033d729ca1204481215c471d03f70821019a301c015b0265c020100ac380fd,
  0x32929303ca325be520448f5047021845748404cae611c4120056b080740fc40b5c6c18063a88417053804c234540668dbf8cc270c4281296e7b97761ea5391602b000c96f9c0f29ca0a4481123d474,
  0x2b047120e07083a0d5e92b000ca4a4c0f28c96f9481123d411c086115d210132b98471048015ac201d03f102d75386054063a88417053804c2301847125c20994382dc6ac1d52b539836370cc4aa94e0,
  0x8c43317aa59c1273f400ca520448f5c0f28c94a4c8c5748404cae612b012a88411d03f70423456647a4a71ae6738000c96f9ca728c0cf52912044812012a21047415c3f70423cac11c0921184609846c,
  0xca0461d0400fed7b48db16a2d46c00be729c0f28c94a4c8d20448f515d210132b984ac04aa2104740fdc14e01308d150056b08011c08406fc47125c20983a3805f1b6d7b49eb998db1aec999c4c2a1c7,
  0x49c00be725ca728c0f2329120448f52b012012a21047415c3f7053804c23454015ac20cac11c0921102613f4270c428709c711d1b17c6253a647b8a799c6b1be6647aa51292a8ce6352e0d815583f400,
  0x3d4010116b0a16e36ce342de04a87038c00c93273ae5696c8e4a800c9327482559508442e3d42c00ca7283d703be520448fd047025340404806a88411d0570fdc108eb00056b080350e9436fcaf4d210,
  0xc0d20448f52b0121d00615da301011c08400fcfd175277096e4bc4611c1a1d4e48b62a168593859138400ca728c0cf548112012a2104740fdc108d380056b019c2118476fc310a17738de74bc00c0d12,
  0x19a3047021007eb5ed836c49791bf098e47085d46c7e00329448f5080270c56e7a0e439000be411c085f1f8fd1f800ca725ca303481123d7232b012012a21047415c3f7051548667994a73f400ca2f9,
  0x7b0e0002f9ca728c0cf548112384ac04804a88411d0570fdc108d380056b08011c0840b5ed836c49791bf09831709e846c5d39000be729ca3033d520448e12b012012a21047415c3f704234e0015ac20,
  0x1d03f705380056b6fc270c5c25b9de79c464a86b36e55952db264db00325ca728c0d20448f5be4a439011c085f3f47d53812012a21047415c3f704230056b0832b019210d543ac14d984e0992661ad1e,
  0x535daac03e4d1365ded56d0e504800be7033d729ca12044811c08570fc01010740496ba8820105c12b0e11f8e417c62538fd1f4e0708476fcdb0c54b8360f814be01000ca303481123d724c9c04a8841,
  0x104240881f0470248412725d90f861536d599eb053d34bf1b32bc1200328c94a412922104574843f04a611c06d8e012002f9ca512c0f28480f515c3f011861232a016a45f4c400c410902207c11c0861,
  0xfea4089bcca80307d6b624085b43070c1761849120055f4c41042404702101c97643e1845d53501ac0624d2316cc4d2bd8e6c41b18800be729c9512c0f28480f515c3f011861232a016a45f4c400cf8,
  0x5047500329448f50881f5ad6e02462002f9ca728c97033d520448a4010570fea40902207c11c0921625bc48b2a00c0505d6b0216d0c1c3048623886f9854dac2ba4d812002f9c0f29ca0f54811201057,
  0xca8227141f7654d13c25af133800bb33db71f800be725ca70344b28480f52905711c3f01186a906200c240884f0958d0272a119bb0c175029883dc1f04702484401f4d71e627985d31d4327814fb06bc,
  0x2c875002f9c0f29ca120448f5010570fea407c2411d8618803ca822119bb0c1d91ec11c09c90f84f0958d025750300a6207e50557b05e053c7b00329be728481123d40415c3fa9011c09c90f82462043,
  0x3d7232900415c3fa90240881f04702485c97643e1854d7166729e65532fca31331f800be725ca70344b28480f5290a515c470fc0461aa418803ca822119bb0c0f70901f047021d5c97647b0f94da4e07,
  0x994a71d400be70348325ca329448f529323010570fea40902207c11c0921118476186200cf7ca98813dbb48c4309430634095d4751f8d79846117667981d329ca845e652d4731cc00c96f9ca72848112,
  0x48c431d5c97647e0f94d1ee9381cb204800be725ca70344b28480f5293230485711c3f01186a906200c240884f0958d02473119bd0c1757018814c405f58f48f2a3dc11c092135cdf986281845f1f667,
  0x6243c635700207300329ca303449203d40415c3fa917d0881f1072a00c055ad6d310086f98911873002f9ca512c0d203d725ca0a42940415c3fa90240881f047020484611c73619bd1883000cf7ca988,
  0x4480415c3fa9022a88030904f0483c63439620435f411c0840118476ed860c00b029c90f8367157e721c00305914d8e6400eaeeba5187500329ca303481123d412010570fea4090221cea26ec031184f,
  0x15c3fa9022092b007d6b04811c0809021865b5340c2b5724361ec00be729c0f28481123d412010570fea40902204702a88036204f10c3c6347562409021865c0480c1c57243e1d400be703ca7283d520,
  0x1cc0415c3fa90300901f047021d5d953475002f9ca728c0d12480f5010570fea45f4240881f047021d441ca8030156b3107b6244611dbe61830029c95dc3e1d400be729ca303481123d4750132a01403,
  0xca728481123d40415c3fa9022a88030904f0483c620431cc3007c11c0840120517143e7247b1845d7687d1be281f800ca728481123d4730482f010570fea40902207dd475c6d1ec00be729ca120448f5,
  0x1007b1845d2b036721c0164538c45f1f5d80f000c0f29ca2f93d5204487b04702174611f8570fc0461aa408aa200c2413c120f18d029881cc2f0c01f101d67687d1be2814ea57000c0c97e2b000be703,
  0x44af9c0d203d4750f004ca8031ec11c094d15c3fa902201424ac01f5ac120f8365dc0a61ab54d012002f9c0f29ca0f5481121f8570fc0461aa408aa200c2413c120f18d02589620431cc2f0c01f04702,
  0xf0003d5125ac1200328ca5204484210421089c10440000c671a06a8d80400328be729c0d20448f515c3f04702012a407c220917d1cc301d47b0f0615372a00c05ac0c4049da38aa5ae93600c00ca728,
  0xc9f1c39400c9f1b39000ca003c68e100329c64e000303c60df000f54496e2b00000c65198698a86500112481c21f800ca42308c00c0c061ec00449206fc7500112481c11cc003d512482a415c00ca420,
  0xa4a216f000a49e5600032329ca700323298a6000a5a115a00325ca12253c00c97033e53800325ca51549c00c971e48400c9b1fc811e002fa4072140400ca4f5c890100324c74fd00325ca1213dc00,
  0x64800c9f249759000327c925a5bc00cc411049bacb875cb4730d47eccc46cd0650a004780df380e1390e53dcfd4051e484571ec235dcc449d3853cf23ce51250994255aa06f2298a79ed60529485bd09,
  0xccc117247a72c00be70272400cc733cd32e65ad717daa0012044ac665800cc411049bacb875cb4730d47eccc46cd0652b0571ecc4069db011095bd906489a3ac4b16a4b644ec424005bd9026c9a2424c,
  0x331ccf34cb8040472d049ba0f0571cc751ec2376c350a07e5dc46195e04246e6a9cb17dcc46ce3174e3000f5ca72844803480426fc4170435708460c425a9040b5c641c62a46de81dc5d875cc00331,
  0x3d59c668b476000481123d6a5ae93675c00ca6f675800ca1d4bddd400003c9ef875000c0ef574c0000c697380000cd234800c0c0573400ca424090003d5206198600303009aa000031a91b0030300509,
  0xa8c17015b3552d638ad91358e8b41b545b1668af778007fa002edda00328ca7033d52044b3311c4910011109c25b86207d7d1d16bca8080156dac0304d1c375db34d8168018f7604d2bd8e6c41b76400,
  0xca725c0f28448f500ca4480a5106a3015d7058427047463d3462417ad5b36340834d1612522551de77e6d1c46e1b15987dee9e032471299cdd82bd4badab406d1c001201847c87ddf003034811200cf5,
  0x34154c0ad2b606156400ca5123d70307c745af2a02805ad6b04d12200328ca703481123d6f9ccc471244004442105c1a8c1f5f4746340562576ac017020394d16d0c1d70598f769de7611cc086347000,
  0x75c3471c4d1318a0699456535691b62e00200328c0f29449203d403ccc47100491084148aa4704010181d0956b312b009943719d70cdc71344c6281a565a4552d7b4ad81f01d0032800ef9100bb2f5a2,
  0x406095db5acc4ac013099434d2102bcd07d5d500800c0dd900836044740f922ca9770140500328ca703449203d7331204712440044421051c0947676c35312b00740201d7d4d1775af2a8482604dc6,
  0x42d2c1b07600303c9724c9ca53e4ea3aeee974ff3cceda147600003c9327480f504c641c50bb28ea3ac54975873cced9441d00003b5ec9190050032848303ca4f544b3304442105d9008360e805a91c1,
  0x104d01de7a8e12e4d5a25529b400ea3c8f33b65134000292f0baeec270ea00328c0c03290a5c93271a8690180110a334d5a25529b3fd002e25abc10c3b259340003c8edb78b8001203d413b285461c76,
  0x7043570b33119db04eb075c310944071d6e31115014691a9e0076c679c5f175ee1d872341558cc4a61cb896a5d430ec9641d00303480f5018d061db44d8d000328c970300ca42946a1a41a018013e442,
  0x329ca12044803104427042510153b5c691a93b1a8003d729ca12044803109c24c84170425a90400447a7e553b5c691a85f4ec7600325ca703ca003449203d724c9c42a90010456b009bf0a0065dc41,
  0xa9006105c1310381d869003033d72848112be403008426fc41704350456ea9006cccc4069c2119db04eb075c015ac280c4400742ead9352eea66905a4c876c094cb406a1a064839ee52c614be2d1a41d,
  0x45e71c47036d2a8ad2c151871a800c0cf5ca11248324c9c426fc41704357084610065a901e018c4068130c46c1ae1d8b05f12c5a4de3864470056b41a54b4aa543c8f33b6511a400c0f28481123d442,
  0x192c679c5f174727b8d00b95571a3312c0100329ca112480426fc41704357084610065045e0730251a61c17c6a175ee0b9c612c5a8c86900329ca112480f5109bf105c10d5c21184019431095c7a9013,
  0x481be1080000c641040000e368a864100003d5206241d00011004126e80600329c97033d72800d1248002109bf105c10d5c2ccc4610065076a4004115ac280197776c13ac1d75b8c40c515095e073069,
  0x3ac0044920700ea0011b738b8420d036c8e2e000c9f2496cdb00327c9256340001907ab6c942650a2e1ec184b800327c92572e000c9f249507a000f5678760000354c6a0000355069001208706400112,
  0x2b0001051b7381153f2ecb5096a80902857ca81d6eb2f734146e4022b0c45dab05dc460e43d1086475dda17d321a46a6bc7652cb81c0e2b3c4b12a2c3a8613aca64766c3b12e10800292753b0002926e,
  0x3d5125b4060012087c0200331ccf340472e00804004061d17dca986734173486202ab05d81d5dc391183d1944075c422b05f8cc4b129353aab60418e2e16f640ef44090930010010f42ade2e0004821e,
  0x6a98f73576cb56f6409b440f12424cb8c4c38ad3b64613e4004492070cef000f544920a94ec00109cb857cc733cd32d12a380404d6490f446e5b809b2424c108004272a6ab31ccf34cb98f8c0de04000,
  0x47000cc73311d09cb81d02011018570c1ce0085f12049ca9cd6a976cd32d0f8423b0ef058f963d0f446e53c508b890b1f484b664c77c4cb4d15001209010b00008cc41101909cb8570c0ecca816ccf34,
  0x188090281d5dc4611c3d2b05f8cc4b128ea2e16f6409b440909304b001ce4272a737316a8115db33311d3751d60072ecb4471200217d15b6ad50e5ee7294d5791c4897c4d515001127c522000f544aa8,
  0xe41d5dc411183d1905f2e1153aacd1284b00109cb98602811ca9cdcc457091776a976ccf3443d1142a514540046dce5bd901e8902e0004272e455863484b12c0073909ca9cdcc5aa04576cb857ccf34,
  0xcc4110484bccc470740809001ca81747134190d3300e3000f5668d3000f5670640000334c6200331ccf34cb8e34244b618d2024400744612c0046f31ccc11cb9096a857ca986091cd348620240a12d76,
  0xcd32db5ad91358f8c4de4b000cb8570900112f31ccc470772a05c1157d4d1911c4d12a000031a06800325ca5164580012f31ccc481272d19c6b1b2d6b543e4880000c6719c00290a59b5150032e15dba,
  0x4d40000cd435000296784bc001832e15dbacc4110484bccc4707408018301882453c684a9151b52c0ddec4a80012f31ccc4811c360deda0dc00cb8576eb310441212f3311c1d020060c32a7357d31049,
  0x7357d311161254fcb4604a92f352d64b0101b4794a5361e4002966b4d800cb8574592f6eb310441212f3311c1d020060c062ca9cd5f4c405c241232d0f97735037b557b040e24a5ec4d4783500029672,
  0x1272d8e2d6128633bed50e4f97a50b00109cb8570fb31ccc4707408044060c00212049ca9cd6a97645b34cb4ec3bc1663cf943d1142ae5ba4f14a50b568813e400cb8576eb310441212f3311c1d18b2a,
  0x1a0701c5ec4b0370dc0038dc91e72e15c240054d53d156eb310441212f3311c1d020060c0623510b0406f1344cb4c4d000e37272e15c240054d6eb310441212f3311c1d020060c062ca9cd5f57631048,
  0x1232d72ada0e52a00325c0cf83e000290a59dc79000e37272e15c240054d53d15ca9cdcc7335f4c44883712c49cd0411c62d1340038dc9cb857090015354f455bacc4110484bccc4707408018301884d,
  0x218e06c792c4ad018301897605cf845b2d8b6d60406f4a5ecb65351285e3792a0c91d109fdabd4c4c52c55db2accb6a829646010000035452c0032e15dbacc4110484bccc4707462ca9cd5f4245d8c4,
  0x73412004c45d808188060c0e37254d45522134d40406018d0b1bdec0deda7b8390400012f31ccc47124f9108370004d38dc9cb857090015354f4572a73731ccd7d311223503712c49cd1ba0441211c1d,
  0x1f8260153976c1309c7b68d1c0e0d5134003d5125c842000101d32dcb87308c0142731044120f333cd2d712c471f82772d5f53437471340dc00449f70dc0012f31ccc4811c1153f2e15f2a075ba0917d,
  0x72d4c1b1e40e934562111e40004109cc4110483c1d32eccf34b5c4112c471f82609de17706c7903acb47308c0172cad2c54c685311aa1118c000dc101d32dcb87308d09cc4110483cccf34b480112c47,
  0x785dc1ac6c0ded24e44c71e310cc423b0dd12a39134ad18c181e6036a5a02dc100004d0dc101d32dcb87308d09cc4110483cccf34b484b11c7e09805131c70cddb04cec12ad710427785dc1ac6812239,
  0x46c483dd4f4714e534ad2c43780e05299d50cceb582143b0a74c44aa3e3956c6f7b049000a5a483700329094250004bcc73312047127340472ecb41042474048731f83c08ddb09c26b5c0104c051a041,
  0x7254e2b4060c042059af6a0c04d1ab124000404bcc73311c11cbb2d15c731f9091edcb0942376cc404813125431a54e0e0490032e15d09cc4110484bccc471f826cb47376c1308c0172c1017d270947b]

set_option maxRecDepth 100000 in
private def cert1 : List Nat := [
  0xd401000490411b12f31ccc470472e6e8241d17d04801ca81d38c0805dc9538ad01830131344c5a87ec160c8ec4a84a004006adb53004c0001012f31ccc470472e125ba090745f4120072a074e302017,
  0x427300401205c350fc261187e10c003d5206083f000f5449700d400ca043084003d5125b0170030301c070032908412000a529293044003d512482a204000ca03f01800cb72ecc73312c47124011cc7e,
  0x54003b2bdb014012c001260b45c4a000a5a4449000f544975108000040615c7b68c07427300401205c3c1cc21cac11cd055144481f9c7066d409c260d042055a04c614824c0054000040615c7b68c07,
  0x401205c3c1cc270983b1d60b120c0066140793daf44c0000101857cc32b0dca6580a71eda301d090401205c3c1cc21044f7054750a4270a20f1f9eeb502a3b0420684a3044b061914b92da553351a90,
  0xcac1068c1104807534ad2c47305c370843c298eb10c130544c1f855118750a42883d1a1282c301c6134598c86b18de27c1a0104d90aa2e3b0530540000d5218c002969d134000040615c7b68c0742730,
  0xf548180310003d5125c4c10032811445000f5449732dc000046f15db90f32b130116aafb2b6be4e9a76a037124fa1e400ca0441100000509cc04c1bc003d5205fc4c0000172406cd0574e109cc07b,
  0x20cb374e3000f566cdd001127d0d900325ca513354003d512ab0790000146dc95385f055b90f06f15c441e72fa84b70441208d4d2b4b1815c40c445304c43480902daa7a4d4afc3a054003d5125d0d4,
  0x4818342c0000457019b93543c110151e72fa84b704823710e31a4f93010b098d944d4430000449206f113001127cd0b000a4a28f900001cbcb708c1215c066e43c111c4114c4a8479044c080c26350d9,
  0xf0754a4370a4b43320f12815001127e529000f544aab470003d59531c000041515c79018446e43c3004c041aabec124eafd2dc08734d442d1c62c27099448252231cc0001127d922000f56651c000f5,
  0x3000071e0f4f04a00001cc0100486f0187310c131eda301d090551b0e1dd64d1c4ca184a42a1a99617d14b403800015054000041530109cc07b1bcc7cac1068c061a41201c111cddd64d1c05c554c8c5,
  0x479210f0061cc4304f342f8bd7560b4aabd07819af0ae4ce0fb0ec20b5303b12d0020b724731282c0b6ba3014d2b4c7580a7461144a80029698450002a0a631cc7000a5a68c7003232a0a8001f07b95e,
  0x3f501479210f0061cd234e20d4b8a64684d2e8b9af41e066bc4ce8fb08a79ed605294d4c0df000a4bd130000a5a652e00325ca12348c000047b1bda301d09cc010048170a02937ce0384e4394f73f501,
  0xcd32b4e1ce381412e4bc1292a135a46d12c468b8062c00a9f055e6c3fec13c8f33b6510600007818b041800001cc01004abdaf01e380000052d1ec6f68c07427300401205c280a5c937ce0384e4394f7,
  0x37d3c1eda301d0905c3ccd1c752c280a446cadce0a82d7c1c655c599b2d02ac412d4ab000a4a784a000011bc061fb30040121cc551d4387245f5381546cdf2b94b2b52d1eda301d0905c280a43c10c13,
  0x154750e1c917d4e0551b37d3c1eda301d0905c3ccd1c7060ba4e12d1351a2f04304cad6d0b0540ae52c29cadce4004a2ac42ae8ff8642c9cde31044a00001cc0100486f01873154750e1c917d4e0551b,
  0x1344aaf2160a8ec10853069c76c51a3fe73104b83c8f33b65106000004180e0b01bc061fb30040121cc551d5c917d4e0551b37cae2b47b68c07424170a14112ac16d81a1280000730040121bc061cc7e,
  0x10c1201c1305c3c0e1c95381809c261d4480641e128ba2e5316941800214825d512800004387245f5387b1bda301d09cc010048170f0061cc4304f344e01546dce1f8551d4284b4df2b54b2b8182c0ba,
  0x7a86a5628f2a11f9bce10011273cdf00003344d1000f849cb73100000457019b9128122df2f132fb2ac00449206ec4a0000115c066e43c1104ccbcb73101208c45710380000105509cc07b1bc1068c06,
  0x1815c066e43c1e6be7254e3b400004570184c3b72f140b712812130003d520604ed001127d4e5001c9538e40032c06057019b909cc1349aa098ab4e8152f8d50f0c446dce82e09ac43a2e4d137c5f,
  0x12b2f02c504eabf3b1ad0e8337a5794980e3cc003d59f3c8003d520628200000115c066e426130273040a6a83c110b7cbdcd052fb62d8c5e4504e81f3b20a0d01400329481123d41fa902050945af81f,
  0x8000004152e4ba06057019b90984c09cc1024d26a83c112be2f414048230404a7132f02c504eabf0803a161c86b53e344f237cf3080000045f06057019b90984c6a83caf8152e4ba09cc13481208c10,
  0x50b9082094eafb12b2f048b705000338f27254e080000041815c066e426131aa3b4152f82730409310d5050121293a080692ecca05000a3e8d29cca000bb2bcca3c8bb0001815c066e42609c3c08209,
  0x2f2f38469028d26a8262ad3a140152f4be354c446cda6b68f4fd5d03cd129ca86517937e7b5805c07c331f461a5ad93f03a081ea57c14000a4a38200000106057019b909cc10983c0544c6a8093b4bd,
  0x17c5d7b84c0b8ecb4cd72ac00060386a857019b90f2a9ac54e13000449d10e8003d520614330001815c066e4262ad3a09c15384e4394b905122050000041208c1815c066e43c111c4114100500c09cc1,
  0xbed3a050d402009054be354c446dce724bb0e8d31046a560b9a3ca89aa6f4a0ce0012044ac82ec00004180e0143500930457019b90a0080f0440551b7381208c31041c4715e0cbc4516d580cc3a79d3a,
  0x2df2f0e057019b9bed3a14010050d4024c10a5cd6a84462c08054bd2f83c46c2a3bc5837ebf6aeb906d914f8da534ad31d6029d18450c7000e4510da37c00449fa368000072c2ac182df2f0e057019b9,
  0x50d4024c10a1aa0f11b738780b17979c16378ec7c02a1e0000045f2ac182ddcd0e1aa15c44cbd8b114066e6fb14010050d4024c10a42846cc77c1ee1f478185e50b4efb6458171ca1e0000045f2ac18,
  0x6e6fb14010050d4024c10a5cd6a84462c152f4be0f0ef3b05837c16afd7906c2ca98c7000012ac182df2f0e057019b9bec50041aa0f02a31cec0b0165e47d0000117cab060b7cbc3815c066e6fb14010,
  0x541400001cb0ab060b7cbc3815c066e6fb4e9cd050d4024152f4be6a8d50f0c446c781046a5607d31c2d5e4162d55f3aca829a8fa2cc505400cb0206d1192e6972d4a82d400004ab060b7cbc3815c06,
  0x327c925c13000482410d400004150432f1d0246e9b913c2563406128351180807422000f54818806000ca4220540005014000180e1aa050ed05000004180e057019b9050d4020ab2df2fbed3a3384c,
  0x6e57d6b9ad1a4e43347d2ac00449f21f400004146e9b9118740181d05410cbc2413c2563409618487391b8a418085c5145130e45fcd0d80341ca984e3b0d7b4c5d8c0412e10f4464e204960d44c3d078,
  0x2408618b511c484f53144dc5374390f9ff804b031c000041405410cbc74091ba6e44f0958d018181181d02408618782acb52e93d4c4dd7f0b11e000051ba6e57d1d0646d54e2d4000041405410cbdba,
  0xcbc74091ba6e44f0951c0198602d8d028d20c0c8344b82eabd0fabc58d65b6cce418c8001208f8ce0032c2e8b1044ba00001050150432f2adac320c800001050150432f1d0246e9b913c256340606021,
  0xcbc18155860904f0958d028301e05f48d164714e3204d360b12ccb06b2bc6e29f030fb10a960e51d8404d0000105410cbc74091ba6e44f0951c02d8d0297d45abd0fabc2b9b04b8fe360000041405410,
  0x2c0112f21332215b043936000004150432f1d0246e9b913f340190f4450a944c800001050150432f1d1ba6e406060556182413c25634d2cd11b739922e059106332e000004c7050746e9b90181d05410,
  0x1d0246e9b913c256340a018180e4365f84b03036000011d0766e9b90181d05410cbc18155860904f0958d0297d10ac103cae6bcda00001cb0746e9b90181d05410cbc18504556182413c256340a2c4b3,
  0x50746e9b90181d05410cbc18504761558602c2413c255f734360ab3003e3204b3a80f14d8f30000004141d1ba6e406074150432f06141155860904f0951b368390d8c03aa13500c0000010541002f2f,
  0x38400c9b1437c00ca70d37400beb15368003d71631c0044b1730000c0f0c1e0000072c17c140c0150432f1d1ba6e4060617d4587831c1d1558602c4d50476538b8300ba30cb92adb04b8493e84d00001,
  0x1d18605410cbc2413c25634d2300c7368d1374df384e4394eb3b4f2b6c993a0f33d2e6bcd4930000c9326a1cf400327c92553cc00c97133c800c93123b400c93113ac00c9f1039400c9f0f39000ca30e,
  0x6e9b913c2501818085233debd0f9c5af13332a002fcbf0032c004141d1ba6e406074150432f060556182413c256340a1185f2e021504765394d044b92f213800c87153336036b043600001cb1ba6e406,
  0x4f5317151c0f94e804ba0d8000044d17c140c07805410cbc74091ba6e44f0958d018180857dcd01d154462e1863480a02cc0638598c8364714d2fcb32c2bc6e0c8031c8108390d800004150432f1d024,
  0x5410cbc181558602c5f088300904f0951b03c0e12c42ae83e0e54d7b80e0032c04449315b00dcfa0dc00cb0c32e4ba6c0490dcfa134000041405410cbc74091ba6e44f0958d0181808436025862d448,
  0x958d0284617cb8088305f7340de185700c03c3963d7e14cc83a83700001050746e9b90181d118150432f0605517cb8088783018602c305f7345384d360372f00e63db04f03700001050746e9b90181d,
  0x951c538060744617cb806055108220d8b333c0e03800004150432f1d0246e9b913c25470066180b6340a088300617dcd18f14cea322bc2ccae6c04200001050746e9b90181d05410cbc18155860904f,
  0x2c0a638598ce321a95f3e6002f40a00001050746e9b90181d05410cbc18155860904f0958d0284617cb808830cd0374714e1080f3b05303abc43d119464e2500a000010dc1405410cbc74091ba6e44f,
  0x7ecc602c000041405410cbc74091ba6e44f0958d02406618085f4694c5ab03800cb0146e9b93dcf90446902c000072c050220d85f0c0150432f1d0246e9b913c2563406060215f4f7cd01d15446618d2,
  0x18180843602809618487143e02c112d00e0280008830091ba80a0033011000010281405410cbc74091ba6e44f0958d0240661848060217143e11d130e408088360c0bd3080b330ab0341c5e83203a01,
  0x12044ac707000004150432f1d0246e9b913c25634060600e07009074765040e000011d0150432f039ba6e406061861913d070003d59d0380048112b100b000010502205410cbc74091ba6e44f0958d,
  0xf02568c1701c3700196019b91bc38050c109cd40e8620d800028380f0d2025ed3502705000005ce051ba054241d1b904006cbc1813c25634220c00a7240b4700e860d7071401f46a00855618ac3480a,
  0x4bde74d51a134000043f0cf2f0fc000050915c066e43c111aa0e8b7048237103a00325ca12412400cd0370dc0000445084376e46f0f0386a83a2dc1208dc4108000072f7358b0e8000280615ed74247b,
  0x17ca1288783c49c0ce4714033000446e4d592281170a7b6a7f160563b878644503c2471e0003d5206107800083280691d8004823b1a4000288821c5f19000296ed17c0002857019b9050c109c4919c5e,
  0x9248c00001cb0ab2b88227248208002927d2b8004823a2ac000fc50124640ccab19000028491b45f20ca321cab0032c02844284a236c8792481170d0b685d161158dc6d1b4004823c21c000284412476,
  0x1e09e1e0003c4440189a2824617058b68a000082280a000001cbc103c49a922462785891cef410a000001028066e42809c3c110491081208c3144dc5798581705b179902088c17ca026a4616c002308b,
  0x20000190780032c02836108376e46f3541415cc40e0c11243a09c28350081883f13450191903985b2dcf12806917c7822c932b8b32d4804967c19000296822d4000072c2ae432b8802cc000fc5011247,
  0x788ec0d0050032c028611c515184000040a190410e3301ec6f041a30181201c7e05c270983c784ae0000a1bc386e43c1e0411986235027099e122c0000c66198000286f0e1b90f07810427098c1784d2,
  0x432f1d02413c2563406074096181814462cd06800a2f1781a0000a007340186410c571f83a1a04104f301ecae0410b68c660481a01c7377417085c90f027098611d405790481443b0ae2971ea61ac4e,
  0x658066e46f0a0383040f3480b001127400f00001725ba054740f5b90400b0d806cd17dcbcd70604f0702514d8d4718f03cac11d3d075d80240b001862b0d22b0003d512ab436000360ac000040a01415,
  0x90150432f1d006060217144f4590f4445f0ac000040a05410cbc74091ba6e44f0958dcd00661a363480f0002b02c2402c000042b05410cbc746e9b9018180840b13c257158d120ac02c0002c0b0000b,
  0xc14ac00303c103d00001028b41a8b66e815090746e41001b343dd7dcbc1813d23084256340f11c481453144c1d8bc09020621745e6add82bc2b642e13989c4409ea06e4bf1670d8000040a03dba6e448,
  0x42fb1404d640f1bc8a017cbf170822305b0000acb2d5b685872a4640cbdbc5482fc00296e72f400c97033d8ba0032500f0a00c0000f26c2c0300324c24b800327c20b600327c1cb500328c18b400329,
  0x2c36108376e46f3543d05057310382b0c11243a2d0270a0b52d8d42e0081880316c4d0cc3f1406d17c8328c8702c000040a109092e85731049019b90f4142b0c12d0270a0b52d8d42e0030e85b2df2f,
  0x9c442000a49f8370000acb0062006f350380203a1143f4e80922cc46e4d51e0411a0bb724d30ccbe560b90da8f4a0a89bc33000a59a436000d40e0080e81438f2f510b7364120cc003d598050000286a,
  0x8106a0000a91c9628cd017c5d18000290a5ba85f0000acb0411a0812585b36c7045436175284da6f2985b001209085b000681359013400028681047a02c90214925bc37180a7108aaa40203304d000a5,
  0xcbd442dcd9048140032c354f91154c52cca32e06a541207ed507c00018801bcd40e0080e8450fd3a024c16e42822daa0f0441e2a9ac4b2ac8e71806a340812546918000cb00a1046817477455e256012,
  0x1e04d2006f350380203a1143f16cd0175151c0db28ca11255a2995802cf93313a310411a0601de7045ca94969029d60051133be4a41014000781a0413127035038024c10a0080e8450fdaa4a01f050e3,
  0x32c0280622db935478134801bcd40e0080e8450fd3a024c10a1aa0f0441045b3405d455581c07136ca317c1407c60aa6b1790b20a6040500041507b4c600000a3ce5f2641f0032c028010188b6e4d5,
  0x1ac14000f565c1f0000b0186f0e03a11480350080fc331401405000cb00a018801bcd422c380e8456e4d51e04102c4d050e61d81f560713e55f17c92278f30500002b2c1040b454361755f4d8202a41f,
  0x88116e4100c03e01b34cbc7d8001813dc953421095c56344861a343480b00001cb00a02c781a04105057427301ec6f043343dc43048131cda407d23084cc57cad6991507958065a037048298fa8d270,
  0x857d088300386734863619b5120afb51b20f80c0344b050000040a05410cbc74091ba6e44f0958d018180873402c0e724220c2002c54d8083e7144861a34348110000b02c000280102c146e81509074,
  0x190f4450a938142581400327c9259050000280105410cbc74091ba6e44f0958d018180857dcd0220c00e0523411c484c41d714090f9b52bdb20300d12c0d0000105410cbc74091ba6e44f0958d01818,
  0x6340606021cd1c9088308d047120514c41d44dc584c096c8191a05e8bc19000010541035b2f1d0246e9b913c25634620502b6416f3b81900022104700507a6410805000004150432f1d0246e9b913f34,
  0xcc410f90f4464e17edc2340d001901e9080f800004150432f1d1ba6e406061234582b640330cc0002a7a29d6f26c9a07833000a5bbc1e0032c0040a0440b0340e2c0b1454150432f1d0246e9b913c25,
  0x6c8390c841030d60f8ecb2d0f4444e93adc205080d4190032c0040a044150432f1d0246e9b913c256340606021cd00b039c9088304540d540b00646619cd218c6b619b211c481440c35913714ec8dc4e,
  0x88300751302586120514c62971613050110000acd0061544610032000010280d02c0e7254d1741105410cbc74091ba6e44f0958d018180857dcd0220c06619cd218d866d61311c48144af44e297162f,
  0x52c0e14acc044003d52061c0e000010280b6e81509074039b9041c901b34cbc1813c256340d174190c81d02462618518bc680440d000010640d02c0e7254d044150432f1d0246e9b913c256340606021,
  0x2006f35038024c10a40b1e5c9190616a9b90f2be2bc2a0b60c52de8050000040d1906802cae425aa0e8571e734115c96e4800f0d444ebe02408048af3043f2dc280a450b68ef0aab706d780b57983016,
  0x2b2f04006034801bcd40e0093042902c7972464184080e8450fc506e4286a83caf8b22bc4410468050ec064161707f5e6d41754dbf01b10917058002967406c00004eccbc1004ad6b64e2064000280d,
  0xc410821e08394b2b6fc06c422a525080b42d4b62e0032cc32358e9b756f0cc940cc00c9f2496033001b26dcb90c8000040a0186f02c0d1e5c919061200d40e009305b90f041cbc100a4167901600001,
  0x51ce00b0000341122f340e8ae11847194110000a034110cc571bf3411847100110000102811034641046802c066e46f2003c3543d0e079350ac6a83a72409022be114583043f2bcb251028184162dc12,
  0x89c75cc07b1ac71041a30482901de305c260b01f4a53207c000040a0180d15c7b68c07cc01004b340e81711c750a03c11864106271c4290446b78c261ce2d1684304c0b72561b4a210b14b8360e2c941,
  0x59aa0e8d2724082debe11458304610fc1208c312bcb25102814010821c58383252cad032fc0381b108522a4202d0b52d8b800cb33a64591246254030000a00411034641040b01b3410c4611c570e813,
  0x120510ee2971ed21ad4d78aba0d00300001028030446603464105b91bc800f0570e0d42ed130e8d202061114c10fc29141e43bc1402c000040a0440d1904102c1f6e46f2003c3543d15c381e4d42b044,
  0xcd2290f82b43d111c24e204960d44c3990826c9e01c3702caa02c002928002c00296e801c000040a034641a0410446600c0b01b3410c571f83a04f301ec1068c1201c7377417085c90f027098611d5e4,
  0x63406074096181814462085230883044d16cd00b1042b00a2f6405d1c910b4c5fb91402749c0784c29ca85a686a7d66008000040a014150432f1d02413c25634060740961848060217145118913088f7,
  0x7a0de008000040a018f701516054241d022041130742fcbc1813d23084256346202586121c506a29009df1c46e1b02b5bd2f7a590b849b474e627160a04a7008000040a00c1a014150432f1d02413c25,
  0x38002409b3cc0d001b96e8641046822d901e89003000c9f2494c0b000a5a140500001028026e46f6e83c0e06415c8b201aa0e868104d42ed131140902061048c10fcb70a029142da790ef1702db5979,
  0x2ac882f47022c0d36d665a89902c6b1bc3839c80350080e8450fc57140093042811068b52d31710cae1ee3581004829b58110006f6e5ba0e03a114641048022c0e0465e4380e00112748110012044ac5,
  0x45479175c9044000072c028026e5ba190410340c2006f350380203a1143f15c50025aa22cf3210992240b2ac882f4701acdb258d00385d04423434b7b587f0440000f2c028016e5ba190413cc8903084,
  0x3cc84224ab04c8803000290a5a0c130000a045b96e8641040d2006f350380203a1143f15c50024c10a0441a08b0f08f36e471c102781e40a40d00003cb00a6e5ba190410348b1bc112348f340db1c162,
  0x15c441248b9164f220e617c0701528034701acdb2580e3405d0440000b2c159b96e8801bcd40e0080e8450fc571400930428160641a08b7826f048294acb7728190a80d00001cb1b96e8641040c0440d,
  0x1bcd40e0080e8450fc5714009304581103c0a50d042d3cbcb743adf358136e0bc334c681413000036e5ba1bcc95594c38c130000a009b96e864104f31a07a2640b28884030801bcd40e0080e8450fc58,
  0x5685d4951a910e704c10172d5b502302c000280100db96e8641c0801bcd40e0080e8450fc571400930428104680f1e4b5ad90b81208dee040d6ae0c95594c38c1000002004036e5ba1907022c9e36c80,
  0x1143f15c501248b01c054a00b9bc0d2980e56896014004823f038000080a00db96e864104f31a07a264a21bc571240501c112780b2100c200d40e009304280203a1143f1604422c701acdb2596a038d0,
  0x6e5ba2006f35038024c10a0081906822ce64099039d6aac807001b96e8801bcd40e0080e8450fc5714064104681e8f321005220a321c050000a00b2c6e5ba190413cc681e8a2264842006f350380203a,
  0x203a1143f15c50024c10a0641046822c3c21ce6408db790700a5e002c00008030140c6e5ba2006f350380203a1143f16057110491906822cc424d642380791246915682709f6415a5aaff00c0000d64,
  0x202b2c00c070140c6e5ba2006f350380203a1143f15c5016044124641046822e47244922359036e4420c705683649407000010146f6e5ba0e03a1140b01cab1a48a01c00028056e5ba2006f35038,
  0x1900f0300001c080246502c0000f340240000c0211808000030084701c006e5ba19003014030000acb0711f11501400029b96e8801bcd40e00930428190411a08b0f00500c073990236de41c02978003,
  0x1c09018040100000c060180002c0f014070400236c4c240922624f0300003002168020000c0085904000014090340a0222d0300003005014000380c1c00f0000d024010280889c0e0000c1040d00007,
  0x2007045900309323e5004c014280100008004040380d129e2048010000e0506b0380001c0a020090184005000449206f413000070400600c0c24c8f940922608525c37948a748e810440000cf700c00,
  0x405034f30080003001004000181024c8e23e4d0040200c010000d02004038531522b00c0000c0a0141001c0602c040080f04590030a324c8f94099078a721837238d041c600705d008000400602c04,
  0x400402018073380100003008a2008000040320c01000010240a0200db70010000200c9901000004040347a00c00]

private def cert : List Nat := cert0 ++ cert1

end Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro a hF hC
  exact Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.refute 10 10 1023 63 802 84 0x7f00000000000000000006552a4800000000000000000000000000000000000c915a9200000000000054a920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000192495200000000000000000000000000000000000000000000000000000000000000000000000000a48000000000000000000800000000000009100009d50200848000000dc6204a0000000d77f0a58000f200000000000300000d77d1458300fe0000110000000730000000000000000fcaeebfb0000000000000200000000000000000004902022f3000000f7eaffff00000000010000040ff7533911f5fa7000ffff8bf54ef000fffbdffbdfe000ffffbbffcaf00091286000ffb000ffaf5bf9eff0000000000000000099a96000fff000b9286000ffb00020a22402000080000b31502179ff800001000012000007b601329d9e400000200000000000040006c4e60000370000000000000004000264a600003719282d0789020000000260e60000375144c60501e00002920036bb9e60007b75fd3bf9fe000000000000000000080380009403ffdedffc5ae6003b05bdbffffe0064ef73c70e01fc74ff73c70e01fc64dd7bc70e01fc _ _ Cert_R45_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2.cert (by decide +kernel) a hF hC
